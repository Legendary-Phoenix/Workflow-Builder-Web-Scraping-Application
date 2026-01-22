"""
scraper_workflow_app_v9.5.py
Single-file Tkinter web scraping workflow builder (v9.5 - Reordering, Stop, & UI Fixes)

Changes from v9.4:
- Feature: Reorder Actions
  - Added Up (▲) and Down (▼) buttons to each action block on the canvas.
  - Implemented `App._move_action(idx, direction)` to handle moving actions.
  - Added `Workflow.fix_all_indices_after_move(old_idx, new_idx)` to safely
    remap all `child_indices` after an action is moved in the main list.
  - `App._get_indent_level(action_idx)` helper extracted for move validation.
  - Move logic prevents moving actions between different indent levels.

- Feature: Stop Workflow
  - Added `stop_requested` (threading.Event) to `ScraperEngine`.
  - Added `stop()` method to `ScraperEngine` to set the event.
  - Added "Stop Workflow" button to `App` UI (`self.stop_button`).
  - `App._run_workflow_threaded` and `App._run_workflow` now manage
    the `run_button` and `stop_button` states.
  - Added `App._stop_workflow()` to call `self.last_engine.stop()`.
  - `ScraperEngine` run methods (`run`, `_run_loop_click`, `_run_load_more`,
    `_run_infinite_scroll`, `_run_child_actions`) now check
    `self.stop_requested.is_set()` and halt execution if true.

- Feature: HTML Structure "Exact Match"
  - `make_html_structure_default` now includes `"text_exact_match": False`.
  - `HtmlStructureEditor` UI (class `HtmlStructureEditor`):
    - Added "Exact" `ttk.Checkbutton` (`self.text_exact_match_var`).
    - Added `self.exact_match_check` to grid.
    - `_write_back` now saves `text_exact_match` state.
    - `set_disabled` now disables the checkbox.
  - Matching function `element_matches` (BeautifulSoup):
    - Updated to check `selector.get("text_exact_match", False)`.
    - Performs an exact match (`text == t`) if True.
  - Selenium finders (`_find_selenium_elements_by_structure`, `_find_selenium_element_by_structure`):
    - Updated text filtering logic to check `text_exact_match` and
      use either `text == elem_text.strip()` or `text.lower() in elem_text.lower()`.

- Bugfix: Loop Click Toggles
  - `App._config_loop_click`:
    - All `ttk.Checkbutton`s (`go_back_var`, `javascript_click_var`,
      `run_children_first_var`, `iterate_single_button_var`, `uniform_var`)
      now have a `command` that immediately updates the `action` dictionary
      using `action.update(...)`.
    - This ensures toggle changes are remembered when switching between
      action configs, just like text fields.

- Migration Logic (`_load_workflow`):
  - Updated to add new (default False) `text_exact_match` key to all
    HTML structures it finds (e.g., in `button_structure`, `selector`, etc.)
    using `dict.setdefault("text_exact_match", False)`.
"""

import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import json
import os
import threading
import time
import re
from functools import partial

# Scraping libraries
from selenium import webdriver
from selenium.webdriver.common.by import By
from selenium.webdriver.chrome.options import Options as ChromeOptions
from selenium.webdriver.chrome.service import Service as ChromeService
from selenium.webdriver.edge.options import Options as EdgeOptions
from selenium.webdriver.edge.service import Service as EdgeService
from bs4 import BeautifulSoup, NavigableString
import pandas as pd
import shutil

# ---------- Constants ----------
COMMON_TAGS = ["div", "ul", "li", "a", "button", "option", "span", "select", "p", "b", "input", "strong", "section", "article", "address", "table", "tr", "th", "td", "hr", "h1", "h2", "h3", "h4", "h5", "h6", "img"]

ACTION_TYPES = [
    "Loop Click",
    "Load More Button",
    "Extract HTML Data",
    "Infinite Scroll",
    "End Flag",
    "Filter Type Aggregation"
]

def get_direct_text_only(element):
    """
    Extract ONLY the direct text nodes of an element,
    excluding text from child tags.
    """
    if element is None:
        return ""
    
    text_parts = []
    for child in element.children:
        if isinstance(child, NavigableString):
            text_parts.append(str(child).strip())
    
    return " ".join(filter(None, text_parts)).strip()

def get_all_descendant_text(element):
    """
    Extracts all descendant text, flattens it, and cleans it.
    """
    if element is None:
        return ""
    
    text = element.get_text(" ", strip=True)
    return re.sub(r'\s+', ' ', text).strip()

# ---------- Helper function to recursively enable/disable widgets ----------
def set_frame_state(frame, state):
    """Recursively enable or disable all widgets in a frame.
    state: 'normal' or 'disabled'
    """
    for child in frame.winfo_children():
        widget_type = child.winfo_class()
        try:
            if widget_type in ('TFrame', 'Frame', 'TLabelframe', 'Labelframe'):
                # Recursively handle nested frames
                set_frame_state(child, state)
            else:
                child.configure(state=state)
        except tk.TclError:
            # Some widgets don't support state config, skip them
            pass

# ---------- Factories for action dicts ----------
def make_html_structure_default(tag="div"):
    """Return an HTML structure dict with tag, attributes list, text filter, and exact match toggle."""
    return {
        "tag": tag, 
        "attributes": [], 
        "text": "",
        "text_exact_match": False # NEW v12.0
    }

def make_loop_click_action():
    return {
        "type": "Loop Click",
        # New: Main toggle
        "iterate_single_button": False,
        
        # New: Single Button Mode Config
        "single_button_structure": make_html_structure_default("button"),
        "single_button_max_iterations": 10,
        
        # Existing: List Button Mode Config
        "uniform": True,
        "button_container": make_html_structure_default(""),
        "button_structure": make_html_structure_default("button"),
        "list_uniform_max_iterations": 10, # Renamed from number_of_buttons
        "button_list": [],
        
        # Shared Config
        "wait_after_click": 1.0,
        "go_back": False,
        "child_indices": [],
        
        # NEW v11.0 Config
        "javascript_click": False,
        "run_children_first": False,
    }

def make_load_more_action():
    return {
        "type": "Load More Button",
        "button_structure": make_html_structure_default("button"),
        "max_attempts": 20,
        "wait_after_click": 1.0
    }

def make_data_field_default(name="Field 1"):
    """
    Returns a default dictionary for a single data field,
    including new data identification parameters.
    """
    return {
        "name": name,
        # --- Element Identification ---
        "selector": make_html_structure_default(""),
        "index": 0,
        "extract_all_descendant_text": False, # NEW
        "regex_patterns": [],
        "relative_start": make_html_structure_default(""),
        "relative_end": make_html_structure_default(""),
        # --- Data Identification (New) ---
        "data_line_index": -1, # -1 means not used
        "data_relative_start": make_html_structure_default(""),
        "data_relative_end": make_html_structure_default(""),
        "data_extraction_regex": []
    }

def make_extract_action():
    return {
        "type": "Extract HTML Data",
        "container_unique": True,
        "scrape_visible_only": False, # NEW
        "container": make_html_structure_default("div"),
        "fields": [
            # {"name": "Field 1", "selector": {...}, "index": 0, ...}
        ],
        "parent_container": make_html_structure_default(""),
        "container_range_start": make_html_structure_default(""),
        "container_range_end": make_html_structure_default("")
    }

def make_infinite_scroll_action():
    return {
        "type": "Infinite Scroll",
        "page_scroll": True,
        "scroll_element": make_html_structure_default(""),
        "scroll_step": 1000,
        "pause_per_scroll": 1.0,
        "max_scroll_attempts": 50
    }

def make_end_flag_action():
    return {"type": "End Flag"}

def make_filter_type_aggregation_action():
    return {
        "type": "Filter Type Aggregation",
        # General
        "wait_after_click": 2.0,
        "unselect_previous_filter": False,
        "javascript_click": False,
        "run_children_first": False,
        # Filter Button Iteration
        "button_container": make_html_structure_default(""),
        "uniform_button_structure": True,
        "uniform_button_structure_detail": make_html_structure_default("button"),
        "uniform_max_iterations": 10,
        "non_uniform_button_list": [],
        # Type Values
        "type_identifier_field_name": "type",
        "type_values": [],
        "merge_rule_fields": ["name", "address"],
        "child_indices": []
    }

# ---------- Utilities for matching and extraction (same essence as v1) ----------
def element_matches(soup_element, selector):
    """Check tag, attributes and text match (substring or exact)."""
    if selector is None or soup_element is None:
        return True
    
    # Handle NavigableString
    if not hasattr(soup_element, 'name'):
        return False
        
    tag = (selector.get("tag") or "").strip().lower()
    if tag and soup_element.name != tag:
        return False
    attrs = selector.get("attributes", []) or []
    for name, val in attrs:
        name = (name or "").strip()
        val = (val or "").strip()
        if not name:
            continue
        if name not in soup_element.attrs:
            return False
        if val:
            actual = soup_element.attrs.get(name)
            if isinstance(actual, list):
                if val not in actual and not any(val in str(a) for a in actual):
                    return False
            else:
                if val not in str(actual):
                    return False
                    
    # --- NEW v12.0: Exact Match Logic ---
    text = (selector.get("text") or "").strip()
    text_exact = selector.get("text_exact_match", False) # Get toggle state
    
    if text:
        t = soup_element.get_text(" ", strip=True)
        if text_exact:
            if text != t: # Exact match
                return False
        else:
            if text.lower() not in t.lower(): # Substring match
                return False
                
    return True

def find_elements_by_structure(soup, structure):
    """Find BS elements that match provided structure (tag + attributes + text)."""
    tag = (structure.get("tag") or "").strip()
    if not tag:
        return []
    candidates = soup.find_all(tag)
    return [c for c in candidates if element_matches(c, structure)]

def extract_field_value(container_soup, field_definition):
    """
    Extract text from an element in the container.
    Stage 1: Find the element using selector, index, regex, and relative positioning.
    Stage 2: Extract specific data from within the found element.
    """
    
    # --- STAGE 1: ELEMENT IDENTIFICATION (Find the HTML element) ---
    
    selector = field_definition.get("selector", {})
    tag = (selector.get("tag") or "").strip()

    if not tag:
        # No tag specified, just use the container itself as the element
        found_element = container_soup
    else:
        # 1. Find all candidates by base selector
        all_candidates = [
            c for c in container_soup.find_all(tag)
            if element_matches(c, selector)
        ]
        if not all_candidates:
            return ""

        # 2. Filter by Relative Positioning (if specified)
        relative_start = field_definition.get("relative_start", {})
        relative_end = field_definition.get("relative_end", {})
        has_start = bool(relative_start.get("tag"))
        has_end = bool(relative_end.get("tag"))

        positioned_candidates = []
        if not has_start and not has_end:
            positioned_candidates = all_candidates
        else:
            all_descendants = list(container_soup.find_all(True))
            start_idx = -1
            end_idx = len(all_descendants)

            if has_start:
                for i, el in enumerate(all_descendants):
                    if element_matches(el, relative_start):
                        start_idx = i
                        break 
            
            if has_end:
                search_from = max(0, start_idx)
                for i in range(search_from, len(all_descendants)):
                    el = all_descendants[i]
                    if element_matches(el, relative_end):
                        end_idx = i
                        break 
            
            for c in all_candidates:
                try:
                    c_idx = all_descendants.index(c)
                    if start_idx < c_idx < end_idx:
                        positioned_candidates.append(c)
                except ValueError:
                    continue
        
        if not positioned_candidates:
            return ""

        # 3. Filter by Regex (if specified)
        regex_patterns = [p for p in field_definition.get("regex_patterns", []) if p]
        final_candidates = []
        if not regex_patterns:
            final_candidates = positioned_candidates
        else:
            compiled_regexes = [re.compile(p) for p in regex_patterns]
            for c in positioned_candidates:
                text = c.get_text(" ", strip=True)
                if any(r.search(text) for r in compiled_regexes):
                    final_candidates.append(c)
        
        if not final_candidates:
            return ""

        # 4. Select by Index
        index = field_definition.get("index", 0)
        if index < len(final_candidates):
            found_element = final_candidates[index]
        else:
            return "" # Index out of bounds

    # --- STAGE 2: DATA IDENTIFICATION (Extract text *from within* the element) ---
    
    data_line_index = field_definition.get("data_line_index", -1)
    data_rel_start = field_definition.get("data_relative_start", {})
    data_rel_end = field_definition.get("data_relative_end", {})
    data_regex = [p for p in field_definition.get("data_extraction_regex", []) if p]

    has_spatial = bool(data_rel_start.get("tag"))
    has_line = (data_line_index >= 0)
    has_regex = bool(data_regex)

    # NEW: Check for all descendant text extraction
    extract_all_text = field_definition.get("extract_all_descendant_text", False)
    if extract_all_text:
        return get_all_descendant_text(found_element)

    if not has_spatial and not has_line and not has_regex:
        # No data identification rules, return DIRECT text only (no children)
        return get_direct_text_only(found_element)
        
    # --- Process Data Identification ---
    
    extracted_text = None

    # 1. Apply Data Spatial Awareness (Relative Positioning *within* element)
    if has_spatial:
        start_el = None
        if data_rel_start.get('tag'):
            # Find first element matching start selector
            start_el = found_element.find(lambda el: element_matches(el, data_rel_start))
        
        text_nodes = []
        
        if start_el:
            # Start from the *next sibling* of the start element
            current_node = start_el.next_sibling
        else:
            # No start element, start from the first child of the found_element
            current_node = found_element.next
        
        while current_node:
            # Check if we hit the end element
            if data_rel_end.get('tag') and element_matches(current_node, data_rel_end):
                break
                
            if isinstance(current_node, NavigableString):
                text_nodes.append(str(current_node).strip())
            
            current_node = current_node.next_sibling

        extracted_text = " ".join(filter(None, text_nodes)).strip()

    # 2. If spatial wasn't used, get text for line indexing
    if extracted_text is None:
        extracted_text = get_direct_text_only(found_element)

    # 3. Apply Line Index
    if has_line:
        lines = extracted_text.split('\n')
        if data_line_index < len(lines):
            extracted_text = lines[data_line_index].strip()
        else:
            extracted_text = "" # Line index out of bounds

    # 4. Apply Data Extraction Regex with Fallback to Original Text
    if has_regex:
        compiled_regexes = [re.compile(p) for p in data_regex]
        for r in compiled_regexes:
            matches = r.findall(extracted_text)
            if matches:
                # findall returns list of strings or list of tuples (if groups)
                if isinstance(matches[0], tuple):
                    extracted_text = " ".join([" ".join(filter(None, m)) for m in matches]).strip()
                else:
                    extracted_text = " ".join(matches).strip()
                break  # Stop after first successful match
        else:
            # No matches from any regex — fallback to original text
            extracted_text = extracted_text.strip()

    return extracted_text.strip()


# ---------- Workflow model ----------
class Workflow:
    def __init__(self):
        self.actions = []
        self.meta = {
            "start_url": "",
            "output_filename": "scraped_data",
            "output_dir": os.getcwd(),
            "output_format": "xlsx",
            "browser_type": "chrome",  # chrome or edge
            "browser_mode": "headless",
            "page_ready_timeout": 5,
            "deduplicate_data": True
        }

    def _fix_indices_after_remove(self, removed_idx):
        """
        Iterates over all Loop Click actions and adjusts their child_indices
        to account for a removed action at removed_idx.
        """
        for parent in self.actions: # Check all potential parents
            if parent.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                old_indices = parent.get("child_indices", [])
                new_indices = []
                for child_idx in old_indices:
                    if child_idx == removed_idx:
                        continue  # This child was the one deleted
                    elif child_idx > removed_idx:
                        new_indices.append(child_idx - 1) # Shift index down
                    else:
                        new_indices.append(child_idx) # Unaffected
                parent["child_indices"] = new_indices

    def _fix_indices_after_add(self, added_idx):
        """
        Iterates over all Loop Click actions and adjusts their child_indices
        to account for a new action added at added_idx.
        """
        for parent in self.actions: # Check all potential parents
            if parent.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                old_indices = parent.get("child_indices", [])
                new_indices = []
                for child_idx in old_indices:
                    if child_idx >= added_idx:
                        new_indices.append(child_idx + 1) # Shift index up
                    else:
                        new_indices.append(child_idx) # Unaffected
                parent["child_indices"] = new_indices
    
    # --- NEW v12.0: Reordering actions ---
    def fix_all_indices_after_move(self, old_idx, new_idx):
        """
        After an action is moved from old_idx to new_idx in self.actions,
        this function remaps all child_indices to point to the correct
        new locations.
        """
        for parent in self.actions: # Check all potential parents
            if parent.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                old_indices = parent.get("child_indices", [])
                new_indices = []
                
                for child_idx in old_indices:
                    if child_idx == old_idx:
                        # The child *was* the action that moved
                        new_indices.append(new_idx)
                    
                    elif old_idx < new_idx:
                        # Action moved DOWN (e.g., 2 -> 5)
                        # Indices in (old_idx, new_idx] shift UP (e.g., 3->2, 4->3, 5->4)
                        if old_idx < child_idx <= new_idx:
                            new_indices.append(child_idx - 1)
                        else:
                            new_indices.append(child_idx) # Unaffected
                            
                    elif old_idx > new_idx:
                        # Action moved UP (e.g., 5 -> 2)
                        # Indices in [new_idx, old_idx) shift DOWN (e.g., 2->3, 3->4, 4->5)
                        if new_idx <= child_idx < old_idx:
                            new_indices.append(child_idx + 1)
                        else:
                            new_indices.append(child_idx) # Unaffected
                            
                # Replace with newly mapped indices
                parent["child_indices"] = new_indices

    def add_action(self, action, pos=None):
        """
        Adds an action at pos (or end) and fixes all child_indices.
        Returns the actual index where the action was inserted.
        """
        if pos is None:
            pos = len(self.actions)
            self.actions.append(action)
        else:
            self.actions.insert(pos, action)
        # Fix all indices *after* inserting
        self._fix_indices_after_add(pos)
        return pos # Return the actual insertion index

    def remove_action_and_fix(self, idx):
        """
        Removes an action at idx and fixes all child_indices references.
        """
        if 0 <= idx < len(self.actions):
            self.actions.pop(idx)
            self._fix_indices_after_remove(idx)

    def to_json(self):
        return json.dumps({"meta": self.meta, "actions": self.actions}, indent=2, default=str)
    def save_to_file(self, path):
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.to_json())
    def load_from_file(self, path):
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        self.meta = data.get("meta", self.meta)
        self.actions = data.get("actions", self.actions)

# ---------- Scraper engine (reused logic, unaffected by UI changes) ----------
class ScraperEngine:
    def __init__(self, workflow: Workflow, status_callback=None):
        self.workflow = workflow
        self.status_cb = status_callback or (lambda s: None)
        self.driver = None
        self.dataframes_per_filter_iteration = [] # For Filter Type Aggregation
        self.data_records = []
        self.execution_log = []  # Store all log messages
        # NEW: Stats for final message
        self.total_records_extracted = 0
        self.duplicate_records_found = 0
        self.final_records_saved = 0
        self.empty_rows_removed = 0
        # --- NEW v12.0: Stop Flag ---
        self.stop_requested = threading.Event()
        
    def log(self, s):
        print("[Scraper]", s)
        self.execution_log.append(s)
        self.status_cb(s)
        
    # --- NEW v12.0: Stop Method ---
    def stop(self):
        """Signals the engine to stop execution."""
        self.log("Stop signal received.")
        self.stop_requested.set()

    def start_browser(self):
        browser_type = self.workflow.meta.get("browser_type", "chrome").lower()
        browser_mode = self.workflow.meta.get("browser_mode", "headless")
        
        self.log(f"Starting {browser_type} browser in {browser_mode} mode...")
        
        try:
            if browser_type == "edge":
                # Check if msedgedriver is in PATH
                driver_path = shutil.which("msedgedriver") or shutil.which("msedgedriver.exe")
                if not driver_path:
                    raise FileNotFoundError(
                        "msedgedriver.exe not found in PATH. "
                        "Please add the Edge WebDriver to your system PATH or place it in the same directory as this script."
                    )
                
                self.log(f"Using Edge driver from: {driver_path}")
                
                options = EdgeOptions()
                if browser_mode == "headless":
                    options.add_argument("--headless=new")
                    options.add_argument("--disable-gpu")
                    options.add_argument("--window-size=1920,1080") 
                options.add_argument("--no-sandbox")
                options.add_argument("--disable-dev-shm-usage")
                
                # Use Service with driver path or let Selenium find it in PATH
                try:
                    service = EdgeService()  # Will use PATH
                    self.driver = webdriver.Edge(service=service, options=options)
                except Exception as e:
                    # Fallback to explicit path
                    service = EdgeService(executable_path=driver_path)
                    self.driver = webdriver.Edge(service=service, options=options)
                
                self.log("Edge browser started successfully")
                
            else:  # default to chrome
                # Check if chromedriver is in PATH
                driver_path = shutil.which("chromedriver") or shutil.which("chromedriver.exe")
                if not driver_path:
                    raise FileNotFoundError(
                        "chromedriver.exe not found in PATH. "
                        "Please add the Chrome WebDriver to your system PATH or place it in the same directory as this script."
                    )
                
                self.log(f"Using Chrome driver from: {driver_path}")
                
                options = ChromeOptions()
                if browser_mode == "headless":
                    options.add_argument("--headless=new")
                    options.add_argument("--disable-gpu")
                    options.add_argument("--window-size=1920,1080")
                options.add_argument("--no-sandbox")
                options.add_argument("--disable-dev-shm-usage")
                
                # Use Service with driver path or let Selenium find it in PATH
                try:
                    service = ChromeService()  # Will use PATH
                    self.driver = webdriver.Chrome(service=service, options=options)
                except Exception as e:
                    # Fallback to explicit path
                    service = ChromeService(executable_path=driver_path)
                    self.driver = webdriver.Chrome(service=service, options=options)
                
                self.log("Chrome browser started successfully")
            
            timeout = max(1, int(self.workflow.meta.get("page_ready_timeout", 5)))
            self.driver.set_page_load_timeout(timeout)
            
        except FileNotFoundError as e:
            self.log(f"❌ Driver not found: {e}")
            raise
        except Exception as e:
            self.log(f"❌ Failed to start browser: {e}")
            raise
            
    def stop_browser(self):
        try:
            if self.driver:
                self.driver.quit()
                self.log("Browser stopped.")
        except Exception as e:
            print("Error closing browser:", e)
        self.driver = None
        
    def open_start_page(self):
        url = self.workflow.meta.get("start_url", "")
        if not url:
            raise ValueError("Start URL empty")
        self.log(f"Opening {url}")
        self.driver.get(url)
        time.sleep(float(self.workflow.meta.get("page_ready_timeout", 5)))
    
    def run(self):
        try:
            # Check stop flag before starting
            if self.stop_requested.is_set(): self.log("Stop requested before start."); return
            
            self.start_browser()
            
            if self.stop_requested.is_set(): self.log("Stop requested after browser start."); return
            
            self.open_start_page()
            
            # Check stop flag after opening page
            if self.stop_requested.is_set(): self.log("Stop requested after page load."); return
            
            # Build a set of all child indices
            child_indices_set = set()
            self.ultimate_ancestors = {} # Map child_idx -> ultimate_ancestor_type

            def find_ancestors(parent_action, parent_idx):
                ultimate_ancestor_type = self.ultimate_ancestors.get(parent_idx, parent_action.get("type"))
                for child_idx in parent_action.get("child_indices", []):
                    child_indices_set.add(child_idx)
                    self.ultimate_ancestors[child_idx] = ultimate_ancestor_type
                    if 0 <= child_idx < len(self.workflow.actions):
                        find_ancestors(self.workflow.actions[child_idx], child_idx)

            for i, action in enumerate(self.workflow.actions):
                if action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                    find_ancestors(action, i) # Now 'i' is correctly defined

            for i, action in enumerate(self.workflow.actions):
                if self.stop_requested.is_set():
                    self.log("Stop requested. Halting workflow.")
                    break
                    
                # If this action is a child of *any* Loop Click, skip it.
                # It will be executed by its parent.
                if i in child_indices_set:
                    self.log(f"Action {i+1}/{len(self.workflow.actions)}: {action.get('type')} (is child, skipping main execution)")
                    continue
                    
                self.log(f"Action {i+1}/{len(self.workflow.actions)}: {action.get('type')}")

                # Run the action
                self._execute_action(action, i)
                
                if action.get("type") == "End Flag":
                    self.log("End Flag reached.")
                    break
            else:
                # If no End Flag was found or run
                if not self.stop_requested.is_set(): # Only save if not stopped
                    if not self.data_records:
                         self.log("⚠️ Workflow finished, but no End Flag was found. No data was extracted.")
                    else:
                        self._save_data()
                        self.log("Workflow finished; saved data.")
                        
        except Exception as e:
            if not self.stop_requested.is_set(): # Don't log error if it was from stopping
                self.log(f"Execution error: {e}")
            self.log(f"Data records collected so far: {len(self.data_records)}")
            
        finally:
            self.stop_browser()

    def _execute_action(self, action, action_idx):
        """Helper to run a single action by type."""
        t = action.get("type")
        if t == "Loop Click":
            self._run_loop_click(action, action_idx)
        elif t == "Load More Button":
            self._run_load_more(action)
        elif t == "Extract HTML Data":
            self._run_extract(action, action_idx)
        elif t == "Infinite Scroll":
            self._run_infinite_scroll(action)
        elif t == "Filter Type Aggregation":
            self._run_filter_type_aggregation(action, action_idx)
        elif t == "End Flag":
            self._save_data()
            self.log("End Flag: saved data.")

    def _scroll_element_into_view(self, element):
        """
        Scrolls a Selenium element into view before clicking.
        """
        try:
            self.driver.execute_script("arguments[0].scrollIntoView(true);", element)
            time.sleep(0.5) # Wait for scroll to settle
            self.log("Scrolled element into view")
        except Exception as e:
            self.log(f"⚠️ Warning: Could not scroll element into view: {e}")

    def _run_child_actions(self, child_indices, parent_idx):
        """
        NEW HELPER: Executes a list of child actions by their indices.
        """
        self.log(f"Running {len(child_indices)} child action(s)...")
        for child_idx in child_indices:
            # --- NEW v12.0: Check stop flag in child loop ---
            if self.stop_requested.is_set():
                self.log("Stop requested before child action.")
                break
                
            if 0 <= child_idx < len(self.workflow.actions):
                child_action = self.workflow.actions[child_idx]
                self.log(f"  -> Running child: {child_action.get('type')} (Action #{child_idx+1})")
                self._execute_action(child_action, child_idx) # Recursive call
            else:
                self.log(f"  -> ⚠️ Invalid child index: {child_idx}")

    def _click_element_with_retry(self, element, use_js_click, max_retries=3, delay=1.5):
        """
        NEW HELPER: Tries to click an element with retry logic.
        Handles normal vs. JS click and scrolling.
        Returns True on success, False on failure.
        """
        if not element:
            self.log("Element to click is None.")
            return False
            
        for attempt in range(max_retries):
            # --- NEW v12.0: Check stop flag before click attempt ---
            if self.stop_requested.is_set():
                self.log("Stop requested during click retry.")
                return False
                
            try:
                # Scroll into view *inside* the retry loop
                self._scroll_element_into_view(element)
                
                if use_js_click:
                    self.log(f"Attempting JS click (attempt {attempt + 1}/{max_retries})...")
                    self.driver.execute_script("arguments[0].click();", element)
                else:
                    self.log(f"Attempting normal click (attempt {attempt + 1}/{max_retries})...")
                    element.click()
                
                self.log("Click successful.")
                return True # Success
                
            except Exception as e:
                self.log(f"⚠️ Click attempt {attempt + 1}/{max_retries} failed: {e}")
                if attempt < max_retries - 1:
                    self.log(f"Retrying in {delay}s...")
                    time.sleep(delay)
                else:
                    self.log("Max retries reached. Click failed.")
                    
        return False # Failed all retries

    def _run_loop_click(self, action, action_idx):
        
        # --- Get all action parameters ---
        iterate_single_button = bool(action.get("iterate_single_button", False))
        wait_after_click = float(action.get("wait_after_click", 1.0))
        go_back = bool(action.get("go_back", False))
        child_indices = action.get("child_indices", [])
        
        # NEW v11.0 params
        use_js_click = bool(action.get("javascript_click", False))
        run_children_first = bool(action.get("run_children_first", False))
        
        
        # --- NEW: SINGLE BUTTON ITERATION LOGIC (Refactored for v11.0) ---
        if iterate_single_button:
            self.log("Running in Single Button Iteration mode.")
            struct = action.get("single_button_structure", {})
            max_iterations = int(action.get("single_button_max_iterations", 10))
            
            for i in range(max_iterations):
                # --- NEW v12.0: Check stop flag in loop ---
                if self.stop_requested.is_set():
                    self.log("Stop requested in loop.")
                    break
                    
                self.log(f"Single Button Iteration: Attempt {i + 1}/{max_iterations}")
                
                # 1. Run Children (if 'Run First' is on)
                if run_children_first:
                    self._run_child_actions(child_indices, action_idx)
                    if self.stop_requested.is_set(): break # Stop after children

                # 2. Find the button
                selenium_elem = self._find_selenium_element_by_structure(struct, occurrence=0)
                if not selenium_elem:
                    self.log("Single button not found. Stopping loop.")
                    break # Button disappeared, stop iterating
                
                # 3. Click the button (with retry)
                click_success = self._click_element_with_retry(
                    selenium_elem, use_js_click, max_retries=3, delay=1.5
                )
                
                if not click_success:
                    self.log(f"Failed to click single button after retries at iteration {i + 1}.")
                    self.log("Stopping loop due to error.")
                    break # Click failed, stop iterating
                
                # Check stop flag *after* click but before sleep
                if self.stop_requested.is_set():
                    self.log("Stop requested in loop.")
                    break
                    
                self.log(f"Clicked single button (iteration {i + 1})")
                time.sleep(wait_after_click)
                    
                # 4. Run Children (if 'Run First' is off)
                if not run_children_first:
                    self._run_child_actions(child_indices, action_idx)
                    if self.stop_requested.is_set(): break # Stop after children
                        
                # 5. Go Back (if configured)
                if go_back:
                    if self.stop_requested.is_set(): break
                    self.log("Going back...")
                    self.driver.back()
                    time.sleep(wait_after_click)
            
            self.log(f"Single button iteration finished.")

        # --- EXISTING: LIST BUTTON ITERATION LOGIC (Refactored for v11.0) ---
        else:
            self.log("Running in List Button Iteration mode.")
            container_struct = action.get("button_container", {})
            uniform = bool(action.get("uniform", True))
            clicked = 0
            
            if uniform:
                # --- Uniform List Mode ---
                struct = action.get("button_structure", {})
                max_clicks = int(action.get("list_uniform_max_iterations", 10))
                
                for i in range(max_clicks):
                    # --- NEW v12.0: Check stop flag in loop ---
                    if self.stop_requested.is_set():
                        self.log("Stop requested in loop.")
                        break
                        
                    # 1. Run Children (if 'Run First' is on)
                    if run_children_first:
                        self._run_child_actions(child_indices, action_idx)
                        if self.stop_requested.is_set(): break # Stop after children
                        
                    # 2. Find the button for this iteration
                    # On each loop, re-find elements to prevent StaleElementReferenceException
                    current_containers = []
                    if container_struct.get("tag"):
                        current_containers = self._find_selenium_elements_by_structure(container_struct)
                        if not current_containers:
                            self.log("Loop Click (Uniform): Containers disappeared. Stopping.")
                            break
                    else:
                        current_containers = [self.driver] # Use whole page
                        
                    all_buttons_now = []
                    for context in current_containers:
                        all_buttons_now.extend(self._find_selenium_elements_by_structure(struct, root_element=context))
                    
                    if i >= len(all_buttons_now):
                        self.log(f"Loop Click (Uniform): Found only {len(all_buttons_now)} buttons. Stopping iteration at index {i}.")
                        break  # No more buttons to click
                    
                    selenium_elem = all_buttons_now[i]
                    
                    # 3. Click the button (with retry)
                    click_success = self._click_element_with_retry(
                        selenium_elem, use_js_click, max_retries=3, delay=1.5
                    )
                    
                    if not click_success:
                        self.log(f"Error clicking uniform button at index {i}.")
                        if go_back:
                             self.log("Stopping loop due to error while 'go_back' is active.")
                             break
                        else:
                             self.log("Continuing to next iteration...")
                             continue # Skip children and go_back
                    
                    # Check stop flag *after* click but before sleep
                    if self.stop_requested.is_set():
                        self.log("Stop requested in loop.")
                        break
                        
                    clicked += 1
                    self.log(f"Clicked uniform button #{clicked} (index {i})")
                    time.sleep(wait_after_click)
                        
                    # 4. Run Children (if 'Run First' is off)
                    if not run_children_first:
                        self._run_child_actions(child_indices, action_idx)
                        if self.stop_requested.is_set(): break # Stop after children
                            
                    # 5. Go Back (if configured)
                    if go_back:
                        if self.stop_requested.is_set(): break
                        self.log("Going back...")
                        self.driver.back()
                        time.sleep(wait_after_click)
                
                self.log(f"Uniform loop click done, clicked {clicked}.")

            else: 
                # --- Non-Uniform List Mode ---
                button_list = action.get("button_list", [])
                for i, struct in enumerate(button_list):
                    
                    # --- NEW v12.0: Check stop flag in loop ---
                    if self.stop_requested.is_set():
                        self.log("Stop requested in loop.")
                        break
                        
                    # 1. Run Children (if 'Run First' is on)
                    if run_children_first:
                         self._run_child_actions(child_indices, action_idx)
                         if self.stop_requested.is_set(): break # Stop after children
                         
                    # 2. Find the button for this iteration
                    current_containers = []
                    if container_struct.get("tag"):
                        current_containers = self._find_selenium_elements_by_structure(container_struct)
                        if not current_containers:
                            self.log("Loop Click (Non-Uniform): Containers disappeared. Stopping.")
                            break
                    else:
                        current_containers = [self.driver]
                    
                    selenium_elem = None
                    for context in current_containers:
                        selenium_elem = self._find_selenium_element_by_structure(struct, occurrence=0, root_element=context)
                        if selenium_elem:
                            break # Found it
                    
                    if not selenium_elem:
                        self.log(f"Non-uniform button at list index {i} not found; skipping.")
                        continue # Skip to next button in list
                        
                    # 3. Click the button (with retry)
                    click_success = self._click_element_with_retry(
                        selenium_elem, use_js_click, max_retries=3, delay=1.5
                    )
                        
                    if not click_success:
                        self.log(f"Error clicking non-uniform button at list index {i}.")
                        if go_back:
                            self.log("Stopping loop due to error while 'go_back' is active.")
                            break
                        else:
                            self.log("Continuing to next iteration...")
                            continue # Skip children and go_back
                    
                    # Check stop flag *after* click but before sleep
                    if self.stop_requested.is_set():
                        self.log("Stop requested in loop.")
                        break
                        
                    clicked += 1
                    self.log(f"Clicked non-uniform button #{clicked} (list index {i})")
                    time.sleep(wait_after_click)
                            
                    # 4. Run Children (if 'Run First' is off)
                    if not run_children_first:
                        self._run_child_actions(child_indices, action_idx)
                        if self.stop_requested.is_set(): break # Stop after children
                            
                    # 5. Go Back (if configured)
                    if go_back:
                        if self.stop_requested.is_set(): break
                        self.log("Going back...")
                        self.driver.back()
                        time.sleep(wait_after_click)
                
                self.log(f"Non-uniform loop finished, clicked {clicked}.")

    # def _find_selenium_elements_by_structure(self, structure, root_element=None):
    #     """Helper to find *all* VISIBLE selenium elements matching structure, optionally within a root_element."""
    #     if root_element is None:
    #         root_element = self.driver
            
    #     tag = (structure.get("tag") or "").strip()
    #     if not tag:
    #         return []
            
    #     attrs = structure.get("attributes", []) or []
    #     parts = [tag]
    #     for name, val in attrs:
    #         if not name:
    #             continue
    #         if val:
    #             # Use CSS 'contains' selector
    #             val_esc = val.replace("'", "\\'")
    #             parts.append(f"[{name}*='{val_esc}']")
    #         else:
    #             parts.append(f"[{name}]")
    #     css = "".join(parts)
        
    #     try:
    #         elems = root_element.find_elements(By.CSS_SELECTOR, css)
    #     except Exception:
    #         elems = []
            
    #     # --- NEW v12.0: Exact Match Logic ---
    #     text = (structure.get("text") or "").strip()
    #     text_exact = structure.get("text_exact_match", False)
        
    #     # Filter by text AND visibility
    #     filtered = []
    #     for e in elems:
    #         try:
    #             # # NEW: Check visibility first
    #             # if not e.is_displayed():
    #             #     continue
                    
    #             if text:
    #                 elem_text = (e.text or "")
    #                 if text_exact:
    #                     if text != elem_text.strip():
    #                         continue
    #                 else:
    #                     if text.lower() not in elem_text.lower():
    #                         continue
                
    #             filtered.append(e) # Add if text matched or if no text was specified
                
    #         except Exception:
    #             # Element might be stale, etc.
    #             continue
    #     return filtered

    def _find_selenium_elements_by_structure(self, structure, root_element=None):
        if root_element is None:
            root_element = self.driver
            
        tag = (structure.get("tag") or "").strip()
        if not tag:
            return []
            
        attrs = structure.get("attributes", []) or []
        parts = [tag]
        for name, val in attrs:
            if not name:
                continue
            if val:
                val_esc = val.replace("'", "\\'")
                parts.append(f"[{name}*='{val_esc}']")
            else:
                parts.append(f"[{name}]")
        css = "".join(parts)
        
        try:
            elems = root_element.find_elements(By.CSS_SELECTOR, css)
        except Exception as e:
            elems = []
            
        text = (structure.get("text") or "").strip()
        text_exact = structure.get("text_exact_match", False)
        
        filtered = []
        for idx, e in enumerate(elems):
            try:
                # Get text regardless of visibility using textContent
                elem_text = (e.get_attribute('textContent') or e.get_attribute('innerText') or e.text or "").strip()
                
                if text:
                    if text_exact:
                        match = (text == elem_text)
                        if not match:
                            continue
                    else:
                        match = (text.lower() in elem_text.lower())
                        if not match:
                            continue
                
                filtered.append(e)
                
            except Exception as ex:
                continue
        
        return filtered

    def _find_selenium_element_by_structure(self, structure, occurrence=0, root_element=None):
        """Finds the Nth (occurrence) VISIBLE selenium element matching structure."""
        
        all_matches = self._find_selenium_elements_by_structure(structure, root_element)
        
        if len(all_matches) > occurrence:
            return all_matches[occurrence]
            
        # Fallback logic (original) - useful for non-CSS-standard attributes
        if root_element is None:
            root_element = self.driver
        
        tag = (structure.get("tag") or "").strip()
        # NEW: Fix bug
        if not tag:
            return None
        attrs = structure.get("attributes", []) or []
        
        # --- NEW v12.0: Exact Match Logic ---
        text = (structure.get("text") or "").strip()
        text_exact = structure.get("text_exact_match", False)
        
        try:
            all_by_tag = root_element.find_elements(By.TAG_NAME, tag)
            filtered = []
            for e in all_by_tag:
                # NEW: Check visibility
                # try:
                #     if not e.is_displayed():
                #         continue
                # except Exception:
                #     continue # Stale element or other issue
                
                ok = True
                for name, val in attrs:
                    if not name:
                        continue
                    aval = e.get_attribute(name)
                    if aval is None:
                        ok = False
                        break
                    if val and val not in aval:
                        ok = False
                        break
                if not ok:
                    continue
                    
                if text:
                    elem_text = (e.text or "")
                    if text_exact:
                        if text != elem_text.strip():
                            continue
                    else:
                        if text.lower() not in elem_text.lower():
                            continue
                            
                filtered.append(e)
                
            if len(filtered) > occurrence:
                return filtered[occurrence]
        except Exception:
            pass
            
        return None

    def _run_load_more(self, action):
        struct = action.get("button_structure", {})
        max_attempts = int(action.get("max_attempts", 20))
        wait_after_click = float(action.get("wait_after_click", 1.0))
        attempt = 0
        while attempt < max_attempts:
            # --- NEW v12.0: Check stop flag in loop ---
            if self.stop_requested.is_set():
                self.log("Stop requested in loop.")
                break
                
            attempt += 1
            elem = self._find_selenium_element_by_structure(struct, occurrence=0)
            if not elem:
                self.log("Load More not found; stopping.")
                break
            try:
                # Use retry click logic (max_retries=1) for consistency
                click_success = self._click_element_with_retry(
                    elem, use_js_click=False, max_retries=1
                )
                
                if not click_success:
                    self.log(f"Error clicking Load More: click failed.")
                    break
                    
                self.log(f"Clicked Load More (attempt {attempt})")
                time.sleep(wait_after_click)
            except Exception as e:
                self.log(f"Error during Load More: {e}")
                break
        self.log(f"Load More finished after {attempt} attempts.")

    def _run_extract(self, action, action_idx):
        # --- NEW v12.0: Check stop flag ---
        if self.stop_requested.is_set():
            self.log("Stop requested before extraction.")
            return

        ultimate_ancestor = self.ultimate_ancestors.get(action_idx)
        is_filter_child = (ultimate_ancestor == "Filter Type Aggregation")

        # --- Get configuration ---
        container_unique = bool(action.get("container_unique", True))
        container_struct = action.get("container", {})
        fields = action.get("fields", [])
        parent = action.get("parent_container", {})
        range_start = action.get("container_range_start", {})
        range_end = action.get("container_range_end", {})
        scrape_visible_only = bool(action.get("scrape_visible_only", False))
        records = 0

        self.log(f"Extract mode: container_unique={container_unique}, scrape_visible_only={scrape_visible_only}")
        self.log(f"Looking for container: tag='{container_struct.get('tag', '')}', attributes={container_struct.get('attributes', [])}")
        self.log(f"Number of fields to extract: {len(fields)}")

        # --- NEW APPROACH: Toggle-based extraction strategy ---
        valid_container_soups = []

        if scrape_visible_only:
            # --- SELENIUM-BASED EXTRACTION (Visible only) ---
            self.log("Using Selenium to find visible containers only...")
            
            # Find visible containers using Selenium
            selenium_containers = self._find_selenium_elements_by_structure(container_struct)
            
            self.log(f"Found {len(selenium_containers)} containers via Selenium. Filtering by visibility...")
            
            visible_selenium_containers = []
            for sel_elem in selenium_containers:
                try:
                    if sel_elem.is_displayed():
                        visible_selenium_containers.append(sel_elem)
                except:
                    continue  # Element might be stale
            
            self.log(f"Found {len(visible_selenium_containers)} visible containers.")
            
            # Convert Selenium elements to BeautifulSoup for extraction
            for sel_elem in visible_selenium_containers:
                try:
                    outer_html = sel_elem.get_attribute('outerHTML')
                    container_soup = BeautifulSoup(outer_html, "html.parser")
                    # Get the root element (first child of the parsed HTML)
                    if container_soup and container_soup.contents:
                        valid_container_soups.append(container_soup.contents[0])
                except Exception as e:
                    self.log(f"⚠️ Warning: Could not convert Selenium container to BeautifulSoup: {e}")
                    continue
            
            self.log(f"Converted {len(valid_container_soups)} visible containers to BeautifulSoup for extraction.")
        
        else:
            # --- BEAUTIFULSOUP-BASED EXTRACTION (All containers, visible + hidden) ---
            self.log("Using BeautifulSoup to find all containers (visible + hidden)...")
            
            soup = BeautifulSoup(self.driver.page_source, "html.parser")
            
            # --- Step 1: Find all potential container_soup objects ---
            all_container_soups = []
            
            if container_unique:
                self.log("Using 'container_unique = True' logic.")
                all_container_soups = find_elements_by_structure(soup, container_struct)
            
            else: # container_unique is False
                self.log("Using 'container_unique = False' logic.")
                if parent.get("tag"):
                    self.log(f"Using Parent Container mode with tag '{parent.get('tag')}'")
                    parents = find_elements_by_structure(soup, parent)
                    self.log(f"Found {len(parents)} parent container(s)")
                    for p in parents:
                        tag = container_struct.get("tag", "")
                        if tag:
                            children = p.find_all(tag)
                            for c in children:
                                if element_matches(c, container_struct):
                                    all_container_soups.append(c)
                        else:
                            self.log("Warning: No container tag specified in Parent mode.")
                    
                elif range_start.get("tag") or range_end.get("tag"):
                    self.log(f"Using Data Container Relative Positioning mode.")
                    start_tag = range_start.get('tag', '')
                    end_tag = range_end.get('tag', '')
                    self.log(f"Start element: tag='{start_tag}', End element: tag='{end_tag}'")
                    
                    all_tags = soup.find_all(True)
                    start_idx = None
                    end_idx = None

                    for idx, el in enumerate(all_tags):
                        if start_idx is None and start_tag and element_matches(el, range_start):
                            start_idx = idx
                            self.log(f"Found start element at index {idx}")
                        if end_idx is None and end_tag and element_matches(el, range_end):
                            end_idx = idx
                            self.log(f"Found end element at index {idx}")
                        
                        if (start_idx is not None or not start_tag) and \
                        (end_idx is not None or not end_tag):
                            break
                    
                    if start_tag and end_tag and start_idx is not None:
                        end_idx = None # Reset
                        for idx in range(start_idx + 1, len(all_tags)):
                            if element_matches(all_tags[idx], range_end):
                                end_idx = idx
                                self.log(f"Found end element *after* start at index {idx}")
                                break

                    if start_tag and start_idx is None:
                        self.log("⚠️ Start element not found. Range invalid.")
                    elif end_tag and end_idx is None:
                        self.log("⚠️ End element not found. Range invalid.")
                    else:
                        final_start_idx = start_idx if start_idx is not None else -1
                        final_end_idx = end_idx if end_idx is not None else len(all_tags)

                        if final_start_idx < final_end_idx:
                            segment = all_tags[final_start_idx + 1 : final_end_idx]
                            self.log(f"Extracting from range: {len(segment)} elements between start and end")
                            for el in segment:
                                if el.name == container_struct.get("tag", "") and element_matches(el, container_struct):
                                    all_container_soups.append(el)
                        else:
                            self.log(f"⚠️ Range not valid: start_idx={start_idx}, end_idx={end_idx}")

                else:
                    self.log("⚠️ container_unique=False but no Parent or Container Range provided.")
                    self.log("Falling back to finding all matching containers on page.")
                    all_container_soups = find_elements_by_structure(soup, container_struct)

            # --- Step 2: Filter containers (must contain at least one data field) ---
            self.log(f"Found {len(all_container_soups)} potential containers. Validating...")
            
            if not fields:
                self.log("No data fields defined. All found containers are considered valid.")
                valid_container_soups = all_container_soups
            else:
                for c in all_container_soups:
                    is_valid = False
                    for f in fields:
                        field_selector = f.get("selector", {})
                        if not field_selector.get("tag"):
                            # Field is container text, so container is valid
                            is_valid = True
                            break
                        
                        # Check if *any* element matches the field's base selector
                        candidates = c.find_all(field_selector.get("tag"))
                        for cand in candidates:
                            if element_matches(cand, field_selector):
                                is_valid = True
                                break
                        if is_valid:
                            break # This container is valid, move to next container
                
                    if is_valid:
                        valid_container_soups.append(c)

            self.log(f"Found {len(valid_container_soups)} valid data containers.")

        # --- Step 3: Extract data from valid containers ---
        for c in valid_container_soups:
            # --- NEW v12.0: Check stop flag in loop ---
            if self.stop_requested.is_set():
                self.log("Stop requested during data extraction loop.")
                break
                
            rec = {}
            for f in fields:
                fname = f.get("name", "field")
                # Pass the *full* field definition dict
                try:
                    rec[fname] = extract_field_value(c, f)
                except Exception as e:
                    self.log(f"⚠️ Error extracting field '{fname}': {e}. Setting to empty.")
                    rec[fname] = ""
            
            if is_filter_child:
                self.dataframes_per_filter_iteration[-1].append(rec)
            else:
                self.data_records.append(rec)

            records += 1
        
        # --- Final Logging ---
        if not self.stop_requested.is_set():
            if records == 0:
                self.log(f"⚠️ WARNING: Extracted 0 records in this step!")
                self.log("Tips for troubleshooting:")
                self.log("  1. Use browser mode 'visible' to see what the page looks like")
                self.log("  2. Check if container tag and attributes are correct")
                self.log("  3. Check 'Parent Container' or 'Container Relative Positioning' if container_unique=False")
                self.log("  4. Verify page is fully loaded (increase page ready timeout)")
                self.log("  5. Verify field selectors match elements *inside* the valid containers")
                if scrape_visible_only:
                    self.log("  6. If 'Only Scrape Visible Containers' is ON, check if containers are actually visible on the page")
            else:
                self.log(f"✅ Extracted {records} record(s) in this step.")

    def _run_filter_type_aggregation(self, action, action_idx):
        self.log("Running Filter Type Aggregation action.")
        self.dataframes_per_filter_iteration = []
        all_iteration_dfs = []

        # --- Get all action parameters ---
        wait_after_click = float(action.get("wait_after_click", 2.0))
        unselect_previous = bool(action.get("unselect_previous_filter", False))
        use_js_click = bool(action.get("javascript_click", False))
        run_children_first = bool(action.get("run_children_first", False))
        child_indices = action.get("child_indices", [])
        type_values = action.get("type_values", [])
        type_field_name = action.get("type_identifier_field_name", "type")
        container_struct = action.get("button_container", {})  # Get container structure

        # --- Determine buttons to iterate ---
        buttons_to_iterate = []
        if action.get("uniform_button_structure", True):
            self.log("Using Uniform Filter Button Structure.")
            max_iter = int(action.get("uniform_max_iterations", 10))
            buttons_to_iterate = [action.get("uniform_button_structure_detail")] * max_iter
        else:
            self.log("Using Non-uniform Filter Button List.")
            buttons_to_iterate = action.get("non_uniform_button_list", [])

        # --- Main Iteration Loop ---
        for i, button_struct in enumerate(buttons_to_iterate):
            if self.stop_requested.is_set(): self.log("Stop requested in loop."); break
            self.log(f"Filter Iteration {i + 1}/{len(buttons_to_iterate)}")

            # Initialize storage for this iteration's data
            self.dataframes_per_filter_iteration.append([])

            if run_children_first:
                self._run_child_actions(child_indices, action_idx)
                if self.stop_requested.is_set(): break

            # --- NEW: Find the button for this iteration (with container support) ---
            current_containers = []
            
            if container_struct.get("tag"):
                current_containers = self._find_selenium_elements_by_structure(container_struct)
                if not current_containers:
                    self.log(f"Filter button container not found at iteration {i+1}. Stopping loop.")
                    break
            else:
                current_containers = [self.driver]  # Use whole page if no container specified

            selenium_elem = None
            for context in current_containers:
                selenium_elem = self._find_selenium_element_by_structure(
                    button_struct, 
                    occurrence=i if action.get("uniform_button_structure") else 0, 
                    root_element=context
                )
                if selenium_elem:
                    break  # Found it in this container
            # --- END NEW SECTION ---

            if not selenium_elem:
                self.log(f"Filter button at iteration {i+1} not found. Stopping loop.")
                break

            # Click the button
            click_success = self._click_element_with_retry(selenium_elem, use_js_click, max_retries=3, delay=1.5)
            if not click_success:
                self.log(f"Failed to click filter button at iteration {i+1}. Stopping loop.")
                break
            
            if self.stop_requested.is_set(): break
            time.sleep(wait_after_click)

            if not run_children_first:
                self._run_child_actions(child_indices, action_idx)
                if self.stop_requested.is_set(): break

            # --- Process this iteration's data ---
            iteration_records = self.dataframes_per_filter_iteration[-1]
            if iteration_records:
                df_iter = pd.DataFrame(iteration_records)
                if i < len(type_values):
                    type_val = type_values[i]
                    df_iter[type_field_name] = type_val
                    self.log(f"Added type '{type_val}' to {len(df_iter)} records.")
                else:
                    self.log(f"⚠️ Warning: No type value defined for iteration {i+1}. Type column will be empty.")
                    df_iter[type_field_name] = ""
                all_iteration_dfs.append(df_iter)
            else:
                self.log(f"No records extracted for iteration {i+1}.")

            # Unselect if needed
            if unselect_previous:
                if self.stop_requested.is_set(): break
                self.log(f"Unselecting filter button for iteration {i+1}...")
                
                # --- NEW: Re-find element with container support for unselect ---
                unselect_elem = None
                for context in current_containers:
                    unselect_elem = self._find_selenium_element_by_structure(
                        button_struct, 
                        occurrence=i if action.get("uniform_button_structure") else 0, 
                        root_element=context
                    )
                    if unselect_elem:
                        break
                # --- END NEW SECTION ---
                
                if unselect_elem:
                    unselect_success = self._click_element_with_retry(unselect_elem, use_js_click, max_retries=3, delay=1.5)
                    if not unselect_success:
                        self.log(f"⚠️ Warning: Failed to unselect filter button at iteration {i+1}.")
                    else:
                        time.sleep(wait_after_click)
                else:
                    self.log(f"⚠️ Warning: Could not find button to unselect for iteration {i+1}.")

        # --- Post-Iteration Aggregation and Merging ---
        if not all_iteration_dfs:
            self.log("Filter Type Aggregation finished, but no data was collected across all iterations.")
            return

        self.log("Aggregating data from all filter iterations...")
        master_df = pd.concat(all_iteration_dfs, ignore_index=True)
        self.log(f"Total records before merge: {len(master_df)}")

        merge_fields = action.get("merge_rule_fields", [])
        if not merge_fields:
            self.log("No merge rule fields specified. Skipping row merge. Appending to main data records.")
            self.data_records.extend(master_df.to_dict('records'))
            return

        self.log(f"Merging rows based on fields: {merge_fields}")

        # Ensure all merge fields exist as columns
        for field in merge_fields:
            if field not in master_df.columns:
                self.log(f"⚠️ Warning: Merge field '{field}' not in data. Creating empty column.")
                master_df[field] = ""
        
        # Custom aggregation logic
        def merge_group(group):
            # Combine types
            types = group[type_field_name].unique()
            merged_row = group.iloc[0].copy()
            merged_row[type_field_name] = ', '.join(map(str, filter(None, types)))
            # Fill missing values from other rows in the group
            for col in group.columns:
                if pd.isna(merged_row[col]) or merged_row[col] == '':
                    non_na_values = group[col].dropna().unique()
                    if len(non_na_values) > 0 and non_na_values[0] != '':
                        merged_row[col] = non_na_values[0]
            return merged_row

        merged_df = master_df.groupby(merge_fields, as_index=False, dropna=False).apply(merge_group)
        self.log(f"Total records after merge: {len(merged_df)}")
        self.data_records.extend(merged_df.to_dict('records'))
        self.log("✅ Filter Type Aggregation complete. Merged data appended to main results.")

    def _run_infinite_scroll(self, action):
        page_scroll = bool(action.get("page_scroll", True))
        step = int(action.get("scroll_step", 1000))
        pause = float(action.get("pause_per_scroll", 1.0))
        max_attempts = int(action.get("max_scroll_attempts", 50))
        attempts = 0
        last_height = self.driver.execute_script("return document.body.scrollHeight")
        while attempts < max_attempts:
            # --- NEW v12.0: Check stop flag in loop ---
            if self.stop_requested.is_set():
                self.log("Stop requested in loop.")
                break
                
            attempts += 1
            if page_scroll:
                self.driver.execute_script(f"window.scrollBy(0, {step});")
            else:
                struct = action.get("scroll_element", {})
                tag = struct.get("tag", "")
                attrs = struct.get("attributes", []) or []
                
                # --- BUGFIX: Properly construct CSS selector for JS ---
                # The old method was too simple and failed on complex selectors.
                # This reuses the robust logic from the Selenium finders.
                # --- BUGFIX: Properly construct CSS selector for JS ---
                # The old method was too simple and failed on complex selectors.
                # This reuses the robust logic from the Selenium finders.
                if tag:
                    parts = [tag]
                    for name, val in attrs:
                        if not name:
                            continue
                        if val:
                            val_esc = val.replace("'", "\\'") # Escape single quotes
                            parts.append(f"[{name}*='{val_esc}']")
                        else:
                            parts.append(f"[{name}]")
                    js_sel = "".join(parts)
                    
                    # NEW FIX: Escape the entire selector string for safe JavaScript embedding
                    js_sel_escaped = js_sel.replace("\\", "\\\\").replace("'", "\\'")
                    
                    script = f"""
                    el = document.querySelector('{js_sel_escaped}');
                    if (el) {{ el.scrollBy(0, {step}); return true; }} else {{ return false; }}
                    """
                    try:
                        res = self.driver.execute_script(script)
                        if not res:
                            self.log("Scrollable element not found; stopping.")
                            break
                    except Exception as e:
                        self.log(f"Error scrolling element: {e}")
                        break

                else:
                    self.log("No scroll element configured; stopping.")
                    break
                
            time.sleep(pause)
            new_height = self.driver.execute_script("return document.body.scrollHeight")
            if new_height == last_height:
                break
            last_height = new_height
        self.log(f"Infinite scroll finished after {attempts} attempts.")

    def _save_data(self):
        if not self.data_records:
            self.log("⚠️ WARNING: No data to save. Zero records were extracted.")
            self.log("Possible reasons:")
            self.log("  - Container elements not found on the page")
            self.log("  - Field selectors don't match any elements")
            self.log("  - Page not fully loaded before extraction")
            self.log("  - Incorrect HTML structure specifications")
            # Set stats even on failure
            self.total_records_extracted = 0
            self.empty_rows_removed = 0
            self.duplicate_records_found = 0
            self.final_records_saved = 0
            return
            
        out_dir = self.workflow.meta.get("output_dir", os.getcwd())
        base = self.workflow.meta.get("output_filename", "scraped_data")
        fmt = self.workflow.meta.get("output_format", "xlsx")
        filename = f"{base}_raw.{fmt}"
        out_path = os.path.join(out_dir, filename)
        
        df = pd.DataFrame(self.data_records)
        records_initial = len(df) # Original total
        self.log(f"Total records found: {records_initial}")
        
        # --- NEW: Remove empty rows ---
        # Replace empty strings with NA to use dropna
        df_cleaned = df.replace(r'^\s*$', pd.NA, regex=True).dropna(how='all')
        empty_rows_removed = records_initial - len(df_cleaned)
        if empty_rows_removed > 0:
            self.log(f"Removed {empty_rows_removed} row(s) that were completely empty.")
        df = df_cleaned
        
        records_before_dedupe = len(df) # Count after empty removal
        duplicates_found = 0 # Initialize
        
        # --- Deduplication Logic ---
        should_deduplicate = self.workflow.meta.get("deduplicate_data", True)
        if should_deduplicate and not df.empty:
            self.log(f"Deduplication enabled. Checking {records_before_dedupe} records...")
            
            # --- Normalization for deduplication ---
            df_normalized = df.copy()
            
            def normalize_text(s):
                if isinstance(s, str):
                    s = s.lower()
                    s = re.sub(r'\s+', ' ', s)
                    s = s.strip()
                return s

            try:
                for col in df_normalized.select_dtypes(include=['object']).columns:
                    df_normalized[col] = df_normalized[col].apply(normalize_text)
                
                duplicates_mask = df_normalized.duplicated(keep='first')
                df = df[~duplicates_mask]
                
            except Exception as e:
                self.log(f"⚠️ Error during deduplication normalization: {e}. Skipping deduplication.")

            records_after_dedupe = len(df)
            duplicates_found = records_before_dedupe - records_after_dedupe
            if duplicates_found > 0:
                self.log(f"Removed {duplicates_found} duplicate row(s) (case/whitespace insensitive).")
            else:
                self.log("No duplicate rows found.")
        elif not should_deduplicate:
            self.log("Deduplication is disabled. Saving all non-empty records.")

        final_records_to_save = len(df)
        
        if final_records_to_save == 0:
             self.log("⚠️ WARNING: After processing (empty/duplicate removal), no data is left to save.")
        else:
            self.log(f"Attempting to save {final_records_to_save} records to: {out_path}")
            try:
                if fmt == "xlsx":
                    df.to_excel(out_path, index=False)
                elif fmt == "csv":
                    df.to_csv(out_path, index=False)
                elif fmt == "json":
                    df.to_json(out_path, orient="records", force_ascii=False)
                else:
                    df.to_excel(out_path, index=False)
                self.log(f"✅ Successfully saved {final_records_to_save} records to {out_path}")
            except Exception as e:
                self.log(f"❌ Failed saving data: {e}")

        # --- Store stats for popup message ---
        self.total_records_extracted = records_initial
        self.empty_rows_removed = empty_rows_removed
        self.duplicate_records_found = duplicates_found
        self.final_records_saved = final_records_to_save

# ---------- Reusable UI component: HTML Structure Editor ----------
class HtmlStructureEditor(ttk.Frame):
    """
    UI component that lets the user specify:
      - Tag (dropdown)
      - Attributes table (add/remove rows of name:value)
      - Text (optional substring)
      - Exact Match (toggle for text)
    The editor binds to an action dict's structure in-place.
    """
    def __init__(self, parent, structure_dict, *args, **kwargs):
        super().__init__(parent, *args, **kwargs)
        self.structure = structure_dict  # mutate in-place
        
        # --- NEW v12.0: Ensure keys exist ---
        self.structure.setdefault("text_exact_match", False)
        self.structure.setdefault("tag", "div" if "tag" not in structure_dict else structure_dict["tag"])
        self.structure.setdefault("attributes", [])
        self.structure.setdefault("text", "")

        # Visual grouping frame
        self.config(relief=tk.GROOVE, padding=6)
        
        # Row 0: Tag dropdown and Text
        ttk.Label(self, text="Tag:").grid(row=0, column=0, sticky=tk.W)
        self.tag_var = tk.StringVar(value=self.structure.get("tag", ""))
        self.tag_combo = ttk.Combobox(self, textvariable=self.tag_var, values=COMMON_TAGS, width=14)
        self.tag_combo.grid(row=0, column=1, sticky=tk.W, padx=4)
        
        ttk.Label(self, text="Text (optional):").grid(row=0, column=2, sticky=tk.W)
        self.text_var = tk.StringVar(value=self.structure.get("text", ""))
        self.text_entry = ttk.Entry(self, textvariable=self.text_var, width=28)
        self.text_entry.grid(row=0, column=3, sticky=tk.W, padx=4)

        # --- NEW v12.0: Exact Match Checkbox ---
        self.text_exact_match_var = tk.BooleanVar(value=self.structure.get("text_exact_match", False))
        self.exact_match_check = ttk.Checkbutton(self, text="Exact", variable=self.text_exact_match_var)
        self.exact_match_check.grid(row=0, column=4, sticky=tk.W, padx=2)
        # ----------------------------------------

        # Attributes list area
        attrs_frame = ttk.Frame(self)
        # --- NEW v12.0: Span all 5 columns ---
        attrs_frame.grid(row=1, column=0, columnspan=5, sticky=tk.W+tk.E, pady=(8,0))
        ttk.Label(attrs_frame, text="Attributes (name | value)").pack(anchor=tk.W)
        self.attrs_container = ttk.Frame(attrs_frame)
        self.attrs_container.pack(fill=tk.X, pady=4)
        # Buttons to add attribute
        btn_frame = ttk.Frame(attrs_frame)
        btn_frame.pack(fill=tk.X)
        self.add_attr_btn = ttk.Button(btn_frame, text="+ Add attribute", command=self._add_attr_row)
        self.add_attr_btn.pack(side=tk.LEFT)
        # initial rows
        self.rows = []
        # populate from structure
        self._refresh_rows()

        # bind changes back to structure on focus out or change events
        self.tag_var.trace_add("write", lambda *a: self._write_back())
        self.text_var.trace_add("write", lambda *a: self._write_back())
        # --- NEW v12.0: Bind new checkbox ---
        self.text_exact_match_var.trace_add("write", lambda *a: self._write_back())

    def _refresh_rows(self):
        # clear
        for w in self.attrs_container.winfo_children():
            w.destroy()
        self.rows = []
        for i, (n, v) in enumerate(self.structure.get("attributes", []) if self.structure.get("attributes") else []):
            self._insert_attr_row(i, n, v)
        # if none, create one empty row
        if not self.rows:
            self.structure["attributes"] = []
            self._add_attr_row()

    def _insert_attr_row(self, idx, name_val_n, name_val_v):
        nvar = tk.StringVar(value=name_val_n)
        vvar = tk.StringVar(value=name_val_v)
        rowframe = ttk.Frame(self.attrs_container)
        rowframe.pack(fill=tk.X, pady=2)
        n_entry = ttk.Entry(rowframe, textvariable=nvar, width=16)
        n_entry.pack(side=tk.LEFT, padx=(0,6))
        v_entry = ttk.Entry(rowframe, textvariable=vvar, width=28)
        v_entry.pack(side=tk.LEFT, padx=(0,6))
        def remove():
            # remove this row from structure and refresh
            try:
                self.structure["attributes"].pop(idx)
            except Exception:
                pass
            self._refresh_rows()
            self._write_back()
        remove_btn = ttk.Button(rowframe, text="Remove", command=remove)
        remove_btn.pack(side=tk.LEFT)
        # save vars
        self.rows.append((nvar, vvar, rowframe, n_entry, v_entry, remove_btn))
        # update structure on change
        nvar.trace_add("write", lambda *a: self._write_back())
        vvar.trace_add("write", lambda *a: self._write_back())

    def _add_attr_row(self):
        # append to underlying structure and refresh
        self.structure.setdefault("attributes", []).append(["", ""])
        self._refresh_rows()
        self._write_back()

    def _write_back(self):
        # commit UI values back into structure dict
        self.structure["tag"] = (self.tag_var.get() or "").strip()
        self.structure["text"] = (self.text_var.get() or "").strip()
        # --- NEW v12.0: Save exact match state ---
        self.structure["text_exact_match"] = self.text_exact_match_var.get()
        
        attrs = []
        for nvar, vvar, _, _, _, _ in self.rows:
            n = (nvar.get() or "").strip()
            v = (vvar.get() or "").strip()
            if n or v:
                attrs.append([n, v])
        self.structure["attributes"] = attrs

    def set_disabled(self, disabled: bool):
        """Enable or disable all widgets in this editor."""
        state = "disabled" if disabled else "normal"
        self.tag_combo.config(state=state)
        self.text_entry.config(state=state)
        self.add_attr_btn.config(state=state)
        # --- NEW v12.0: Disable exact match checkbox ---
        self.exact_match_check.config(state=state)
        
        for nvar, vvar, frame, n_entry, v_entry, remove_btn in self.rows:
            n_entry.config(state=state)
            v_entry.config(state=state)
            remove_btn.config(state=state)

# ---------- Main Application UI ----------
class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Web Scraper Workflow Builder (v9.5)")
        self.geometry("1200x760")
        self.workflow = Workflow()
        self.selected_action_index = None
        self.last_engine = None  # Store last engine for log viewing
        self._build_ui()
        self._refresh_canvas()

    def _build_ui(self):
        self._create_menu()
        # Paned layout: left canvas + right config
        main_pane = ttk.PanedWindow(self, orient=tk.HORIZONTAL)
        main_pane.pack(fill=tk.BOTH, expand=True)

        left_frame = ttk.Frame(main_pane, width=750)
        right_frame = ttk.Frame(main_pane, width=450)
        main_pane.add(left_frame, weight=2)
        main_pane.add(right_frame, weight=1)

        # Metadata area
        meta = ttk.LabelFrame(left_frame, text="Workflow Metadata")
        meta.pack(fill=tk.X, padx=8, pady=6)
        ttk.Label(meta, text="Start URL:").grid(row=0, column=0, sticky=tk.W, padx=4, pady=2)
        self.start_url_var = tk.StringVar()
        ttk.Entry(meta, textvariable=self.start_url_var, width=90).grid(row=0, column=1, padx=4, pady=2, sticky=tk.W, columnspan=3)
        ttk.Label(meta, text="Output filename (base):").grid(row=1, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_filename_var = tk.StringVar(value=self.workflow.meta["output_filename"])
        ttk.Entry(meta, textvariable=self.output_filename_var).grid(row=1, column=1, sticky=tk.W, padx=4, pady=2)
        ttk.Label(meta, text="Output directory:").grid(row=2, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_dir_var = tk.StringVar(value=self.workflow.meta["output_dir"])
        ttk.Entry(meta, textvariable=self.output_dir_var, width=60).grid(row=2, column=1, sticky=tk.W, padx=4, pady=2)
        ttk.Button(meta, text="Browse...", command=self._select_output_dir).grid(row=2, column=2, padx=4)
        ttk.Label(meta, text="Output format:").grid(row=3, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_format_var = tk.StringVar(value=self.workflow.meta["output_format"])
        ttk.Combobox(meta, textvariable=self.output_format_var, values=["xlsx", "csv", "json"], width=8).grid(row=3, column=1, sticky=tk.W)
        
        ttk.Label(meta, text="Browser type:").grid(row=3, column=1, sticky=tk.E, padx=80)
        self.browser_type_var = tk.StringVar(value=self.workflow.meta.get("browser_type", "chrome"))
        ttk.Combobox(meta, textvariable=self.browser_type_var, values=["chrome", "edge"], width=10).grid(row=3, column=2, sticky=tk.W)
        
        ttk.Label(meta, text="Browser mode:").grid(row=4, column=0, sticky=tk.W, padx=4, pady=2)
        self.browser_mode_var = tk.StringVar(value=self.workflow.meta["browser_mode"])
        ttk.Combobox(meta, textvariable=self.browser_mode_var, values=["headless", "visible"], width=10).grid(row=4, column=1, sticky=tk.W)
        
        ttk.Label(meta, text="Page ready timeout (s):").grid(row=4, column=1, sticky=tk.E, padx=80)
        self.timeout_var = tk.IntVar(value=self.workflow.meta["page_ready_timeout"])
        ttk.Entry(meta, textvariable=self.timeout_var, width=8).grid(row=4, column=2, sticky=tk.W)

        self.deduplicate_var = tk.BooleanVar(value=self.workflow.meta.get("deduplicate_data", True))
        ttk.Checkbutton(meta, text="Deduplicate data (after removing empty rows)", variable=self.deduplicate_var).grid(row=5, column=0, sticky=tk.W, padx=4, pady=2, columnspan=3)

        # Canvas area
        canvas_frame = ttk.LabelFrame(left_frame, text="Workflow Canvas")
        canvas_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        self.canvas = tk.Canvas(canvas_frame)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        vscroll = ttk.Scrollbar(canvas_frame, orient=tk.VERTICAL, command=self.canvas.yview)
        vscroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.canvas.configure(yscrollcommand=vscroll.set)
        self.canvas.bind('<Configure>', lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.inner_frame = ttk.Frame(self.canvas)
        self.canvas.create_window((0,0), window=self.inner_frame, anchor='nw')
        
        # --- NEW v12.0: Control Buttons ---
        controls = ttk.Frame(left_frame)
        controls.pack(fill=tk.X, padx=8, pady=6)
        ttk.Button(controls, text="Add Action", command=self._on_add_action_click).pack(side=tk.LEFT)
        
        self.run_button = ttk.Button(controls, text="Run Workflow", command=self._run_workflow_threaded)
        self.run_button.pack(side=tk.LEFT, padx=6)
        
        self.stop_button = ttk.Button(controls, text="Stop Workflow", command=self._stop_workflow, state="disabled")
        self.stop_button.pack(side=tk.LEFT, padx=6)

        ttk.Button(controls, text="View Execution Log", command=self._view_execution_log).pack(side=tk.LEFT, padx=6)
        # ----------------------------------

        # Config panel on right - NOW SCROLLABLE
        config_outer = ttk.LabelFrame(right_frame, text="Action Config")
        config_outer.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        
        self.config_canvas = tk.Canvas(config_outer)
        self.config_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        config_vscroll = ttk.Scrollbar(config_outer, orient=tk.VERTICAL, command=self.config_canvas.yview)
        config_vscroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.config_canvas.configure(yscrollcommand=config_vscroll.set)
        
        self.config_panel = ttk.Frame(self.config_canvas)
        self.config_canvas.create_window((0, 0), window=self.config_panel, anchor='nw')
        
        self.config_panel.bind('<Configure>', lambda e: self.config_canvas.configure(scrollregion=self.config_canvas.bbox("all")))
        
        def _on_main_canvas_mousewheel(event):
            self.config_canvas.yview_scroll(int(-1*(event.delta/120)), "units")
        self._on_main_canvas_mousewheel = _on_main_canvas_mousewheel # Save ref
        self.config_canvas.bind_all("<MouseWheel>", self._on_main_canvas_mousewheel)
        
        ttk.Label(self.config_panel, text="Select an action on the left to edit its configuration.", wraplength=380).pack(padx=8, pady=8)

        # Status bar
        self.status_var = tk.StringVar(value="Ready")
        status = ttk.Frame(self)
        status.pack(side=tk.BOTTOM, fill=tk.X)
        ttk.Label(status, textvariable=self.status_var).pack(side=tk.LEFT, padx=4)

    # ---------- Canvas rendering ----------
    
    # --- NEW v12.0: Helper to get indent level ---
    def _get_indent_level(self, action_idx):
        """Helper function to find the indentation level of an action."""
        temp_actions = self.workflow.actions
        
        def get_indent_recursive(idx):
            for p_idx, p_action in enumerate(temp_actions):
                if p_action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                    if idx in p_action.get("child_indices", []):
                        # Found parent, level is 1 + parent's level
                        return 1 + get_indent_recursive(p_idx)
            return 0 # No parent found, top level
            
        return get_indent_recursive(action_idx)

    def _get_parent_action(self, child_idx):
        """Finds the parent action of a given child index."""
        if child_idx < 0 or child_idx >= len(self.workflow.actions):
            return None

        for action in self.workflow.actions:
            if action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                child_indices = action.get("child_indices", [])
                if child_idx in child_indices:
                    return action
        return None



    def _refresh_canvas(self):
        for w in self.inner_frame.winfo_children():
            w.destroy()
        
        child_indices_set = set()
        for parent in self.workflow.actions: # Check all potential parents
            if parent.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                child_indices_set.update(parent.get("child_indices", []))

        for idx, action in enumerate(self.workflow.actions):
            is_child = (idx in child_indices_set)
            
            # --- NEW v12.0: Use helper ---
            indent_level = self._get_indent_level(idx)
            
            frame = ttk.Frame(self.inner_frame, relief=tk.RIDGE, borderwidth=2)
            
            indent_px = indent_level * 32
            
            if is_child:
                frame.config(style="Child.TFrame")
                frame.pack(fill=tk.X, padx=(8 + indent_px, 8), pady=6)
            else:
                frame.pack(fill=tk.X, padx=8, pady=6)
                
            title = f"{idx+1}. {action.get('type')}"
            ttk.Label(frame, text=title, font=("Segoe UI", 10, "bold")).pack(side=tk.LEFT, padx=6)
            
            # --- Controls on the right (in reverse order of packing) ---

            # --- NEW v12.0: Reorder Buttons ---
            ttk.Button(frame, text="▲", width=3, command=partial(self._move_action, idx, "up")).pack(side=tk.RIGHT, padx=(4,2))
            ttk.Button(frame, text="▼", width=3, command=partial(self._move_action, idx, "down")).pack(side=tk.RIGHT, padx=(0,2))

            ttk.Button(frame, text="Delete", command=partial(self._delete_action, idx)).pack(side=tk.RIGHT)
            ttk.Button(frame, text="Select", command=partial(self._select_action, idx)).pack(side=tk.RIGHT, padx=4)
            # ----------------------------------
            
            if action.get("type") in ["Loop Click", "Filter Type Aggregation"] and action.get("child_indices"):
                child_count = len(action.get("child_indices", []))
                ttk.Label(frame, text=f"({child_count} children)", foreground="blue").pack(side=tk.RIGHT, padx=8)

    # --- NEW v12.0: Move Action Logic ---
    def _move_action(self, idx_to_move, direction):
        """Move an action block and all its children up or down."""
    
        # 1. Find all indices in the block to move (parent + all descendants)
        block_indices = []
        q = [idx_to_move]
        visited = {idx_to_move}
        
        while q:
            current_idx = q.pop(0)
            block_indices.append(current_idx)
            
            action = self.workflow.actions[current_idx]
            if action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                for child_idx in sorted(action.get("child_indices", [])):
                    if child_idx not in visited:
                        visited.add(child_idx)
                        q.append(child_idx)
        
        block_indices.sort()
        block_size = len(block_indices)
        
        # 2. Determine the target index for the move
        if direction == "up":
            # Can't move up if it's the first action
            if idx_to_move == 0:
                return
            
            # Find the index of the action immediately preceding the block
            target_swap_idx = idx_to_move - 1
            
            # Find the full block of the preceding action
            prev_block_q = [target_swap_idx]
            prev_block_indices = []
            visited_prev = {target_swap_idx}
            
            while prev_block_q:
                current_idx = prev_block_q.pop(0)
                prev_block_indices.append(current_idx)
                action = self.workflow.actions[current_idx]
                if action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                    for child_idx in sorted(action.get("child_indices", [])):
                        if child_idx not in visited_prev:
                            visited_prev.add(child_idx)
                            prev_block_q.append(child_idx)
            
            prev_block_size = len(prev_block_indices)
            move_offset = -prev_block_size
            
        else:
            # Can't move down if the block is at the end
            if max(block_indices) >= len(self.workflow.actions) - 1:
                return
            
            # The target is the action immediately following the block
            target_swap_idx = max(block_indices) + 1
            move_offset = 1 # We only need to move past one action to start the next block

        # 3. Perform the move
        # Pop the block from the list (in reverse to not mess up indices)
        block_actions = [self.workflow.actions.pop(i) for i in reversed(block_indices)]
        block_actions.reverse() # Restore original order

        # Insert the block at the new position
        new_start_idx = idx_to_move + move_offset
        for i, action in enumerate(block_actions):
            self.workflow.actions.insert(new_start_idx + i, action)

        # 4. Remap all indices in the entire workflow
        for i in range(len(block_indices)):
            old_idx = block_indices[i]
            new_idx = new_start_idx + i
            self.workflow.fix_all_indices_after_move(old_idx, new_idx)

        # 5. Update selection and refresh UI
        if self.selected_action_index in block_indices:
            self.selected_action_index += move_offset

        self._refresh_canvas()
        
        if self.selected_action_index is not None:
            try:
                self._load_config_for_action(self.workflow.actions[self.selected_action_index])
            except IndexError:
                self.selected_action_index = None
                self._clear_config_panel()

    # ---------- Add / Remove actions ----------
    def _on_add_action_click(self):
        popup = tk.Toplevel(self)
        popup.title("Add Action")
        popup.geometry("320x260")
        ttk.Label(popup, text="Choose action type:").pack(padx=8, pady=8)
        for t in ACTION_TYPES:
            # Pass parent_action=None
            ttk.Button(popup, text=t, width=28, command=partial(self._add_action_and_close, t, popup, None)).pack(padx=8, pady=4)
    
    def _add_action_and_close(self, atype, popup, parent_action=None):
        popup.destroy()
        action_dict = None
        if atype == "Loop Click":
            action_dict = make_loop_click_action()
        elif atype == "Load More Button":
            action_dict = make_load_more_action()
        elif atype == "Extract HTML Data":
            action_dict = make_extract_action()
            # Add one default field with the new structure
            action_dict["fields"].append(make_data_field_default("Field 1"))
        elif atype == "Infinite Scroll":
            action_dict = make_infinite_scroll_action()
        elif atype == "End Flag":
            action_dict = make_end_flag_action()
        elif atype == "Filter Type Aggregation":
            action_dict = make_filter_type_aggregation_action()
        
        if action_dict is None:
            return

        if parent_action:
            try:
                parent_idx = self.workflow.actions.index(parent_action)
                child_indices = parent_action.get("child_indices", [])
                insert_at = parent_idx + 1
                if child_indices:
                    max_child_idx = max(child_indices)
                    insert_at = max_child_idx + 1
                
                new_action_idx = self.workflow.add_action(action_dict, pos=insert_at)
                parent_action.setdefault("child_indices", []).append(new_action_idx)
                
            except ValueError:
                new_action_idx = self.workflow.add_action(action_dict)
                parent_action.setdefault("child_indices", []).append(new_action_idx)
        else:
            self.workflow.add_action(action_dict)

        self._refresh_canvas()
        if parent_action:
            self._load_config_for_action(parent_action)

    def _select_action(self, idx):
        self.selected_action_index = idx
        self._load_config_for_action(self.workflow.actions[idx])

    def _delete_action(self, idx):
        if not messagebox.askyesno("Delete", f"Delete action {idx+1}?\n\nThis will ALSO delete all of its child actions (if any)."):
            return
            
        action_to_delete = self.workflow.actions[idx]
        
        indices_to_delete = set()
        
        def find_all_children(parent_idx):
            if parent_idx in indices_to_delete:
                return
            
            if not (0 <= parent_idx < len(self.workflow.actions)):
                return
                
            indices_to_delete.add(parent_idx)
            parent_action = self.workflow.actions[parent_idx]
            
            if parent_action.get("type") in ["Loop Click", "Filter Type Aggregation"]:
                child_indices = parent_action.get("child_indices", [])
                for child_idx in child_indices:
                    find_all_children(child_idx) # Recurse
                    
        find_all_children(idx)
        
        sorted_indices = sorted(list(indices_to_delete), reverse=True)
        
        for idx_to_remove in sorted_indices:
            self.workflow.remove_action_and_fix(idx_to_remove)
            
        self.selected_action_index = None
        self._refresh_canvas()
        self._clear_config_panel()

    # ---------- Config panel rendering (dynamic) ----------
    def _clear_config_panel(self):
        for w in self.config_panel.winfo_children():
            w.destroy()
        ttk.Label(self.config_panel, text="Select an action on the left to edit its configuration.", wraplength=380).pack(padx=8, pady=8)

    def _load_config_for_action(self, action):
        # clear panel
        for w in self.config_panel.winfo_children():
            w.destroy()
        ttk.Label(self.config_panel, text=f"Config: {action.get('type')}", font=("Segoe UI", 11, "bold")).pack(anchor=tk.W, padx=8, pady=6)
        t = action.get("type")
        if t == "Loop Click":
            self._config_loop_click(action)
        elif t == "Load More Button":
            self._config_load_more(action)
        elif t == "Extract HTML Data":
            self._config_extract(action)
        elif t == "Infinite Scroll":
            self._config_infinite_scroll(action)
        elif t == "Filter Type Aggregation":
            self._config_filter_type_aggregation(action)
        elif t == "End Flag":
            ttk.Label(self.config_panel, text="End Flag: no config").pack(padx=8, pady=8)
        # Save / Close controls
        ctrl = ttk.Frame(self.config_panel)
        ctrl.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=8)
        ttk.Button(ctrl, text="Save Config", command=partial(self._save_current_config, action)).pack(side=tk.RIGHT, padx=6)
        ttk.Button(ctrl, text="Close", command=self._clear_config_panel).pack(side=tk.RIGHT)

    # ---------- Action-specific config builders ----------
    def _config_loop_click(self, action):
        frm = ttk.Frame(self.config_panel)
        frm.pack(fill=tk.X, padx=8, pady=6)
        
        # --- General settings ---
        gen_frame = ttk.Frame(frm)
        gen_frame.pack(fill=tk.X)
        ttk.Label(gen_frame, text="Wait after click (s):").grid(row=0, column=0, sticky=tk.W, pady=2)
        wait_var = tk.DoubleVar(value=action.get("wait_after_click", 1.0))
        ttk.Entry(gen_frame, textvariable=wait_var, width=8).grid(row=0, column=1, sticky=tk.W, padx=4)

        go_back_var = tk.BooleanVar(value=action.get("go_back", False))
        # --- NEW v12.0: Added command for bugfix ---
        ttk.Checkbutton(gen_frame, text="Go back after children run", variable=go_back_var, command=lambda: action.update(go_back=go_back_var.get())).grid(row=1, column=0, sticky=tk.W, columnspan=2, pady=2)
        
        # --- NEW v11.0 Toggles ---
        javascript_click_var = tk.BooleanVar(value=action.get("javascript_click", False))
        # --- NEW v12.0: Added command for bugfix ---
        ttk.Checkbutton(gen_frame, text="Use JavaScript Click (Bypasses visibility)", variable=javascript_click_var, command=lambda: action.update(javascript_click=javascript_click_var.get())).grid(row=2, column=0, sticky=tk.W, columnspan=2, pady=2)

        run_children_first_var = tk.BooleanVar(value=action.get("run_children_first", False))
        # --- NEW v12.0: Added command for bugfix ---
        ttk.Checkbutton(gen_frame, text="Run Child Actions First (Order of Iteration)", variable=run_children_first_var, command=lambda: action.update(run_children_first=run_children_first_var.get())).grid(row=3, column=0, sticky=tk.W, columnspan=2, pady=2)


        # --- NEW: Main Iteration Mode Toggle ---
        iterate_single_button_var = tk.BooleanVar(value=action.get("iterate_single_button", False))
        
        # --- NEW v12.0: Command for bugfix ---
        def on_iteration_mode_toggle():
            is_single_mode = iterate_single_button_var.get()
            # Save state immediately
            action["iterate_single_button"] = is_single_mode 
            
            if is_single_mode:
                set_frame_state(single_button_section, "normal")
                single_button_html_editor.set_disabled(False)
                
                set_frame_state(list_button_section, "disabled")
                container_html_editor.set_disabled(True)
                uniform_html_editor.set_disabled(True)
                # Also disable all widgets in non-uniform section
                set_frame_state(nonuniform_section, "disabled")
            else:
                set_frame_state(single_button_section, "disabled")
                single_button_html_editor.set_disabled(True)
                
                set_frame_state(list_button_section, "normal")
                container_html_editor.set_disabled(False)
                # Re-run nested toggle logic
                on_uniform_toggle() # This will re-enable the correct part
                
        ttk.Checkbutton(frm, text="Single Button Iteration (e.g., 'Next' page)", variable=iterate_single_button_var, command=on_iteration_mode_toggle).pack(anchor=tk.W, pady=(10, 4))
        
        # --- NEW: Section 1 - Single Button Iteration ---
        single_button_section = ttk.LabelFrame(self.config_panel, text="Single Button Iteration")
        single_button_section.pack(fill=tk.X, padx=8, pady=6)
        
        single_iter_frame = ttk.Frame(single_button_section)
        single_iter_frame.pack(fill=tk.X, padx=4, pady=4)
        ttk.Label(single_iter_frame, text="Maximum Iterations:").pack(side=tk.LEFT)
        single_button_max_iterations_var = tk.IntVar(value=action.get("single_button_max_iterations", 10))
        ttk.Entry(single_iter_frame, textvariable=single_button_max_iterations_var, width=8).pack(side=tk.LEFT, padx=4)
        
        single_button_html_editor = HtmlStructureEditor(single_button_section, action.get("single_button_structure", make_html_structure_default("button")))
        single_button_html_editor.pack(fill=tk.X, padx=4, pady=4)

        # --- NEW: Section 2 - List Button Iteration ---
        list_button_section = ttk.LabelFrame(self.config_panel, text="List Button Iteration (e.g., Categories)")
        list_button_section.pack(fill=tk.BOTH, padx=8, pady=6, expand=True)
        
        # --- Optional Button Container (MOVED) ---
        container_section = ttk.LabelFrame(list_button_section, text="Optional: Button Container")
        container_section.pack(fill=tk.X, padx=4, pady=6)
        ttk.Label(container_section, text="If specified, only finds buttons inside this container.").pack(anchor=tk.W, padx=4)
        container_html_editor = HtmlStructureEditor(container_section, action.get("button_container", make_html_structure_default("")))
        container_html_editor.pack(fill=tk.X, padx=4, pady=4)
        
        # --- Uniform/Non-Uniform (MOVED) ---
        uniform_var = tk.BooleanVar(value=action.get("uniform", True))
        
        # --- NEW v12.0: Command for bugfix ---
        def on_uniform_toggle(*a):
            state_uniform = uniform_var.get()
            # Save state immediately
            action["uniform"] = state_uniform
            
            if state_uniform:
                set_frame_state(uniform_section, "normal")
                set_frame_state(nonuniform_section, "disabled")
                uniform_html_editor.set_disabled(False)
            else:
                set_frame_state(uniform_section, "disabled")
                set_frame_state(nonuniform_section, "normal")
                uniform_html_editor.set_disabled(True)
        
        ttk.Checkbutton(list_button_section, text="Uniform button structure", variable=uniform_var, command=on_uniform_toggle).pack(anchor=tk.W, pady=4, padx=4)

        # --- Uniform Section (MOVED) ---
        uniform_section = ttk.LabelFrame(list_button_section, text="Uniform Button Structure")
        uniform_section.pack(fill=tk.X, padx=4, pady=6)
        
        num_frame = ttk.Frame(uniform_section)
        num_frame.pack(fill=tk.X, padx=4, pady=4)
        # RENAMED Label
        ttk.Label(num_frame, text="Maximum Iterations:").pack(side=tk.LEFT)
        # RENAMED Variable
        list_uniform_max_iterations_var = tk.IntVar(value=action.get("list_uniform_max_iterations", 10))
        ttk.Entry(num_frame, textvariable=list_uniform_max_iterations_var, width=8).pack(side=tk.LEFT, padx=4)
        
        uniform_html_editor = HtmlStructureEditor(uniform_section, action.get("button_structure", make_html_structure_default("button")))
        uniform_html_editor.pack(fill=tk.X, padx=4, pady=4)

        # --- Non-Uniform Section (MOVED & UPDATED) ---
        nonuniform_section = ttk.LabelFrame(list_button_section, text="Non-uniform Button List")
        nonuniform_section.pack(fill=tk.BOTH, padx=4, pady=6, expand=True)

        # Create wrapper frame for LIST + SCROLLBAR
        list_area = ttk.Frame(nonuniform_section)
        list_area.pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        # Listbox (height=6)
        nonuniform_listbox = tk.Listbox(list_area, height=6)
        nonuniform_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=4, pady=4)

        # Scrollbar inside list_area
        nb_scroll = ttk.Scrollbar(list_area, orient=tk.VERTICAL, command=nonuniform_listbox.yview)
        nb_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        nonuniform_listbox.configure(yscrollcommand=nb_scroll.set)

        # Load items
        def refresh_nonuniform_list():
            nonuniform_listbox.delete(0, tk.END)
            for b in action.get("button_list", []):
                tag_text = f"{b.get('tag','') or ''}"
                text_text = f" | {b.get('text','') or ''}" if b.get('text','') else ""
                nonuniform_listbox.insert(tk.END, f"{tag_text}{text_text}")

        refresh_nonuniform_list()

        # Add new button
        def add_nonuniform():
            p = tk.Toplevel(self)
            p.title("Add Button")
            p.geometry("500x400")

            temp_structure = make_html_structure_default("button")

            ttk.Label(p, text="Button HTML Structure:").pack(padx=8, pady=8, anchor=tk.W)

            html_editor = HtmlStructureEditor(p, temp_structure)
            html_editor.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)

            def save():
                html_editor._write_back()
                action.setdefault("button_list", []).append(temp_structure)
                refresh_nonuniform_list()
                p.destroy()

            ttk.Button(p, text="Add", command=save).pack(pady=8)

        # Remove selected
        def remove_nonuniform():
            sel = nonuniform_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select", "Select button to remove")
                return
            idx = sel[0]
            action["button_list"].pop(idx)
            refresh_nonuniform_list()

        # Buttons moved BELOW the list
        btns = ttk.Frame(nonuniform_section)
        btns.pack(side=tk.BOTTOM, fill=tk.X, padx=4, pady=4)

        ttk.Button(btns, text="+ Add button", command=add_nonuniform).pack(side=tk.LEFT, padx=4)
        ttk.Button(btns, text="Remove selected", command=remove_nonuniform).pack(side=tk.LEFT, padx=4)


        # --- Child Action Section (UNCHANGED) ---
        child_frame = ttk.LabelFrame(self.config_panel, text="Child Actions (Run after each click)")
        child_frame.pack(fill=tk.X, padx=8, pady=6)
        
        child_listbox = tk.Listbox(child_frame, height=5)
        child_listbox.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=4, pady=4)
        child_scroll = ttk.Scrollbar(child_frame, orient=tk.VERTICAL, command=child_listbox.yview)
        child_listbox.configure(yscrollcommand=child_scroll.set)
        child_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        def refresh_child_list():
            child_listbox.delete(0, tk.END)
            child_indices = action.get("child_indices", [])
            for child_idx in child_indices:
                if 0 <= child_idx < len(self.workflow.actions):
                    child_action = self.workflow.actions[child_idx]
                    child_listbox.insert(tk.END, f"Action #{child_idx+1}: {child_action.get('type')}")
                else:
                    child_listbox.insert(tk.END, f"Action #{child_idx+1}: (Invalid Index)")
        refresh_child_list()

        def add_child():
            popup = tk.Toplevel(self)
            popup.title("Add Child Action")
            popup.geometry("320x260")
            ttk.Label(popup, text="Choose child action type:").pack(padx=8, pady=8)
            child_action_types = [t for t in ACTION_TYPES if t != "End Flag"]
            for t in child_action_types:
                cmd = partial(self._add_action_and_close, t, popup, parent_action=action)
                ttk.Button(popup, text=t, width=28, command=cmd).pack(padx=8, pady=4)
        
        def remove_child():
            sel = child_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select", "Select child action to remove")
                return
            
            list_idx = sel[0]
            if list_idx >= len(action.get("child_indices", [])):
                return
                
            child_workflow_idx = action.get("child_indices")[list_idx]
            
            if not messagebox.askyesno("Remove child", f"Remove Action #{child_workflow_idx+1}?\n\nThis will delete the action and ALL its children from the main workflow."):
                return

            self._delete_action(child_workflow_idx)
            
            try:
                current_idx = self.workflow.actions.index(action)
                self._load_config_for_action(action)
            except ValueError:
                self._clear_config_panel()
                self._refresh_canvas()

        
        child_btns = ttk.Frame(child_frame)
        child_btns.pack(fill=tk.X, padx=4, pady=4)
        ttk.Button(child_btns, text="Add Child...", command=add_child).pack(side=tk.LEFT, padx=4)
        ttk.Button(child_btns, text="Remove Selected Child", command=remove_child).pack(side=tk.LEFT)

        # --- NEW: Main Toggle Logic ---
        # (Moved logic into on_iteration_mode_toggle)
        
        # Initial call to set correct state
        on_iteration_mode_toggle()

        action["_ui_widgets"] = {
            "wait_var": wait_var,
            "go_back_var": go_back_var,
            "javascript_click_var": javascript_click_var, # NEW
            "run_children_first_var": run_children_first_var, # NEW
            
            "iterate_single_button_var": iterate_single_button_var,
            "single_button_max_iterations_var": single_button_max_iterations_var,
            "single_button_html_editor": single_button_html_editor,
            
            "uniform_var": uniform_var,
            "list_uniform_max_iterations_var": list_uniform_max_iterations_var, # Renamed
            "container_html_editor": container_html_editor,
            "uniform_html_editor": uniform_html_editor,
            
            "nonuniform_listbox": nonuniform_listbox,
            "child_listbox": child_listbox
        }

    def _config_load_more(self, action):
        frm = ttk.Frame(self.config_panel)
        frm.pack(fill=tk.X, padx=8, pady=6)
        ttk.Label(frm, text="Load More Button Identification:").pack(anchor=tk.W)
        html_editor = HtmlStructureEditor(frm, action.get("button_structure", make_html_structure_default("button")))
        html_editor.pack(fill=tk.X)
        ttk.Label(frm, text="Max attempts:").pack(anchor=tk.W, pady=(8,0))
        max_var = tk.IntVar(value=action.get("max_attempts", 20))
        ttk.Entry(frm, textvariable=max_var, width=8).pack(anchor=tk.W)
        ttk.Label(frm, text="Wait after click (s):").pack(anchor=tk.W, pady=(8,0))
        wait_var = tk.DoubleVar(value=action.get("wait_after_click", 1.0))
        ttk.Entry(frm, textvariable=wait_var, width=8).pack(anchor=tk.W)
        action["_ui_widgets"] = {"html_editor": html_editor, "max_var": max_var, "wait_var": wait_var}

    def _config_extract(self, action):
        frm = ttk.Frame(self.config_panel)
        frm.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        
        # --- Toggles ---
        cu_var = tk.BooleanVar(value=action.get("container_unique", True))
        scrape_visible_var = tk.BooleanVar(value=action.get("scrape_visible_only", False)) # NEW
        toggles_frame = ttk.Frame(frm)
        toggles_frame.pack(fill=tk.X, pady=4)
        
        # --- NEW v12.0: Command for bugfix ---
        def on_uniqueness_change():
            cu = cu_var.get()
            action["container_unique"] = cu # Save immediately
            
            if cu:
                set_frame_state(parent_section, "disabled")
                set_frame_state(range_section, "disabled")
                parent_editor.set_disabled(True)
                container_range_start_editor.set_disabled(True)
                container_range_end_editor.set_disabled(True)
            else:
                set_frame_state(parent_section, "normal")
                set_frame_state(range_section, "normal")
                parent_editor.set_disabled(False)
                container_range_start_editor.set_disabled(False)
                container_range_end_editor.set_disabled(False)
                
        ttk.Checkbutton(toggles_frame, text="Container unique", variable=cu_var, command=on_uniqueness_change).grid(row=0, column=0, sticky=tk.W)

        # NEW: Scrape Visible Only Toggle
        ttk.Checkbutton(toggles_frame, text="Only Scrape Visible Containers", variable=scrape_visible_var, command=lambda: action.update(scrape_visible_only=scrape_visible_var.get())).grid(row=1, column=0, sticky=tk.W)

        # --- Container block (always visible) ---
        ttk.Label(frm, text="Container element (each record)").pack(anchor=tk.W, pady=(6,0))
        container_editor = HtmlStructureEditor(frm, action.get("container", make_html_structure_default("div")))
        container_editor.pack(fill=tk.X, pady=4)

        # --- Fields (always available) ---
        fields_frame = ttk.LabelFrame(frm, text="Data Fields (double-click to edit)")
        fields_frame.pack(fill=tk.BOTH, expand=True, pady=6)
        
        fields_listbox = tk.Listbox(fields_frame)
        fields_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=4, pady=4)
        fl_scroll = ttk.Scrollbar(fields_frame, orient=tk.VERTICAL, command=fields_listbox.yview)
        fields_listbox.configure(yscrollcommand=fl_scroll.set)
        fl_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        
        def refresh_fields():
            fields_listbox.delete(0, tk.END)
            for f in action.get("fields", []):
                fields_listbox.insert(tk.END, f.get("name", "unnamed"))
        refresh_fields()
        
        # --- Field Editor Popup ---
        def _open_field_editor(field_data, is_new=False):
            p = tk.Toplevel(self)
            p.title("Edit Field" if not is_new else "Add Field")
            # Increased size for new options
            p.geometry("700x850") # Increased height
            p.transient(self)
            p.grab_set()

            # --- Create Canvas and Scrollbar ---
            popup_canvas = tk.Canvas(p)
            popup_scrollbar = ttk.Scrollbar(p, orient="vertical", command=popup_canvas.yview)
            popup_canvas.configure(yscrollcommand=popup_scrollbar.set)
            
            popup_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
            popup_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
            
            # --- Main content frame (INSIDE CANVAS) ---
            content_frame = ttk.Frame(popup_canvas, padding=(10, 10))
            popup_canvas.create_window((0, 0), window=content_frame, anchor="nw")

            def on_frame_configure(event):
                popup_canvas.configure(scrollregion=popup_canvas.bbox("all"))
            content_frame.bind("<Configure>", on_frame_configure)
            
            def on_popup_mousewheel(event):
                popup_canvas.yview_scroll(int(-1*(event.delta/120)), "units")
            
            self.config_canvas.bind_all("<MouseWheel>", on_popup_mousewheel) 
            
            def on_popup_close():
                self.config_canvas.bind_all("<MouseWheel>", self._on_main_canvas_mousewheel)
                p.destroy()
            
            p.protocol("WM_DELETE_WINDOW", on_popup_close)

            # --- SECTION 1: ELEMENT IDENTIFICATION ---
            element_id_frame = ttk.LabelFrame(content_frame, text="Data Field Element Identification")
            element_id_frame.pack(fill=tk.X, pady=4)

            # --- Field Name ---
            name_frame = ttk.Frame(element_id_frame)
            name_frame.pack(fill=tk.X, pady=4, padx=5)
            ttk.Label(name_frame, text="Field name:").pack(side=tk.LEFT, padx=(0, 5))
            name_var = tk.StringVar(value=field_data.get("name", ""))
            ttk.Entry(name_frame, textvariable=name_var, width=40).pack(side=tk.LEFT, fill=tk.X, expand=True)
            
            # NEW: Extract All Descendant Text Toggle
            descendant_text_var = tk.BooleanVar(value=field_data.get("extract_all_descendant_text", False))
            descendant_text_check = ttk.Checkbutton(element_id_frame, text="Extract All Descendant Text", variable=descendant_text_var)
            descendant_text_check.pack(anchor=tk.W, padx=5, pady=4)

            # --- Base HTML Selector ---
            selector_frame = ttk.LabelFrame(element_id_frame, text="Field HTML Structure (Selector)")
            selector_frame.pack(fill=tk.X, pady=8, padx=5)
            html_editor = HtmlStructureEditor(
                selector_frame, 
                field_data.get("selector", make_html_structure_default(""))
            )
            html_editor.pack(fill=tk.X, padx=5, pady=5)
            
            # --- Advanced Matching Frame (Renamed) ---
            adv_matching_frame = ttk.LabelFrame(element_id_frame, text="Advanced Matching (Optional)")
            adv_matching_frame.pack(fill=tk.BOTH, expand=True, pady=8, padx=5)

            # --- Index ---
            index_frame = ttk.Frame(adv_matching_frame)
            index_frame.pack(fill=tk.X, padx=5, pady=8)
            ttk.Label(index_frame, text="1. Sequential Index (0-based):").pack(side=tk.LEFT)
            index_var = tk.IntVar(value=field_data.get("index", 0))
            ttk.Spinbox(index_frame, from_=0, to=100, textvariable=index_var, width=6).pack(side=tk.LEFT, padx=5)
            ttk.Label(index_frame, text="(Extract the Nth match)").pack(side=tk.LEFT, fill=tk.X)

            # --- Regex (for element matching) ---
            regex_frame = ttk.LabelFrame(adv_matching_frame, text="2. Regex Patterns (Filter *elements* by text content)")
            regex_frame.pack(fill=tk.X, padx=5, pady=8)
            ttk.Label(regex_frame, text="Selects element if *any* pattern matches. (Max 10)", font=("Segoe UI", 8)).pack(anchor=tk.W, padx=5)
            
            regex_vars = []
            existing_patterns = field_data.get("regex_patterns", [])
            for i in range(10):
                rf = ttk.Frame(regex_frame)
                rf.pack(fill=tk.X, padx=5, pady=2)
                ttk.Label(rf, text=f"{i+1}:").pack(side=tk.LEFT)
                var = tk.StringVar()
                if i < len(existing_patterns):
                    var.set(existing_patterns[i])
                ttk.Entry(rf, textvariable=var, width=50).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
                regex_vars.append(var)

            # --- Relative Positioning (for element matching) ---
            relative_frame = ttk.LabelFrame(adv_matching_frame, text="3. Relative Positioning (Find *element* between markers)")
            relative_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=8)
            ttk.Label(relative_frame, text="Finds field element *after* Start and *before* End.", font=("Segoe UI", 8)).pack(anchor=tk.W, padx=5)
            
            ttk.Label(relative_frame, text="Start (After):").pack(anchor=tk.W, padx=5, pady=(5,0))
            relative_start_editor = HtmlStructureEditor(
                relative_frame,
                field_data.get("relative_start", make_html_structure_default(""))
            )
            relative_start_editor.pack(fill=tk.X, padx=5, pady=2)
            
            ttk.Label(relative_frame, text="End (Before):").pack(anchor=tk.W, padx=5, pady=(5,0))
            relative_end_editor = HtmlStructureEditor(
                relative_frame,
                field_data.get("relative_end", make_html_structure_default(""))
            )
            relative_end_editor.pack(fill=tk.X, padx=5, pady=2)

            
            # --- SECTION 2: DATA IDENTIFICATION (NEW) ---
            data_id_frame = ttk.LabelFrame(content_frame, text="Data Identification (Optional - Extract data *from within* the found element)")
            data_id_frame.pack(fill=tk.BOTH, expand=True, pady=8)

            # --- Subsection 2a: Spatial Awareness ---
            spatial_frame = ttk.LabelFrame(data_id_frame, text="1. Data Spatial Awareness (Contextual Matching)")
            spatial_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=8)

            # Line Index
            line_frame = ttk.Frame(spatial_frame)
            line_frame.pack(fill=tk.X, padx=5, pady=8)
            ttk.Label(line_frame, text="Line Index (0-based):").pack(side=tk.LEFT)
            data_line_index_var = tk.IntVar(value=field_data.get("data_line_index", -1))
            ttk.Spinbox(line_frame, from_=-1, to=100, textvariable=data_line_index_var, width=6).pack(side=tk.LEFT, padx=5)
            ttk.Label(line_frame, text="(-1 to disable. Uses text lines *after* spatial positioning, if any.)").pack(side=tk.LEFT, fill=tk.X)
            
            # New Relative Positioning
            ttk.Label(spatial_frame, text="Start (After - find text nodes *after* this element):").pack(anchor=tk.W, padx=5, pady=(5,0))
            data_relative_start_editor = HtmlStructureEditor(
                spatial_frame,
                field_data.get("data_relative_start", make_html_structure_default(""))
            )
            data_relative_start_editor.pack(fill=tk.X, padx=5, pady=2)
            
            ttk.Label(spatial_frame, text="End (Before - stop finding text nodes *before* this element):").pack(anchor=tk.W, padx=5, pady=(5,0))
            data_relative_end_editor = HtmlStructureEditor(
                spatial_frame,
                field_data.get("data_relative_end", make_html_structure_default(""))
            )
            data_relative_end_editor.pack(fill=tk.X, padx=5, pady=2)

            # --- Subsection 2b: Data Extraction Regex ---
            data_regex_frame = ttk.LabelFrame(data_id_frame, text="2. Data Extraction Regex Pattern")
            data_regex_frame.pack(fill=tk.X, padx=5, pady=8)
            ttk.Label(data_regex_frame, text="Extracts data matching *any* pattern. (Max 5)", font=("Segoe UI", 8)).pack(anchor=tk.W, padx=5)
            
            data_regex_vars = []
            existing_data_patterns = field_data.get("data_extraction_regex", [])
            for i in range(5):
                rf = ttk.Frame(data_regex_frame)
                rf.pack(fill=tk.X, padx=5, pady=2)
                ttk.Label(rf, text=f"{i+1}:").pack(side=tk.LEFT)
                var = tk.StringVar()
                if i < len(existing_data_patterns):
                    var.set(existing_data_patterns[i])
                ttk.Entry(rf, textvariable=var, width=50).pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
                data_regex_vars.append(var)


            # --- Save Button ---
            def save():
                # --- Write back from Element ID editors ---
                html_editor._write_back()
                relative_start_editor._write_back()
                relative_end_editor._write_back()
                
                regex_patterns = [v.get().strip() for v in regex_vars if v.get().strip()]
                
                field_data["name"] = name_var.get().strip()
                field_data["selector"] = html_editor.structure
                field_data["extract_all_descendant_text"] = descendant_text_var.get() # NEW
                field_data["index"] = index_var.get()
                field_data["regex_patterns"] = regex_patterns
                field_data["relative_start"] = relative_start_editor.structure
                field_data["relative_end"] = relative_end_editor.structure
                
                # --- Write back from Data ID editors (NEW) ---
                data_relative_start_editor._write_back()
                data_relative_end_editor._write_back()
                
                data_regex_patterns = [v.get().strip() for v in data_regex_vars if v.get().strip()]

                field_data["data_line_index"] = data_line_index_var.get()
                field_data["data_relative_start"] = data_relative_start_editor.structure
                field_data["data_relative_end"] = data_relative_end_editor.structure
                field_data["data_extraction_regex"] = data_regex_patterns
                
                if is_new:
                    action.setdefault("fields", []).append(field_data)
                
                refresh_fields()
                on_popup_close()
            
            ttk.Button(content_frame, text="Save Field", command=save).pack(pady=10)

        def add_field():
            new_field = make_data_field_default(f"Field {len(action.get('fields',[]))+1}")
            _open_field_editor(new_field, is_new=True)
        
        def edit_field(event=None):
            sel = fields_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select", "Select a field to edit")
                return
            idx = sel[0]
            field_to_edit = action["fields"][idx]
            _open_field_editor(field_to_edit, is_new=False)
        
        fields_listbox.bind("<Double-Button-1>", edit_field)
        
        def remove_field():
            sel = fields_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select", "Select field to remove")
                return
            idx = sel[0]
            action["fields"].pop(idx)
            refresh_fields()
        
        btns = ttk.Frame(fields_frame)
        btns.pack(side=tk.BOTTOM, fill=tk.X)
        ttk.Button(btns, text="+ Add field", command=add_field).pack(side=tk.LEFT, padx=4, pady=6)
        ttk.Button(btns, text="Edit selected", command=edit_field).pack(side=tk.LEFT, padx=4, pady=6)
        ttk.Button(btns, text="Remove selected", command=remove_field).pack(side=tk.LEFT, padx=4, pady=6)

        # --- Parent/Range sections ---
        parent_section = ttk.LabelFrame(frm, text="Parent Container (Mandatory if 'Container unique' is False)")
        parent_section.pack(fill=tk.X, pady=6)
        parent_editor = HtmlStructureEditor(parent_section, action.get("parent_container", make_html_structure_default("")))
        parent_editor.pack(fill=tk.X, pady=4)
        
        range_section = ttk.LabelFrame(frm, text="Data Container Relative Positioning (Optional)")
        range_section.pack(fill=tk.X, pady=6)
        ttk.Label(range_section, text="Start element:").pack(anchor=tk.W, padx=4, pady=(4,0))
        container_range_start_editor = HtmlStructureEditor(range_section, action.get("container_range_start", make_html_structure_default("")))
        container_range_start_editor.pack(fill=tk.X, pady=4, padx=4)
        ttk.Label(range_section, text="End element:").pack(anchor=tk.W, padx=4, pady=(4.0))
        container_range_end_editor = HtmlStructureEditor(range_section, action.get("container_range_end", make_html_structure_default("")))
        container_range_end_editor.pack(fill=tk.X, pady=4, padx=4)

        # --- Logic moved into on_uniqueness_change ---
        
        on_uniqueness_change() # Call on load

        action["_ui_widgets"] = {
            "cu_var": cu_var,
            "scrape_visible_var": scrape_visible_var, # NEW
            "container_editor": container_editor,
            "parent_editor": parent_editor,
            "container_range_start_editor": container_range_start_editor,
            "container_range_end_editor": container_range_end_editor,
            "fields_listbox": fields_listbox
        }

    def _config_filter_type_aggregation(self, action):
        # --- General Settings ---
        gen_frame = ttk.LabelFrame(self.config_panel, text="General Settings")
        gen_frame.pack(fill=tk.X, padx=8, pady=6)
        
        ttk.Label(gen_frame, text="Wait after click (s):").grid(row=0, column=0, sticky=tk.W, pady=2, padx=4)
        wait_var = tk.DoubleVar(value=action.get("wait_after_click", 2.0))
        ttk.Entry(gen_frame, textvariable=wait_var, width=8).grid(row=0, column=1, sticky=tk.W, padx=4)

        unselect_var = tk.BooleanVar(value=action.get("unselect_previous_filter", False))
        ttk.Checkbutton(gen_frame, text="Unselect previous filter", variable=unselect_var, command=lambda: action.update(unselect_previous_filter=unselect_var.get())).grid(row=1, column=0, columnspan=2, sticky=tk.W, pady=2, padx=4)

        js_click_var = tk.BooleanVar(value=action.get("javascript_click", False))
        ttk.Checkbutton(gen_frame, text="Use JavaScript Click", variable=js_click_var, command=lambda: action.update(javascript_click=js_click_var.get())).grid(row=2, column=0, columnspan=2, sticky=tk.W, pady=2, padx=4)

        run_first_var = tk.BooleanVar(value=action.get("run_children_first", False))
        ttk.Checkbutton(gen_frame, text="Run Child Actions First", variable=run_first_var, command=lambda: action.update(run_children_first=run_first_var.get())).grid(row=3, column=0, columnspan=2, sticky=tk.W, pady=2, padx=4)

        # --- Filter Button Iteration ---
        iter_section = ttk.LabelFrame(self.config_panel, text="Filter Button Iteration")
        iter_section.pack(fill=tk.X, padx=8, pady=6)
        
        # --- NEW: Button Container Section ---
        container_section = ttk.LabelFrame(iter_section, text="Optional: Filter Button Container")
        container_section.pack(fill=tk.X, padx=4, pady=6)
        container_html_editor = HtmlStructureEditor(container_section, action.get("button_container", make_html_structure_default("")))
        container_html_editor.pack(fill=tk.X, padx=4, pady=4)

        uniform_var = tk.BooleanVar(value=action.get("uniform_button_structure", True))
        uniform_section = ttk.LabelFrame(iter_section, text="Uniform Button Structure")
        nonuniform_section = ttk.LabelFrame(iter_section, text="Non-uniform Button List")

        # --- MODIFIED: Show/disable instead of hide ---
        def on_uniform_toggle():
            is_uniform = uniform_var.get()
            action["uniform_button_structure"] = is_uniform
            if is_uniform:
                set_frame_state(uniform_section, "normal")
                uniform_html_editor.set_disabled(False)
                set_frame_state(nonuniform_section, "disabled")
            else:
                set_frame_state(uniform_section, "disabled")
                uniform_html_editor.set_disabled(True)
                set_frame_state(nonuniform_section, "normal")
        
        ttk.Checkbutton(iter_section, text="Uniform filter button structure", variable=uniform_var, command=on_uniform_toggle).pack(anchor=tk.W, pady=4, padx=4)
        
        # Pack both sections, the toggle will manage their state
        uniform_section.pack(fill=tk.X, padx=4, pady=6)
        nonuniform_section.pack(fill=tk.BOTH, padx=4, pady=6, expand=True)

        # Uniform Section
        num_frame = ttk.Frame(uniform_section)
        num_frame.pack(fill=tk.X, padx=4, pady=4)
        ttk.Label(num_frame, text="Maximum Iterations:").pack(side=tk.LEFT)
        uniform_max_iter_var = tk.IntVar(value=action.get("uniform_max_iterations", 10))
        ttk.Entry(num_frame, textvariable=uniform_max_iter_var, width=8).pack(side=tk.LEFT, padx=4)
        uniform_html_editor = HtmlStructureEditor(uniform_section, action.get("uniform_button_structure_detail", make_html_structure_default("button")))
        uniform_html_editor.pack(fill=tk.X, padx=4, pady=4)

        # Non-Uniform Section
        # Create a container for the list + scrollbar
        list_area = ttk.Frame(nonuniform_section)
        list_area.pack(side=tk.TOP, fill=tk.BOTH, expand=True)

        # Listbox inside list_area
        #nonuniform_listbox = tk.Listbox(list_area)
        nonuniform_listbox = tk.Listbox(list_area, height=6)
        nonuniform_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=4, pady=1)

        # Scrollbar inside list_area
        nb_scroll = ttk.Scrollbar(list_area, orient=tk.VERTICAL, command=nonuniform_listbox.yview)
        nb_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        nonuniform_listbox.configure(yscrollcommand=nb_scroll.set)

        def refresh_nonuniform_list():
            nonuniform_listbox.delete(0, tk.END)
            for b in action.get("non_uniform_button_list", []):
                tag_text = f"{b.get('tag','') or ''}"
                text_text = f" | {b.get('text','') or ''}" if b.get('text','') else ""
                nonuniform_listbox.insert(tk.END, f"{tag_text}{text_text}")

        refresh_nonuniform_list()

        def add_nonuniform():
            p = tk.Toplevel(self)
            p.title("Add Button")
            p.geometry("500x400")

            temp_structure = make_html_structure_default("button")
            html_editor = HtmlStructureEditor(p, temp_structure)
            html_editor.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)

            def save():
                html_editor._write_back()
                action.setdefault("non_uniform_button_list", []).append(temp_structure)
                refresh_nonuniform_list()
                p.destroy()

            ttk.Button(p, text="Add", command=save).pack(pady=8)

        def remove_nonuniform():
            sel = nonuniform_listbox.curselection()
            if not sel:
                return
            action["non_uniform_button_list"].pop(sel[0])
            refresh_nonuniform_list()

        # Buttons BELOW the list (proper placement)
        btns = ttk.Frame(nonuniform_section)
        btns.pack(side=tk.BOTTOM, fill=tk.X, padx=4, pady=4)

        ttk.Button(btns, text="+ Add button", command=add_nonuniform).pack(side=tk.LEFT)
        ttk.Button(btns, text="Remove selected", command=remove_nonuniform).pack(side=tk.LEFT, padx=4)

        on_uniform_toggle()


        # --- Type Values Section ---
        type_section = ttk.LabelFrame(self.config_panel, text="Type Values")
        type_section.pack(fill=tk.X, padx=8, pady=6)

        type_name_frame = ttk.Frame(type_section)
        type_name_frame.pack(fill=tk.X, padx=4, pady=4)
        ttk.Label(type_name_frame, text="Type Identifier Field Name:").pack(side=tk.LEFT)
        type_field_name_var = tk.StringVar(value=action.get("type_identifier_field_name", "type"))
        ttk.Entry(type_name_frame, textvariable=type_field_name_var).pack(side=tk.LEFT, padx=4)

        type_list_frame = ttk.Frame(type_section)
        type_list_frame.pack(fill=tk.X, padx=4, pady=4)
        type_listbox = tk.Listbox(type_list_frame, height=4)
        type_listbox.pack(side=tk.LEFT, fill=tk.X, expand=True)
        
        def refresh_type_list():
            type_listbox.delete(0, tk.END)
            for v in action.get("type_values", []): type_listbox.insert(tk.END, v)
        refresh_type_list()

        def add_type():
            p = tk.Toplevel(self); p.title("Add Type Value"); p.geometry("300x100")
            ttk.Label(p, text="Enter type value:").pack(pady=5)
            entry_var = tk.StringVar()
            ttk.Entry(p, textvariable=entry_var, width=40).pack(pady=5)
            def save():
                val = entry_var.get().strip()
                if val: action.setdefault("type_values", []).append(val); refresh_type_list()
                p.destroy()
            ttk.Button(p, text="Add", command=save).pack(pady=5)

        def remove_type():
            sel = type_listbox.curselection()
            if not sel: return
            action["type_values"].pop(sel[0]); refresh_type_list()

        type_btns = ttk.Frame(type_list_frame)
        type_btns.pack(side=tk.LEFT, padx=4)
        ttk.Button(type_btns, text="Add Type", command=add_type).pack(pady=2)
        ttk.Button(type_btns, text="Remove", command=remove_type).pack(pady=2)

        # --- Post-Aggregation Merge Rule ---
        merge_section = ttk.LabelFrame(self.config_panel, text="Post-Aggregation Merge Rule")
        merge_section.pack(fill=tk.X, padx=8, pady=6)
        ttk.Label(merge_section, text="Group rows by these fields:").pack(anchor=tk.W, padx=4)

        merge_list_frame = ttk.Frame(merge_section)
        merge_list_frame.pack(fill=tk.X, padx=4, pady=4)
        merge_listbox = tk.Listbox(merge_list_frame, height=3)
        merge_listbox.pack(side=tk.LEFT, fill=tk.X, expand=True)

        def refresh_merge_list():
            merge_listbox.delete(0, tk.END)
            for f in action.get("merge_rule_fields", []): merge_listbox.insert(tk.END, f)
        refresh_merge_list()

        def add_merge_field():
            p = tk.Toplevel(self); p.title("Add Merge Field"); p.geometry("300x100")
            ttk.Label(p, text="Enter field name:").pack(pady=5)
            entry_var = tk.StringVar()
            ttk.Entry(p, textvariable=entry_var, width=40).pack(pady=5)
            def save():
                val = entry_var.get().strip()
                if val: action.setdefault("merge_rule_fields", []).append(val); refresh_merge_list()
                p.destroy()
            ttk.Button(p, text="Add", command=save).pack(pady=5)

        def remove_merge_field():
            sel = merge_listbox.curselection()
            if not sel: return
            action["merge_rule_fields"].pop(sel[0]); refresh_merge_list()

        merge_btns = ttk.Frame(merge_list_frame)
        merge_btns.pack(side=tk.LEFT, padx=4)
        ttk.Button(merge_btns, text="Add Field", command=add_merge_field).pack(pady=2)
        ttk.Button(merge_btns, text="Remove", command=remove_merge_field).pack(pady=2)

        # --- Child Actions ---
        child_frame = ttk.LabelFrame(self.config_panel, text="Child Actions")
        child_frame.pack(fill=tk.X, padx=8, pady=6)
        child_listbox = tk.Listbox(child_frame, height=4)
        child_listbox.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=4, pady=4)
        
        def refresh_child_list():
            child_listbox.delete(0, tk.END)
            for child_idx in action.get("child_indices", []):
                if 0 <= child_idx < len(self.workflow.actions):
                    child_listbox.insert(tk.END, f"Action #{child_idx+1}: {self.workflow.actions[child_idx].get('type')}")
        refresh_child_list()

        def add_child():
            popup = tk.Toplevel(self); popup.title("Add Child Action"); popup.geometry("320x260")
            for t in [t for t in ACTION_TYPES if t != "End Flag"]:
                cmd = partial(self._add_action_and_close, t, popup, parent_action=action)
                ttk.Button(popup, text=t, width=28, command=cmd).pack(padx=8, pady=4)

        def remove_child():
            sel = child_listbox.curselection()
            if not sel: return
            child_workflow_idx = action.get("child_indices")[sel[0]]
            if messagebox.askyesno("Remove child", f"Remove Action #{child_workflow_idx+1}?"):
                self._delete_action(child_workflow_idx)
                try: self._load_config_for_action(action)
                except ValueError: self._clear_config_panel(); self._refresh_canvas()

        child_btns = ttk.Frame(child_frame)
        child_btns.pack(fill=tk.X, padx=4, pady=4)
        ttk.Button(child_btns, text="Add Child...", command=add_child).pack(side=tk.LEFT)
        ttk.Button(child_btns, text="Remove Selected Child", command=remove_child).pack(side=tk.LEFT, padx=4)

        action["_ui_widgets"] = {
            "wait_var": wait_var, "unselect_var": unselect_var, "js_click_var": js_click_var, "run_first_var": run_first_var,
            "container_html_editor": container_html_editor, "uniform_var": uniform_var,
            "uniform_max_iter_var": uniform_max_iter_var, "uniform_html_editor": uniform_html_editor,
            "type_field_name_var": type_field_name_var, "type_values": action.get("type_values", []),
            "merge_rule_fields": action.get("merge_rule_fields", []),
        }

    def _config_infinite_scroll(self, action):
        frm = ttk.Frame(self.config_panel)
        frm.pack(fill=tk.X, padx=8, pady=6)
        
        page_scroll_var = tk.BooleanVar(value=action.get("page_scroll", True))
        
        # --- NEW v12.0: Command for bugfix ---
        def on_page_scroll_toggle():
            page_scroll = page_scroll_var.get()
            action["page_scroll"] = page_scroll # Save immediately
            
            if page_scroll:
                set_frame_state(scroll_element_section, "disabled")
                scroll_editor.set_disabled(True)
            else:
                set_frame_state(scroll_element_section, "normal")
                scroll_editor.set_disabled(False)
        
        ttk.Checkbutton(frm, text="Page scroll (whole page)", variable=page_scroll_var, command=on_page_scroll_toggle).pack(anchor=tk.W)
        ttk.Label(frm, text="Scroll step (px):").pack(anchor=tk.W, pady=(6,0))
        step_var = tk.IntVar(value=action.get("scroll_step", 1000))
        ttk.Entry(frm, textvariable=step_var, width=10).pack(anchor=tk.W)
        ttk.Label(frm, text="Pause per scroll (s):").pack(anchor=tk.W, pady=(6,0))
        pause_var = tk.DoubleVar(value=action.get("pause_per_scroll", 1.0))
        ttk.Entry(frm, textvariable=pause_var, width=10).pack(anchor=tk.W)
        ttk.Label(frm, text="Max scroll attempts:").pack(anchor=tk.W, pady=(6,0))
        max_var = tk.IntVar(value=action.get("max_scroll_attempts", 50))
        ttk.Entry(frm, textvariable=max_var, width=10).pack(anchor=tk.W)
        
        scroll_element_section = ttk.LabelFrame(self.config_panel, text="Scrollable Element (if Page scroll unchecked)")
        scroll_element_section.pack(fill=tk.X, padx=8, pady=8)
        scroll_editor = HtmlStructureEditor(scroll_element_section, action.get("scroll_element", make_html_structure_default("")))
        scroll_editor.pack(fill=tk.X, pady=4, padx=4)
        
        on_page_scroll_toggle()
        
        action["_ui_widgets"] = {
            "page_scroll_var": page_scroll_var,
            "step_var": step_var,
            "pause_var": pause_var,
            "max_var": max_var,
            "scroll_editor": scroll_editor
        }

    # ---------- Save current config back into action dict ----------
    def _save_current_config(self, action):
        idx = self.selected_action_index
        if idx is None:
             pass 
        
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_type"] = self.browser_type_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())
        self.workflow.meta["deduplicate_data"] = bool(self.deduplicate_var.get())

        w = action.get("_ui_widgets", {})
        t = action.get("type")
        if t == "Loop Click":
            # Shared
            action["wait_after_click"] = float(w["wait_var"].get())
            action["go_back"] = bool(w["go_back_var"].get())
            
            # NEW v11.0
            action["javascript_click"] = bool(w["javascript_click_var"].get())
            action["run_children_first"] = bool(w["run_children_first_var"].get())
            
            # New: Main toggle
            action["iterate_single_button"] = bool(w["iterate_single_button_var"].get())
            
            # New: Single Button Mode
            action["single_button_max_iterations"] = int(w["single_button_max_iterations_var"].get())
            w["single_button_html_editor"]._write_back()
            action["single_button_structure"] = w["single_button_html_editor"].structure
            
            # Existing: List Button Mode
            action["uniform"] = bool(w["uniform_var"].get())
            action["list_uniform_max_iterations"] = int(w["list_uniform_max_iterations_var"].get()) # Renamed
            w["container_html_editor"]._write_back()
            action["button_container"] = w["container_html_editor"].structure
            w["uniform_html_editor"]._write_back()
            action["button_structure"] = w["uniform_html_editor"].structure
            
        elif t == "Load More Button":
            w["html_editor"]._write_back()
            action["button_structure"] = w["html_editor"].structure
            action["max_attempts"] = int(w["max_var"].get())
            action["wait_after_click"] = float(w["wait_var"].get())
        elif t == "Extract HTML Data":
            w["container_editor"]._write_back()
            action["container"] = w["container_editor"].structure
            action["container_unique"] = bool(w["cu_var"].get())
            action["scrape_visible_only"] = bool(w["scrape_visible_var"].get()) # NEW
            
            w["parent_editor"]._write_back()
            action["parent_container"] = w["parent_editor"].structure
            
            w["container_range_start_editor"]._write_back()
            action["container_range_start"] = w["container_range_start_editor"].structure
            w["container_range_end_editor"]._write_back()
            action["container_range_end"] = w["container_range_end_editor"].structure
            
            cu = action["container_unique"]
            parent_tag = action["parent_container"].get("tag", "")
            if not cu and not parent_tag:
                messagebox.showerror(
                    "Validation Error",
                    "If 'Container unique' is False, you MUST provide a 'Parent container' (with at least a Tag)."
                )
                return 
            
        elif t == "Infinite Scroll":
            page_scroll = bool(w["page_scroll_var"].get())
            action["page_scroll"] = page_scroll
            action["scroll_step"] = int(w["step_var"].get())
            action["pause_per_scroll"] = float(w["pause_var"].get())
            action["max_scroll_attempts"] = int(w["max_var"].get())
            w["scroll_editor"]._write_back()
            action["scroll_element"] = w["scroll_editor"].structure
        
        elif t == "Filter Type Aggregation":
            action["wait_after_click"] = float(w["wait_var"].get())
            action["unselect_previous_filter"] = bool(w["unselect_var"].get())
            action["javascript_click"] = bool(w["js_click_var"].get())
            action["run_children_first"] = bool(w["run_first_var"].get())

            w["container_html_editor"]._write_back()
            action["button_container"] = w["container_html_editor"].structure

            is_uniform = bool(w["uniform_var"].get())
            action["uniform_button_structure"] = is_uniform
            
            action["uniform_max_iterations"] = int(w["uniform_max_iter_var"].get())
            w["uniform_html_editor"]._write_back()
            action["uniform_button_structure_detail"] = w["uniform_html_editor"].structure

            action["type_identifier_field_name"] = w["type_field_name_var"].get().strip()
            
            # Validation
            num_types = len(action.get("type_values", []))
            num_buttons = 0
            if is_uniform:
                num_buttons = action["uniform_max_iterations"]
            else:
                num_buttons = len(action.get("non_uniform_button_list", []))
            
            if num_types < num_buttons:
                messagebox.showerror("Validation Error", 
                    f"The number of Type Values ({num_types}) is less than the number of filter buttons ({num_buttons}).\n\n"
                    "Please add more type values to match the button count.")
                return

        messagebox.showinfo("Saved", "Configuration saved for the selected action.")
        self._refresh_canvas()
        try:
            if action in self.workflow.actions:
                self._load_config_for_action(action)
            else:
                self._clear_config_panel()
        except Exception:
            self._clear_config_panel()


    # ---------- File operations ----------
    def _select_output_dir(self):
        d = filedialog.askdirectory(initialdir=self.output_dir_var.get() or os.getcwd())
        if d:
            self.output_dir_var.set(d)

    def _create_menu(self):
        menubar = tk.Menu(self)
        filem = tk.Menu(menubar, tearoff=0)
        filem.add_command(label="New Workflow", command=self._new_workflow)
        filem.add_command(label="Load Workflow...", command=self._load_workflow)
        filem.add_command(label="Save Workflow...", command=self._save_workflow)
        filem.add_separator()
        filem.add_command(label="Exit", command=self.quit)
        menubar.add_cascade(label="File", menu=filem)
        runm = tk.Menu(menubar, tearoff=0)
        runm.add_command(label="Run Workflow", command=self._run_workflow_threaded)
        # --- NEW v12.0: Add Stop to menu ---
        runm.add_command(label="Stop Workflow", command=self._stop_workflow)
        menubar.add_cascade(label="Run", menu=runm)
        self.config(menu=menubar)

    def _new_workflow(self):
        if not messagebox.askyesno("New", "Clear current workflow?"):
            return
        self.workflow = Workflow()
        self.start_url_var.set("")
        self.output_filename_var.set("scraped_data")
        self.output_dir_var.set(os.getcwd())
        self.output_format_var.set("xlsx")
        self.browser_type_var.set("chrome")
        self.browser_mode_var.set("headless")
        self.timeout_var.set(5)
        self.deduplicate_var.set(True)
        self._refresh_canvas()
        self._clear_config_panel()

    def _save_workflow(self):
        p = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("Workflow JSON", "*.json")])
        if not p:
            return
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_type"] = self.browser_type_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())
        self.workflow.meta["deduplicate_data"] = bool(self.deduplicate_var.get())
        
        try:
            self.workflow.save_to_file(p)
            messagebox.showinfo("Saved", f"Workflow saved to {p}")
        except Exception as e:
            messagebox.showerror("Save error", str(e))

    def _load_workflow(self):
        p = filedialog.askopenfilename(filetypes=[("Workflow JSON", "*.json")])
        if not p:
            return
        try:
            wf = Workflow()
            wf.load_from_file(p)
            self.workflow = wf
            
            self.start_url_var.set(self.workflow.meta.get("start_url", ""))
            self.output_filename_var.set(self.workflow.meta.get("output_filename", "scraped_data"))
            self.output_dir_var.set(self.workflow.meta.get("output_dir", os.getcwd()))
            self.output_format_var.set(self.workflow.meta.get("output_format", "xlsx"))
            self.browser_type_var.set(self.workflow.meta.get("browser_type", "chrome"))
            self.browser_mode_var.set(self.workflow.meta.get("browser_mode", "headless"))
            self.timeout_var.set(self.workflow.meta.get("page_ready_timeout", 5))
            self.deduplicate_var.set(self.workflow.meta.get("deduplicate_data", True))
            
            # --- Migration Logic for older save files ---
            def migrate_v12_html_structure(struct_dict):
                """Helper to recursively add text_exact_match to HTML structures."""
                if isinstance(struct_dict, dict):
                    if "tag" in struct_dict and "attributes" in struct_dict:
                        struct_dict.setdefault("text_exact_match", False)
                    # Recurse for nested structures
                    for key, value in struct_dict.items():
                        migrate_v12_html_structure(value)
                elif isinstance(struct_dict, list):
                    for item in struct_dict:
                        migrate_v12_html_structure(item)
            
            for action in self.workflow.actions:
                migrate_v12_html_structure(action)
                
                if action.get("type") == "Loop Click":
                    # Migrate child_index to child_indices
                    if "child_index" in action:
                        idx = action.get("child_index")
                        action["child_indices"] = [idx] if idx is not None else []
                        action.pop("child_index", None)
                    if "button_container" not in action:
                        action["button_container"] = make_html_structure_default("")
                        
                    # --- v10 Migration ---
                    action.setdefault("iterate_single_button", False)
                    action.setdefault("single_button_structure", make_html_structure_default("button"))
                    action.setdefault("single_button_max_iterations", 10)
                    if "number_of_buttons" in action:
                        action["list_uniform_max_iterations"] = action.pop("number_of_buttons")
                    else:
                        action.setdefault("list_uniform_max_iterations", 10)
                        
                    # --- NEW v11 Migration ---
                    action.setdefault("javascript_click", False)
                    action.setdefault("run_children_first", False)

                
                if action.get("type") == "Extract HTML Data":
                    if "data_element_unique" in action:
                        action.pop("data_element_unique", None)
                    if "range_start" in action:
                        action["container_range_start"] = action.pop("range_start")
                    if "range_end" in action:
                        action["container_range_end"] = action.pop("range_end")
                    
                    for f in action.get("fields", []):
                        f.setdefault("index", 0)
                        f.setdefault("extract_all_descendant_text", False) # NEW
                        f.setdefault("regex_patterns", [])
                        f.setdefault("relative_start", make_html_structure_default(""))
                        f.setdefault("relative_end", make_html_structure_default(""))
                        # --- Add new data identification keys ---
                        f.setdefault("data_line_index", -1)
                        f.setdefault("data_relative_start", make_html_structure_default(""))
                        f.setdefault("data_relative_end", make_html_structure_default(""))
                        f.setdefault("data_extraction_regex", [])
                
                # No migration needed for Filter Type Aggregation as it's new
                if action.get("type") == "Filter Type Aggregation":
                    pass
            
            self._refresh_canvas()
            self._clear_config_panel()
            messagebox.showinfo("Loaded", f"Loaded and migrated workflow from {p}")
        except Exception as e:
            messagebox.showerror("Load error", str(e))

    # ---------- Execution ----------
    def _run_workflow_threaded(self):
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_type"] = self.browser_type_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())
        self.workflow.meta["deduplicate_data"] = bool(self.deduplicate_var.get())
        
        if not self.workflow.meta.get("start_url"):
            messagebox.showerror("Missing URL", "Please provide a Start URL before running.")
            return
            
        # --- NEW v12.0: Toggle button states ---
        self.run_button.config(state="disabled")
        self.stop_button.config(state="normal")
        
        t = threading.Thread(target=self._run_workflow)
        t.daemon = True
        t.start()
        
    # --- NEW v12.0: Stop Workflow ---
    def _stop_workflow(self):
        if self.last_engine:
            self.last_engine.stop() # Signal the engine to stop
            self.stop_button.config(state="disabled") # Prevent multiple clicks
            self._set_status("Stopping...")

    def _run_workflow(self):
        engine = ScraperEngine(self.workflow, status_callback=self._set_status)
        self.last_engine = engine
        try:
            self._set_status("Starting...")
            engine.run()
            
            # --- Check if stop was requested ---
            if engine.stop_requested.is_set():
                self._set_status("Workflow stopped by user.")
                messagebox.showinfo("Stopped", "Workflow execution was stopped by the user.")
            else:
                self._set_status("Finished")
                
                # --- NEW v11.0: Detailed Success/Warning Message ---
                final_saved = engine.final_records_saved
                total_extracted = engine.total_records_extracted
                duplicates = engine.duplicate_records_found
                empty_removed = engine.empty_rows_removed

                if final_saved > 0:
                    message = f"Workflow execution completed.\n\n" \
                              f"✅ Saved {final_saved} unique records successfully.\n\n" \
                              f"Total records found: {total_extracted}\n" \
                              f"Empty rows removed: {empty_removed}\n" \
                              f"Duplicate records removed: {duplicates}\n\n" \
                              f"Click 'View Execution Log' to see details."
                    messagebox.showinfo("Done", message)
                elif total_extracted > 0:
                    messagebox.showwarning("Done", f"Workflow execution completed.\n\n⚠️ No data was saved.\n\n" \
                                              f"Total records found: {total_extracted}\n" \
                                              f"Empty rows removed: {empty_removed}\n" \
                                              f"Duplicate records removed: {duplicates}\n\n" \
                                              f"All records were either empty or duplicates.\n" \
                                              f"Click 'View Execution Log' to see details.")
                else:
                    messagebox.showwarning("Done", f"Workflow execution completed.\n\n⚠️ No data was extracted (0 records).\n\nClick 'View Execution Log' to see what went wrong.")

        except Exception as e:
            if not engine.stop_requested.is_set(): # Only show error if not user-stopped
                messagebox.showerror("Run error", str(e))
                self._set_status(f"Error: {e}")
        finally:
            # --- NEW v12.0: Reset button states ---
            self.run_button.config(state="normal")
            self.stop_button.config(state="disabled")
            if not engine.stop_requested.is_set() and not self.status_var.get().startswith("Error"):
                self._set_status("Ready")

    def _view_execution_log(self):
        """Display the execution log in a popup window"""
        if not self.last_engine:
            messagebox.showinfo("No Log", "Run a workflow first to generate an execution log.")
            return
        
        log_window = tk.Toplevel(self)
        log_window.title("Execution Log")
        log_window.geometry("800x600")
        
        text_frame = ttk.Frame(log_window)
        text_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=8)
        
        log_text = tk.Text(text_frame, wrap=tk.WORD, font=("Consolas", 9))
        log_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        
        scrollbar = ttk.Scrollbar(text_frame, orient=tk.VERTICAL, command=log_text.yview)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        log_text.configure(yscrollcommand=scrollbar.set)
        
        # Use new detailed stats
        log_text.insert("1.0", f"=== EXECUTION LOG ===\n")
        log_text.insert("end", f"Total Records Found: {self.last_engine.total_records_extracted}\n")
        log_text.insert("end", f"Empty Rows Removed: {self.last_engine.empty_rows_removed}\n")
        log_text.insert("end", f"Duplicate Records Removed: {self.last_engine.duplicate_records_found}\n")
        log_text.insert("end", f"Final Records Saved: {self.last_engine.final_records_saved}\n")
        log_text.insert("end", f"="*50 + "\n\n")
        
        for msg in self.last_engine.execution_log:
            log_text.insert("end", msg + "\n")
        
        log_text.configure(state="disabled")
        
        ttk.Button(log_window, text="Close", command=log_window.destroy).pack(pady=8)

    def _set_status(self, s):
        self.status_var.set(s)

# ---------- Custom styles ----------
def setup_styles(root):
    style = ttk.Style(root)
    style.configure("Child.TFrame", background="#f0f8ff", bordercolor="#3b82f6")

# ---------- Main ----------
if __name__ == "__main__":
    app = App()
    setup_styles(app)
    app.mainloop()