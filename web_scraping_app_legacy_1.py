"""
scraper_workflow_app.py
Single-file Tkinter web scraping workflow builder (version 1)

Features implemented (per user spec):
- Workflow canvas with stacked modular action blocks
- Actions: Loop Click (with child Extract), Load More Button, Extract HTML Data,
  Infinite Scroll, End Flag
- Workflow metadata: Start URL, output filename, output dir, browser mode, timeout
- Execution engine using Selenium (Chrome via webdriver_manager)
- Data extraction using BeautifulSoup on page_source (Selenium-driven pages)
- Output: .xlsx (default), .csv, .json saved with "_raw" suffix
- Comments and reasonably structured code for readability

Limitations / Notes:
- This is a version-1 baseline. Many UI niceties (drag-drop reorder, visual
  preview of selectors) are not implemented to keep the single-file code approachable.
- The script tries to be defensive against infinite loops using max attempt fields.
- For production, split into modules and add robust error handling, logging, and
  more selector testing UI.
"""

import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import json
import os
from functools import partial
import threading
import time
import re

# Selenium & scraping
from selenium import webdriver
from selenium.webdriver.common.by import By
from selenium.webdriver.chrome.options import Options
from webdriver_manager.chrome import ChromeDriverManager
from bs4 import BeautifulSoup
import pandas as pd

# ---------------------------
# Data model: Represent actions as Python dicts
# ---------------------------

# Action types supported
ACTION_TYPES = [
    "Loop Click",
    "Load More Button",
    "Extract HTML Data",
    "Infinite Scroll",
    "End Flag"
]

# Default shapes / helper factories for action configs
def make_loop_click_action():
    return {
        "type": "Loop Click",
        "uniform": True,  # True => uniform button structure
        "button_structure": {"tag": "button", "attributes": [], "text": ""},  # for uniform
        "number_of_buttons": 10,  # default safety limit
        "button_list": [],  # if uniform=False -> list of structures
        "wait_after_click": 1.0,
        "go_back": False,
        "child": None  # will hold one child action (usually Extract HTML Data)
    }

def make_load_more_action():
    return {
        "type": "Load More Button",
        "button_structure": {"tag": "button", "attributes": [], "text": ""},
        "max_attempts": 20,
        "wait_after_click": 1.0
    }

def make_extract_action():
    return {
        "type": "Extract HTML Data",
        # Container element (can be unique/non-unique)
        "container_unique": True,
        "data_element_unique": True,
        "container": {"tag": "div", "attributes": [], "text": ""},
        # Always allow multiple data fields
        "fields": [
            # each field: {"name": "Store Name", "selector": {"tag": "h2", "attributes": [], "text": ""}, "method":"text"}
        ],
        # When both toggles False, optional start/end or parent become available:
        "use_parent_container": False,
        "parent_container": {"tag": "", "attributes": [], "text": ""},
        "use_range": False,
        "range_start": {"tag": "", "attributes": [], "text": ""},
        "range_end": {"tag": "", "attributes": [], "text": ""}
    }

def make_infinite_scroll_action():
    return {
        "type": "Infinite Scroll",
        "page_scroll": True,
        "scroll_element": {"tag": "", "attributes": [], "text": ""},
        "scroll_step": 1000,
        "pause_per_scroll": 1.0,
        "max_scroll_attempts": 50
    }

def make_end_flag_action():
    return {
        "type": "End Flag"
    }

# ---------------------------
# Utility helper functions for selectors and matching
# ---------------------------

def element_matches(soup_element, selector):
    """
    Determine if a BeautifulSoup element matches the selector dict:
    selector = {"tag": "div", "attributes": [["class","store"]], "text": "optional substring"}
    Tag must match if provided (tag provided by our UI is mandatory).
    Attributes are list of [name, value] pairs. If an attribute's value is empty, just check attribute existence.
    Text, if provided, is treated as substring match (case-insensitive).
    """
    if selector is None:
        return True
    tag = selector.get("tag", "").lower().strip()
    if tag and soup_element.name != tag:
        return False
    # attributes is list of pairs
    attrs = selector.get("attributes", [])
    for attr_pair in attrs:
        if len(attr_pair) != 2:
            continue
        key, val = attr_pair
        key = key.strip()
        val = val.strip()
        if not key:
            continue
        # if attribute not present -> no match
        if key not in soup_element.attrs:
            return False
        if val:
            # attribute present; attribute values might be lists (like class)
            actual = soup_element.attrs.get(key)
            if isinstance(actual, list):
                # check if val exists in list OR substring present
                if val not in actual and not any(val in v for v in actual if isinstance(v, str)):
                    return False
            else:
                if val not in str(actual):
                    return False
    # text matching
    text = selector.get("text", "")
    if text:
        t = soup_element.get_text(" ", strip=True)
        if text.lower() not in t.lower():
            return False
    return True

def find_elements_by_structure(soup, structure):
    """
    Return list of elements in soup that match given structure dict.
    """
    tag = structure.get("tag", "").strip()
    if not tag:
        return []
    # Build a simple attribute filter dict for BeautifulSoup.find_all where possible
    attrs = {}
    # For class attribute, if user provided multiple classes as a string, we can do substring match later
    for name, val in structure.get("attributes", []):
        name = name.strip()
        if not name:
            continue
        # pass attributes as is; we'll filter exact/substring after
        attrs[name] = re.compile(re.escape(val)) if val else True  # a crude approach
    # Find by tag and then filter by attributes/text more strictly
    candidates = soup.find_all(tag)
    matches = []
    for c in candidates:
        if element_matches(c, structure):
            matches.append(c)
    return matches

def extract_field_value(container_soup, field_selector):
    """
    Given a container BeautifulSoup element and a field selector structure, return extracted text.
    Trimming whitespace is automatically applied.
    field_selector: {"tag": "h2", "attributes":[...], "text":""}
    method: currently only 'text' supported (future: attribute)
    """
    tag = field_selector.get("tag", "").strip()
    if not tag:
        # If no tag specified, return full container text
        raw = container_soup.get_text(" ", strip=True)
        return raw.strip()
    # find first matching element inside container
    candidates = container_soup.find_all(tag)
    for c in candidates:
        if element_matches(c, field_selector):
            # extract text
            raw = c.get_text(" ", strip=True)
            return raw.strip()
    # not found -> empty string
    return ""

# ---------------------------
# Workflow data model & manager
# ---------------------------

class Workflow:
    """
    Stores actions in sequential order.
    Each action is a dict as created by the factory functions above.
    """
    def __init__(self):
        self.actions = []  # list of action dicts
        self.meta = {
            "start_url": "",
            "output_filename": "scraped_data",
            "output_dir": os.getcwd(),
            "output_format": "xlsx",  # xlsx, csv, json
            "browser_mode": "headless",  # headless or visible
            "page_ready_timeout": 5  # seconds
        }

    def add_action(self, action, pos=None):
        if pos is None:
            self.actions.append(action)
        else:
            self.actions.insert(pos, action)

    def remove_action(self, index):
        if 0 <= index < len(self.actions):
            self.actions.pop(index)

    def to_json(self):
        return json.dumps({
            "meta": self.meta,
            "actions": self.actions
        }, default=str, indent=2)

    def save_to_file(self, path):
        with open(path, "w", encoding="utf-8") as f:
            f.write(self.to_json())

    def load_from_file(self, path):
        with open(path, "r", encoding="utf-8") as f:
            content = json.load(f)
        self.meta = content.get("meta", self.meta)
        self.actions = content.get("actions", [])

# ---------------------------
# Scraper engine (Selenium-backed)
# ---------------------------

class ScraperEngine:
    """
    Executes a Workflow using Selenium (Chrome) and BeautifulSoup for parsing.
    The engine is intentionally simple but implements the rules from the spec.
    """
    def __init__(self, workflow: Workflow, status_callback=None):
        self.workflow = workflow
        # status_callback is a function(status_text:str) to update UI
        self.status_callback = status_callback or (lambda s: None)
        self.driver = None
        self.data_records = []  # list of dicts that will be saved at the end

    def log(self, text):
        print("[Scraper] ", text)
        self.status_callback(text)

    def start_browser(self):
        # configure Selenium Chrome options
        options = Options()
        if self.workflow.meta.get("browser_mode", "headless") == "headless":
            options.add_argument("--headless=new")
            options.add_argument("--disable-gpu")
        # some default options for reliability
        options.add_argument("--no-sandbox")
        options.add_argument("--disable-dev-shm-usage")
        # Create driver using webdriver_manager for convenience
        self.driver = webdriver.Chrome(ChromeDriverManager().install(), options=options)
        self.driver.set_page_load_timeout(max(10, int(self.workflow.meta.get("page_ready_timeout", 5))))

    def stop_browser(self):
        try:
            if self.driver:
                self.driver.quit()
        except Exception as e:
            print("Error stopping browser:", e)
        self.driver = None

    def open_start_page(self):
        url = self.workflow.meta.get("start_url", "")
        if not url:
            raise ValueError("Start URL is empty.")
        self.log(f"Opening {url}")
        self.driver.get(url)
        # Simple wait for page ready
        time.sleep(float(self.workflow.meta.get("page_ready_timeout", 5)))

    def run(self):
        """
        Main entrypoint to execute the workflow.
        """
        try:
            self.start_browser()
            self.open_start_page()
            # iterate through actions sequentially
            for i, action in enumerate(self.workflow.actions):
                self.log(f"Executing action {i+1}/{len(self.workflow.actions)}: {action.get('type')}")
                atype = action.get("type")
                if atype == "Loop Click":
                    self._run_loop_click(action)
                elif atype == "Load More Button":
                    self._run_load_more(action)
                elif atype == "Extract HTML Data":
                    self._run_extract(action)
                elif atype == "Infinite Scroll":
                    self._run_infinite_scroll(action)
                elif atype == "End Flag":
                    # End flag: save data and break
                    self._save_data()
                    self.log("End flag reached: data saved and execution stopped.")
                    break
                else:
                    self.log(f"Unknown action type {atype}")
            else:
                # If loop completes without End Flag, still save data
                self._save_data()
                self.log("Workflow completed: data saved.")
        except Exception as e:
            self.log(f"Execution error: {e}")
        finally:
            self.stop_browser()

    # --------------
    # Action implementations
    # --------------
    def _run_loop_click(self, action):
        """
        Loop Click logic:
          - If uniform: find N elements by structure, iterate up to number_of_buttons
          - If non-uniform: iterate over provided list and click each button structure
          - After each click: wait, run child action if exists, optionally go back
        """
        uniform = bool(action.get("uniform", True))
        wait_after_click = float(action.get("wait_after_click", 1.0))
        go_back = bool(action.get("go_back", False))

        soup = BeautifulSoup(self.driver.page_source, "html.parser")

        if uniform:
            structure = action.get("button_structure", {})
            self.log(f"Finding uniform buttons: {structure}")
            candidates = find_elements_by_structure(soup, structure)
            self.log(f"{len(candidates)} candidate elements found (document snapshot).")
            # We will click by locating elements via Selenium using a naive approach: CSS selector from tag+attributes
            max_clicks = int(action.get("number_of_buttons", len(candidates)))
            clicked = 0
            for idx, _ in enumerate(candidates):
                if clicked >= max_clicks:
                    break
                # attempt to find the element again via Selenium to ensure it's interactable
                try:
                    selenium_elem = self._find_selenium_element_by_structure(structure, occurrence=idx)
                    if selenium_elem:
                        selenium_elem.click()
                        clicked += 1
                        self.log(f"Clicked uniform button #{clicked}")
                        time.sleep(wait_after_click)
                        # Run child action if exists
                        child = action.get("child")
                        if child:
                            self._run_child_action(child)
                        if go_back:
                            self.driver.back()
                            time.sleep(wait_after_click)
                    else:
                        self.log("Could not find selenium element for uniform button occurrence.")
                except Exception as e:
                    self.log(f"Error clicking uniform button: {e}")
            self.log(f"Loop click finished: clicked {clicked} elements.")
        else:
            # non-uniform - iterate over button_list: each is a structure
            button_list = action.get("button_list", [])
            clicked = 0
            for bidx, struct in enumerate(button_list):
                try:
                    selenium_elem = self._find_selenium_element_by_structure(struct, occurrence=0)
                    if selenium_elem:
                        selenium_elem.click()
                        clicked += 1
                        self.log(f"Clicked non-uniform button #{clicked}")
                        time.sleep(wait_after_click)
                        child = action.get("child")
                        if child:
                            self._run_child_action(child)
                        if go_back:
                            self.driver.back()
                            time.sleep(wait_after_click)
                    else:
                        self.log(f"Button #{bidx+1} not found; skipping.")
                except Exception as e:
                    self.log(f"Error clicking non-uniform button {bidx+1}: {e}")
            self.log(f"Non-uniform loop click finished: clicked {clicked} elements.")

    def _run_load_more(self, action):
        """
        Click "Load More" button until it disappears or until max_attempts reached.
        """
        struct = action.get("button_structure", {})
        max_attempts = int(action.get("max_attempts", 20))
        wait_after_click = float(action.get("wait_after_click", 1.0))
        attempt = 0
        while attempt < max_attempts:
            attempt += 1
            elem = self._find_selenium_element_by_structure(struct, occurrence=0)
            if not elem:
                self.log("Load More button no longer present or not found; stopping.")
                break
            try:
                elem.click()
                self.log(f"Clicked Load More (attempt {attempt})")
                time.sleep(wait_after_click)
            except Exception as e:
                self.log(f"Error clicking Load More on attempt {attempt}: {e}")
                break
        self.log(f"Load More finished after {attempt} attempts.")

    def _run_extract(self, action):
        """
        Extract HTML Data from current page view and append to data_records.
        Extraction modes are controlled by container_unique and data_element_unique toggles.
        Multiple fields are always supported.
        """
        soup = BeautifulSoup(self.driver.page_source, "html.parser")
        container_unique = bool(action.get("container_unique", True))
        data_element_unique = bool(action.get("data_element_unique", True))
        container_struct = action.get("container", {})
        fields = action.get("fields", [])
        # Basic strategy:
        # - If container_unique=True: find the unique container and then either extract fields from within it
        #   - If the container contains multiple records (e.g., a table), still user should specify container that encloses each record
        # - If container_unique=False and data_element_unique=True:
        #   - search the document for candidate containers that contain the data element's selector at least once
        # - If both False and parent/range specified, use parent's children or range to find containers
        self.log("Starting extraction step...")
        records_extracted = 0

        # Helper: for each found record container, produce a dict of fields
        def extract_from_container(record_container):
            rec = {}
            for f in fields:
                fname = f.get("name", "field")
                selector = f.get("selector", {"tag": "", "attributes": [], "text": ""})
                value = extract_field_value(record_container, selector)
                rec[fname] = value
            return rec

        if container_unique and data_element_unique:
            # Expect one container that contains many data elements or each container is unique record
            # We'll try to find all matching container elements. Treat each container element as one record.
            containers = find_elements_by_structure(soup, container_struct)
            self.log(f"Found {len(containers)} containers (unique/unique mode).")
            for c in containers:
                rec = extract_from_container(c)
                self.data_records.append(rec)
                records_extracted += 1
        elif (not container_unique) and data_element_unique:
            # find all elements that match container tag, then check if they contain at least one of the data fields' selector element
            candidates = soup.find_all(container_struct.get("tag", "div"))
            self.log(f"{len(candidates)} candidate container tags found for non-unique container mode.")
            for c in candidates:
                # check if any field's selector exists inside c
                valid = False
                for f in fields:
                    sel = f.get("selector", {})
                    # find matching elements inside c
                    if sel.get("tag", ""):
                        inner = c.find_all(sel.get("tag"))
                        for ii in inner:
                            if element_matches(ii, sel):
                                valid = True
                                break
                    if valid:
                        break
                if valid:
                    rec = extract_from_container(c)
                    self.data_records.append(rec)
                    records_extracted += 1
            self.log(f"Extracted {records_extracted} records (non-unique container, unique data element).")
        else:
            # both not unique -> rely on parent container OR range (start/end)
            if action.get("use_parent_container"):
                parent_struct = action.get("parent_container", {})
                parents = find_elements_by_structure(soup, parent_struct)
                self.log(f"Found {len(parents)} parent containers.")
                for p in parents:
                    # find children matching container tag inside parent
                    tag = container_struct.get("tag", "")
                    if not tag:
                        continue
                    children = p.find_all(tag)
                    for c in children:
                        if element_matches(c, container_struct):
                            rec = extract_from_container(c)
                            self.data_records.append(rec)
                            records_extracted += 1
                self.log(f"Extracted {records_extracted} records using parent container.")
            elif action.get("use_range"):
                # find start and end elements in document and collect elements between them of container tag
                start_struct = action.get("range_start", {})
                end_struct = action.get("range_end", {})
                # Find first occurrence of start and end
                all_tags = soup.find_all(True)
                start_idx, end_idx = None, None
                for idx, el in enumerate(all_tags):
                    if start_idx is None and element_matches(el, start_struct):
                        start_idx = idx
                    if end_idx is None and element_matches(el, end_struct):
                        end_idx = idx
                    if start_idx is not None and end_idx is not None:
                        break
                if start_idx is not None and end_idx is not None and start_idx < end_idx:
                    # collect containers between start_idx and end_idx
                    segment = all_tags[start_idx:end_idx+1]
                    for el in segment:
                        if el.name == container_struct.get("tag", "") and element_matches(el, container_struct):
                            rec = extract_from_container(el)
                            self.data_records.append(rec)
                            records_extracted += 1
                else:
                    self.log("Range start/end not found or invalid; no records extracted in range mode.")
            else:
                self.log("Both container and data elements not unique, and neither parent nor range specified; no extraction performed.")

        self.log(f"Extraction step complete: {records_extracted} records appended.")

    def _run_infinite_scroll(self, action):
        """
        Scroll logic:
          - If page_scroll: execute JS to scroll down by step until max attempts
          - If not page_scroll: try to find scrollable element in DOM and scroll that element
        """
        page_scroll = bool(action.get("page_scroll", True))
        step = int(action.get("scroll_step", 1000))
        pause = float(action.get("pause_per_scroll", 1.0))
        max_attempts = int(action.get("max_scroll_attempts", 50))

        attempts = 0
        last_height = self.driver.execute_script("return document.body.scrollHeight")
        self.log(f"Initial page height: {last_height}")
        while attempts < max_attempts:
            attempts += 1
            if page_scroll:
                self.log(f"Scrolling page by {step} pixels (attempt {attempts})")
                self.driver.execute_script(f"window.scrollBy(0, {step});")
            else:
                # scroll inside specific element
                struct = action.get("scroll_element", {})
                # attempt to find element by JS query - build a basic selector from tag and first attribute if provided
                js_selector = None
                tag = struct.get("tag", "")
                attrs = struct.get("attributes", [])
                if tag:
                    if attrs and attrs[0][0]:
                        # try document.querySelectorAll(tag[attr='value'])[0]
                        aname, aval = attrs[0]
                        js_selector = f"{tag}[{aname}='{aval}']"
                    else:
                        js_selector = tag
                if js_selector:
                    try:
                        script = f"""
                        el = document.querySelector('{js_selector}');
                        if (el) {{ el.scrollBy(0, {step}); return true; }} else {{ return false; }}
                        """
                        res = self.driver.execute_script(script)
                        if not res:
                            self.log("Scrollable element not found via constructed selector; stopping.")
                            break
                    except Exception as e:
                        self.log(f"Error scrolling element: {e}")
                        break
                else:
                    self.log("No scroll element selector constructed; stopping.")
                    break
            time.sleep(pause)
            new_height = self.driver.execute_script("return document.body.scrollHeight")
            if new_height == last_height:
                # assume end
                self.log("No change in page height after scrolling; assuming end of content.")
                break
            last_height = new_height
        self.log(f"Infinite scroll finished after {attempts} attempts.")

    def _run_child_action(self, child_action):
        """
        Only support Extract HTML Data as child for now (per spec). But we check type.
        """
        ctype = child_action.get("type")
        if ctype == "Extract HTML Data":
            self._run_extract(child_action)
        else:
            self.log("Child action type not supported (only Extract HTML Data supported as child).")

    # --------------
    # Helper: find selenium element by our structure definition
    # --------------
    def _find_selenium_element_by_structure(self, structure, occurrence=0):
        """
        Try to find a selenium element that matches the structure.
        This uses a best-effort approach:
        - Build a CSS selector from tag + attributes (simple)
        - Use find_elements to get list, then filter by text and other attributes
        - Return the element at the requested occurrence index or None
        """
        tag = structure.get("tag", "").strip()
        if not tag:
            return None
        # construct CSS selector
        attrs = structure.get("attributes", [])
        selector_parts = [tag]
        for name, val in attrs:
            if not name:
                continue
            if val:
                # escape quotes
                val_esc = val.replace("'", "\\'")
                selector_parts.append(f"[{name}*='{val_esc}']")
            else:
                selector_parts.append(f"[{name}]")
        css_selector = "".join(selector_parts)
        try:
            elems = self.driver.find_elements(By.CSS_SELECTOR, css_selector)
        except Exception:
            elems = []
        # filter by text substring if provided
        text = structure.get("text", "").strip()
        filtered = []
        for e in elems:
            try:
                etext = e.text or ""
                if text:
                    if text.lower() in etext.lower():
                        filtered.append(e)
                else:
                    filtered.append(e)
            except Exception:
                continue
        if len(filtered) > occurrence:
            return filtered[occurrence]
        # fallback: if CSS didn't find, try finding all elements by tag and attribute using JS; expensive, so last resort
        try:
            all_by_tag = self.driver.find_elements(By.TAG_NAME, tag)
            # filter manually
            for e in all_by_tag:
                try:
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
                    if text and text.lower() not in (e.text or "").lower():
                        continue
                    filtered.append(e)
                except Exception:
                    continue
            if len(filtered) > occurrence:
                return filtered[occurrence]
        except Exception:
            pass
        return None

    # --------------
    # Save data_records to output file according to workflow metadata
    # --------------
    def _save_data(self):
        if not self.data_records:
            self.log("No data to save.")
            return
        out_dir = self.workflow.meta.get("output_dir", os.getcwd())
        base_name = self.workflow.meta.get("output_filename", "scraped_data")
        fmt = self.workflow.meta.get("output_format", "xlsx")
        # append suffix _raw
        filename = f"{base_name}_raw"
        out_path = os.path.join(out_dir, f"{filename}.{fmt}")
        df = pd.DataFrame(self.data_records)
        try:
            if fmt == "xlsx":
                df.to_excel(out_path, index=False)
            elif fmt == "csv":
                df.to_csv(out_path, index=False)
            elif fmt == "json":
                df.to_json(out_path, orient="records", force_ascii=False)
            else:
                df.to_excel(out_path + ".xlsx", index=False)
            self.log(f"Saved {len(self.data_records)} records to {out_path}")
        except Exception as e:
            self.log(f"Failed to save data: {e}")

# ---------------------------
# Tkinter UI
# ---------------------------

class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Web Scraper Workflow Builder (v1)")
        self.geometry("1100x700")
        # Workflow instance
        self.workflow = Workflow()
        # UI frames
        self._create_menu()
        self._create_main_panes()
        # Keep track of selected action index
        self.selected_action_index = None
        # status line
        self.status_var = tk.StringVar(value="Ready")
        self._create_status_bar()

    # -----------------------
    # UI creation
    # -----------------------
    def _create_menu(self):
        menubar = tk.Menu(self)
        filemenu = tk.Menu(menubar, tearoff=0)
        filemenu.add_command(label="New Workflow", command=self._new_workflow)
        filemenu.add_command(label="Load Workflow...", command=self._load_workflow)
        filemenu.add_command(label="Save Workflow...", command=self._save_workflow)
        filemenu.add_separator()
        filemenu.add_command(label="Exit", command=self.quit)
        menubar.add_cascade(label="File", menu=filemenu)
        runmenu = tk.Menu(menubar, tearoff=0)
        runmenu.add_command(label="Run Workflow", command=self._run_workflow_threaded)
        menubar.add_cascade(label="Run", menu=runmenu)
        self.config(menu=menubar)

    def _create_main_panes(self):
        # Left: canvas workspace (scrollable)
        main_pane = ttk.PanedWindow(self, orient=tk.HORIZONTAL)
        main_pane.pack(fill=tk.BOTH, expand=True)

        left_frame = ttk.Frame(main_pane, width=650)
        right_frame = ttk.Frame(main_pane, width=450)

        main_pane.add(left_frame, weight=3)
        main_pane.add(right_frame, weight=1)

        # Left frame: metadata on top, canvas below
        meta_frame = ttk.LabelFrame(left_frame, text="Workflow Metadata")
        meta_frame.pack(fill=tk.X, padx=8, pady=6)

        # Metadata widgets
        ttk.Label(meta_frame, text="Start URL:").grid(row=0, column=0, sticky=tk.W, padx=4, pady=2)
        self.start_url_var = tk.StringVar(value=self.workflow.meta["start_url"])
        ttk.Entry(meta_frame, textvariable=self.start_url_var, width=80).grid(row=0, column=1, padx=4, pady=2, sticky=tk.W)

        ttk.Label(meta_frame, text="Output filename (base):").grid(row=1, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_filename_var = tk.StringVar(value=self.workflow.meta["output_filename"])
        ttk.Entry(meta_frame, textvariable=self.output_filename_var).grid(row=1, column=1, padx=4, pady=2, sticky=tk.W)

        ttk.Label(meta_frame, text="Output directory:").grid(row=2, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_dir_var = tk.StringVar(value=self.workflow.meta["output_dir"])
        dir_entry = ttk.Entry(meta_frame, textvariable=self.output_dir_var, width=60)
        dir_entry.grid(row=2, column=1, sticky=tk.W, padx=4, pady=2)
        ttk.Button(meta_frame, text="Browse...", command=self._select_output_dir).grid(row=2, column=2, padx=4)

        ttk.Label(meta_frame, text="Output format:").grid(row=3, column=0, sticky=tk.W, padx=4, pady=2)
        self.output_format_var = tk.StringVar(value=self.workflow.meta["output_format"])
        ttk.Combobox(meta_frame, textvariable=self.output_format_var, values=["xlsx", "csv", "json"], width=8).grid(row=3, column=1, sticky=tk.W, padx=4, pady=2)

        ttk.Label(meta_frame, text="Browser mode:").grid(row=3, column=1, sticky=tk.E, padx=120, pady=2)
        self.browser_mode_var = tk.StringVar(value=self.workflow.meta["browser_mode"])
        ttk.Combobox(meta_frame, textvariable=self.browser_mode_var, values=["headless", "visible"], width=10).grid(row=3, column=2, sticky=tk.W, padx=4, pady=2)

        ttk.Label(meta_frame, text="Page ready timeout (s):").grid(row=4, column=0, sticky=tk.W, padx=4, pady=2)
        self.timeout_var = tk.IntVar(value=self.workflow.meta["page_ready_timeout"])
        ttk.Entry(meta_frame, textvariable=self.timeout_var, width=8).grid(row=4, column=1, sticky=tk.W, padx=4, pady=2)

        # Canvas area for actions
        canvas_frame = ttk.LabelFrame(left_frame, text="Workflow Canvas")
        canvas_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)

        # Scrollable canvas using a Canvas + inner Frame trick
        self.canvas = tk.Canvas(canvas_frame)
        self.canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        vscroll = ttk.Scrollbar(canvas_frame, orient=tk.VERTICAL, command=self.canvas.yview)
        vscroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.canvas.configure(yscrollcommand=vscroll.set)
        self.canvas.bind('<Configure>', lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))

        self.inner_frame = ttk.Frame(self.canvas)
        self.canvas.create_window((0, 0), window=self.inner_frame, anchor='nw')

        # Add button to add actions at the end
        bottom_controls = ttk.Frame(left_frame)
        bottom_controls.pack(fill=tk.X, padx=8, pady=4)
        ttk.Button(bottom_controls, text="Add Action", command=self._on_add_action_click).pack(side=tk.LEFT)
        ttk.Button(bottom_controls, text="Run Workflow", command=self._run_workflow_threaded).pack(side=tk.LEFT, padx=6)

        # Right frame: config panel
        config_frame = ttk.LabelFrame(right_frame, text="Action Config")
        config_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        self.config_frame = config_frame

        self._build_config_panel_empty()

    def _create_status_bar(self):
        status = ttk.Frame(self, relief=tk.SUNKEN)
        status.pack(side=tk.BOTTOM, fill=tk.X)
        ttk.Label(status, textvariable=self.status_var).pack(side=tk.LEFT, padx=4)

    # -----------------------
    # Canvas / action blocks management
    # -----------------------
    def _refresh_canvas(self):
        # Clear previous
        for widget in self.inner_frame.winfo_children():
            widget.destroy()
        # Recreate action blocks
        for idx, action in enumerate(self.workflow.actions):
            frame = ttk.Frame(self.inner_frame, relief=tk.RIDGE, borderwidth=2)
            frame.pack(fill=tk.X, padx=8, pady=6)
            title = f"{idx+1}. {action.get('type')}"
            ttk.Label(frame, text=title, font=("Segoe UI", 10, "bold")).pack(side=tk.LEFT, padx=6)
            ttk.Button(frame, text="Select", command=partial(self._select_action, idx)).pack(side=tk.RIGHT, padx=4)
            ttk.Button(frame, text="Delete", command=partial(self._delete_action, idx)).pack(side=tk.RIGHT)
            # If this is a Loop Click and has child, show child summary
            if action.get("type") == "Loop Click" and action.get("child"):
                ttk.Label(frame, text="(has child)    ", foreground="blue").pack(side=tk.RIGHT)

    def _on_add_action_click(self):
        # Show a small popup to choose action type
        popup = tk.Toplevel(self)
        popup.title("Choose Action Type")
        popup.geometry("300x220")
        ttk.Label(popup, text="Select action to add:").pack(padx=8, pady=8)
        for t in ACTION_TYPES:
            ttk.Button(popup, text=t, width=25, command=partial(self._add_action_and_close, t, popup)).pack(padx=8, pady=4)

    def _add_action_and_close(self, action_type, popup):
        popup.destroy()
        action = None
        if action_type == "Loop Click":
            action = make_loop_click_action()
        elif action_type == "Load More Button":
            action = make_load_more_action()
        elif action_type == "Extract HTML Data":
            action = make_extract_action()
            # Pre-add a default sample field
            action["fields"].append({
                "name": "Field 1",
                "selector": {"tag": "", "attributes": [], "text": ""}
            })
        elif action_type == "Infinite Scroll":
            action = make_infinite_scroll_action()
        elif action_type == "End Flag":
            action = make_end_flag_action()
        if action is not None:
            self.workflow.add_action(action)
            self._refresh_canvas()

    def _select_action(self, idx):
        self.selected_action_index = idx
        action = self.workflow.actions[idx]
        self._load_config_for_action(action)

    def _delete_action(self, idx):
        if messagebox.askyesno("Delete action", "Are you sure you want to delete this action?"):
            self.workflow.remove_action(idx)
            self.selected_action_index = None
            self._refresh_canvas()
            self._build_config_panel_empty()

    # -----------------------
    # Config panel dynamic forms
    # -----------------------
    def _build_config_panel_empty(self):
        # Remove existing config widgets
        for w in self.config_frame.winfo_children():
            w.destroy()
        ttk.Label(self.config_frame, text="Select an action block on the left to edit its config.", wraplength=380).pack(padx=8, pady=8)

    def _load_config_for_action(self, action):
        # Clear config frame and populate fields depending on action type
        for w in self.config_frame.winfo_children():
            w.destroy()
        atype = action.get("type")
        ttk.Label(self.config_frame, text=f"Config: {atype}", font=("Segoe UI", 11, "bold")).pack(anchor=tk.W, padx=8, pady=6)

        if atype == "Loop Click":
            self._config_loop_click(action)
        elif atype == "Load More Button":
            self._config_load_more(action)
        elif atype == "Extract HTML Data":
            self._config_extract(action)
        elif atype == "Infinite Scroll":
            self._config_infinite_scroll(action)
        elif atype == "End Flag":
            ttk.Label(self.config_frame, text="End Flag: no configuration").pack(padx=8, pady=8)

        # common Save and Close buttons
        btn_frame = ttk.Frame(self.config_frame)
        btn_frame.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=8)
        ttk.Button(btn_frame, text="Save Config", command=self._save_current_config).pack(side=tk.RIGHT, padx=6)
        ttk.Button(btn_frame, text="Close", command=lambda: self._build_config_panel_empty()).pack(side=tk.RIGHT)

    # -----------------------
    # Config builders for each action type
    # -----------------------
    def _config_loop_click(self, action):
        frm = ttk.Frame(self.config_frame)
        frm.pack(fill=tk.X, padx=8, pady=6)

        # Uniform toggle
        uniform_var = tk.BooleanVar(value=action.get("uniform", True))
        ttk.Checkbutton(frm, text="Uniform button structure", variable=uniform_var).grid(row=0, column=0, sticky=tk.W)

        # Number of buttons (only for uniform)
        ttk.Label(frm, text="Number of buttons (max):").grid(row=1, column=0, sticky=tk.W, padx=4, pady=4)
        num_var = tk.IntVar(value=action.get("number_of_buttons", 10))
        ttk.Entry(frm, textvariable=num_var, width=8).grid(row=1, column=1, sticky=tk.W)

        # Wait after click
        ttk.Label(frm, text="Wait after click (s):").grid(row=2, column=0, sticky=tk.W, padx=4, pady=4)
        wait_var = tk.DoubleVar(value=action.get("wait_after_click", 1.0))
        ttk.Entry(frm, textvariable=wait_var, width=8).grid(row=2, column=1, sticky=tk.W)

        # Go back toggle
        go_back_var = tk.BooleanVar(value=action.get("go_back", False))
        ttk.Checkbutton(frm, text="Go back after click and extract", variable=go_back_var).grid(row=3, column=0, sticky=tk.W, padx=4, pady=4)

        # Uniform structure editor
        struct_frame = ttk.LabelFrame(self.config_frame, text="Uniform Button Structure (if uniform)")
        struct_frame.pack(fill=tk.X, padx=8, pady=6)
        # Tag
        ttk.Label(struct_frame, text="Tag:").grid(row=0, column=0, sticky=tk.W, padx=4, pady=2)
        tag_var = tk.StringVar(value=action.get("button_structure", {}).get("tag", "button"))
        ttk.Combobox(struct_frame, textvariable=tag_var, values=["div", "li", "a", "button", "span", "p", "input"], width=12).grid(row=0, column=1, padx=4, pady=2)
        # Text
        ttk.Label(struct_frame, text="Text (optional):").grid(row=1, column=0, sticky=tk.W, padx=4, pady=2)
        text_var = tk.StringVar(value=action.get("button_structure", {}).get("text", ""))
        ttk.Entry(struct_frame, textvariable=text_var, width=30).grid(row=1, column=1, padx=4, pady=2)

        # Attributes table (simple lines)
        attr_lines = []

        def refresh_attr_lines():
            for w in struct_frame.grid_slaves():
                if int(w.grid_info()["row"]) >= 3:
                    w.destroy()
            for i, (name, val) in enumerate(action.get("button_structure", {}).get("attributes", []) if action.get("button_structure") else []):
                nvar = tk.StringVar(value=name)
                vvar = tk.StringVar(value=val)
                attr_lines.append((nvar, vvar))
                ttk.Entry(struct_frame, textvariable=nvar, width=12).grid(row=3+i, column=0, padx=4, pady=2)
                ttk.Entry(struct_frame, textvariable=vvar, width=18).grid(row=3+i, column=1, padx=4, pady=2)
                def remove_line(idx=i):
                    action["button_structure"]["attributes"].pop(idx)
                    refresh_attr_lines()
                ttk.Button(struct_frame, text="Remove", command=remove_line).grid(row=3+i, column=2, padx=4, pady=2)

        # Initialize attr list
        if "button_structure" in action and "attributes" in action["button_structure"]:
            pass
        else:
            action["button_structure"] = {"tag": "button", "attributes": [], "text": ""}

        def add_attr_line():
            action["button_structure"]["attributes"].append(["", ""])
            refresh_attr_lines()

        ttk.Button(struct_frame, text="+ Add attribute", command=add_attr_line).grid(row=100, column=0, padx=4, pady=6, sticky=tk.W)

        refresh_attr_lines()

        # Non-uniform list editor
        list_frame = ttk.LabelFrame(self.config_frame, text="Non-uniform button list (if not uniform)")
        list_frame.pack(fill=tk.BOTH, padx=8, pady=6, expand=True)
        listbox = tk.Listbox(list_frame)
        listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=4, pady=4)
        lb_scroll = ttk.Scrollbar(list_frame, orient=tk.VERTICAL, command=listbox.yview)
        listbox.configure(yscrollcommand=lb_scroll.set)
        lb_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        # populate listbox
        def refresh_button_listbox():
            listbox.delete(0, tk.END)
            for b in action.get("button_list", []):
                tag = b.get("tag", "")
                txt = b.get("text", "")
                listbox.insert(tk.END, f"{tag} | {txt}")

        refresh_button_listbox()

        def add_nonuniform_button():
            # popup to gather simple struct
            p = tk.Toplevel(self)
            p.title("Add Button Structure")
            ttk.Label(p, text="Tag:").grid(row=0, column=0, padx=4, pady=4)
            tvar = tk.StringVar(value="button")
            ttk.Combobox(p, textvariable=tvar, values=["div", "li", "a", "button", "span", "p", "input"], width=12).grid(row=0, column=1, padx=4, pady=4)
            ttk.Label(p, text="Text (optional):").grid(row=1, column=0, padx=4, pady=4)
            txtvar = tk.StringVar(value="")
            ttk.Entry(p, textvariable=txtvar).grid(row=1, column=1, padx=4, pady=4)
            def save_button_struct():
                action["button_list"].append({"tag": tvar.get().strip(), "attributes": [], "text": txtvar.get().strip()})
                refresh_button_listbox()
                p.destroy()
            ttk.Button(p, text="Add", command=save_button_struct).grid(row=2, column=0, columnspan=2, pady=8)
        ttk.Button(list_frame, text="+ Add button", command=add_nonuniform_button).pack(side=tk.BOTTOM, padx=4, pady=4)

        # Child action control (Add/Remove child)
        child_frame = ttk.Frame(self.config_frame)
        child_frame.pack(fill=tk.X, padx=8, pady=6)
        ttk.Label(child_frame, text="Child action:").pack(side=tk.LEFT, padx=4)
        child_label = ttk.Label(child_frame, text="(none)")
        child_label.pack(side=tk.LEFT, padx=4)
        if action.get("child"):
            child_label.config(text=action["child"].get("type"))

        def add_child_extract():
            # create an Extract action and attach as child
            if action.get("child"):
                messagebox.showinfo("Child exists", "This Loop Click already has a child. Remove first to add another.")
                return
            child = make_extract_action()
            # create a default field
            child["fields"].append({"name": "Field 1", "selector": {"tag": "", "attributes": [], "text": ""}})
            action["child"] = child
            child_label.config(text=child.get("type"))
            self._refresh_canvas()

        def remove_child():
            if not action.get("child"):
                return
            if messagebox.askyesno("Remove child", "Remove child action?"):
                action["child"] = None
                child_label.config(text="(none)")
                self._refresh_canvas()

        ttk.Button(child_frame, text="Add Child Extract", command=add_child_extract).pack(side=tk.RIGHT, padx=4)
        ttk.Button(child_frame, text="Remove Child", command=remove_child).pack(side=tk.RIGHT)

        # Save widgets state binders: store them on action so _save_current_config can access them
        action["_ui_widgets"] = {
            "uniform_var": uniform_var,
            "num_var": num_var,
            "wait_var": wait_var,
            "go_back_var": go_back_var,
            "tag_var": tag_var,
            "text_var": text_var,
            # attributes are packed inside action["button_structure"]["attributes"]
        }

    def _config_load_more(self, action):
        frm = ttk.Frame(self.config_frame)
        frm.pack(fill=tk.X, padx=8, pady=6)
        # Button structure: tag/text and attributes
        ttk.Label(frm, text="Button Tag:").grid(row=0, column=0, sticky=tk.W)
        tag_var = tk.StringVar(value=action.get("button_structure", {}).get("tag", "button"))
        ttk.Combobox(frm, textvariable=tag_var, values=["div", "li", "a", "button", "span", "p", "input"], width=12).grid(row=0, column=1, sticky=tk.W)

        ttk.Label(frm, text="Button Text (optional):").grid(row=1, column=0, sticky=tk.W)
        text_var = tk.StringVar(value=action.get("button_structure", {}).get("text", ""))
        ttk.Entry(frm, textvariable=text_var, width=30).grid(row=1, column=1, sticky=tk.W)

        ttk.Label(frm, text="Max load attempts:").grid(row=2, column=0, sticky=tk.W)
        max_var = tk.IntVar(value=action.get("max_attempts", 20))
        ttk.Entry(frm, textvariable=max_var, width=8).grid(row=2, column=1, sticky=tk.W)

        ttk.Label(frm, text="Wait after click (s):").grid(row=3, column=0, sticky=tk.W)
        wait_var = tk.DoubleVar(value=action.get("wait_after_click", 1.0))
        ttk.Entry(frm, textvariable=wait_var, width=8).grid(row=3, column=1, sticky=tk.W)

        action["_ui_widgets"] = {
            "tag_var": tag_var,
            "text_var": text_var,
            "max_var": max_var,
            "wait_var": wait_var
        }

    def _config_extract(self, action):
        frm = ttk.Frame(self.config_frame)
        frm.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)

        # Toggles for unique flags
        cu_var = tk.BooleanVar(value=action.get("container_unique", True))
        de_var = tk.BooleanVar(value=action.get("data_element_unique", True))
        ttk.Checkbutton(frm, text="Container unique", variable=cu_var).grid(row=0, column=0, sticky=tk.W)
        ttk.Checkbutton(frm, text="Data element unique", variable=de_var).grid(row=0, column=1, sticky=tk.W)

        # Container editor
        cont_frame = ttk.LabelFrame(self.config_frame, text="Container element (identify each record)")
        cont_frame.pack(fill=tk.X, padx=8, pady=6)
        ttk.Label(cont_frame, text="Tag:").grid(row=0, column=0, sticky=tk.W)
        ctag_var = tk.StringVar(value=action.get("container", {}).get("tag", "div"))
        ttk.Combobox(cont_frame, textvariable=ctag_var, values=["div", "li", "tr", "td", "article", "section", "p", "span"], width=12).grid(row=0, column=1, padx=4, pady=2)
        ttk.Label(cont_frame, text="Text (optional):").grid(row=1, column=0, sticky=tk.W)
        ctext_var = tk.StringVar(value=action.get("container", {}).get("text", ""))
        ttk.Entry(cont_frame, textvariable=ctext_var, width=30).grid(row=1, column=1, padx=4, pady=2)

        # Attribute rows similar to other editors
        def add_container_attr():
            action["container"]["attributes"].append(["", ""])
            self._load_config_for_action(action)  # refresh
        ttk.Button(cont_frame, text="+ Add attribute", command=add_container_attr).grid(row=10, column=0, padx=4, pady=4, sticky=tk.W)

        # Data fields editor (always available)
        fields_frame = ttk.LabelFrame(self.config_frame, text="Data Fields (always available)")
        fields_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=6)
        # Listbox of fields
        fields_listbox = tk.Listbox(fields_frame)
        fields_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=4, pady=4)
        flb_scroll = ttk.Scrollbar(fields_frame, orient=tk.VERTICAL, command=fields_listbox.yview)
        fields_listbox.configure(yscrollcommand=flb_scroll.set)
        flb_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        def refresh_fields_listbox():
            fields_listbox.delete(0, tk.END)
            for f in action.get("fields", []):
                fields_listbox.insert(tk.END, f.get("name", "unnamed"))

        refresh_fields_listbox()

        def add_field_popup():
            p = tk.Toplevel(self)
            p.title("Add Field")
            ttk.Label(p, text="Field name:").grid(row=0, column=0, padx=4, pady=4)
            name_var = tk.StringVar(value=f"Field {len(action.get('fields', []))+1}")
            ttk.Entry(p, textvariable=name_var).grid(row=0, column=1, padx=4, pady=4)
            ttk.Label(p, text="Selector tag (optional):").grid(row=1, column=0, padx=4, pady=4)
            stag_var = tk.StringVar(value="")
            ttk.Combobox(p, textvariable=stag_var, values=["", "h1", "h2", "h3", "p", "span", "a", "img", "div", "li"], width=12).grid(row=1, column=1, padx=4, pady=4)
            ttk.Label(p, text="Selector text (optional):").grid(row=2, column=0, padx=4, pady=4)
            stext_var = tk.StringVar(value="")
            ttk.Entry(p, textvariable=stext_var).grid(row=2, column=1, padx=4, pady=4)
            def save_field():
                action["fields"].append({
                    "name": name_var.get().strip(),
                    "selector": {"tag": stag_var.get().strip(), "attributes": [], "text": stext_var.get().strip()}
                })
                refresh_fields_listbox()
                p.destroy()
            ttk.Button(p, text="Add Field", command=save_field).grid(row=3, column=0, columnspan=2, pady=6)
        ttk.Button(fields_frame, text="+ Add field", command=add_field_popup).pack(side=tk.BOTTOM, pady=6)

        def edit_field_popup():
            sel = fields_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select field", "Please select a field to edit.")
                return
            idx = sel[0]
            f = action["fields"][idx]
            p = tk.Toplevel(self)
            p.title("Edit Field")
            ttk.Label(p, text="Field name:").grid(row=0, column=0, padx=4, pady=4)
            name_var = tk.StringVar(value=f.get("name", ""))
            ttk.Entry(p, textvariable=name_var).grid(row=0, column=1, padx=4, pady=4)
            ttk.Label(p, text="Selector tag (optional):").grid(row=1, column=0, padx=4, pady=4)
            stag_var = tk.StringVar(value=f.get("selector", {}).get("tag", ""))
            ttk.Combobox(p, textvariable=stag_var, values=["", "h1", "h2", "h3", "p", "span", "a", "img", "div", "li"], width=12).grid(row=1, column=1, padx=4, pady=4)
            ttk.Label(p, text="Selector text (optional):").grid(row=2, column=0, padx=4, pady=4)
            stext_var = tk.StringVar(value=f.get("selector", {}).get("text", ""))
            ttk.Entry(p, textvariable=stext_var).grid(row=2, column=1, padx=4, pady=4)
            def save_field():
                f["name"] = name_var.get().strip()
                f["selector"]["tag"] = stag_var.get().strip()
                f["selector"]["text"] = stext_var.get().strip()
                refresh_fields_listbox()
                p.destroy()
            ttk.Button(p, text="Save Field", command=save_field).grid(row=3, column=0, columnspan=2, pady=6)
        ttk.Button(fields_frame, text="Edit selected field", command=edit_field_popup).pack(side=tk.BOTTOM, padx=4, pady=2)

        def remove_field():
            sel = fields_listbox.curselection()
            if not sel:
                messagebox.showinfo("Select field", "Please select a field to remove.")
                return
            idx = sel[0]
            action["fields"].pop(idx)
            refresh_fields_listbox()
        ttk.Button(fields_frame, text="Remove selected field", command=remove_field).pack(side=tk.BOTTOM, padx=4, pady=2)

        # Parent container / range options (appear only when both toggles false)
        parent_frame = ttk.LabelFrame(self.config_frame, text="Parent container (optional; used if container/data element NOT unique)")
        parent_frame.pack(fill=tk.X, padx=8, pady=6)
        use_parent_var = tk.BooleanVar(value=action.get("use_parent_container", False))
        ttk.Checkbutton(parent_frame, text="Use parent container", variable=use_parent_var).grid(row=0, column=0, sticky=tk.W)
        # range
        range_frame = ttk.LabelFrame(self.config_frame, text="Range (start/end) - optional")
        range_frame.pack(fill=tk.X, padx=8, pady=6)
        use_range_var = tk.BooleanVar(value=action.get("use_range", False))
        ttk.Checkbutton(range_frame, text="Use start/end range", variable=use_range_var).grid(row=0, column=0, sticky=tk.W)

        # store UI widgets for saving later
        action["_ui_widgets"] = {
            "container_unique": cu_var,
            "data_element_unique": de_var,
            "ctag_var": ctag_var,
            "ctext_var": ctext_var,
            "use_parent_var": use_parent_var,
            "use_range_var": use_range_var
        }

    def _config_infinite_scroll(self, action):
        frm = ttk.Frame(self.config_frame)
        frm.pack(fill=tk.X, padx=8, pady=6)
        page_scroll_var = tk.BooleanVar(value=action.get("page_scroll", True))
        ttk.Checkbutton(frm, text="Page scroll (scroll whole page)", variable=page_scroll_var).grid(row=0, column=0, sticky=tk.W)
        ttk.Label(frm, text="Scroll step (px):").grid(row=1, column=0, sticky=tk.W)
        step_var = tk.IntVar(value=action.get("scroll_step", 1000))
        ttk.Entry(frm, textvariable=step_var, width=10).grid(row=1, column=1, sticky=tk.W)
        ttk.Label(frm, text="Pause per scroll (s):").grid(row=2, column=0, sticky=tk.W)
        pause_var = tk.DoubleVar(value=action.get("pause_per_scroll", 1.0))
        ttk.Entry(frm, textvariable=pause_var, width=10).grid(row=2, column=1, sticky=tk.W)
        ttk.Label(frm, text="Max scroll attempts:").grid(row=3, column=0, sticky=tk.W)
        max_var = tk.IntVar(value=action.get("max_scroll_attempts", 50))
        ttk.Entry(frm, textvariable=max_var, width=10).grid(row=3, column=1, sticky=tk.W)

        action["_ui_widgets"] = {
            "page_scroll_var": page_scroll_var,
            "step_var": step_var,
            "pause_var": pause_var,
            "max_var": max_var
        }

    # -----------------------
    # Save current config of selected action back to model
    # -----------------------
    def _save_current_config(self):
        idx = self.selected_action_index
        if idx is None:
            messagebox.showinfo("No selection", "Please select an action to save.")
            return
        action = self.workflow.actions[idx]
        atype = action.get("type")
        # update workflow metadata from top UI as well
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())

        widgets = action.get("_ui_widgets", {})
        if atype == "Loop Click":
            action["uniform"] = widgets["uniform_var"].get()
            action["number_of_buttons"] = int(widgets["num_var"].get())
            action["wait_after_click"] = float(widgets["wait_var"].get())
            action["go_back"] = widgets["go_back_var"].get()
            # write back button_structure tag/text (attributes are edited in-place when user added)
            action["button_structure"]["tag"] = widgets["tag_var"].get().strip()
            action["button_structure"]["text"] = widgets["text_var"].get().strip()
        elif atype == "Load More Button":
            action["button_structure"]["tag"] = widgets["tag_var"].get().strip()
            action["button_structure"]["text"] = widgets["text_var"].get().strip()
            action["max_attempts"] = int(widgets["max_var"].get())
            action["wait_after_click"] = float(widgets["wait_var"].get())
        elif atype == "Extract HTML Data":
            action["container_unique"] = widgets["container_unique"].get()
            action["data_element_unique"] = widgets["data_element_unique"].get()
            action["container"]["tag"] = widgets["ctag_var"].get().strip()
            action["container"]["text"] = widgets["ctext_var"].get().strip()
            action["use_parent_container"] = widgets["use_parent_var"].get()
            action["use_range"] = widgets["use_range_var"].get()
            # Note: fields were edited via popups and are already in action["fields"]
        elif atype == "Infinite Scroll":
            action["page_scroll"] = widgets["page_scroll_var"].get()
            action["scroll_step"] = int(widgets["step_var"].get())
            action["pause_per_scroll"] = float(widgets["pause_var"].get())
            action["max_scroll_attempts"] = int(widgets["max_var"].get())
        # clear selection and refresh canvas
        self._refresh_canvas()
        self._build_config_panel_empty()
        messagebox.showinfo("Saved", "Configuration saved for the selected action.")

    # -----------------------
    # Workflow save/load helpers
    # -----------------------
    def _new_workflow(self):
        if messagebox.askyesno("New workflow", "Clear current workflow and start a new one?"):
            self.workflow = Workflow()
            self.start_url_var.set("")
            self.output_filename_var.set("scraped_data")
            self.output_dir_var.set(os.getcwd())
            self.output_format_var.set("xlsx")
            self.browser_mode_var.set("headless")
            self.timeout_var.set(5)
            self._refresh_canvas()
            self._build_config_panel_empty()
            self.status_var.set("Created new workflow")

    def _save_workflow(self):
        path = filedialog.asksaveasfilename(defaultextension=".json", filetypes=[("Workflow JSON", "*.json")])
        if not path:
            return
        # ensure metadata fields synced
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())
        try:
            self.workflow.save_to_file(path)
            messagebox.showinfo("Saved", f"Workflow saved to {path}")
        except Exception as e:
            messagebox.showerror("Save error", str(e))

    def _load_workflow(self):
        path = filedialog.askopenfilename(filetypes=[("Workflow JSON", "*.json")])
        if not path:
            return
        try:
            wf = Workflow()
            wf.load_from_file(path)
            self.workflow = wf
            # populate metadata UI
            self.start_url_var.set(self.workflow.meta.get("start_url", ""))
            self.output_filename_var.set(self.workflow.meta.get("output_filename", "scraped_data"))
            self.output_dir_var.set(self.workflow.meta.get("output_dir", os.getcwd()))
            self.output_format_var.set(self.workflow.meta.get("output_format", "xlsx"))
            self.browser_mode_var.set(self.workflow.meta.get("browser_mode", "headless"))
            self.timeout_var.set(self.workflow.meta.get("page_ready_timeout", 5))
            self._refresh_canvas()
            messagebox.showinfo("Loaded", f"Workflow loaded from {path}")
        except Exception as e:
            messagebox.showerror("Load error", str(e))

    def _select_output_dir(self):
        d = filedialog.askdirectory(initialdir=self.output_dir_var.get() or os.getcwd())
        if d:
            self.output_dir_var.set(d)

    # -----------------------
    # Execution: run workflow in background thread
    # -----------------------
    def _run_workflow_threaded(self):
        # Save current metadata before run
        self.workflow.meta["start_url"] = self.start_url_var.get().strip()
        self.workflow.meta["output_filename"] = self.output_filename_var.get().strip()
        self.workflow.meta["output_dir"] = self.output_dir_var.get().strip()
        self.workflow.meta["output_format"] = self.output_format_var.get().strip()
        self.workflow.meta["browser_mode"] = self.browser_mode_var.get().strip()
        self.workflow.meta["page_ready_timeout"] = int(self.timeout_var.get())
        # Prevent UI freeze: run in a thread
        t = threading.Thread(target=self._run_workflow)
        t.daemon = True
        t.start()

    def _run_workflow(self):
        # Basic checks
        if not self.workflow.meta.get("start_url"):
            messagebox.showerror("Missing Start URL", "Please specify the start URL in metadata.")
            return
        # instantiate engine
        engine = ScraperEngine(self.workflow, status_callback=self._set_status)
        # run
        try:
            self._set_status("Starting workflow...")
            engine.run()
            self._set_status("Workflow finished.")
            messagebox.showinfo("Run complete", "Workflow execution completed (check status).")
        except Exception as e:
            messagebox.showerror("Run error", str(e))
        finally:
            self._set_status("Ready")

    def _set_status(self, text):
        self.status_var.set(text)

# ---------------------------
# Main entry
# ---------------------------

if __name__ == "__main__":
    app = App()
    app.mainloop()
