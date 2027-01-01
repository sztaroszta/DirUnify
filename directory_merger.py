"""
DirUnify

Description:
    A cross-platform (macOS-first) GUI and CLI tool that merges one or more source
    folders and files into a single destination folder. Handles name conflicts without
    overwriting files, checks duplicates with SHA-256 (and optional openrsync), finds
    matching files across subfolders regardless of path, keeps macOS bundles intact,
    and supports full or selective Undo.

Operational Workflow:
  1.  Acquires a single-instance lock (~/.dirunify.lock), picks up OS Dark/Light mode,
      scales UI fonts (75%-150% zoom), and opens a split sidebar/workspace GUI with
      optional drag-and-drop.
  2.  Adds one or more Source folders or files (Folder A) through native multi-select
      dialogs, an inline lazy-loading folder tree, clipboard paste, recent paths, or
      external drive shortcuts. Sources can be reordered by priority, and 1-to-1
      Source/Destination swapping is supported.
  3.  Sets transfer mode (Move vs. Copy), folder layout (Match Folders, Contents Only,
      or Flatten), and conflict rules that keep at least one guard enabled so files
      are never silently overwritten:
        a. Conflict Suffix Renaming: Compares Date Modified (with Date Created as
           tiebreaker) so the newer file keeps its name and older copies get
           incrementing suffixes ('name (2).ext' -> '(3)', 'name_2.ext', or
           'name (from Source).ext').
        b. Content & Metadata Verification: Checks colliding items by size, a 64 KB
           head/tail pre-hash, multi-threaded SHA-256 cached in SQLite, optional
           macOS openrsync cross-checks, and metadata/xattr checks limited to media
           and macOS creative files.
        c. Global Duplicate Detection: Optionally builds a size-bucketed SHA-256
           index across all Destination subfolders (and up to 5 parent folders above
           Destination) to find matching files even at different paths.
  4.  Runs a read-only discovery scan that skips Finder/Explorer junk, flags
      undownloaded .icloud placeholders, filters partial downloads and Office lock
      files, applies exclude globs, checks volume case-sensitivity (NFC-normalized)
      and coarse FAT/exFAT timestamp windows, sanitizes illegal characters for
      FAT32/exFAT/NTFS/SMB destinations, checks Finder locks/permissions/Aliases,
      applies the symlink policy (Skip, Preserve, Follow), and treats macOS bundles
      (.app, .rtfd, .xcodeproj, etc.) as single units.
  5.  Shows the plan in a searchable, filterable, sortable Flat Table or Folder Tree
      with Resulting Dest Path previews, disk space numbers (Payload, Extra Req,
      Dest Free), re-scan change badges, bulk/per-row overrides, and a side-by-side
      Inspector with color-coded diffs, sips image thumbnails, unified text diffs,
      Spotlight capture dates (mdls), and Quick Look.
  6.  Shows a Pre-Merge Summary before running, then transfers files while keeping
      macOS awake (caffeinate). Uses APFS clones (cp -c) or hardlinks in Copy mode,
      chunked temp-file staging (.fm_tmp_* -> os.replace) for files over 16 MB with
      live MB/s, ETA, and mid-file Stop cleanup, cross-volume SHA-256 checks before
      deleting moved sources, and bottom-up empty folder cleanup (skipping system
      roots, standard user folders, and mount points).
  7.  Stores presets, logs, hash indexes, and Undo checkpoints in ~/.dirunify/
      (migrating older data folders automatically). Displaced and deduped items go
      into a size-capped FIFO Undo cache (falling back to OS Trash) for searchable
      batch-wide or selective Undo (including dependent collisions; Cmd+Z / Ctrl+Z).
  8.  Exports scan/run reports to multi-sheet Excel workbooks (.xlsx), CSVs (.csv)
      with settings, skipped-item, and log sections, and timestamped logs (.txt),
      and can run headlessly from the CLI with saved presets and/or path overrides.

Usage:
    - Requires Python 3.11+ standard library only (zero required third-party packages).
    - Optional enhancements:
          pip install tkinterdnd2 send2trash        # Cross-platform drag-and-drop & Trash
          pip install pyobjc-framework-Cocoa         # macOS-only in-process Trash/Aliases
    - Launch the Graphical User Interface (GUI):
          python3 directory_merger.py
    - List saved presets:
          python3 directory_merger.py --list-presets
    - Run headless dry-run or live merge via preset / CLI flags:
          python3 directory_merger.py --preset "MyPreset" --dry-run --export-csv plan.csv
          python3 directory_merger.py --source /path/to/src --dest /path/to/dest --mode copy --run

Author:     Vitalii Starosta
Website:    https://starosta.app
GitHub:     https://github.com/sztaroszta
License:    GNU General Public License v3 (GPLv3)
"""

from __future__ import annotations

import argparse
import atexit
import concurrent.futures
import csv
import ctypes
import difflib
import errno
import fnmatch
import hashlib
import json
import logging
import os
import platform
import plistlib
import re
import shutil
import signal
import sqlite3
import stat
import struct
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import traceback
import unicodedata
import uuid
import zipfile
from datetime import datetime
from logging.handlers import RotatingFileHandler
from xml.sax.saxutils import escape as xml_escape
from tkinter import filedialog, font as tkfont, messagebox, ttk

try:
    import fcntl
except ImportError:
    fcntl = None

# Optional native macOS Foundation bindings for silent in-process Trash & Alias resolution
try:
    from Foundation import NSURL, NSFileManager
    HAS_PYOBJC = True
except ImportError:
    HAS_PYOBJC = False

try:
    import send2trash
    HAS_SEND2TRASH = True
except ImportError:
    HAS_SEND2TRASH = False

# Optional Finder drag-and-drop support; falls back cleanly to pure stdlib tk.Tk if absent.
try:
    from tkinterdnd2 import DND_FILES, TkinterDnD
    HAS_TKINTERDND2 = True
except Exception:
    DND_FILES = None
    TkinterDnD = None
    HAS_TKINTERDND2 = False

# Persistent storage paths (no time-based expiration on history)
LEGACY_APP_DATA_DIRS = (
    os.path.join(os.path.expanduser("~"), ".foldermerge"),
    os.path.join(os.path.expanduser("~"), ".folderforge_merge"),
)
APP_DATA_DIR = os.path.join(os.path.expanduser("~"), ".dirunify")
CACHE_DIR = os.path.join(APP_DATA_DIR, "cache")
HISTORY_FILE = os.path.join(APP_DATA_DIR, "history.json")
CONFIG_FILE = os.path.join(APP_DATA_DIR, "config.json")
HASH_CACHE_DB = os.path.join(APP_DATA_DIR, "hash_cache.db")
LOG_FILE = os.path.join(APP_DATA_DIR, "dirunify.log")

LOCK_FILE = os.path.join(os.path.expanduser("~"), ".dirunify.lock")
MY_PID = os.getpid()
_LOCK_FD = None

# Apple Finder color tag badges & cache for fast in-process xattr decoding
TAG_COLOR_MAP = {
    1: "⚪️",  # Gray
    2: "🟢",  # Green
    3: "🟣",  # Purple
    4: "🔵",  # Blue
    5: "🟡",  # Yellow
    6: "🔴",  # Red
    7: "🟠",  # Orange
    0: "🏷️",  # No Color
}
DEFAULT_COLOR_NAMES = {
    "gray": 1, "grey": 1, "green": 2, "purple": 3,
    "blue": 4, "yellow": 5, "red": 6, "orange": 7,
}
KNOWN_TAG_COLORS: dict[str, int] = {}
_TAG_COLOR_LOCK = threading.Lock()

# Native Darwin libc bindings for zero-subprocess xattr inspection & replication (thread-safe per call)
_GETXATTR = None
_LISTXATTR = None
_SETXATTR = None
if platform.system() == "Darwin":
    try:
        _libc = ctypes.cdll.LoadLibrary("/usr/lib/libc.dylib")
        _GETXATTR = _libc.getxattr
        _GETXATTR.argtypes = [
            ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p,
            ctypes.c_size_t, ctypes.c_uint32, ctypes.c_int,
        ]
        _GETXATTR.restype = ctypes.c_ssize_t

        _LISTXATTR = _libc.listxattr
        _LISTXATTR.argtypes = [
            ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_int,
        ]
        _LISTXATTR.restype = ctypes.c_ssize_t

        _SETXATTR = _libc.setxattr
        _SETXATTR.argtypes = [
            ctypes.c_char_p, ctypes.c_char_p, ctypes.c_void_p,
            ctypes.c_size_t, ctypes.c_uint32, ctypes.c_int,
        ]
        _SETXATTR.restype = ctypes.c_int
    except Exception:
        _GETXATTR = None
        _LISTXATTR = None
        _SETXATTR = None

DEFAULT_CACHE_LIMIT_GB = 4.0
MAX_RECENT_PATHS = 10
QUICK_PREHASH_BYTES = 65536  # 64 KB head + 64 KB tail
ROWS_PER_PAGE = 200
# Stream regular files above 16 MB in 2 MB chunks so intra-file MB/s, ETA, and mid-file Stop stay responsive.
STREAM_PROGRESS_THRESHOLD = 16 * 1024 * 1024
STREAM_COPY_CHUNK_BYTES = 2 * 1024 * 1024


class MergeCancelledError(Exception):
    """Raised when the user requests Stop mid-transfer so partial targets can be rolled back cleanly."""

# macOS Finder and Windows Explorer artifacts ignored during merge & empty-folder cleanup (stored lowercase)
IGNORED_JUNK_FILES = {
    ".ds_store",
    ".appledouble",
    ".lsoverride",
    "thumbs.db",
    "ehthumbs.db",
    "desktop.ini",
}

# Active browser/transfer partial-download suffixes skipped when the Partial-Download Guard is active
PARTIAL_DOWNLOAD_EXTS = {
    ".crdownload",
    ".part",
    ".download",
    ".partial",
    ".tmp",
    ".!qb",
    ".bc!",
}

# Ephemeral / OS provenance xattrs (e.g., Preview "last opened", Safari quarantine,
# macOS Sequoia provenance) excluded from strict metadata equality so viewing,
# downloading, or AirDropping an identical file doesn't flag it as modified.
IGNORED_XATTR_NAMES = {
    "com.apple.lastuseddate#PS",
    "com.apple.macl",
    "com.apple.provenance",
    "com.apple.quarantine",
}

# Filesystems with coarse timestamp resolution (2-second FAT/exFAT steps or SMB drift)
# requiring a 2-second mtime window so identical copied media isn't flagged as modified.
COARSE_MTIME_FS = {
    "msdos",
    "vfat",
    "fat32",
    "fat16",
    "fat12",
    "exfat",
    "smbfs",
    "cifs",
}

# macOS bundle/package directory extensions that Finder presents as single files.
# Walking inside them and renaming internal resources to '(2)' would corrupt the package.
MACOS_PACKAGE_EXTS = {
    ".app",
    ".rtfd",
    ".bundle",
    ".framework",
    ".plugin",
    ".kext",
    ".xpc",
    ".xcodeproj",
    ".xcworkspace",
    ".playground",
    ".fcpbundle",
    ".logicx",
    ".band",
    ".photoslibrary",
    ".photolibrary",
    ".aplibrary",
    ".vmwarevm",
    ".sparsebundle",
    ".sparseimage",
    ".pages",
    ".numbers",
    ".key",
    ".scptd",
    ".pkg",
    ".mpkg",
}

# File extensions where dates, Finder tags, or extended attributes are meaningful
# enough to disqualify an otherwise byte-identical match when strict mode is enabled.
METADATA_SENSITIVE_EXTS = {
    # Photography & Images (EXIF/capture dates, Finder tags, color profiles)
    ".jpg", ".jpeg", ".png", ".heic", ".heif", ".tif", ".tiff",
    ".raw", ".cr2", ".cr3", ".nef", ".arw", ".dng", ".orf", ".raf",
    # Video & Audio (recording timestamps, media tags)
    ".mov", ".mp4", ".m4v", ".avi", ".mkv", ".mts",
    ".wav", ".aiff", ".aif", ".flac", ".m4a", ".mp3",
    # macOS Native Docs & Design Projects (xattrs, Finder tags, creative metadata)
    ".psd", ".ai", ".sketch", ".fig", ".pages", ".numbers", ".key",
    ".rtfd", ".webloc", ".scpt",
}

IMAGE_PREVIEW_EXTS = {
    ".jpg", ".jpeg", ".png", ".heic", ".heif", ".tif", ".tiff",
    ".gif", ".bmp", ".webp", ".raw", ".cr2", ".cr3", ".nef",
    ".arw", ".dng", ".orf", ".raf",
}

TEXT_DIFF_EXTS = {
    ".txt", ".md", ".py", ".js", ".ts", ".jsx", ".tsx", ".json",
    ".csv", ".tsv", ".xml", ".html", ".htm", ".css", ".scss",
    ".yaml", ".yml", ".toml", ".ini", ".conf", ".cfg", ".sh",
    ".zsh", ".bash", ".sql", ".log", ".c", ".cpp", ".h", ".swift",
    ".java", ".rb", ".go", ".rs", ".php", ".env",
}

def cleanup_lock():
    """Releases the exclusive process lock file cleanly upon shutdown or signal."""
    global _LOCK_FD
    if fcntl is None:
        return
    try:
        if os.path.exists(LOCK_FILE):
            with open(LOCK_FILE, "r", encoding="utf-8") as f:
                if f.read().strip() == str(MY_PID):
                    os.unlink(LOCK_FILE)
    except Exception:
        pass
    try:
        if _LOCK_FD is not None:
            fcntl.flock(_LOCK_FD, fcntl.LOCK_UN)
            _LOCK_FD.close()
            _LOCK_FD = None
    except Exception:
        pass


def acquire_process_lock():
    """
    Acquires a non-blocking exclusive lock via fcntl.flock so two instances cannot
    simultaneously write to hash_cache.db, history.json, or cache/.
    """
    global _LOCK_FD
    if fcntl is None:
        return
    try:
        _LOCK_FD = open(LOCK_FILE, "a+", encoding="utf-8")
        fcntl.flock(_LOCK_FD, fcntl.LOCK_EX | fcntl.LOCK_NB)
        _LOCK_FD.seek(0)
        _LOCK_FD.truncate(0)
        _LOCK_FD.write(str(MY_PID))
        _LOCK_FD.flush()
        atexit.register(cleanup_lock)
        signal.signal(signal.SIGTERM, lambda s, f: (cleanup_lock(), sys.exit(0)))
        signal.signal(signal.SIGINT, lambda s, f: (cleanup_lock(), sys.exit(0)))
    except OSError as e:
        if e.errno in (errno.EACCES, errno.EAGAIN):
            try:
                with open(LOCK_FILE, "r", encoding="utf-8") as f:
                    running_pid = f.read().strip() or "unknown"
                print(f"⚠️ DirUnify is already running under PID {running_pid}.", file=sys.stderr)
            except Exception:
                print("⚠️ Another instance of DirUnify is already running.", file=sys.stderr)
            sys.exit(1)
        raise


def make_app_frontmost():
    """Brings the Python GUI process to the front on macOS so dialogs are never hidden."""
    if platform.system() != "Darwin":
        return
    # Prefer in-process Cocoa activation on the main thread so macOS Sequoia never stalls on System Events TCC prompts.
    if threading.current_thread() is threading.main_thread():
        try:
            from AppKit import NSApplication, NSRunningApplication

            NSApplication.sharedApplication().activateIgnoringOtherApps_(True)
            app = NSRunningApplication.currentApplication()
            if app is not None:
                app.activateWithOptions_(1 << 1)
            return
        except Exception:
            pass

    def _run_osascript():
        try:
            script = f'tell application "System Events" to set frontmost of first process whose unix id is {os.getpid()} to true'
            subprocess.run(["/usr/bin/osascript", "-e", script], capture_output=True, text=True, check=False, timeout=2)
        except Exception:
            pass

    if threading.current_thread() is threading.main_thread():
        threading.Thread(target=_run_osascript, daemon=True).start()
    else:
        _run_osascript()


def send_macos_notification(message: str, title: str = "DirUnify"):
    """Sends a native macOS Notification Center alert with sanitized text."""
    if platform.system() != "Darwin":
        return
    escaped_msg = message.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ").replace("\r", "")
    escaped_title = title.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ").replace("\r", "")
    script = f'display notification "{escaped_msg}" with title "{escaped_title}" sound name "Glass"'
    try:
        subprocess.run(["/usr/bin/osascript", "-e", script], capture_output=True, check=False, timeout=2)
    except Exception:
        pass


def get_external_volumes() -> list[str]:
    """Discovers mounted non-system external drives under /Volumes (filtering root st_dev)."""
    volumes: list[str] = []
    if platform.system() != "Darwin" or not os.path.exists("/Volumes"):
        return volumes
    try:
        root_dev = os.stat("/").st_dev
        for item in sorted(os.listdir("/Volumes")):
            if item.startswith("."):
                continue
            v_path = os.path.join("/Volumes", item)
            try:
                if os.path.realpath(v_path) in ("/", "/System/Volumes/Data"):
                    continue
                if item in ("Macintosh HD", "Macintosh HD - Data"):
                    continue
                st = os.stat(v_path)
                if st.st_dev == root_dev:
                    continue
                if os.path.isdir(v_path):
                    volumes.append(v_path)
            except OSError:
                continue
    except Exception:
        pass
    return volumes

def is_macos_dark_mode() -> bool:
    """
    Detects whether OS Dark Mode is currently enabled on macOS or Windows.

    Returns:
        bool: True if Dark Mode is active on macOS or Windows, False otherwise.
    """
    system_name = platform.system()
    if system_name == "Darwin":
        try:
            cmd = ["defaults", "read", "-g", "AppleInterfaceStyle"]
            out = subprocess.check_output(cmd, stderr=subprocess.DEVNULL, timeout=2)
            return "Dark" in out.decode("utf-8")
        except Exception:
            return False
    if system_name == "Windows":
        try:
            import winreg
            key_path = r"Software\Microsoft\Windows\CurrentVersion\Themes\Personalize"
            with winreg.OpenKey(winreg.HKEY_CURRENT_USER, key_path) as key:
                apps_use_light, _ = winreg.QueryValueEx(key, "AppsUseLightTheme")
                return apps_use_light == 0
        except Exception:
            return False
    return False


UI_FONT = (
    ".AppleSystemUIFont"
    if platform.system() == "Darwin"
    else ("Segoe UI" if platform.system() == "Windows" else "TkDefaultFont")
)
MONO_FONT = (
    "Menlo"
    if platform.system() == "Darwin"
    else ("Consolas" if platform.system() == "Windows" else "TkFixedFont")
)


UI_ZOOM_LEVELS = (75, 80, 90, 95, 100, 105, 110, 120, 130, 140, 150)


def build_font_palette(root=None, zoom_pct: int = 100) -> dict:
    """
    Creates or updates a cross-platform semantic font palette derived from Tk's native
    TkDefaultFont and TkFixedFont so macOS (San Francisco / Menlo), Windows (Segoe UI /
    Consolas), and Linux render a unified visual hierarchy across tk, ttk, and menus.
    """
    is_mac = platform.system() == "Darwin"
    # On macOS Aqua, Tcl/Tk 9 can initialize tk scaling above 1.0 (e.g. ~1.33 on Retina
    # displays), inflating point fonts relative to fixed-pixel panels and column widths.
    # Resetting tk scaling to 1.0 and using negative pixel sizes keeps Cocoa point sizing 1:1.
    if is_mac and root is not None:
        try:
            if float(root.tk.call("tk", "scaling")) > 1.05:
                root.tk.call("tk", "scaling", 1.0)
        except Exception:
            pass

    # Clamp UI zoom scale between 75% and 150% and enforce a 7px minimum readability floor
    scale = max(0.75, min(1.5, float(zoom_pct) / 100.0))

    sizes = {
        "app_title": 12,
        "dialog_title": 11,
        "heading": 10,
        "cta": 10,
        "body": 10,
        "body_bold": 10,
        "control": 9,
        "control_bold": 9,
        "section": 9 if is_mac else 8,
        "caption": 9 if is_mac else 8,
        "caption_italic": 9 if is_mac else 8,
        "mono": 9,
        "mono_bold": 9,
        "log": 9,
    }

    try:
        base_ui = tkfont.Font(name="TkDefaultFont", exists=True, root=root)
        base_mono = tkfont.Font(name="TkFixedFont", exists=True, root=root)
        ui_family = base_ui.actual("family") or UI_FONT
        if ui_family.startswith(".") and ui_family != ".AppleSystemUIFont":
            ui_family = UI_FONT
        # On macOS, TkFixedFont resolves to Monaco (no native Bold face) or internal dot-prefixed
        # SF Mono names that CoreText can fall back to Times-Roman; Menlo provides native Regular + Bold.
        raw_mono = base_mono.actual("family") or MONO_FONT
        mono_family = MONO_FONT if (is_mac or raw_mono.startswith(".")) else raw_mono

        # Apply accessibility scaling only when system font clearly exceeds OS baseline
        if is_mac:
            sys_sz = abs(base_ui.actual("size") or 13)
            scale_bump = min(2, max(0, sys_sz - 15))
        else:
            scale_bump = max(0, (base_ui.actual("size") or 10) - 10)
        if scale_bump:
            sizes = {k: v + scale_bump for k, v in sizes.items()}
        sizes = {k: max(7, int(round(v * scale))) for k, v in sizes.items()}
    except Exception:
        sizes = {k: max(7, int(round(v * scale))) for k, v in sizes.items()}

        def _fb(val: int) -> int:
            return -val if is_mac else val

        return {
            "app_title": (UI_FONT, _fb(sizes["app_title"]), "bold"),
            "dialog_title": (UI_FONT, _fb(sizes["dialog_title"]), "bold"),
            "heading": (UI_FONT, _fb(sizes["heading"]), "bold"),
            "cta": (UI_FONT, _fb(sizes["cta"]), "bold"),
            "body": (UI_FONT, _fb(sizes["body"])),
            "body_bold": (UI_FONT, _fb(sizes["body_bold"]), "bold"),
            "control": (UI_FONT, _fb(sizes["control"])),
            "control_bold": (UI_FONT, _fb(sizes["control_bold"]), "bold"),
            "section": (UI_FONT, _fb(sizes["section"]), "bold"),
            "caption": (UI_FONT, _fb(sizes["caption"])),
            "caption_italic": (UI_FONT, _fb(sizes["caption_italic"]), "italic"),
            "mono": (MONO_FONT, _fb(sizes["mono"])),
            "mono_bold": (MONO_FONT, _fb(sizes["mono_bold"]), "bold"),
            "log": (MONO_FONT, _fb(sizes["log"])),
        }

    # Negative sizes on macOS specify exact Cocoa logical pixels (CoreText still renders at 2x Retina)
    specs = {
        "app_title": (ui_family, -sizes["app_title"] if is_mac else sizes["app_title"], "bold", "roman"),
        "dialog_title": (ui_family, -sizes["dialog_title"] if is_mac else sizes["dialog_title"], "bold", "roman"),
        "heading": (ui_family, -sizes["heading"] if is_mac else sizes["heading"], "bold", "roman"),
        "cta": (ui_family, -sizes["cta"] if is_mac else sizes["cta"], "bold", "roman"),
        "body": (ui_family, -sizes["body"] if is_mac else sizes["body"], "normal", "roman"),
        "body_bold": (ui_family, -sizes["body_bold"] if is_mac else sizes["body_bold"], "bold", "roman"),
        "control": (ui_family, -sizes["control"] if is_mac else sizes["control"], "normal", "roman"),
        "control_bold": (ui_family, -sizes["control_bold"] if is_mac else sizes["control_bold"], "bold", "roman"),
        "section": (ui_family, -sizes["section"] if is_mac else sizes["section"], "bold", "roman"),
        "caption": (ui_family, -sizes["caption"] if is_mac else sizes["caption"], "normal", "roman"),
        "caption_italic": (ui_family, -sizes["caption_italic"] if is_mac else sizes["caption_italic"], "normal", "italic"),
        "mono": (mono_family, -sizes["mono"] if is_mac else sizes["mono"], "normal", "roman"),
        "mono_bold": (mono_family, -sizes["mono_bold"] if is_mac else sizes["mono_bold"], "bold", "roman"),
        "log": (mono_family, -sizes["log"] if is_mac else sizes["log"], "normal", "roman"),
    }

    try:
        existing_names = set(tkfont.names(root=root))
        palette: dict = {}
        for key, (fam, sz, wt, sl) in specs.items():
            fname = f"FM_{key}"
            if fname in existing_names:
                f_obj = tkfont.Font(name=fname, exists=True, root=root)
                f_obj.configure(family=fam, size=sz, weight=wt, slant=sl)
            else:
                f_obj = tkfont.Font(root=root, name=fname, family=fam, size=sz, weight=wt, slant=sl)
            palette[key] = f_obj
        return palette
    except Exception:
        return {
            key: (fam, sz, wt) if sl == "roman" else (fam, sz, sl)
            for key, (fam, sz, wt, sl) in specs.items()
        }


def get_theme_palette(dark_mode: bool) -> dict:
    """
    Returns a high-contrast color palette for Dark or Light mode.

    Args:
        dark_mode (bool): Flag indicating whether Dark Mode color scheme should be used.

    Returns:
        dict: Dictionary mapping UI element identifiers to hex color codes.
    """
    if dark_mode:
        return {
            "bg": "#14151B",
            "card_bg": "#1B1D26",
            "subcard_bg": "#222531",
            "header_bg": "#282C3B",
            "row_bg": "#181A22",
            "row_alt_bg": "#1E212B",
            "row_select_bg": "#25314B",
            "fg": "#F3F4F6",
            "fg_muted": "#9AA3B5",
            "entry_bg": "#12131A",
            "entry_fg": "#F9FAFB",
            "log_bg": "#111218",
            "log_fg": "#C2CBD9",
            "insert_bg": "#FFFFFF",
            "btn_bg": "#2A2E3D",
            "btn_fg": "#F3F4F6",
            "btn_hover": "#363B4F",
            "btn_disabled_bg": "#232735",
            "btn_disabled_fg": "#737B91",
            "btn_accent_bg": "#3B82F6",
            "btn_accent_hover": "#2563EB",
            "accent_subtle": "#1E3A5F",
            "warn_subtle": "#332611",
            "stop_bg": "#DC2626",
            "stop_fg": "#FFFFFF",
            "stop_hover": "#B91C1C",
            "clear_btn_bg": "#2E1B20",
            "clear_btn_fg": "#FCA5A5",
            "clear_btn_hover": "#3D2229",
            "clear_btn_border": "#991B1B",
            "border": "#33384A",
            "disabled_border": "#303648",
            "prev_batch_fg": "#60A5FA",
            "success_fg": "#34D399",
            "warn_fg": "#FBBF24",
            "error_fg": "#F87171",
            "override_fg": "#C084FC",
            "grp_source_bg": "#2563EB",
            "grp_source_hover": "#1D4ED8",
            "grp_source_fg": "#60A5FA",
            "src_card_bg": "#1C2333",
            "src_card_border": "#2D3D5E",
            "grp_dest_fg": "#34D399",
            "dst_card_bg": "#192624",
            "dst_card_border": "#274A42",
            "grp_mode_bg": "#0F766E",
            "grp_mode_hover": "#115E59",
            "grp_mode_fg": "#2DD4BF",
            "mode_move_card_bg": "#272118",
            "mode_move_card_border": "#574123",
            "mode_move_fg": "#FBBF24",
            "mode_move_active_bg": "#D97706",
            "mode_copy_card_bg": "#192529",
            "mode_copy_card_border": "#26494E",
            "mode_copy_fg": "#2DD4BF",
            "mode_copy_active_bg": "#0F766E",
            "grp_nav_bg": "#475569",
            "grp_nav_hover": "#334155",
            "grp_nav_fg": "#94A3B8",
            "grp_struct_bg": "#7C3AED",
            "grp_struct_hover": "#6D28D9",
            "grp_struct_fg": "#A78BFA",
            "grp_verify_bg": "#0369A1",
            "grp_verify_hover": "#075985",
            "grp_verify_fg": "#38BDF8",
            "grp_cache_fg": "#F59E0B",
        }
    else:
        return {
            "bg": "#EEF1F5",
            "card_bg": "#FFFFFF",
            "subcard_bg": "#F7F9FC",
            "header_bg": "#E8EDF3",
            "row_bg": "#FFFFFF",
            "row_alt_bg": "#F8FAFD",
            "row_select_bg": "#DBEAFE",
            "fg": "#111827",
            "fg_muted": "#5B6475",
            "entry_bg": "#FFFFFF",
            "entry_fg": "#111827",
            "log_bg": "#F8FAFC",
            "log_fg": "#374151",
            "insert_bg": "#111827",
            "btn_bg": "#F3F5F8",
            "btn_fg": "#111827",
            "btn_hover": "#E2E7EE",
            "btn_disabled_bg": "#EAECEF",
            "btn_disabled_fg": "#94A3B8",
            "btn_accent_bg": "#2563EB",
            "btn_accent_hover": "#1D4ED8",
            "accent_subtle": "#EFF6FF",
            "warn_subtle": "#FFFBEB",
            "stop_bg": "#DC2626",
            "stop_fg": "#FFFFFF",
            "stop_hover": "#B91C1C",
            "clear_btn_bg": "#FEF2F2",
            "clear_btn_fg": "#DC2626",
            "clear_btn_hover": "#FEE2E2",
            "clear_btn_border": "#FCA5A5",
            "border": "#CBD5E1",
            "disabled_border": "#CBD5E1",
            "prev_batch_fg": "#2563EB",
            "success_fg": "#059669",
            "warn_fg": "#D97706",
            "error_fg": "#DC2626",
            "override_fg": "#7C3AED",
            "grp_source_bg": "#2563EB",
            "grp_source_hover": "#1D4ED8",
            "grp_source_fg": "#2563EB",
            "src_card_bg": "#F2F6FF",
            "src_card_border": "#BFDBFE",
            "grp_dest_fg": "#059669",
            "dst_card_bg": "#F0FAF5",
            "dst_card_border": "#A7F3D0",
            "grp_mode_bg": "#0F766E",
            "grp_mode_hover": "#115E59",
            "grp_mode_fg": "#0F766E",
            "mode_move_card_bg": "#FFF9EE",
            "mode_move_card_border": "#FCD34D",
            "mode_move_fg": "#B45309",
            "mode_move_active_bg": "#D97706",
            "mode_copy_card_bg": "#EFF9F9",
            "mode_copy_card_border": "#99F6E4",
            "mode_copy_fg": "#0F766E",
            "mode_copy_active_bg": "#0F766E",
            "grp_nav_bg": "#475569",
            "grp_nav_hover": "#334155",
            "grp_nav_fg": "#475569",
            "grp_struct_bg": "#6D28D9",
            "grp_struct_hover": "#5B21B6",
            "grp_struct_fg": "#6D28D9",
            "grp_verify_bg": "#0369A1",
            "grp_verify_hover": "#075985",
            "grp_verify_fg": "#0369A1",
            "grp_cache_fg": "#D97706",
        }


def open_in_system_file_manager(path: str, reveal_item: bool = False):
    """
    Reveals a directory (or highlights a specific file/package) in the OS file explorer.

    Args:
        path (str): Directory or file path to open/reveal.
        reveal_item (bool): If True, highlights the item inside its parent folder when supported.
    """
    if not path or not os.path.lexists(path):
        return
    system_name = platform.system()
    try:
        if system_name == "Darwin":
            cmd = ["open", "-R", path] if reveal_item else ["open", path]
            subprocess.Popen(cmd)
        elif system_name == "Windows":
            if reveal_item and os.path.isfile(path):
                subprocess.Popen(["explorer", "/select,", os.path.normpath(path)])
            else:
                os.startfile(path if os.path.isdir(path) else os.path.dirname(path))
        else:
            target = os.path.dirname(path) if (reveal_item and os.path.isfile(path)) else path
            subprocess.Popen(["xdg-open", target])
    except Exception as e:
        print(f"[Error] Failed to open folder: {e}")


def ask_multiple_directories(
    parent=None,
    title: str = "Select Folder(s)",
    initial_dir: str | None = None,
) -> list[str]:
    """
    Opens a folder browser supporting native multi-folder selection on macOS
    (Cmd+Click / Shift+Click via Apple JXA chooseFolder) while falling back cleanly
    to tkinter's askdirectory on Windows/Linux or if osascript is unavailable.
    """
    ToolTip.hide_active()
    # Flush Cocoa window removal before synchronous osascript/filedialog blocks the main loop.
    if parent is not None:
        try:
            parent.update_idletasks()
        except Exception:
            pass
    if platform.system() == "Darwin":
        init_clause = ""
        if initial_dir and os.path.isdir(initial_dir):
            init_clause = f"opts.defaultLocation = Path({json.dumps(os.path.abspath(initial_dir))});"
        jxa = (
            "var app = Application.currentApplication();"
            "app.includeStandardAdditions = true;"
            "app.activate();"
            f"var opts = {{withPrompt: {json.dumps(title)}, multipleSelectionsAllowed: true}};"
            f"{init_clause}"
            "try {"
            "  var res = app.chooseFolder(opts);"
            "  var arr = Array.isArray(res) ? res : [res];"
            "  JSON.stringify(arr.map(function(p) { return p.toString(); }));"
            "} catch (e) {"
            "  if (e.errorNumber === -128) { '[]'; } else { throw e; }"
            "}"
        )
        try:
            proc = subprocess.run(
                ["/usr/bin/osascript", "-l", "JavaScript", "-e", jxa],
                capture_output=True,
                text=True,
                check=False,
            )
            make_app_frontmost()
            if proc.returncode == 0:
                parsed = json.loads(proc.stdout.strip() or "[]")
                if isinstance(parsed, list):
                    return [p for p in parsed if isinstance(p, str) and p]
        except Exception:
            make_app_frontmost()

    kw = {"title": title}
    if parent is not None:
        kw["parent"] = parent
    if initial_dir and os.path.isdir(initial_dir):
        kw["initialdir"] = initial_dir
    chosen = filedialog.askdirectory(**kw)
    return [chosen] if chosen else []


def ask_multiple_files(
    parent=None,
    title: str = "Select File(s)",
    initial_dir: str | None = None,
) -> list[str]:
    """
    Opens a file browser supporting native multi-file selection on macOS
    (Cmd+Click / Shift+Click via Apple JXA chooseFile, plus package selection)
    while falling back cleanly to tkinter's askopenfilenames on Windows/Linux.
    """
    ToolTip.hide_active()
    # Flush Cocoa window removal before synchronous osascript/filedialog blocks the main loop.
    if parent is not None:
        try:
            parent.update_idletasks()
        except Exception:
            pass
    if platform.system() == "Darwin":
        init_clause = ""
        if initial_dir and os.path.isdir(initial_dir):
            init_clause = f"opts.defaultLocation = Path({json.dumps(os.path.abspath(initial_dir))});"
        jxa = (
            "var app = Application.currentApplication();"
            "app.includeStandardAdditions = true;"
            "app.activate();"
            f"var opts = {{withPrompt: {json.dumps(title)}, multipleSelectionsAllowed: true}};"
            f"{init_clause}"
            "try {"
            "  var res = app.chooseFile(opts);"
            "  var arr = Array.isArray(res) ? res : [res];"
            "  JSON.stringify(arr.map(function(p) { return p.toString(); }));"
            "} catch (e) {"
            "  if (e.errorNumber === -128) { '[]'; } else { throw e; }"
            "}"
        )
        try:
            proc = subprocess.run(
                ["/usr/bin/osascript", "-l", "JavaScript", "-e", jxa],
                capture_output=True,
                text=True,
                check=False,
            )
            make_app_frontmost()
            if proc.returncode == 0:
                parsed = json.loads(proc.stdout.strip() or "[]")
                if isinstance(parsed, list):
                    return [p for p in parsed if isinstance(p, str) and p]
        except Exception:
            make_app_frontmost()

    kw = {"title": title}
    if parent is not None:
        kw["parent"] = parent
    if initial_dir and os.path.isdir(initial_dir):
        kw["initialdir"] = initial_dir
    chosen = filedialog.askopenfilenames(**kw)
    return [p for p in chosen if p] if chosen else []


def reveal_paths_in_finder(paths: list[str], open_dirs_directly: bool = True):
    """
    Reveals multiple paths in a single Finder window organized with tabs (Cmd+T),
    falling back to open_in_system_file_manager on non-macOS or AppleScript failure.
    """
    valid_paths = list(dict.fromkeys(os.path.abspath(p) for p in paths if p and os.path.lexists(p)))
    if not valid_paths:
        return
    if platform.system() != "Darwin":
        open_in_system_file_manager(valid_paths[0], reveal_item=os.path.isfile(valid_paths[0]))
        return

    folder_groups: dict[str, list[str]] = {}
    for p in valid_paths:
        if open_dirs_directly and os.path.isdir(p):
            folder_groups.setdefault(p, [])
        else:
            folder_groups.setdefault(os.path.dirname(p), []).append(p)

    folders = list(folder_groups.keys())[:10]
    first_dir = folders[0].replace("\\", "\\\\").replace('"', '\\"')
    first_files = folder_groups[folders[0]]

    as_lines = [
        'tell application "Finder"',
        "    activate",
        "    set targetWin to make new Finder window",
        f'    set target of targetWin to (POSIX file "{first_dir}")',
    ]
    if first_files:
        first_aliases = ", ".join(
            f'(POSIX file "{f.replace(chr(92), chr(92) * 2).replace(chr(34), chr(92) + chr(34))}") as alias'
            for f in first_files
        )
        as_lines.extend(["    try", f"        select {{{first_aliases}}}", "    end try"])

    for folder in folders[1:]:
        folder_esc = folder.replace("\\", "\\\\").replace('"', '\\"')
        files = folder_groups[folder]
        as_lines.extend([
            "end tell",
            'tell application "System Events"',
            '    tell process "Finder"',
            '        keystroke "t" using command down',
            "    end tell",
            "end tell",
            "delay 0.15",
            'tell application "Finder"',
            f'    set target of front Finder window to (POSIX file "{folder_esc}")',
        ])
        if files:
            aliases = ", ".join(
                f'(POSIX file "{f.replace(chr(92), chr(92) * 2).replace(chr(34), chr(92) + chr(34))}") as alias'
                for f in files
            )
            as_lines.extend(["    try", f"        select {{{aliases}}}", "    end try"])

    as_lines.append("end tell")
    try:
        proc = subprocess.run(["/usr/bin/osascript", "-e", "\n".join(as_lines)], capture_output=True, text=True, timeout=6)
        if proc.returncode != 0:
            open_in_system_file_manager(valid_paths[0], reveal_item=not os.path.isdir(valid_paths[0]))
    except Exception:
        open_in_system_file_manager(valid_paths[0], reveal_item=not os.path.isdir(valid_paths[0]))


def open_quick_look(path: str):
    """
    Previews a file or bundle using macOS Quick Look (qlmanage -p), falling back to
    native file open on Windows/Linux.

    Args:
        path (str): Path to preview.
    """
    if not path or not os.path.lexists(path):
        return
    system_name = platform.system()
    try:
        if system_name == "Darwin":
            subprocess.Popen(
                ["qlmanage", "-p", path],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
            )
        elif system_name == "Windows":
            os.startfile(path)
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception as e:
        print(f"[Error] Failed to Quick Look path: {e}")


class MacSleepInhibitor:
    """
    Holds a macOS IOKit idle & disk sleep assertion (/usr/bin/caffeinate -i -m -w <pid>)
    while scans or merges run so long external-drive transfers do not stall on sleep.
    The -w <pid> flag ensures caffeinate exits automatically if Python terminates abruptly.
    """

    def __init__(self):
        self.proc = None

    def __enter__(self):
        if platform.system() == "Darwin" and os.path.exists("/usr/bin/caffeinate"):
            try:
                self.proc = subprocess.Popen(
                    ["/usr/bin/caffeinate", "-i", "-m", "-w", str(os.getpid())],
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                )
            except Exception:
                self.proc = None
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        if self.proc is not None:
            try:
                self.proc.terminate()
                self.proc.wait(timeout=2)
            except Exception:
                try:
                    self.proc.kill()
                except Exception:
                    pass
            self.proc = None


def move_to_os_trash(path: str) -> tuple[bool, str]:
    """
    Moves an item to the OS Trash/Recycle Bin. On macOS, tries in-process PyObjC
    NSFileManager first (silent and subprocess-free), then send2trash, then JXA osascript.
    """
    if not os.path.lexists(path):
        return True, "Path already absent"
    abs_path = os.path.abspath(path)
    system_name = platform.system()
    try:
        if system_name == "Darwin":
            if HAS_PYOBJC:
                try:
                    url = NSURL.fileURLWithPath_(abs_path)
                    ok, _, err = NSFileManager.defaultManager().trashItemAtURL_resultingItemURL_error_(url, None, None)
                    if ok and not os.path.lexists(abs_path):
                        return True, "Moved to macOS Trash (PyObjC)"
                except Exception:
                    pass
            if HAS_SEND2TRASH:
                try:
                    send2trash.send2trash(abs_path)
                    if not os.path.lexists(abs_path):
                        return True, "Moved to macOS Trash (send2trash)"
                except Exception:
                    pass
            jxa = (
                "ObjC.import('Foundation');"
                "function run(argv) {"
                "  var ok = $.NSFileManager.defaultManager.trashItemAtURLResultingItemURLError("
                "    $.NSURL.fileURLWithPath(argv[0]), null, null"
                "  );"
                "  if (!ok) throw new Error('NSFileManager refused to trash item');"
                "  return 'OK';"
                "}"
            )
            res = subprocess.run(
                ["/usr/bin/osascript", "-l", "JavaScript", "-e", jxa, abs_path],
                capture_output=True,
                text=True,
                timeout=30,
            )
            if res.returncode == 0 and not os.path.lexists(abs_path):
                return True, "Moved to macOS Trash"
            err = (res.stderr or res.stdout or "").strip() or f"exit code {res.returncode}"
            return False, f"macOS Trash failed ({err})"

        if system_name == "Windows":
            import ctypes as _ct
            from ctypes import wintypes

            class SHFILEOPSTRUCTW(_ct.Structure):
                _fields_ = [
                    ("hwnd", wintypes.HWND),
                    ("wFunc", _ct.c_uint),
                    ("pFrom", wintypes.LPCWSTR),
                    ("pTo", wintypes.LPCWSTR),
                    ("fFlags", _ct.c_uint16),
                    ("fAnyOperationsAborted", wintypes.BOOL),
                    ("hNameMappings", _ct.c_void_p),
                    ("lpszProgressTitle", wintypes.LPCWSTR),
                ]

            op = SHFILEOPSTRUCTW()
            op.wFunc = 3
            op.pFrom = abs_path + "\0\0"
            op.fFlags = 0x0040 | 0x0010 | 0x0004
            rc = _ct.windll.shell32.SHFileOperationW(_ct.byref(op))
            if rc == 0 and not op.fAnyOperationsAborted and not os.path.lexists(abs_path):
                return True, "Moved to Windows Recycle Bin"
            return False, f"Recycle Bin failed (code {rc})"

        for cmd in (["gio", "trash", abs_path], ["trash-put", abs_path]):
            if shutil.which(cmd[0]):
                res = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
                if res.returncode == 0 and not os.path.lexists(abs_path):
                    return True, f"Moved to Trash via {cmd[0]}"
        return False, "No desktop Trash CLI (gio / trash-put) found"
    except Exception as e:
        return False, f"Trash exception ({e})"


def format_bytes(num_bytes: int) -> str:
    """
    Formats a byte count into a clean human-readable KB/MB/GB string.

    Args:
        num_bytes (int): Size in bytes.

    Returns:
        str: Formatted size string.
    """
    if 0 < num_bytes < 1024 * 100:
        return f"{num_bytes / 1024:.1f} KB"
    if num_bytes < 1024 * 1024 * 1024:
        return f"{num_bytes / (1024 * 1024):.1f} MB"
    return f"{num_bytes / (1024 * 1024 * 1024):.2f} GB"


def format_eta(seconds: float) -> str:
    """Formats remaining seconds into MM:SS or HH:MM:SS for progress displays."""
    if seconds < 0 or seconds > 86400 * 7:
        return "--:--"
    sec = int(round(seconds))
    hrs, rem = divmod(sec, 3600)
    mins, secs = divmod(rem, 60)
    if hrs > 0:
        return f"{hrs:02d}:{mins:02d}:{secs:02d}"
    return f"{mins:02d}:{secs:02d}"


def format_timestamp_str(ts: float | None) -> str:
    """Formats a POSIX timestamp into a readable YYYY-MM-DD HH:MM:SS string."""
    if ts is None:
        return "N/A"
    try:
        return datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")
    except Exception:
        return "N/A"


def format_time_delta(ts_a: float, ts_b: float) -> str:
    """Returns a concise human-readable difference between two POSIX timestamps."""
    diff = abs(ts_a - ts_b)
    if diff <= 1.0:
        return "Match"
    if diff < 60:
        return f"{diff:.0f}s"
    if diff < 3600:
        return f"{diff / 60:.0f}m"
    if diff < 86400:
        return f"{diff / 3600:.1f}h"
    return f"{diff / 86400:.1f}d"


_XML_INVALID_CHARS_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f\ud800-\udfff\ufffe\uffff]")


def write_xlsx_workbook(
    out_path: str,
    sheet_title: str,
    headers: list[str],
    rows_data: list[list],
    numeric_cols: set[int] | None = None,
    extra_sheets: list[tuple[str, list[str], list[list], set[int]]] | None = None,
):
    """
    Writes a standalone OpenXML (.xlsx) workbook using Python's built-in zipfile module
    (zero third-party dependencies) supporting multiple worksheets with styled frozen
    header rows, auto-filters, and auto-sized column widths.
    """

    def _col_letter(col_idx: int) -> str:
        letters = []
        while col_idx > 0:
            col_idx, rem = divmod(col_idx - 1, 26)
            letters.append(chr(65 + rem))
        return "".join(reversed(letters))

    def _clean_xml_text(val) -> str:
        return xml_escape(_XML_INVALID_CHARS_RE.sub("", str(val))[:32767])

    def _build_sheet_xml(
        s_headers: list[str],
        s_rows: list[list],
        s_num_cols: set[int],
        is_first: bool = False,
    ) -> str:
        num_cols = max(len(s_headers), 1)
        max_row = len(s_rows) + 1
        last_col = _col_letter(num_cols)

        col_widths = [len(str(h)) + 4 for h in s_headers]
        for row in s_rows:
            for c_i, val in enumerate(row[:num_cols]):
                col_widths[c_i] = max(col_widths[c_i], min(len(str(val)) + 3, 68))
        cols_xml = "".join(
            f'<col min="{i + 1}" max="{i + 1}" width="{max(10, min(w, 68))}" customWidth="1"/>'
            for i, w in enumerate(col_widths)
        )

        sheet_rows_xml: list[str] = []
        hdr_cells = []
        for c_i, h_val in enumerate(s_headers, start=1):
            ref = f"{_col_letter(c_i)}1"
            hdr_cells.append(
                f'<c r="{ref}" t="inlineStr" s="1"><is><t xml:space="preserve">{_clean_xml_text(h_val)}</t></is></c>'
            )
        sheet_rows_xml.append(f'<row r="1" ht="20" customHeight="1">{"".join(hdr_cells)}</row>')

        for r_i, row in enumerate(s_rows, start=2):
            r_cells = []
            for c_i in range(1, num_cols + 1):
                val = row[c_i - 1] if (c_i - 1) < len(row) else ""
                ref = f"{_col_letter(c_i)}{r_i}"
                if (
                    (c_i - 1) in s_num_cols
                    and isinstance(val, (int, float))
                    and not isinstance(val, bool)
                    and val == val
                    and abs(val) != float("inf")
                ):
                    r_cells.append(f'<c r="{ref}" s="2"><v>{val}</v></c>')
                else:
                    r_cells.append(
                        f'<c r="{ref}" t="inlineStr"><is><t xml:space="preserve">{_clean_xml_text(val)}</t></is></c>'
                    )
            sheet_rows_xml.append(f'<row r="{r_i}">{"".join(r_cells)}</row>')

        tab_sel_attr = ' tabSelected="1"' if is_first else ""
        return (
            '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
            '<worksheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
            f'<dimension ref="A1:{last_col}{max_row}"/>'
            f'<sheetViews><sheetView{tab_sel_attr} workbookViewId="0">'
            '<pane ySplit="1" topLeftCell="A2" activePane="bottomLeft" state="frozen"/>'
            '<selection pane="bottomLeft" activeCell="A2" sqref="A2"/>'
            "</sheetView></sheetViews>"
            '<sheetFormatPr defaultRowHeight="15"/>'
            f"<cols>{cols_xml}</cols>"
            f"<sheetData>{''.join(sheet_rows_xml)}</sheetData>"
            f'<autoFilter ref="A1:{last_col}{max_row}"/>'
            "</worksheet>"
        )

    raw_sheets = [(sheet_title, headers, rows_data, numeric_cols or set())] + list(extra_sheets or [])
    used_titles: set[str] = set()
    sheet_specs: list[tuple[int, str, str]] = []
    for idx, (s_title, s_hdr, s_rows, s_nums) in enumerate(raw_sheets, start=1):
        base_t = re.sub(r'[:\\/?*\[\]]+', "_", s_title).strip()[:31] or f"Sheet{idx}"
        safe_t = base_t
        if safe_t.lower() in used_titles:
            sfx = f"_{idx}"
            safe_t = f"{base_t[: 31 - len(sfx)]}{sfx}"
        used_titles.add(safe_t.lower())
        sheet_specs.append((idx, safe_t, _build_sheet_xml(s_hdr, s_rows, s_nums, is_first=(idx == 1))))

    sheet_overrides_xml = "".join(
        f'<Override PartName="/xl/worksheets/sheet{idx}.xml" '
        'ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.worksheet+xml"/>'
        for idx, _, _ in sheet_specs
    )
    content_types_xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">'
        '<Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>'
        '<Default Extension="xml" ContentType="application/xml"/>'
        '<Override PartName="/xl/workbook.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet.main+xml"/>'
        f"{sheet_overrides_xml}"
        '<Override PartName="/xl/styles.xml" ContentType="application/vnd.openxmlformats-officedocument.spreadsheetml.styles+xml"/>'
        "</Types>"
    )
    rels_xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="xl/workbook.xml"/>'
        "</Relationships>"
    )
    sheet_rels_xml = "".join(
        f'<Relationship Id="rId{idx}" '
        'Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/worksheet" '
        f'Target="worksheets/sheet{idx}.xml"/>'
        for idx, _, _ in sheet_specs
    )
    styles_rid = f"rId{len(sheet_specs) + 1}"
    wb_rels_xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">'
        f"{sheet_rels_xml}"
        f'<Relationship Id="{styles_rid}" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/styles" Target="styles.xml"/>'
        "</Relationships>"
    )
    sheets_decl_xml = "".join(
        f'<sheet name="{_clean_xml_text(s_name)}" sheetId="{idx}" r:id="rId{idx}"/>'
        for idx, s_name, _ in sheet_specs
    )
    workbook_xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<workbook xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main" '
        'xmlns:r="http://schemas.openxmlformats.org/officeDocument/2006/relationships">'
        '<bookViews><workbookView xWindow="0" yWindow="0" windowWidth="24000" windowHeight="14000"/></bookViews>'
        f"<sheets>{sheets_decl_xml}</sheets>"
        "</workbook>"
    )
    # Excel requires fills 0 (none) and 1 (gray125) before custom solid header fills at index 2.
    styles_xml = (
        '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
        '<styleSheet xmlns="http://schemas.openxmlformats.org/spreadsheetml/2006/main">'
        '<fonts count="2">'
        '<font><sz val="11"/><name val="Calibri"/></font>'
        '<font><b/><sz val="11"/><color rgb="FF111827"/><name val="Calibri"/></font>'
        "</fonts>"
        '<fills count="3">'
        '<fill><patternFill patternType="none"/></fill>'
        '<fill><patternFill patternType="gray125"/></fill>'
        '<fill><patternFill patternType="solid"><fgColor rgb="FFE8EDF3"/><bgColor indexed="64"/></patternFill></fill>'
        "</fills>"
        '<borders count="2">'
        "<border><left/><right/><top/><bottom/><diagonal/></border>"
        '<border><left/><right/><top/><bottom style="thin"><color rgb="FFCBD5E1"/></bottom><diagonal/></border>'
        "</borders>"
        '<cellStyleXfs count="1"><xf numFmtId="0" fontId="0" fillId="0" borderId="0"/></cellStyleXfs>'
        '<cellXfs count="3">'
        '<xf numFmtId="0" fontId="0" fillId="0" borderId="0" xfId="0"/>'
        '<xf numFmtId="0" fontId="1" fillId="2" borderId="1" xfId="0" applyFont="1" applyFill="1" applyBorder="1"/>'
        '<xf numFmtId="3" fontId="0" fillId="0" borderId="0" xfId="0" applyNumberFormat="1"/>'
        "</cellXfs>"
        '<cellStyles count="1"><cellStyle name="Normal" xfId="0" builtinId="0"/></cellStyles>'
        "</styleSheet>"
    )

    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        zf.writestr("[Content_Types].xml", content_types_xml)
        zf.writestr("_rels/.rels", rels_xml)
        zf.writestr("xl/_rels/workbook.xml.rels", wb_rels_xml)
        zf.writestr("xl/workbook.xml", workbook_xml)
        zf.writestr("xl/styles.xml", styles_xml)
        for idx, _, s_xml in sheet_specs:
            zf.writestr(f"xl/worksheets/sheet{idx}.xml", s_xml)


def resolve_global_dedup_root(dest_root: str, levels_above: int) -> tuple[str, int, str | None]:
    """
    Climbs up to `levels_above` parent directory levels above `dest_root` for Global
    Duplicate Detection while enforcing volume-boundary and protected system-root stops
    so searches never cross into /Volumes, /Users, or unrelated mounted filesystems.

    Returns:
        tuple[str, int, str | None]: (resolved_root_path, actual_levels_climbed, clamp_note_or_None).
    """
    if not dest_root:
        return dest_root, 0, None
    abs_dest = os.path.abspath(os.path.expanduser(dest_root))
    if levels_above <= 0:
        return abs_dest, 0, None

    anc_dest = get_existing_ancestor(abs_dest)
    try:
        dest_dev = os.stat(anc_dest).st_dev if anc_dest else None
    except OSError:
        dest_dev = None

    system_name = platform.system()
    if system_name == "Windows":
        sys_drive = os.path.normcase(os.path.abspath(os.environ.get("SystemDrive", "C:") + os.sep)).lower()
        protected_roots = {sys_drive, os.path.join(sys_drive, "users"), os.path.join(sys_drive, "windows")}
    elif system_name == "Darwin":
        protected_roots = {"/", "/volumes", "/users", "/system", "/library", "/applications", "/private"}
    else:
        protected_roots = {"/", "/mnt", "/media", "/home"}

    cur = abs_dest
    climbed = 0
    clamp_note = None
    for _ in range(levels_above):
        parent = os.path.dirname(cur)
        if not parent or parent == cur:
            clamp_note = f"clamped at root after {climbed} level(s)"
            break
        parent_real = os.path.realpath(parent) if os.path.exists(parent) else parent
        if parent_real.lower() in protected_roots:
            clamp_note = f"stopped before protected system folder '{parent_real}' ({climbed} level(s))"
            break
        if os.path.exists(parent) and dest_dev is not None:
            try:
                if os.stat(parent).st_dev != dest_dev:
                    clamp_note = f"stopped at volume boundary ({climbed} level(s))"
                    break
            except OSError:
                break
        cur = parent
        climbed += 1

    if not os.path.isdir(cur):
        fallback = get_existing_ancestor(cur)
        if fallback:
            cur = fallback
    return cur, climbed, clamp_note


def _build_settings_summary_export_data(
    cfg: dict,
    rows: list[dict],
    skipped_details: dict[str, list[str]],
    preset_name: str = "",
    view_mode: str = "",
    table_filter: str = "",
    search_query: str = "",
    ui_zoom_pct: int | None = None,
    dest_free_bytes: int | None = None,
    extra_req_bytes: int | None = None,
    cache_limit_gb: float | None = None,
    log_lines: list[str] | None = None,
    merge_stats: dict | None = None,
) -> tuple[list[list], list[list], list[list]]:
    """
    Builds structured rows containing every selected menu, toggle, path, scan tally,
    disk telemetry metric, skipped/guarded path, and merge outcome for XLSX/CSV export.
    """
    on_off = lambda v: "On" if v else "Off"
    sources = list(cfg.get("sources") or [])
    dest_root = cfg.get("dest_root", "")

    struct_labels = {
        "match_folders": "Match Folders (Keep Source Folder Name)",
        "nested": "Contents Only (Preserve Internal Subfolders)",
        "flatten": "Flatten into Destination Root",
    }
    suffix_labels = {
        "numbered": "name (2).ext -> (3)",
        "underscore": "name_2.ext -> _3",
        "source_tag": "name (from Source).ext",
    }
    sym_labels = {
        "skip": "Skip (Safe)",
        "preserve": "Preserve Symlink As-Is",
        "follow": "Follow & Copy Target",
    }
    engine_labels = {
        "dual": "Dual (Python SHA-256 + macOS openrsync)",
        "fast": "Fast (Python SHA-256 only)",
    }

    g_dedup = bool(cfg.get("global_dedup")) and bool(cfg.get("check_identical"))
    g_above = bool(cfg.get("global_dedup_above"))
    try:
        g_levels = max(1, int(cfg.get("global_dedup_levels", 1) or 1))
    except (TypeError, ValueError):
        g_levels = 1
    if g_dedup and g_above and dest_root:
        g_root, g_climbed, g_clamp = resolve_global_dedup_root(dest_root, g_levels)
        g_scope_str = f"On — {g_levels} level(s) requested, {g_climbed} climbed -> {g_root}"
        if g_clamp:
            g_scope_str += f" ({g_clamp})"
    elif g_dedup:
        g_scope_str = f"Off (Destination only: {dest_root})"
    else:
        g_scope_str = "Off"

    dest_anc = get_existing_ancestor(dest_root) if dest_root else ""
    dest_fs = (get_volume_fs_type(dest_anc) or "Unknown").upper() if dest_anc else "N/A"
    dest_cs = ("Case-Sensitive" if is_path_case_sensitive(dest_anc) else "Case-Insensitive") if dest_anc else "N/A"

    settings_rows: list[list] = [
        ["Session & Paths", "Exported At", datetime.now().strftime("%Y-%m-%d %H:%M:%S")],
        ["Session & Paths", "Execution Mode", cfg.get("exec_context", "GUI")],
        ["Session & Paths", "Active Preset", preset_name or "(None / Custom)"],
        ["Session & Paths", "Transfer Mode", str(cfg.get("op_mode", "move")).upper()],
        ["Session & Paths", "Destination Folder (B)", dest_root or "(None)"],
        ["Session & Paths", "Destination Volume", f"{dest_fs} · {dest_cs}"],
    ]
    if sources:
        for i, sp in enumerate(sources, start=1):
            settings_rows.append(["Session & Paths", f"Source Folder #{i} (A)", sp])
    else:
        settings_rows.append(["Session & Paths", "Source Folders (A)", "(None)"])

    settings_rows.extend([
        ["Rules", "Folder Structure", struct_labels.get(cfg.get("structure_mode", "nested"), str(cfg.get("structure_mode", "nested")))],
        ["Rules", "Rename Older Conflict with Suffix", on_off(cfg.get("rename_older", True))],
        ["Rules", "Conflict Suffix Style", suffix_labels.get(cfg.get("conflict_suffix", "numbered"), str(cfg.get("conflict_suffix", "numbered")))],
        ["Rules", "Verify 100% Same Content & Metadata", on_off(cfg.get("check_identical", True))],
        ["Rules", "Global Dedup (Check ALL Dest Subfolders)", on_off(g_dedup)],
        ["Rules", "Global Dedup Parent Levels Above Dest", g_scope_str],
        ["Rules", "Strict Dates/Tags for Media & macOS Files Only", on_off(cfg.get("strict_meta_types", True))],
        ["Rules", "Protect macOS Bundles (.app, .rtfd, etc.) as Atomic", on_off(cfg.get("protect_packages", True))],
        ["Rules", "Symlink Policy", sym_labels.get(cfg.get("symlink_policy", "preserve"), str(cfg.get("symlink_policy", "preserve")))],
        ["Filters & Speed", "Skip Hidden Dotfiles & Dotfolders (.*)", on_off(cfg.get("skip_hidden", False))],
        ["Filters & Speed", "Skip Partial Downloads (.crdownload, .part, .tmp)", on_off(cfg.get("skip_partial_dl", True))],
        ["Filters & Speed", "Skip Office/LibreOffice Temp Locks (~$*, .~lock.*)", on_off(cfg.get("skip_office_temp", True))],
        ["Filters & Speed", "Auto-Sanitize FAT/exFAT/NTFS/SMB Names", on_off(cfg.get("auto_sanitize", True))],
        ["Filters & Speed", "Exclude Globs", cfg.get("exclude_patterns_raw", "") or "(None)"],
        ["Filters & Speed", "Verification Engine", engine_labels.get("dual" if cfg.get("use_openrsync", True) else "fast")],
        ["Filters & Speed", "Fast 64KB Head/Tail Pre-Hash", on_off(cfg.get("use_quick_prehash", True))],
        ["Filters & Speed", "Persist SHA-256 Hash DB Across Scans", on_off(cfg.get("use_hash_cache", True))],
        ["Cache & Safety", "Verify SHA-256 Before Deleting Cross-Volume Moves", on_off(cfg.get("verify_cross_vol", True))],
        ["Cache & Safety", "Keep Empty Source Root Folder(s) After Move", on_off(cfg.get("keep_empty_src_root", False))],
        ["Cache & Safety", "Include Empty Subfolders (Move & Copy)", on_off(cfg.get("include_empty_dirs", True))],
        ["Cache & Safety", "Use APFS Instant Clones (cp -c) in Copy Mode", on_off(cfg.get("apfs_clone", True))],
        ["Cache & Safety", "Use Hardlinks (os.link) on Same Volume in Copy Mode", on_off(cfg.get("hardlink_mode", False))],
        ["Cache & Safety", "Undo Rollback Cache Enabled", on_off(cfg.get("cache_enabled", True))],
        ["Cache & Safety", "Move Uncached Deleted Duplicates to OS Trash", on_off(cfg.get("trash_uncached", True))],
        ["Cache & Safety", "Max Undo Cache Size (GB)", f"{cache_limit_gb:.2f} GB" if cache_limit_gb is not None else "Default"],
    ])

    if view_mode or table_filter or search_query or ui_zoom_pct is not None:
        settings_rows.extend([
            ["UI & View", "Global UI Zoom", f"{ui_zoom_pct}%" if ui_zoom_pct is not None else "100%"],
            ["UI & View", "Preview View Mode", view_mode or "flat"],
            ["UI & View", "Active Table Filter Pill", table_filter or "all"],
            ["UI & View", "Active Search Query", search_query or "(None)"],
        ])

    # Tally scan & merge outputs from rows
    tot_items = len(rows)
    chk_cnt = sum(1 for r in rows if r.get("checked"))
    uniq_cnt = sum(1 for r in rows if r.get("plan_kind") == "unique")
    conf_ren_cnt = sum(1 for r in rows if r.get("plan_kind") == "conflict_rename")
    conf_skip_cnt = sum(1 for r in rows if r.get("plan_kind") == "conflict_skip")
    same_cnt = sum(1 for r in rows if r.get("plan_kind") == "identical")
    gdup_cnt = sum(1 for r in rows if r.get("plan_kind") == "global_dup")
    ovr_cnt = sum(1 for r in rows if r.get("override_action"))
    preflight_cnt = sum(1 for r in rows if r.get("preflight_error"))
    merged_cnt = sum(1 for r in rows if r.get("merged"))
    failed_cnt = sum(1 for r in rows if r.get("failed"))
    pending_cnt = sum(1 for r in rows if not r.get("merged"))

    payload_b = 0
    dedup_saved_b = 0
    for r in rows:
        ov = r.get("override_action")
        sz = r.get("size_bytes", 0)
        if ov == "force_skip":
            continue
        if r.get("plan_kind") == "conflict_skip" and ov not in ("force_src_clean", "force_dst_clean", "force_overwrite"):
            continue
        if r.get("plan_kind") in ("identical", "global_dup") and ov not in (
            "force_keep_global", "force_src_clean", "force_dst_clean", "force_overwrite"
        ):
            dedup_saved_b += sz
            continue
        payload_b += sz

    if dest_free_bytes is None and dest_anc:
        try:
            dest_free_bytes = shutil.disk_usage(dest_anc).free
        except OSError:
            dest_free_bytes = None

    total_skipped_items = sum(len(v) for v in skipped_details.values())
    skip_breakdown = ", ".join(f"{k}: {len(v)}" for k, v in skipped_details.items() if v) or "None"

    settings_rows.extend([
        ["Scan & Merge Outputs", "Total Scanned Items", f"{tot_items:,} (Checked: {chk_cnt:,}, Pending: {pending_cnt:,})"],
        ["Scan & Merge Outputs", "Plan Breakdown", f"Unique: {uniq_cnt:,} | (2) Rename: {conf_ren_cnt:,} | Conflict Skip: {conf_skip_cnt:,} | 100% Same: {same_cnt:,} | Global Dup: {gdup_cnt:,}"],
        ["Scan & Merge Outputs", "Manual Overrides / Pre-Flight Blocked", f"Overrides: {ovr_cnt:,} | Pre-Flight Blocked: {preflight_cnt:,}"],
        ["Scan & Merge Outputs", "Total Payload Size", f"{format_bytes(payload_b)} ({payload_b:,} bytes)"],
        ["Scan & Merge Outputs", "Estimated Extra Dest Space Needed", format_bytes(extra_req_bytes) if extra_req_bytes is not None else "N/A"],
        ["Scan & Merge Outputs", "Deduplicated Space Saved", f"{format_bytes(dedup_saved_b)} ({dedup_saved_b:,} bytes)"],
        ["Scan & Merge Outputs", "Available Dest Free Space", format_bytes(dest_free_bytes) if dest_free_bytes is not None else "N/A"],
        ["Scan & Merge Outputs", "Skipped & Guarded Items", f"{total_skipped_items:,} ({skip_breakdown})"],
    ])

    if merge_stats:
        settings_rows.append([
            "Scan & Merge Outputs",
            "Merge Execution Summary",
            f"Moved: {merge_stats.get('moved', 0):,}, Copied: {merge_stats.get('copied', 0):,}, "
            f"Suffix Renamed: {merge_stats.get('renamed_2', 0):,}, 100% Same Deduped: {merge_stats.get('deduped', 0):,}, "
            f"Overwritten: {merge_stats.get('overwritten', 0):,}, Skipped: {merge_stats.get('skipped', 0):,}, "
            f"Empty Dirs Cleaned: {merge_stats.get('cleaned_dirs', 0):,}, Errors: {merge_stats.get('errors', 0):,}",
        ])
    elif merged_cnt > 0 or failed_cnt > 0:
        status_tally: dict[str, int] = {}
        for r in rows:
            st = str(r.get("status_text", "Ready"))
            status_tally[st] = status_tally.get(st, 0) + 1
        tally_str = ", ".join(f"{k}: {v:,}" for k, v in status_tally.items())
        settings_rows.append([
            "Scan & Merge Outputs",
            "Merge Execution Summary",
            f"Merged/Processed: {merged_cnt:,}, Failed: {failed_cnt:,}, Pending: {pending_cnt:,} ({tally_str})",
        ])
    else:
        settings_rows.append([
            "Scan & Merge Outputs",
            "Merge Execution Summary",
            "Not Yet Executed (Scan Preview Only)",
        ])

    cat_labels = [
        ("locked", "LOCKED / READ-ONLY"),
        ("compat", "FS COMPATIBILITY"),
        ("broken_aliases", "BROKEN FINDER ALIAS"),
        ("icloud", "iCLOUD PLACEHOLDER"),
        ("partial", "PARTIAL DOWNLOAD"),
        ("office_temp", "OFFICE TEMP LOCK"),
        ("symlinks", "SYMLINK"),
        ("excluded", "EXCLUDED"),
    ]
    skipped_rows: list[list] = []
    for key, label in cat_labels:
        for p in skipped_details.get(key, []):
            skipped_rows.append([label, p])
    if not skipped_rows:
        skipped_rows.append(["NONE", "No items were skipped or blocked by guards."])

    log_rows: list[list] = []
    for idx_l, ln in enumerate(log_lines or [], start=1):
        log_rows.append([idx_l, ln])
    if not log_rows:
        log_rows.append([1, "(No activity log lines recorded)"])

    return settings_rows, skipped_rows, log_rows


def is_ignored_junk_file(filename: str) -> bool:
    """
    Checks if a filename is a macOS Finder artifact (.DS_Store, ._ AppleDouble, etc.).

    Args:
        filename (str): Base filename.

    Returns:
        bool: True if it should be ignored during folder merging.
    """
    return filename.lower() in IGNORED_JUNK_FILES or filename.startswith("._")


def is_icloud_placeholder(filename: str) -> bool:
    """
    Detects macOS iCloud Drive evicted placeholder files (.name.ext.icloud).

    Args:
        filename (str): Base filename.

    Returns:
        bool: True if file is an undownloaded iCloud placeholder.
    """
    return filename.startswith(".") and filename.endswith(".icloud")


def is_partial_download_file(filename: str) -> bool:
    """Detects incomplete browser or transfer download files by suffix."""
    low = filename.lower()
    return any(low.endswith(ext) for ext in PARTIAL_DOWNLOAD_EXTS)

def is_office_temp_file(filename: str) -> bool:
    """Detects active Microsoft Office (~$*) and LibreOffice (.~lock.*) lock files."""
    return filename.startswith("~$") or filename.startswith(".~lock.")


def sanitize_rel_path_for_fs(rel_path: str, dest_fs_type: str) -> tuple[str, bool]:
    """
    Sanitizes path components for cross-filesystem compatibility (replacing <>:\"|?*
    and control characters with '_', plus stripping trailing spaces/dots on FAT/exFAT/NTFS).
    """
    fat_or_ntfs = {"msdos", "vfat", "fat32", "fat16", "fat12", "exfat", "ntfs"}
    win_compat_family = fat_or_ntfs | {"smbfs", "cifs"}
    # Only sanitize automatically when a FAT32/exFAT/NTFS/SMB destination filesystem is detected
    if not dest_fs_type or dest_fs_type not in win_compat_family:
        return rel_path, False
    parts = rel_path.split(os.sep)
    cleaned_parts: list[str] = []
    changed = False
    for p in parts:
        if not p or p in (".", ".."):
            cleaned_parts.append(p)
            continue
        new_p = re.sub(r'[<>:"\\|?*\x00-\x1f]', "_", p)
        if dest_fs_type in fat_or_ntfs:
            new_p = new_p.rstrip(" .")
        if not new_p or new_p in (".", ".."):
            new_p = "_"
        if new_p != p:
            changed = True
        cleaned_parts.append(new_p)
    return os.sep.join(cleaned_parts), changed


def _clean_tag_name(raw_tag: str, color_code: int | None = None) -> str:
    """Normalizes raw Apple Finder tag metadata into a badge-prefixed display label."""
    if not raw_tag:
        return ""
    tag = str(raw_tag).strip().rstrip(",").strip("\"'")
    extracted = color_code
    if extracted is None:
        m = re.search(r"(?:\\n|\n)(\d+)", tag)
        if m:
            try:
                extracted = int(m.group(1))
            except ValueError:
                pass
    tag = tag.split("\\n")[0].split("\n")[0].strip().strip("\"'").strip()
    if not tag or tag.lower() in ("null", "(null)"):
        return ""
    with _TAG_COLOR_LOCK:
        if extracted in TAG_COLOR_MAP and extracted != 0:
            KNOWN_TAG_COLORS[tag.lower()] = extracted
        if extracted is None or extracted == 0 or extracted not in TAG_COLOR_MAP:
            extracted = KNOWN_TAG_COLORS.get(tag.lower(), DEFAULT_COLOR_NAMES.get(tag.lower(), 0))
    badge = TAG_COLOR_MAP.get(extracted, TAG_COLOR_MAP[0])
    return f"{badge} {tag}" if badge else tag


def get_file_finder_tags(file_path: str, follow_symlinks: bool = False) -> list[str]:
    """Reads Apple Finder tags via in-process libc getxattr (no subprocess overhead)."""
    if platform.system() != "Darwin" or not _GETXATTR:
        return []
    try:
        opts = 0 if follow_symlinks else 1
        p_bytes = os.fsencode(file_path)
        name_bytes = b"com.apple.metadata:_kMDItemUserTags"
        sz = _GETXATTR(p_bytes, name_bytes, None, 0, 0, opts)
        if sz <= 0:
            return []
        buf = ctypes.create_string_buffer(sz)
        res = _GETXATTR(p_bytes, name_bytes, buf, sz, 0, opts)
        if res <= 0:
            return []
        plist_data = plistlib.loads(buf.raw[:res])
        if not isinstance(plist_data, list):
            return []
        tags: list[str] = []
        for item in plist_data:
            cl = _clean_tag_name(str(item))
            if cl and cl not in tags:
                tags.append(cl)
        return tags
    except Exception:
        return []


def is_macos_alias(path: str) -> bool:
    """
    Detects native macOS Finder Alias files via PyObjC NSURLIsAliasFileKey,
    falling back to FinderInfo kIsAlias bit (0x8000 at bytes 8..10) via libc getxattr.
    """
    if platform.system() != "Darwin" or os.path.islink(path) or os.path.isdir(path):
        return False
    if HAS_PYOBJC:
        try:
            url = NSURL.fileURLWithPath_(os.path.abspath(path))
            ok, is_alias, _ = url.getResourceValue_forKey_error_(None, "NSURLIsAliasFileKey", None)
            if ok:
                return bool(is_alias)
        except Exception:
            pass
    if _GETXATTR:
        try:
            p_bytes = os.fsencode(path)
            sz = _GETXATTR(p_bytes, b"com.apple.FinderInfo", None, 0, 0, 1)
            if sz >= 10:
                buf = ctypes.create_string_buffer(sz)
                if _GETXATTR(p_bytes, b"com.apple.FinderInfo", buf, sz, 0, 1) >= 10:
                    fd_flags = struct.unpack(">H", buf.raw[8:10])[0]
                    return bool(fd_flags & 0x8000)
        except Exception:
            pass
    return False


def resolve_shortcut_target(path: str, is_symlink: bool = False, is_alias: bool = False) -> tuple[str, str, bool]:
    """
    Resolves destination targets for POSIX symlinks and macOS Finder Aliases without
    mounting remote shares (NSURLBookmarkResolutionWithoutUI | WithoutMounting = 768).
    Returns (target_path, status_label, is_broken).
    """
    if is_symlink or os.path.islink(path):
        try:
            raw_t = os.readlink(path)
            resolved = raw_t if os.path.isabs(raw_t) else os.path.normpath(os.path.join(os.path.dirname(path), raw_t))
            exists = os.path.exists(resolved)
            return resolved, ("Valid" if exists else "Target Missing (Broken)"), not exists
        except Exception as e:
            return f"Error: {e}", "Target Missing (Broken)", True

    if is_alias and platform.system() == "Darwin":
        target_path = None
        if HAS_PYOBJC:
            try:
                url = NSURL.fileURLWithPath_(os.path.abspath(path))
                b_data, _ = NSURL.bookmarkDataWithContentsOfURL_error_(url, None)
                if b_data:
                    # 256 (WithoutUI) | 512 (WithoutMounting) prevents Finder auth/mount hangs
                    t_url, _, _ = NSURL.URLByResolvingBookmarkData_options_relativeToURL_bookmarkDataIsStale_error_(
                        b_data, 768, None, None, None
                    )
                    if t_url:
                        target_path = t_url.path()
            except Exception:
                pass
        if not target_path:
            try:
                esc = os.path.abspath(path).replace("\\", "\\\\").replace('"', '\\"')
                as_cmd = (
                    'tell application "Finder"\n'
                    '  try\n'
                    f'    set itm to (POSIX file "{esc}") as alias\n'
                    '    return POSIX path of ((original item of itm) as alias)\n'
                    '  on error\n'
                    '    return "BROKEN"\n'
                    '  end try\n'
                    'end tell'
                )
                res = subprocess.run(["/usr/bin/osascript", "-e", as_cmd], capture_output=True, text=True, timeout=2.5)
                out = res.stdout.strip()
                if out and out != "BROKEN":
                    target_path = out
            except Exception:
                pass
        if target_path and target_path != "BROKEN":
            exists = os.path.exists(target_path)
            return target_path, ("Valid" if exists else "Target Missing (Broken)"), not exists
        return "Unresolved Alias Target", "Target Missing (Broken)", True

    return "", "Regular Item", False
def is_macos_package(dir_path: str) -> bool:
    """
    Detects whether a directory should be treated as an atomic macOS package/bundle
    (e.g., .app, .rtfd, .xcodeproj, .fcpbundle, .pages).
    Checks known package extensions first for instant zero-subprocess scanning.

    Args:
        dir_path (str): Path to directory candidate.

    Returns:
        bool: True if the directory is a package/bundle.
    """
    _, ext = os.path.splitext(dir_path.rstrip(os.sep))
    return ext.lower() in MACOS_PACKAGE_EXTS


def is_item_finder_locked(path: str) -> bool:
    """
    Checks macOS immutable file flags (Finder 'Locked' checkbox: UF_IMMUTABLE / SF_IMMUTABLE)
    using lstat so symlinks themselves are inspected safely.
    """
    try:
        st = os.lstat(path)
        flags = getattr(st, "st_flags", 0)
        uf_imm = getattr(stat, "UF_IMMUTABLE", 0x0002)
        sf_imm = getattr(stat, "SF_IMMUTABLE", 0x00020000)
        return bool(flags & (uf_imm | sf_imm))
    except OSError:
        return False


def get_macos_spotlight_info(path: str) -> tuple[str, str, str, str]:
    """
    Queries macOS Spotlight metadata via /usr/bin/mdls for capture date, pixel dimensions,
    media playback duration (HH:MM:SS / MM:SS), and Finder Kind descriptor.
    Returns ('N/A', '', '', '') on non-macOS or unindexed drives.
    """
    if platform.system() != "Darwin" or not os.path.exists(path):
        return "N/A", "", "", ""
    try:
        res = subprocess.run(
            [
                "/usr/bin/mdls",
                "-name", "kMDItemContentCreationDate",
                "-name", "kMDItemPixelWidth",
                "-name", "kMDItemPixelHeight",
                "-name", "kMDItemDurationSeconds",
                "-name", "kMDItemKind",
                path,
            ],
            capture_output=True,
            text=True,
            timeout=2.5,
        )
        if res.returncode != 0:
            return "N/A", "", "", ""
        attrs: dict[str, str] = {}
        for line in res.stdout.splitlines():
            if "=" not in line:
                continue
            k, _, v = line.partition("=")
            attrs[k.strip()] = v.strip()

        cdate = attrs.get("kMDItemContentCreationDate", "(null)")
        if not cdate or cdate == "(null)":
            cdate = "N/A"
        elif " +" in cdate:
            cdate = cdate.split(" +")[0]

        w = attrs.get("kMDItemPixelWidth", "(null)")
        h = attrs.get("kMDItemPixelHeight", "(null)")
        dims = f"{w}x{h}" if (w and w != "(null)" and h and h != "(null)") else ""

        dur_str = ""
        dur_raw = attrs.get("kMDItemDurationSeconds", "(null)")
        if dur_raw and dur_raw != "(null)":
            try:
                total_sec = int(round(float(dur_raw)))
                hrs, rem = divmod(total_sec, 3600)
                mins, secs = divmod(rem, 60)
                dur_str = f"{hrs:02d}:{mins:02d}:{secs:02d}" if hrs > 0 else f"{mins:02d}:{secs:02d}"
            except Exception:
                pass

        kind_str = attrs.get("kMDItemKind", "(null)").strip('"')
        if kind_str == "(null)":
            kind_str = ""
        return cdate, dims, dur_str, kind_str
    except Exception:
        return "N/A", "", "", ""


def get_existing_ancestor(path: str) -> str:
    """Walks up path segments until an existing filesystem directory/path is found."""
    cur = os.path.abspath(path)
    while cur and not os.path.exists(cur):
        parent = os.path.dirname(cur)
        if parent == cur:
            break
        cur = parent
    return cur


# Protects OS system directories, standard user folders (~/Downloads, ~/Desktop, etc.),
# and disk/external-volume mount points so Move cleanup never deletes permanent roots
# even when 'Keep empty Source root folder(s) after Move' is unchecked by default.
def is_protected_source_root(path: str) -> bool:
    """
    Returns True when `path` resolves to an OS/system directory, user Home or standard
    desktop/inbox folder, or a mounted filesystem/external volume root.
    """
    try:
        real_p = os.path.normcase(os.path.realpath(path))
    except OSError:
        return True

    try:
        if os.path.ismount(path) or os.path.ismount(real_p):
            return True
        parent_p = os.path.dirname(real_p)
        if parent_p and parent_p != real_p and os.path.exists(parent_p):
            if os.stat(real_p).st_dev != os.stat(parent_p).st_dev:
                return True
    except OSError:
        return True

    system_name = platform.system()
    protected: set[str] = set()
    home_dir = os.path.expanduser("~")
    if home_dir and home_dir != "~":
        try:
            home_real = os.path.normcase(os.path.realpath(home_dir))
            protected.add(home_real)
            for sub in (
                "Desktop",
                "Documents",
                "Downloads",
                "Pictures",
                "Movies",
                "Music",
                "Public",
                "Applications",
                "Library",
                "Videos",
            ):
                protected.add(os.path.normcase(os.path.realpath(os.path.join(home_real, sub))))
        except OSError:
            pass

    if system_name == "Darwin":
        for sys_p in (
            "/",
            "/Volumes",
            "/Users",
            "/Applications",
            "/System",
            "/Library",
            "/private",
            "/tmp",
            "/var",
            "/etc",
            "/usr",
            "/bin",
            "/sbin",
            "/opt",
        ):
            try:
                protected.add(os.path.normcase(os.path.realpath(sys_p)))
            except OSError:
                protected.add(os.path.normcase(sys_p))
        try:
            vols_real = os.path.normcase(os.path.realpath("/Volumes"))
            if os.path.dirname(real_p) == vols_real:
                return True
        except OSError:
            pass
    elif system_name == "Windows":
        sys_drive = os.path.abspath(os.environ.get("SystemDrive", "C:") + os.sep)
        for sys_p in (
            sys_drive,
            os.path.join(sys_drive, "Users"),
            os.path.join(sys_drive, "Windows"),
            os.path.join(sys_drive, "Program Files"),
            os.path.join(sys_drive, "Program Files (x86)"),
        ):
            protected.add(os.path.normcase(os.path.realpath(sys_p)))
    else:
        for sys_p in ("/", "/home", "/mnt", "/media", "/tmp", "/var", "/etc", "/usr", "/opt"):
            protected.add(os.path.normcase(os.path.realpath(sys_p)))

    return real_p in protected


# Determine volume case-sensitivity once per directory via POSIX pathconf(_PC_CASE_SENSITIVE)
# so virtual collision keys on macOS APFS/exFAT match real filesystem semantics (since Python's
# posixpath.normcase is a no-op on macOS even when APFS is case-insensitive).
def is_path_case_sensitive(path: str) -> bool:
    """
    Checks whether the filesystem backing `path` is case-sensitive.

    Args:
        path (str): Target directory or file path (may not exist yet).

    Returns:
        bool: True if case-sensitive, False if case-insensitive (e.g., default APFS/Windows/exFAT).
    """
    system_name = platform.system()
    if system_name == "Windows":
        return False
    probe = get_existing_ancestor(path)
    if hasattr(os, "pathconf") and probe:
        try:
            pc_name = "PC_CASE_SENSITIVE"
            if pc_name in os.pathconf_names:
                val = os.pathconf(probe, pc_name)
                if val == 0:
                    return False
                if val == 1:
                    return True
        except Exception:
            pass
    # Default macOS APFS/HFS+ volumes are case-insensitive; Linux filesystems default case-sensitive.
    return system_name != "Darwin"


# Normalize collision dictionary keys to Unicode NFC + lowercase when the destination filesystem
# is case-insensitive, preventing false "unique" previews for 'Photo.jpg' vs 'photo.jpg' on APFS.
def normalize_collision_key(path: str, case_sensitive: bool) -> str:
    """
    Produces a collision-lookup key respecting filesystem case-sensitivity and Unicode NFC.

    Args:
        path (str): Candidate filesystem path.
        case_sensitive (bool): Filesystem case-sensitivity flag.

    Returns:
        str: Normalized lookup key.
    """
    norm = unicodedata.normalize("NFC", os.path.normcase(os.path.abspath(path)))
    return norm if case_sensitive else norm.lower()


def _is_same_dir_entry(path_a: str, path_b: str, case_sensitive: bool) -> bool:
    """
    Returns True when two paths point to the exact same directory entry (same parent
    directory inode and same NFC/case-normalized filename), preventing Move deduplication
    from deleting a file against itself on case-mismatched APFS paths while still
    allowing separate-folder hardlinks to deduplicate normally.
    """
    try:
        abs_a = os.path.abspath(path_a)
        abs_b = os.path.abspath(path_b)
        if not os.path.samefile(os.path.dirname(abs_a), os.path.dirname(abs_b)):
            return False
        base_a = unicodedata.normalize("NFC", os.path.basename(abs_a))
        base_b = unicodedata.normalize("NFC", os.path.basename(abs_b))
        return (base_a == base_b) if case_sensitive else (base_a.lower() == base_b.lower())
    except OSError:
        return False


def are_on_same_volume(path_a: str, path_b: str) -> bool:
    """
    Returns True if both paths reside on the same underlying mounted filesystem (st_dev).
    """
    try:
        anc_a = get_existing_ancestor(path_a)
        anc_b = get_existing_ancestor(path_b)
        if not anc_a or not anc_b:
            return False
        return os.stat(anc_a).st_dev == os.stat(anc_b).st_dev
    except OSError:
        return False


def get_volume_fs_type(path: str) -> str:
    """
    Detects the underlying filesystem type (e.g., 'apfs', 'exfat', 'msdos', 'ntfs', 'smbfs')
    for `path` using OS mount tables without triggering slow network probes.
    """
    anc = get_existing_ancestor(path)
    if not anc:
        return ""
    system_name = platform.system()
    try:
        if system_name == "Darwin":
            # Longest mount-point prefix wins so nested external volumes under /Volumes match accurately.
            res = subprocess.run(["/sbin/mount"], capture_output=True, text=True, timeout=2.0)
            if res.returncode == 0:
                target_real = os.path.realpath(anc)
                best_len = -1
                best_fs = ""
                for line in res.stdout.splitlines():
                    m = re.match(r"^.+?\s+on\s+(.+?)\s+\(([^,)]+)", line)
                    if not m:
                        continue
                    mp_real = os.path.realpath(m.group(1))
                    if target_real == mp_real or mp_real == os.sep or target_real.startswith(mp_real + os.sep):
                        if len(mp_real) > best_len:
                            best_len = len(mp_real)
                            best_fs = m.group(2).strip().lower()
                return best_fs
        elif system_name == "Linux" and os.path.exists("/proc/mounts"):
            target_real = os.path.realpath(anc)
            best_len = -1
            best_fs = ""
            with open("/proc/mounts", "r", encoding="utf-8", errors="replace") as f:
                for line in f:
                    parts = line.split()
                    if len(parts) >= 3:
                        mp_real = os.path.realpath(parts[1].replace("\\040", " "))
                        if target_real == mp_real or mp_real == "/" or target_real.startswith(mp_real + "/"):
                            if len(mp_real) > best_len:
                                best_len = len(mp_real)
                                best_fs = parts[2].strip().lower()
            return best_fs
        elif system_name == "Windows":
            import ctypes
            root_buf = ctypes.create_unicode_buffer(260)
            fs_buf = ctypes.create_unicode_buffer(64)
            if ctypes.windll.kernel32.GetVolumePathNameW(anc, root_buf, 260):
                if ctypes.windll.kernel32.GetVolumeInformationW(
                    root_buf.value, None, 0, None, None, None, fs_buf, 64
                ):
                    return fs_buf.value.strip().lower()
    except Exception:
        pass
    return ""


def check_dest_fs_compatibility(
    dst_rel_path: str,
    size_bytes: int,
    is_symlink: bool,
    dest_fs_type: str,
) -> str | None:
    """
    Pre-flight check catching external-drive limits before merge:
      - FAT32/MSDOS 4 GiB - 1 byte single-file size ceiling
      - Symlinks unsupported on FAT/exFAT volumes
      - Characters illegal on FAT/exFAT/NTFS/SMB volumes (< > : " \\ | ? * and trailing space/dot)
    """
    if not dest_fs_type:
        return None
    fat_family = {"msdos", "vfat", "fat32", "fat16", "fat12"}
    win_compat_family = fat_family | {"exfat", "ntfs", "smbfs", "cifs"}

    if dest_fs_type in fat_family and size_bytes >= 4294967295:
        return f"Exceeds {dest_fs_type.upper()} 4 GB max file size limit"
    if dest_fs_type in (fat_family | {"exfat"}) and is_symlink:
        return f"{dest_fs_type.upper()} volume does not support symbolic links"
    if dest_fs_type in win_compat_family:
        for part in dst_rel_path.split(os.sep):
            if not part or part in (".", ".."):
                continue
            if re.search(r'[<>:"\\|?*\x00-\x1f]', part):
                return f"Illegal character for {dest_fs_type.upper()} in '{part}'"
            if part.endswith((" ", ".")) and dest_fs_type in (fat_family | {"exfat", "ntfs"}):
                return f"Trailing space/dot invalid on {dest_fs_type.upper()} in '{part}'"
    return None


def get_path_size_bytes(
    path: str,
    is_package: bool = False,
    is_symlink: bool = False,
    follow_symlinks: bool = False,
) -> int:
    """
    Returns byte size for a regular file, symlink, or total non-junk payload bytes inside an atomic package.
    Checks os.path.islink first so directory-pointing symlinks are never traversed unless follow_symlinks=True.
    """
    try:
        if is_symlink or (os.path.islink(path) and not follow_symlinks):
            return os.lstat(path).st_size
        if not is_package and not os.path.isdir(path):
            return os.path.getsize(path)
        total = 0
        visited_dirs: set[tuple[int, int]] = set()
        for dirpath, dirnames, filenames in os.walk(path, topdown=True, followlinks=follow_symlinks):
            # Guard cyclic directory symlinks when dereferencing package trees
            if follow_symlinks:
                try:
                    st_d = os.stat(dirpath)
                    dir_id = (st_d.st_dev, st_d.st_ino)
                    if dir_id in visited_dirs:
                        dirnames[:] = []
                        continue
                    visited_dirs.add(dir_id)
                except OSError:
                    dirnames[:] = []
                    continue
            for fname in filenames:
                if is_ignored_junk_file(fname):
                    continue
                fpath = os.path.join(dirpath, fname)
                try:
                    if os.path.islink(fpath) and not follow_symlinks:
                        total += os.lstat(fpath).st_size
                    elif os.path.isfile(fpath):
                        total += os.path.getsize(fpath)
                except OSError:
                    pass
        return total
    except OSError:
        return 0


def compute_head_tail_signature(file_path: str, chunk_bytes: int = QUICK_PREHASH_BYTES) -> str:
    """
    Mathematical fast pre-filter for large files (> 2 * chunk_bytes): hashes the first
    64 KB and last 64 KB of the file. If head+tail hashes differ, full file contents are
    guaranteed to differ without streaming multi-GB bodies; if they match, callers still
    run full SHA-256 so zero false positives can occur.

    Args:
        file_path (str): Path to target file.
        chunk_bytes (int): Bytes to read from start and end.

    Returns:
        str: Hexadecimal SHA-256 digest of head + tail slices (plus file length).
    """
    size = os.path.getsize(file_path)
    hasher = hashlib.sha256()
    hasher.update(str(size).encode("ascii"))
    with open(file_path, "rb") as f:
        hasher.update(f.read(chunk_bytes))
        if size > chunk_bytes * 2:
            f.seek(-chunk_bytes, os.SEEK_END)
            hasher.update(f.read(chunk_bytes))
        elif size > chunk_bytes:
            hasher.update(f.read())
    return hasher.hexdigest()


def compute_sha256(file_path: str, stop_check=None) -> str:
    """
    Computes a SHA-256 content digest using Python 3.11+ C-level file_digest when
    no mid-file stop check is needed, or chunked reads when stop_check is provided.

    Args:
        file_path (str): Path to the file.
        stop_check (callable | None): Optional predicate checked per chunk during long transfers.

    Returns:
        str: Hexadecimal SHA-256 digest string.
    """
    with open(file_path, "rb") as f:
        if hasattr(hashlib, "file_digest") and stop_check is None:
            return hashlib.file_digest(f, "sha256").hexdigest()
        hasher = hashlib.sha256()
        chunk_sz = STREAM_COPY_CHUNK_BYTES if stop_check is not None else 1048576
        while True:
            if stop_check is not None and stop_check():
                raise MergeCancelledError("SHA-256 verification cancelled by user")
            chunk = f.read(chunk_sz)
            if not chunk:
                break
            hasher.update(chunk)
        return hasher.hexdigest()


def compute_item_digest(
    path: str,
    is_package: bool = False,
    is_symlink: bool = False,
    follow_symlinks: bool = False,
    hash_cache=None,
    stop_check=None,
) -> str:
    """
    Computes a deterministic SHA-256 digest for a symlink target string, regular file,
    or atomic macOS package tree (hashing sorted relative non-junk subpaths and bytes).
    """
    if is_symlink or (os.path.islink(path) and not follow_symlinks):
        link_target = os.readlink(path)
        return hashlib.sha256(b"SYMLINK:" + link_target.encode("utf-8", errors="surrogateescape")).hexdigest()
    if not is_package and not os.path.isdir(path):
        if hash_cache is not None:
            # Forward stop_check so cache misses abort mid-file on Stop while saving completed hashes
            return hash_cache.get_or_compute(path, stop_check=stop_check)
        return compute_sha256(path, stop_check=stop_check)
    hasher = hashlib.sha256()
    entries = []
    visited_dirs: set[tuple[int, int]] = set()
    for dirpath, dirnames, filenames in os.walk(path, topdown=True, followlinks=follow_symlinks):
        if stop_check is not None and stop_check():
            raise MergeCancelledError("Package digest cancelled by user")
        if follow_symlinks:
            try:
                st_d = os.stat(dirpath)
                dir_id = (st_d.st_dev, st_d.st_ino)
                if dir_id in visited_dirs:
                    dirnames[:] = []
                    continue
                visited_dirs.add(dir_id)
            except OSError:
                dirnames[:] = []
                continue
        dirnames.sort()
        for fname in sorted(filenames):
            if is_ignored_junk_file(fname):
                continue
            full_p = os.path.join(dirpath, fname)
            rel = os.path.relpath(full_p, path)
            entries.append((rel, full_p))
    for rel, full_p in sorted(entries, key=lambda x: x[0]):
        if stop_check is not None and stop_check():
            raise MergeCancelledError("Package digest cancelled by user")
        hasher.update(rel.encode("utf-8", errors="surrogateescape"))
        if os.path.islink(full_p) and not follow_symlinks:
            hasher.update(b"L:" + os.readlink(full_p).encode("utf-8", errors="surrogateescape"))
        elif os.path.isfile(full_p):
            if hash_cache is not None:
                f_digest = hash_cache.get_or_compute(full_p, stop_check=stop_check)
            else:
                f_digest = compute_sha256(full_p, stop_check=stop_check)
            hasher.update(b"F:" + f_digest.encode("ascii"))
    return hasher.hexdigest()


def get_xattr_signature(file_path: str, follow_symlinks: bool = True) -> tuple[tuple[str, bytes], ...]:
    """
    Extracts normalized macOS extended attributes (Finder tags, color labels, etc.),
    using in-process libc listxattr/getxattr first (zero subprocess overhead) and
    excluding volatile last-opened timestamps.
    """
    if platform.system() != "Darwin":
        return ()
    if os.path.islink(file_path) and not follow_symlinks:
        return ()

    # Fast in-process Darwin libc xattr extraction (parallelizable across threads)
    if _LISTXATTR and _GETXATTR:
        try:
            opts = 0 if follow_symlinks else 1
            p_bytes = os.fsencode(file_path)
            list_sz = _LISTXATTR(p_bytes, None, 0, opts)
            if list_sz <= 0:
                return ()
            name_buf = ctypes.create_string_buffer(list_sz)
            got = _LISTXATTR(p_bytes, name_buf, list_sz, opts)
            if got <= 0:
                return ()
            raw_names = [n.decode("utf-8", errors="surrogateescape") for n in name_buf.raw[:got].split(b"\x00") if n]
            attrs: list[tuple[str, bytes]] = []
            for attr_name in sorted(raw_names):
                if attr_name in IGNORED_XATTR_NAMES:
                    continue
                n_bytes = os.fsencode(attr_name)
                val_sz = _GETXATTR(p_bytes, n_bytes, None, 0, 0, opts)
                if val_sz <= 0:
                    attrs.append((attr_name, b""))
                else:
                    v_buf = ctypes.create_string_buffer(val_sz)
                    v_got = _GETXATTR(p_bytes, n_bytes, v_buf, val_sz, 0, opts)
                    attrs.append((attr_name, v_buf.raw[: max(0, v_got)]))
            return tuple(attrs)
        except Exception:
            pass

    if hasattr(os, "listxattr") and hasattr(os, "getxattr"):
        try:
            attrs = []
            for name in sorted(os.listxattr(file_path, follow_symlinks=follow_symlinks)):
                if name in IGNORED_XATTR_NAMES:
                    continue
                attrs.append((name, os.getxattr(file_path, name, follow_symlinks=follow_symlinks)))
            return tuple(attrs)
        except Exception:
            pass

    try:
        res = subprocess.run(["/usr/bin/xattr", "-lx", file_path], capture_output=True, text=True, timeout=10)
        if res.returncode != 0:
            return ()
        lines = []
        skip_block = False
        for line in res.stdout.splitlines():
            if line and not line[0].isspace() and line.endswith(":"):
                attr_name = line[:-1].strip()
                skip_block = attr_name in IGNORED_XATTR_NAMES
                if not skip_block:
                    lines.append((attr_name, b""))
            elif not skip_block and line.strip():
                lines.append(("__data__", line.strip().encode("utf-8")))
        return tuple(lines)
    except Exception:
        return ()


def get_file_timestamp_tuple(file_path: str, follow_symlinks: bool = False) -> tuple[float, float]:
    """
    Returns (st_mtime, st_birthtime) for timestamp ordering on macOS.
    Primary comparison uses st_mtime (Date Modified), with st_birthtime (Date Created)
    as tiebreaker—preventing the macOS copy quirk where copying an old file gives it
    today's Date Created while preserving its true Date Modified.

    Args:
        file_path (str): Path to file, symlink, or package directory.
        follow_symlinks (bool): If True, inspects target stat rather than link stat.

    Returns:
        tuple[float, float]: (mtime, birthtime).
    """
    try:
        st = os.stat(file_path) if follow_symlinks else os.lstat(file_path)
    except OSError:
        st = os.lstat(file_path)
    # Python 3.12+ exposes st_birthtime on Windows; older Windows Python stores creation time in st_ctime.
    if hasattr(st, "st_birthtime"):
        birthtime = st.st_birthtime
    elif platform.system() == "Windows":
        birthtime = st.st_ctime
    else:
        birthtime = st.st_mtime
    return (st.st_mtime, birthtime)


def get_rsync_binary() -> str | None:
    """
    Resolves Apple's openrsync on macOS. Skipped on Windows because drive letters (C:\\)
    conflict with POSIX rsync host syntax and Windows has no native openrsync.

    Returns:
        str | None: Executable path on macOS, or None on Windows.
    """
    if platform.system() == "Windows":
        return None
    if os.path.exists("/usr/bin/rsync"):
        return "/usr/bin/rsync"
    return shutil.which("rsync")


def run_openrsync_dry_check(
    src_path: str,
    dst_path: str,
    strict_meta: bool,
    is_package: bool = False,
    modify_window: int = 0,
    stop_check=None,
) -> tuple[bool, str]:
    """
    Cross-checks two files (or package directories) using macOS Sequoia's built-in openrsync
    in read-only dry-run mode (-acni by default, or -aEcni when strict_meta=True: archive,
    optional extended attributes/Finder tags, checksum, dry-run, itemize-changes).

    Args:
        src_path (str): Source file or package directory path.
        dst_path (str): Destination file or package directory path.
        strict_meta (bool): If True, require timestamps and extended attributes to match too;
                            if False, verify checksum and size match while ignoring date/tag drift.
        is_package (bool): If True, compares directory trees recursively with trailing slashes.

    Returns:
        tuple[bool, str]: (is_identical_according_to_rsync, detail_reason).
    """
    rsync_bin = get_rsync_binary()
    if not rsync_bin:
        return False, "rsync binary not found for cross-check"

    try:
        # Use -aEcni (including extended attributes/Finder tags) when strict metadata applies;
        # use -acni when strict_meta is False so quarantine/ephemeral xattrs don't cause false diffs.
        rsync_flags = "-aEcni" if strict_meta else "-acni"
        s_arg = (src_path.rstrip(os.sep) + os.sep) if is_package else src_path
        d_arg = (dst_path.rstrip(os.sep) + os.sep) if is_package else dst_path
        cmd = [rsync_bin, rsync_flags]
        if modify_window > 0:
            cmd.append(f"--modify-window={modify_window}")
        if is_package:
            # Exclude Finder junk inside bundles and flag extra destination files too
            cmd.extend(["--delete", "--exclude=.DS_Store", "--exclude=._*"])
        cmd.extend([s_arg, d_arg])

        if stop_check is None:
            res = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            rc, out_txt, err_txt = res.returncode, res.stdout, res.stderr
        else:
            # Drain stdout/stderr incrementally via communicate(timeout=...) to avoid pipe buffer
            # deadlocks while still terminating openrsync immediately on Stop.
            proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            deadline = time.monotonic() + 120.0
            while True:
                if stop_check():
                    proc.terminate()
                    try:
                        proc.communicate(timeout=1.0)
                    except Exception:
                        proc.kill()
                    raise MergeCancelledError("openrsync verification cancelled by user")
                rem = deadline - time.monotonic()
                if rem <= 0:
                    proc.kill()
                    proc.communicate()
                    return False, "openrsync timed out (120s)"
                try:
                    out_txt, err_txt = proc.communicate(timeout=min(0.1, rem))
                    rc = proc.returncode
                    break
                except subprocess.TimeoutExpired:
                    continue

        if rc != 0:
            err = (err_txt or "").strip() or f"exit code {rc}"
            return False, f"openrsync error ({err})"

        lines = [ln.strip() for ln in out_txt.splitlines() if ln.strip()]
        if not lines:
            return True, f"openrsync {rsync_flags} confirmed exact match"

        # Parse ONLY genuine openrsync itemize-changes lines (YXcstpoguax), ignoring
        # status headers like "Transfer starting: N files" that openrsync prints to stdout.
        # idx 2 = checksum ('c' or '+'), idx 3 = size ('s'), idx 4 = time ('t'), idx 10 = xattr ('x')
        for ln in lines:
            if ln.startswith("*deleting"):
                return False, "openrsync reported extra file inside destination package"
            code = ln.split(" ", 1)[0]
            if not re.match(r"^[<>ch.*][fdLDS][.+a-zA-Z0-9?]{7,10}$", code):
                continue
            if "+" in code:
                return False, "openrsync reported file missing/new"
            ftype = code[1]
            c_flag = code[2]
            s_flag = code[3]
            t_flag = code[4]
            x_flag = code[10] if len(code) > 10 else "."

            if c_flag != "." or s_flag != ".":
                return False, f"openrsync {rsync_flags} checksum/size mismatch ({code})"

            # Ignore directory mtime drift when strict_meta is False; enforce timestamp/xattr match when True
            if strict_meta and (t_flag != "." or x_flag != "."):
                if ftype != "d" or x_flag != ".":
                    return False, f"openrsync {rsync_flags} detected timestamp/xattr difference ({code})"

        return True, f"openrsync {rsync_flags} checksum match"
    except Exception as e:
        return False, f"openrsync exception ({e})"


def _compare_two_regular_files(
    src_path: str,
    dst_path: str,
    strict_meta: bool,
    use_quick_prehash: bool,
    ext: str,
    hash_cache=None,
    mtime_tolerance: float = 1.0,
    stop_check=None,
) -> tuple[bool, str, str]:
    """
    Internal helper comparing two regular files via size, optional 64KB head/tail pre-hash,
    full SHA-256 (optionally pulled from PersistentHashCache), and optional strict metadata/xattr verification.
    """
    src_stat = os.stat(src_path)
    dst_stat = os.stat(dst_path)

    # Fast pre-filter: differing byte size immediately guarantees files are different
    if src_stat.st_size != dst_stat.st_size:
        return (
            False,
            "size_diff",
            f"Size differs ({src_stat.st_size} vs {dst_stat.st_size} bytes)",
        )

    if stop_check is not None and stop_check():
        raise MergeCancelledError("Verification cancelled by user")

    # Fast mathematical pre-hash for files > 128 KB before streaming full SHA-256
    # (skipped if both files already have cached full SHA-256 entries)
    src_cached_sha = hash_cache.get_if_valid(src_path, src_stat) if hash_cache is not None else None
    dst_cached_sha = hash_cache.get_if_valid(dst_path, dst_stat) if hash_cache is not None else None

    if (
        use_quick_prehash
        and (src_cached_sha is None or dst_cached_sha is None)
        and src_stat.st_size > QUICK_PREHASH_BYTES * 2
    ):
        if compute_head_tail_signature(src_path) != compute_head_tail_signature(dst_path):
            return (
                False,
                "content_diff",
                "Same size, but quick head/tail 64KB pre-hash differs",
            )

    # Check 1 (Python): Exact byte-for-byte SHA-256 hash
    src_sha = src_cached_sha if src_cached_sha is not None else (
        hash_cache.get_or_compute(src_path, stop_check=stop_check)
        if hash_cache is not None
        else compute_sha256(src_path, stop_check=stop_check)
    )
    dst_sha = dst_cached_sha if dst_cached_sha is not None else (
        hash_cache.get_or_compute(dst_path, stop_check=stop_check)
        if hash_cache is not None
        else compute_sha256(dst_path, stop_check=stop_check)
    )
    if src_sha != dst_sha:
        return (
            False,
            "content_diff",
            "Same size, but content differs (SHA-256 mismatch)",
        )

    # Check 1b (Python): Metadata & Finder xattrs when strict mode applies to this filetype
    if strict_meta:
        # Default 1.0s handles APFS sub-second drift; 2.0s is passed for FAT32/exFAT/SMB volumes
        mtime_diff = abs(src_stat.st_mtime - dst_stat.st_mtime) > mtime_tolerance
        src_xattr = get_xattr_signature(src_path)
        dst_xattr = get_xattr_signature(dst_path)
        xattr_diff = src_xattr != dst_xattr
        if mtime_diff or xattr_diff:
            reasons = []
            if mtime_diff:
                reasons.append("modified date differs")
            if xattr_diff:
                reasons.append("Finder tags/xattrs differ")
            return (
                False,
                "meta_diff",
                f"Bytes match (SHA-256), but {', '.join(reasons)} "
                f"(strict metadata type {ext} -> treated as different)",
            )

    return True, "ok", "Python checks passed"


def verify_files_100_percent_same(
    src_path: str,
    dst_path: str,
    strict_meta_for_types: bool,
    use_openrsync: bool = True,
    use_quick_prehash: bool = True,
    is_package: bool = False,
    src_is_symlink: bool = False,
    dst_is_symlink: bool = False,
    follow_symlinks: bool = False,
    hash_cache=None,
    mtime_tolerance: float = 1.0,
    stop_check=None,
) -> tuple[bool, str, str]:
    """
    Dual-verification engine verifying that two files, preserved symlinks, or atomic macOS
    packages are 100% identical before skipping/deduplicating, optionally cross-checking
    with openrsync -aEcni.

    Returns:
        tuple[bool, str, str]: (is_identical, category_tag, human_readable_log_reason).
    """
    # Preserved symlinks are compared strictly by link target when follow_symlinks is False
    eff_src_link = src_is_symlink or (os.path.islink(src_path) and not follow_symlinks)
    eff_dst_link = dst_is_symlink or (os.path.islink(dst_path) and not follow_symlinks)
    if eff_src_link or eff_dst_link:
        if eff_src_link != eff_dst_link:
            return (
                False,
                "type_diff",
                "Type mismatch (symbolic link vs regular file/package)",
            )
        try:
            t_src = os.readlink(src_path)
            t_dst = os.readlink(dst_path)
            if t_src == t_dst:
                return True, "identical_bytes", f"100% identical symlink (target -> '{t_src}')"
            return (
                False,
                "content_diff",
                f"Symlink targets differ ('{t_src}' vs '{t_dst}')",
            )
        except OSError as e:
            return False, "type_diff", f"Could not read symlink target ({e})"

    src_is_dir = os.path.isdir(src_path)
    dst_is_dir = os.path.isdir(dst_path)
    if src_is_dir != dst_is_dir:
        return (
            False,
            "type_diff",
            "Type mismatch (macOS package/directory vs regular file)",
        )

    ext = os.path.splitext(src_path.rstrip(os.sep))[1].lower()
    is_meta_sensitive = ext in METADATA_SENSITIVE_EXTS
    strict_meta = strict_meta_for_types and is_meta_sensitive

    if is_package or src_is_dir:
        # Compare two atomic macOS package trees recursively (ignoring Finder junk)
        def collect_bundle_map(root_dir: str) -> dict[str, str]:
            mapping: dict[str, str] = {}
            visited_dirs: set[tuple[int, int]] = set()
            for dp, dnames, fns in os.walk(root_dir, topdown=True, followlinks=follow_symlinks):
                if follow_symlinks:
                    try:
                        st_d = os.stat(dp)
                        dir_id = (st_d.st_dev, st_d.st_ino)
                        if dir_id in visited_dirs:
                            dnames[:] = []
                            continue
                        visited_dirs.add(dir_id)
                    except OSError:
                        dnames[:] = []
                        continue
                for fn in fns:
                    if is_ignored_junk_file(fn):
                        continue
                    fp = os.path.join(dp, fn)
                    rel = os.path.relpath(fp, root_dir)
                    mapping[rel] = fp
            return mapping

        src_map = collect_bundle_map(src_path)
        dst_map = collect_bundle_map(dst_path)
        if set(src_map.keys()) != set(dst_map.keys()):
            return (
                False,
                "bundle_diff",
                f"Package internal files differ ({len(src_map)} vs {len(dst_map)} files)",
            )

        for rel in sorted(src_map.keys()):
            if stop_check is not None and stop_check():
                raise MergeCancelledError("Package verification cancelled by user")
            s_sub = src_map[rel]
            d_sub = dst_map[rel]
            if (os.path.islink(s_sub) or os.path.islink(d_sub)) and not follow_symlinks:
                if not (os.path.islink(s_sub) and os.path.islink(d_sub) and os.readlink(s_sub) == os.readlink(d_sub)):
                    return False, "bundle_diff", f"Package internal symlink '{rel}' differs"
                continue
            ok, cat, msg = _compare_two_regular_files(
                s_sub,
                d_sub,
                strict_meta=strict_meta,
                use_quick_prehash=use_quick_prehash,
                ext=ext,
                hash_cache=hash_cache,
                mtime_tolerance=mtime_tolerance,
                stop_check=stop_check,
            )
            if not ok:
                return False, cat, f"Inside package ({rel}): {msg}"

        if strict_meta:
            if abs(os.stat(src_path).st_mtime - os.stat(dst_path).st_mtime) > mtime_tolerance:
                return False, "meta_diff", f"Package modified date differs ({ext})"
            if get_xattr_signature(src_path) != get_xattr_signature(dst_path):
                return False, "meta_diff", f"Package Finder tags/xattrs differ ({ext})"
    else:
        ok, cat, msg = _compare_two_regular_files(
            src_path,
            dst_path,
            strict_meta=strict_meta,
            use_quick_prehash=use_quick_prehash,
            ext=ext,
            hash_cache=hash_cache,
            mtime_tolerance=mtime_tolerance,
            stop_check=stop_check,
        )
        if not ok:
            return False, cat, msg

    # Check 2 (macOS openrsync): Run dual verification when openrsync/rsync is available & enabled.
    # Skipped when follow_symlinks=True on a symlink so rsync compares content rather than link itself.
    has_rsync = (
        use_openrsync
        and (get_rsync_binary() is not None)
        and not (follow_symlinks and (os.path.islink(src_path) or os.path.islink(dst_path)))
    )
    if has_rsync:
        if stop_check is not None and stop_check():
            raise MergeCancelledError("Verification cancelled by user")
        rsync_mod_win = int(round(mtime_tolerance)) if mtime_tolerance > 1.0 else 0
        # Python already verified strict mtime and filtered xattrs excluding IGNORED_XATTR_NAMES;
        # run openrsync with strict_meta=False (-acni) as an independent byte/size cross-check so
        # ephemeral Preview/Finder xattrs (e.g., com.apple.lastuseddate#PS) do not cause false diffs.
        rsync_ok, rsync_msg = run_openrsync_dry_check(
            src_path,
            dst_path,
            strict_meta=False,
            is_package=(is_package or src_is_dir),
            modify_window=rsync_mod_win,
            stop_check=stop_check,
        )
        if not rsync_ok:
            return (
                False,
                "rsync_diff",
                f"Python SHA-256 matched, but {rsync_msg} -> treated as different",
            )

    engine_label = "Python SHA-256 & openrsync" if has_rsync else "Python Size + SHA-256"
    kind_label = "package " if (is_package or src_is_dir) else ""

    if strict_meta:
        return (
            True,
            "identical_strict",
            f"100% identical {kind_label}({engine_label} + metadata match for {ext})",
        )
    if is_meta_sensitive and not strict_meta_for_types:
        return (
            True,
            "identical_bytes",
            f"100% identical {kind_label}bytes ({engine_label} match; "
            f"strict metadata sub-toggle OFF for {ext})",
        )
    return (
        True,
        "identical_bytes",
        f"100% identical {kind_label}bytes ({engine_label} match; "
        f"timestamp drift ignored for standard type {ext or 'no-ext'})",
    )


def get_next_numbered_path(
    target_folder: str,
    original_filename: str,
    start_index: int = 2,
    reserved_paths: set[str] | None = None,
    case_sensitive: bool | None = None,
    suffix_style: str = "numbered",
    source_tag: str = "",
) -> tuple[str, str]:
    """
    Generates a collision-free conflict filename before the extension without stacking
    ugly suffixes like 'photo (2) (2).jpg'.

    Supported suffix styles:
      - 'numbered':   'photo (2).jpg' -> if input already ends in ' (2)', steps to 'photo (3).jpg'
      - 'underscore': 'photo_2.jpg'   -> if input already ends in '_2', steps to 'photo_3.jpg'
      - 'source_tag': 'photo (from SourceName).jpg' -> falls back to '(from SourceName 2)' if taken

    Returns:
        tuple[str, str]: (full_candidate_path, candidate_filename).
    """
    if case_sensitive is None:
        case_sensitive = is_path_case_sensitive(target_folder)
    base_name, ext = os.path.splitext(original_filename)

    def _is_taken(cand_path: str) -> bool:
        norm_candidate = normalize_collision_key(cand_path, case_sensitive)
        in_reserved = reserved_paths is not None and norm_candidate in reserved_paths
        return os.path.lexists(cand_path) or in_reserved

    if suffix_style == "source_tag" and source_tag:
        safe_tag = re.sub(r'[\\/:*?"<>|]+', "_", source_tag).strip() or "Source"
        clean_base = re.sub(r"\s*\(from [^)]+\)$", "", base_name)
        cand_name = f"{clean_base} (from {safe_tag}){ext}"
        cand_path = os.path.join(target_folder, cand_name)
        if not _is_taken(cand_path):
            return cand_path, cand_name
        counter = start_index
        while True:
            cand_name = f"{clean_base} (from {safe_tag} {counter}){ext}"
            cand_path = os.path.join(target_folder, cand_name)
            if not _is_taken(cand_path):
                return cand_path, cand_name
            counter += 1

    if suffix_style == "underscore":
        m = re.match(r"^(.*?)_(\d+)$", base_name)
        if m and int(m.group(2)) >= 2:
            clean_base = m.group(1)
            counter = max(start_index, int(m.group(2)) + 1)
        else:
            clean_base = base_name
            counter = start_index
        while True:
            cand_name = f"{clean_base}_{counter}{ext}"
            cand_path = os.path.join(target_folder, cand_name)
            if not _is_taken(cand_path):
                return cand_path, cand_name
            counter += 1

    # Default 'numbered' style: strip trailing ' (N)' when N >= 2 so (2) increments to (3)
    m = re.match(r"^(.*?)\s*\((\d+)\)$", base_name)
    if m and int(m.group(2)) >= 2:
        clean_base = m.group(1)
        counter = max(start_index, int(m.group(2)) + 1)
    else:
        clean_base = base_name
        counter = start_index

    while True:
        candidate_name = f"{clean_base} ({counter}){ext}"
        candidate_path = os.path.join(target_folder, candidate_name)
        if not _is_taken(candidate_path):
            return candidate_path, candidate_name
        counter += 1


def _copy_xattrs(src_path: str, dst_path: str, follow_symlinks: bool = True):
    """
    Replicates extended attributes (Finder tags, FinderInfo, resource forks) in-process
    after chunked Python copies, safely ignoring unsupported attributes on FAT32/exFAT.
    """
    if platform.system() == "Darwin" and _LISTXATTR and _GETXATTR and _SETXATTR:
        try:
            opts = 0 if follow_symlinks else 1
            src_b = os.fsencode(src_path)
            dst_b = os.fsencode(dst_path)
            list_sz = _LISTXATTR(src_b, None, 0, opts)
            if list_sz <= 0:
                return
            name_buf = ctypes.create_string_buffer(list_sz)
            got = _LISTXATTR(src_b, name_buf, list_sz, opts)
            if got <= 0:
                return
            for raw_name in name_buf.raw[:got].split(b"\x00"):
                if not raw_name:
                    continue
                val_sz = _GETXATTR(src_b, raw_name, None, 0, 0, opts)
                if val_sz < 0:
                    continue
                if val_sz == 0:
                    _SETXATTR(dst_b, raw_name, b"", 0, 0, 0)
                else:
                    val_buf = ctypes.create_string_buffer(val_sz)
                    v_got = _GETXATTR(src_b, raw_name, val_buf, val_sz, 0, opts)
                    if v_got >= 0:
                        _SETXATTR(dst_b, raw_name, val_buf, v_got, 0, 0)
        except Exception:
            pass
        return

    if hasattr(os, "listxattr") and hasattr(os, "getxattr") and hasattr(os, "setxattr"):
        try:
            for name in os.listxattr(src_path, follow_symlinks=follow_symlinks):
                try:
                    val = os.getxattr(src_path, name, follow_symlinks=follow_symlinks)
                    os.setxattr(dst_path, name, val, follow_symlinks=False)
                except OSError:
                    pass
        except OSError:
            pass


def _copy_regular_file_chunked(
    src_file: str,
    dst_file: str,
    progress_cb=None,
    stop_check=None,
):
    """
    Streams a regular file in 2 MB chunks into a short hidden staging filename inside
    the destination folder, then atomically renames into place. Guarantees Stop or I/O
    errors never leave a half-written file or hit 255-byte ENAMETOOLONG limits.
    """
    dst_dir = os.path.dirname(dst_file)
    tmp_dst = os.path.join(dst_dir, f".fm_tmp_{uuid.uuid4().hex[:12]}")
    try:
        with open(src_file, "rb") as f_in, open(tmp_dst, "wb") as f_out:
            while True:
                if stop_check is not None and stop_check():
                    raise MergeCancelledError("Transfer cancelled mid-file")
                buf = f_in.read(STREAM_COPY_CHUNK_BYTES)
                if not buf:
                    break
                f_out.write(buf)
                if progress_cb is not None:
                    progress_cb(len(buf))
                if stop_check is not None and stop_check():
                    raise MergeCancelledError("Transfer cancelled mid-file")
        # Replicate xattrs before copystat so read-only source permissions (e.g., 0444) don't block setxattr
        _copy_xattrs(src_file, tmp_dst, follow_symlinks=True)
        try:
            shutil.copystat(src_file, tmp_dst)
        except OSError:
            pass
        os.replace(tmp_dst, dst_file)
    except Exception:
        if os.path.lexists(tmp_dst):
            try:
                os.remove(tmp_dst)
            except OSError:
                pass
        raise


def _copy_dir_tree_with_progress(
    eff_src: str,
    dst_path: str,
    follow_links: bool = False,
    progress_cb=None,
    stop_check=None,
):
    """
    Copies a large macOS package/bundle directory with byte-level intra-file progress
    and clean partial-tree rollback if cancelled mid-transfer.
    """
    visited_dirs: set[tuple[int, int]] = set()
    dir_stats: list[tuple[str, str]] = []
    try:
        os.makedirs(dst_path, exist_ok=True)
        dir_stats.append((eff_src, dst_path))
        for dirpath, dirnames, filenames in os.walk(eff_src, topdown=True, followlinks=follow_links):
            if stop_check is not None and stop_check():
                raise MergeCancelledError("Package transfer cancelled")
            if follow_links:
                try:
                    st_d = os.stat(dirpath)
                    d_id = (st_d.st_dev, st_d.st_ino)
                    if d_id in visited_dirs:
                        dirnames[:] = []
                        continue
                    visited_dirs.add(d_id)
                except OSError:
                    dirnames[:] = []
                    continue

            rel_dp = os.path.relpath(dirpath, eff_src)
            cur_dst_dir = dst_path if rel_dp == "." else os.path.join(dst_path, rel_dp)

            kept_dirs = []
            for dname in dirnames:
                s_sub = os.path.join(dirpath, dname)
                d_sub = os.path.join(cur_dst_dir, dname)
                if os.path.islink(s_sub) and not follow_links:
                    os.symlink(os.readlink(s_sub), d_sub)
                else:
                    os.makedirs(d_sub, exist_ok=True)
                    dir_stats.append((s_sub, d_sub))
                    kept_dirs.append(dname)
            dirnames[:] = kept_dirs

            for fname in filenames:
                if stop_check is not None and stop_check():
                    raise MergeCancelledError("Package transfer cancelled")
                s_f = os.path.join(dirpath, fname)
                d_f = os.path.join(cur_dst_dir, fname)
                if os.path.islink(s_f) and not follow_links:
                    os.symlink(os.readlink(s_f), d_f)
                elif os.path.isfile(s_f):
                    sz = os.path.getsize(s_f)
                    if sz > STREAM_PROGRESS_THRESHOLD:
                        _copy_regular_file_chunked(
                            s_f, d_f, progress_cb=progress_cb, stop_check=stop_check
                        )
                    else:
                        shutil.copyfile(s_f, d_f)
                        _copy_xattrs(s_f, d_f, follow_symlinks=True)
                        try:
                            shutil.copystat(s_f, d_f)
                        except OSError:
                            pass
                        if progress_cb is not None and sz > 0:
                            progress_cb(sz)

        # Restore folder timestamps/xattrs bottom-up after writing child files
        for s_d, d_d in reversed(dir_stats):
            try:
                shutil.copystat(s_d, d_d)
            except OSError:
                pass
            _copy_xattrs(s_d, d_d, follow_symlinks=True)
    except Exception:
        if os.path.lexists(dst_path):
            shutil.rmtree(dst_path, ignore_errors=True)
        raise


def perform_copy_item(
    src_path: str,
    dst_path: str,
    is_package: bool = False,
    use_apfs_clone: bool = True,
    symlink_policy: str = "skip",
    use_hardlink: bool = False,
    progress_cb=None,
    stop_check=None,
) -> str:
    """
    Copies a file, preserved symlink, or atomic macOS package directory. Supports same-volume
    hardlinks (regular files), macOS APFS copy-on-write clones (/bin/cp -cp / -Rcp), and
    chunked streaming with live intra-file progress & mid-file cancellation for giant items.

    Returns:
        str: Method label ("hardlink", "apfs_clone", "symlink_copy", "deref_copy", or "standard_copy").
    """
    follow_links = symlink_policy == "follow"
    if os.path.islink(src_path) and not follow_links:
        os.symlink(os.readlink(src_path), dst_path)
        return "symlink_copy"

    # When following a symlink, resolve real target path so cp/copytree copies actual content
    eff_src = os.path.realpath(src_path) if (os.path.islink(src_path) and follow_links) else src_path
    eff_is_dir = is_package or os.path.isdir(eff_src)

    dst_dir = os.path.dirname(dst_path)
    same_vol = are_on_same_volume(eff_src, dst_dir)

    if use_hardlink and not eff_is_dir and same_vol:
        try:
            os.link(eff_src, dst_path)
            return "hardlink"
        except OSError:
            pass

    if (
        use_apfs_clone
        and platform.system() == "Darwin"
        and same_vol
        and not (eff_is_dir and follow_links)
    ):
        try:
            cp_flags = ["-Rcp"] if eff_is_dir else ["-cp"]
            res = subprocess.run(
                ["/bin/cp"] + cp_flags + [eff_src, dst_path],
                capture_output=True,
                text=True,
                timeout=120,
            )
            if res.returncode == 0 and os.path.lexists(dst_path):
                return "apfs_clone"
        except Exception:
            pass
        # Clean up any partial clone artifact before falling back to standard copy
        if os.path.lexists(dst_path):
            try:
                if os.path.islink(dst_path):
                    os.unlink(dst_path)
                elif os.path.isdir(dst_path):
                    shutil.rmtree(dst_path, ignore_errors=True)
                else:
                    os.remove(dst_path)
            except OSError:
                pass

    # Stream giant single files & large bundles in chunks so Stop & MB/s updates remain live
    if not eff_is_dir:
        try:
            f_sz = os.path.getsize(eff_src)
        except OSError:
            f_sz = 0
        if f_sz > STREAM_PROGRESS_THRESHOLD or (progress_cb is not None and platform.system() != "Darwin"):
            _copy_regular_file_chunked(
                eff_src, dst_path, progress_cb=progress_cb, stop_check=stop_check
            )
            return "deref_copy" if (os.path.islink(src_path) and follow_links) else "standard_copy"
    else:
        pkg_sz = get_path_size_bytes(eff_src, is_package=True, follow_symlinks=follow_links)
        if pkg_sz > STREAM_PROGRESS_THRESHOLD:
            _copy_dir_tree_with_progress(
                eff_src,
                dst_path,
                follow_links=follow_links,
                progress_cb=progress_cb,
                stop_check=stop_check,
            )
            return "deref_copy" if (os.path.islink(src_path) and follow_links) else "standard_copy"

    # On macOS, shutil.copy2 drops extended attributes (Finder tags, resource forks).
    # /bin/cp -p (or -Rp / -RLp for bundles) preserves xattrs cleanly on <= 16 MB items.
    if platform.system() == "Darwin":
        try:
            if eff_is_dir:
                cp_flags = ["-RLp"] if follow_links else ["-Rp"]
            else:
                cp_flags = ["-p"]
            res = subprocess.run(
                ["/bin/cp"] + cp_flags + [eff_src, dst_path],
                capture_output=True,
                text=True,
            )
            if res.returncode == 0 and os.path.lexists(dst_path):
                return "deref_copy" if (os.path.islink(src_path) and follow_links) else "standard_copy"
        except Exception:
            pass
        if os.path.lexists(dst_path):
            try:
                if os.path.islink(dst_path):
                    os.unlink(dst_path)
                elif os.path.isdir(dst_path):
                    shutil.rmtree(dst_path, ignore_errors=True)
                else:
                    os.remove(dst_path)
            except OSError:
                pass

    # Fallback uses atomic chunked/tree copy + _copy_xattrs + guarded copystat so
    # unsupported BSD st_flags (e.g. APFS -> ExFAT chflags EINVAL) never abort the transfer
    # or leave an unverified orphan file at dst_path.
    if eff_is_dir:
        _copy_dir_tree_with_progress(
            eff_src,
            dst_path,
            follow_links=follow_links,
            progress_cb=progress_cb,
            stop_check=stop_check,
        )
    else:
        _copy_regular_file_chunked(
            eff_src, dst_path, progress_cb=progress_cb, stop_check=stop_check
        )
    return "deref_copy" if (os.path.islink(src_path) and follow_links) else "standard_copy"


def perform_move_item(
    src_path: str,
    dst_path: str,
    is_package: bool = False,
    verify_cross_vol: bool = True,
    symlink_policy: str = "skip",
    progress_cb=None,
    stop_check=None,
    status_cb=None,
) -> str:
    """
    Moves a file, preserved symlink, or atomic macOS package directory.
    - For 'preserve' symlinks: moves the symlink itself (never dereferencing target).
    - For 'follow' symlinks: safely copies the target payload into Destination, verifies
      SHA-256 if cross-volume, and unlinks ONLY the Source symlink (leaving external targets intact).
    - For cross-volume regular files/packages: chunk-copies with live progress -> verifies
      SHA-256 -> deletes source (or cleans up unverified target on cancel/mismatch).

    Returns:
        str: Method label ("symlink_move", "deref_move", "same_vol_move",
             "verified_cross_vol_move", or "standard_move").
    """
    follow_links = symlink_policy == "follow"
    if os.path.islink(src_path):
        if not follow_links:
            dst_dir = os.path.dirname(dst_path)
            if are_on_same_volume(src_path, dst_dir):
                shutil.move(src_path, dst_path)
            else:
                os.symlink(os.readlink(src_path), dst_path)
                os.unlink(src_path)
            return "symlink_move"

        # Follow & Copy Target mode in Move: copy real target to dst_path, verify digest, remove ONLY source symlink
        real_src = os.path.realpath(src_path)
        real_is_pkg = is_package or os.path.isdir(real_src)
        perform_copy_item(
            src_path,
            dst_path,
            is_package=real_is_pkg,
            use_apfs_clone=False,
            symlink_policy="follow",
            progress_cb=progress_cb,
            stop_check=stop_check,
        )
        if verify_cross_vol:
            if status_cb:
                status_cb("Verifying target SHA-256...")
            try:
                src_digest = compute_item_digest(
                    real_src, is_package=real_is_pkg, follow_symlinks=True, stop_check=stop_check
                )
                dst_digest = compute_item_digest(
                    dst_path, is_package=real_is_pkg, follow_symlinks=True, stop_check=stop_check
                )
            except Exception:
                try:
                    if os.path.isdir(dst_path):
                        shutil.rmtree(dst_path, ignore_errors=True)
                    elif os.path.lexists(dst_path):
                        os.remove(dst_path)
                except OSError:
                    pass
                raise
            if src_digest != dst_digest:
                try:
                    if os.path.isdir(dst_path):
                        shutil.rmtree(dst_path, ignore_errors=True)
                    elif os.path.lexists(dst_path):
                        os.remove(dst_path)
                except OSError:
                    pass
                raise IOError(
                    f"Target SHA-256 verification failed for symlink '{os.path.basename(src_path)}'; source symlink preserved."
                )
        os.unlink(src_path)
        return "deref_move"

    dst_dir = os.path.dirname(dst_path)
    same_vol = are_on_same_volume(src_path, dst_dir)
    if same_vol:
        shutil.move(src_path, dst_path)
        return "same_vol_move"

    # Cross-volume move: copy with intra-file progress -> optionally verify SHA-256 -> delete source
    perform_copy_item(
        src_path,
        dst_path,
        is_package=is_package,
        use_apfs_clone=False,
        symlink_policy=symlink_policy,
        progress_cb=progress_cb,
        stop_check=stop_check,
    )
    if verify_cross_vol:
        if status_cb:
            status_cb("Verifying cross-volume SHA-256...")
        try:
            # Match perform_copy_item's symlink dereferencing so bundles with internal symlinks verify cleanly
            src_digest = compute_item_digest(
                src_path, is_package=is_package, follow_symlinks=follow_links, stop_check=stop_check
            )
            dst_digest = compute_item_digest(
                dst_path, is_package=is_package, follow_symlinks=follow_links, stop_check=stop_check
            )
        except Exception:
            # Remove unverified partial destination before propagating cancel/I/O error; source remains intact
            try:
                if os.path.islink(dst_path):
                    os.unlink(dst_path)
                elif os.path.isdir(dst_path):
                    shutil.rmtree(dst_path, ignore_errors=True)
                elif os.path.lexists(dst_path):
                    os.remove(dst_path)
            except OSError:
                pass
            raise
        if src_digest != dst_digest:
            try:
                if os.path.islink(dst_path):
                    os.unlink(dst_path)
                elif os.path.isdir(dst_path):
                    shutil.rmtree(dst_path, ignore_errors=True)
                elif os.path.lexists(dst_path):
                    os.remove(dst_path)
            except OSError:
                pass
            raise IOError(
                f"Cross-volume SHA-256 verification failed for '{os.path.basename(src_path)}'; "
                f"original source file preserved safely."
            )

    if is_package or os.path.isdir(src_path):
        shutil.rmtree(src_path)
    else:
        os.remove(src_path)
    return "verified_cross_vol_move" if verify_cross_vol else "standard_move"


class CustomButton(tk.Frame):
    """
    Custom flat button widget ensuring reliable contrast, crisp 1px Frame borders
    (avoiding macOS Tk 9.0 tk.Label highlightthickness clipping artifacts), and
    symmetrical vertical text alignment across macOS Dark/Light modes.
    """

    def __init__(
        self,
        master,
        text,
        command=None,
        bg="#2D2D3A",
        fg="#F3F4F6",
        hover_bg="#3B3B4C",
        disabled_bg="#22222C",
        disabled_fg="#5C5C6E",
        border_color=None,
        disabled_border=None,
        font=(UI_FONT, 10, "bold"),
        padx=12,
        pady=6,
        **kwargs,
    ):
        self.normal_border = border_color or hover_bg
        if disabled_border is not None:
            self.disabled_border = disabled_border
        else:
            is_dark_dis = (
                len(disabled_bg) == 7
                and disabled_bg.startswith("#")
                and int(disabled_bg[1:3], 16) < 128
            )
            self.disabled_border = "#303648" if is_dark_dis else "#CBD5E1"
        self.command = command
        self.normal_bg = bg
        self.normal_fg = fg
        self.hover_bg = hover_bg
        self.disabled_bg = disabled_bg
        self.disabled_fg = disabled_fg
        self.is_disabled = False
        self._pressed = False
        self._padx = padx
        self._pady = pady

        cursor = "pointinghand" if platform.system() == "Darwin" else "hand2"
        super().__init__(
            master,
            bg=self.normal_border,
            bd=0,
            relief="flat",
            highlightthickness=0,
            cursor=cursor,
        )
        self._inner = tk.Frame(self, bg=bg, bd=0, relief="flat", highlightthickness=0, cursor=cursor)
        self._inner.pack(fill="both", expand=True, padx=1, pady=1)

        lbl_anchor = kwargs.pop("anchor", "center")
        self._label = tk.Label(
            self._inner,
            text=text,
            bg=bg,
            fg=fg,
            font=font,
            padx=0,
            pady=0,
            bd=0,
            relief="flat",
            highlightthickness=0,
            anchor=lbl_anchor,
            cursor=cursor,
            **kwargs,
        )
        self._label.pack(
            fill="both",
            expand=True,
            padx=padx,
            pady=self._calc_symmetrical_pady(pady),
        )

        for w in (self, self._inner, self._label):
            w.bind("<Enter>", self._on_enter)
            w.bind("<Leave>", self._on_leave)
            # Fire on ButtonRelease-1 so dialogs/popups open after mouse-up completes instead of mid-press
            w.bind("<ButtonPress-1>", self._on_press)
            w.bind("<ButtonRelease-1>", self._on_release)

    @staticmethod
    def _calc_symmetrical_pady(pady):
        if isinstance(pady, tuple):
            return pady
        # On macOS CoreText, .AppleSystemUIFont ascent includes extra top leading above
        # capitals; shifting 1px upward centers uppercase/title button labels symmetrically.
        if platform.system() == "Darwin" and isinstance(pady, int) and pady >= 2:
            return (pady - 1, pady + 1)
        return pady

    def _pointer_inside_self(self) -> bool:
        try:
            px, py = self.winfo_pointerxy()
            rx, ry = self.winfo_rootx(), self.winfo_rooty()
            return (rx <= px < rx + self.winfo_width()) and (ry <= py < ry + self.winfo_height())
        except Exception:
            return False

    def _on_enter(self, event=None):
        if not self.is_disabled:
            self._inner.config(bg=self.hover_bg)
            self._label.config(bg=self.hover_bg)

    def _on_leave(self, event=None):
        if not self.is_disabled and not self._pointer_inside_self():
            self._inner.config(bg=self.normal_bg)
            self._label.config(bg=self.normal_bg)

    def _on_press(self, event=None):
        if not self.is_disabled:
            self._pressed = True

    def _on_release(self, event=None):
        if self.is_disabled or not self._pressed:
            self._pressed = False
            return
        self._pressed = False
        if not self._pointer_inside_self():
            return
        if self.command:
            # Dismiss any active tooltip before command() opens a blocking OS dialog or popup
            ToolTip.hide_active()
            self.command()

    def set_state(self, state: str):
        self._pressed = False
        if state == "disabled":
            self.is_disabled = True
            super().config(bg=self.disabled_border, cursor="arrow")
            self._inner.config(bg=self.disabled_bg, cursor="arrow")
            self._label.config(bg=self.disabled_bg, fg=self.disabled_fg, cursor="arrow")
        else:
            self.is_disabled = False
            cur = "pointinghand" if platform.system() == "Darwin" else "hand2"
            super().config(bg=self.normal_border, cursor=cur)
            self._inner.config(bg=self.normal_bg, cursor=cur)
            self._label.config(bg=self.normal_bg, fg=self.normal_fg, cursor=cur)

    def set_text(self, text: str):
        self._label.config(text=text)

    def set_image(self, image):
        self._label.config(image=image)

    def set_palette(self, bg: str, fg: str, hover_bg: str, border_color: str | None = None):
        self.normal_bg = bg
        self.normal_fg = fg
        self.hover_bg = hover_bg
        self.normal_border = border_color or hover_bg
        if not self.is_disabled:
            super().config(bg=self.normal_border)
            self._inner.config(bg=self.normal_bg)
            self._label.config(bg=self.normal_bg, fg=self.normal_fg)

    def cget(self, key: str):
        if key in ("text", "textvariable", "image", "compound", "font", "fg", "foreground", "anchor", "justify", "wraplength"):
            return self._label.cget(key)
        if key in ("bg", "background"):
            return self._inner.cget("bg")
        return super().cget(key)

    def config(self, cnf=None, **kwargs):
        if isinstance(cnf, dict):
            merged = dict(cnf)
            merged.update(kwargs)
            kwargs = merged
            cnf = None
        if not kwargs and cnf is None:
            return super().configure()
        if isinstance(cnf, str):
            return self._label.configure(cnf) if cnf in (
                "text", "textvariable", "image", "compound", "font", "fg", "foreground", "anchor", "justify", "wraplength"
            ) else super().configure(cnf)

        req_state = kwargs.pop("state", None)
        if req_state is not None:
            self.set_state(req_state)

        if "fg" in kwargs or "foreground" in kwargs:
            new_fg = kwargs.pop("fg", kwargs.pop("foreground", None))
            if new_fg is not None:
                self.normal_fg = new_fg
                if not self.is_disabled:
                    self._label.config(fg=new_fg)

        if "bg" in kwargs or "background" in kwargs:
            new_bg = kwargs.pop("bg", kwargs.pop("background", None))
            if new_bg is not None:
                self.normal_bg = new_bg
                if not self.is_disabled:
                    self._inner.config(bg=new_bg)
                    self._label.config(bg=new_bg)

        repack_pad = False
        if "padx" in kwargs:
            self._padx = kwargs.pop("padx")
            repack_pad = True
        if "pady" in kwargs:
            self._pady = kwargs.pop("pady")
            repack_pad = True
        if repack_pad:
            self._label.pack_configure(padx=self._padx, pady=self._calc_symmetrical_pady(self._pady))

        lbl_keys = ("text", "textvariable", "image", "compound", "font", "anchor", "justify", "wraplength")
        lbl_kw = {k: kwargs.pop(k) for k in list(kwargs.keys()) if k in lbl_keys}
        if lbl_kw:
            self._label.config(**lbl_kw)
        if kwargs:
            return super().configure(**kwargs)
        return None

    configure = config


class AutoScrollbar(ttk.Scrollbar):
    """
    Native OS scrollbar (Dark/Light-aware on macOS Sequoia) that automatically
    hides via grid_remove() when the scrollable content already fits cleanly.
    """

    def __init__(self, master=None, **kw):
        super().__init__(master, **kw)
        self._is_shown = False
        self._flip_count = 0
        self._last_flip_t = 0.0
        self._latched = False
        self._pending_toggle_id = None

    def grid_configure(self, cnf={}, **kw):
        self._is_shown = True
        return super().grid_configure(cnf, **kw)

    grid = grid_configure

    def grid_remove(self):
        self._is_shown = False
        return super().grid_remove()

    def _apply_visibility(self, show: bool):
        self._pending_toggle_id = None
        try:
            if not self.winfo_exists() or self._latched or show == self._is_shown:
                return
            # Circuit-breaker over a 2s window across both show and hide transitions prevents macOS Aqua relayout loops.
            now = time.monotonic()
            if now - self._last_flip_t < 2.0:
                self._flip_count += 1
            else:
                self._flip_count = 0
            self._last_flip_t = now
            if self._flip_count >= 4:
                self._latched = True
                if not self._is_shown:
                    self.grid()
                return
            if show:
                self.grid()
            else:
                self.grid_remove()
        except Exception:
            pass

    def set(self, lo, hi):
        try:
            # Defer grid/grid_remove to after_idle so geometry changes never re-enter synchronously mid-layout.
            target_show = not (float(lo) <= 0.0 and float(hi) >= 1.0)
            if not self._latched:
                if self._pending_toggle_id is not None:
                    try:
                        self.after_cancel(self._pending_toggle_id)
                    except Exception:
                        pass
                    self._pending_toggle_id = None
                if target_show != self._is_shown:
                    self._pending_toggle_id = self.after_idle(self._apply_visibility, target_show)
        except Exception:
            pass
        super().set(lo, hi)


class SegmentedControl(tk.Frame):
    """
    Modern segmented pill control synchronized bidirectionally with a tk.StringVar,
    replacing macOS Aqua indicatoron=False radiobuttons that fail to show active state.
    """

    def __init__(
        self,
        master,
        variable: tk.StringVar,
        options: list[tuple[str, str]],
        theme: dict,
        command=None,
        font=None,
        padx: int = 9,
        pady: int = 4,
        equal_width: bool = True,
        active_bg: str | None = None,
        active_fg: str = "#FFFFFF",
        inactive_bg: str | None = None,
        border_color: str | None = None,
    ):
        self.theme = theme
        self.variable = variable
        self.command = command
        self.is_disabled = False
        self.active_bg = active_bg
        self.active_fg = active_fg
        self.inactive_bg = inactive_bg
        self._normal_border = border_color or theme["border"]
        self._items: list[tuple[tk.Frame, tk.Label, str]] = []
        self._hovered_val: str | None = None
        # Maps option values to optional (inactive_or_hover_fg, active_fg) overrides
        self._custom_fg: dict[str, tuple[str | None, str | None]] = {}
        self._custom_active_bg: dict[str, str] = {}

        init_inact_bg = inactive_bg or theme.get("subcard_bg", theme["card_bg"])
        super().__init__(
            master,
            bg=init_inact_bg,
            highlightthickness=1,
            highlightbackground=self._normal_border,
            bd=0,
        )
        use_font = font or theme.get("fonts", {}).get("control_bold", (UI_FONT, 9, "bold"))
        cursor = "pointinghand" if platform.system() == "Darwin" else "hand2"
        sym_pady = CustomButton._calc_symmetrical_pady(pady)

        for idx, (label_txt, val) in enumerate(options):
            cell = tk.Frame(
                self,
                bg=init_inact_bg,
                bd=0,
                highlightthickness=0,
                cursor=cursor,
            )
            cell.grid(row=0, column=idx, sticky="nsew")
            lbl = tk.Label(
                cell,
                text=label_txt,
                font=use_font,
                padx=0,
                pady=0,
                bd=0,
                highlightthickness=0,
                anchor="center",
                cursor=cursor,
            )
            lbl.pack(fill="both", expand=True, padx=padx, pady=sym_pady)
            if equal_width:
                self.grid_columnconfigure(idx, weight=1, uniform="seg")
            else:
                self.grid_columnconfigure(idx, weight=1)
            for w in (cell, lbl):
                w.bind("<Button-1>", lambda e, v=val: self._on_click(v))
                w.bind("<Enter>", lambda e, v=val: self._on_enter(v))
                w.bind("<Leave>", lambda e, v=val, c=cell: self._on_leave(v, c))
            self._items.append((cell, lbl, val))

        self.grid_rowconfigure(0, weight=1)
        self._trace_id = self.variable.trace_add("write", lambda *_: self._refresh())
        self.bind("<Destroy>", self._on_destroy, add="+")
        self._refresh()

    def _on_destroy(self, event=None):
        if event is None or event.widget is self:
            try:
                self.variable.trace_remove("write", self._trace_id)
            except Exception:
                pass

    def _on_click(self, val: str):
        if self.is_disabled:
            return
        if self.variable.get() != val:
            self.variable.set(val)
        if self.command:
            self.command()

    def _on_enter(self, val: str):
        if not self.is_disabled:
            self._hovered_val = val
            self._refresh()

    def _on_leave(self, val: str, cell: tk.Frame):
        if self._hovered_val == val:
            try:
                px, py = cell.winfo_pointerxy()
                rx, ry = cell.winfo_rootx(), cell.winfo_rooty()
                if (rx <= px < rx + cell.winfo_width()) and (ry <= py < ry + cell.winfo_height()):
                    return
            except Exception:
                pass
            self._hovered_val = None
            self._refresh()

    def set_option_label(self, value: str, label_text: str):
        for _, lbl, val in self._items:
            if val == value and lbl.winfo_exists():
                if lbl.cget("text") != label_text:
                    lbl.config(text=label_text)
                break

    def set_option_fg(
        self,
        value: str,
        fg_color: str | None = None,
        active_fg_color: str | None = None,
    ):
        new_entry = (fg_color, active_fg_color) if (fg_color or active_fg_color) else None
        if self._custom_fg.get(value) != new_entry:
            if new_entry is None:
                self._custom_fg.pop(value, None)
            else:
                self._custom_fg[value] = new_entry
            self._refresh()

    def set_option_active_bg(self, value: str, bg_color: str | None = None):
        if bg_color is None:
            self._custom_active_bg.pop(value, None)
        else:
            self._custom_active_bg[value] = bg_color
        self._refresh()

    def set_inactive_bg(self, bg_color: str | None):
        if self.inactive_bg != bg_color:
            self.inactive_bg = bg_color
            if self.winfo_exists():
                super().config(bg=bg_color or self.theme.get("subcard_bg", self.theme["card_bg"]))
            self._refresh()

    def set_border_color(self, border_color: str | None):
        self._normal_border = border_color or self.theme["border"]
        if not self.is_disabled and self.winfo_exists():
            super().config(highlightbackground=self._normal_border)

    def set_tooltips(self, tooltips: dict[str, str], wraplength: int = 380) -> dict[str, "ToolTip"]:
        """
        Attaches an independent ToolTip to each segment container by option value so
        hovering individual buttons shows button-specific help instead of a shared Frame tooltip.
        """
        tip_map: dict[str, ToolTip] = {}
        for cell, _, val in self._items:
            text = tooltips.get(val)
            if text:
                tip_map[val] = ToolTip(cell, text, self.theme, wraplength=wraplength)
        return tip_map

    def _refresh(self):
        if not self.winfo_exists():
            return
        t = self.theme
        cur = self.variable.get()
        inact_bg = self.inactive_bg or t.get("subcard_bg", t["card_bg"])
        for cell, lbl, val in self._items:
            if not lbl.winfo_exists():
                continue
            is_active = val == cur
            custom_pair = self._custom_fg.get(val)
            custom_fg = custom_pair[0] if custom_pair else None
            custom_active_fg = (custom_pair[1] or custom_fg) if custom_pair else None
            if self.is_disabled:
                bg = t.get("accent_subtle", t["btn_disabled_bg"]) if is_active else t["btn_disabled_bg"]
                fg = t["btn_disabled_fg"]
            elif is_active:
                bg = self._custom_active_bg.get(val) or self.active_bg or t["btn_accent_bg"]
                fg = custom_active_fg or self.active_fg
            elif self._hovered_val == val:
                bg = t["btn_hover"]
                fg = custom_fg or t["fg"]
            else:
                bg = inact_bg
                fg = custom_fg or t["fg_muted"]
            cell.config(bg=bg)
            lbl.config(bg=bg, fg=fg)

    def set_state(self, state: str):
        self.is_disabled = state == "disabled"
        cur = "arrow" if self.is_disabled else ("pointinghand" if platform.system() == "Darwin" else "hand2")
        bdr = self.theme.get("disabled_border", self.theme["border"]) if self.is_disabled else self._normal_border
        super().config(highlightbackground=bdr)
        for cell, lbl, _ in self._items:
            cell.config(cursor=cur)
            lbl.config(cursor=cur)
        self._refresh()

    def config(self, **kwargs):
        if "state" in kwargs:
            self.set_state(kwargs.pop("state"))
        if kwargs:
            super().config(**kwargs)

    configure = config


class FlatDropdown(tk.Frame):
    """
    Theme-matched flat dropdown button backed by a 1px Frame border, Label, vector
    Canvas chevron indicator (preventing macOS symbol-font height bloat), and system
    tk.Menu — eliminating macOS Aqua NSPopUpButton outer halos and alignment drift.
    """

    def __init__(
        self,
        master,
        variable: tk.StringVar,
        options: list[tuple[str, str]],
        theme: dict,
        command=None,
        font=None,
        padx: int = 8,
        pady: int = 4,
        width: int | None = 14,
    ):
        self.theme = theme
        self.variable = variable
        self.command = command
        self._on_select_cb = None
        self.is_disabled = False
        self._pressed = False
        self._dropdown_options: list[tuple[str, str]] = []
        self._label_map: dict[str, str] = {}
        self._display_var = tk.StringVar(value="")

        use_font = font or theme.get("fonts", {}).get("control", (UI_FONT, 9))
        cursor = "pointinghand" if platform.system() == "Darwin" else "hand2"
        sym_pady = CustomButton._calc_symmetrical_pady(pady)

        super().__init__(
            master,
            bg=theme["border"],
            bd=0,
            relief="flat",
            highlightthickness=0,
            cursor=cursor,
        )
        self._inner = tk.Frame(
            self,
            bg=theme["btn_bg"],
            bd=0,
            relief="flat",
            highlightthickness=0,
            cursor=cursor,
        )
        self._inner.pack(fill="both", expand=True, padx=1, pady=1)

        lbl_kw: dict = {
            "textvariable": self._display_var,
            "font": use_font,
            "bg": theme["btn_bg"],
            "fg": theme["fg"],
            "anchor": "w",
            "padx": 0,
            "pady": 0,
            "bd": 0,
            "highlightthickness": 0,
            "cursor": cursor,
        }
        if width is not None:
            lbl_kw["width"] = width
        self._label = tk.Label(self._inner, **lbl_kw)
        self._arrow = tk.Canvas(
            self._inner,
            width=9,
            height=11,
            bg=theme["btn_bg"],
            bd=0,
            highlightthickness=0,
            cursor=cursor,
        )
        self._draw_chevron(theme["fg_muted"])
        self._arrow.pack(side="right", anchor="center", padx=(3, padx))
        self._label.pack(side="left", fill="both", expand=True, padx=(padx, 2), pady=sym_pady)

        if platform.system() == "Darwin":
            self._menu = tk.Menu(self, tearoff=0)
        else:
            self._menu = tk.Menu(
                self,
                tearoff=0,
                bg=theme["card_bg"],
                fg=theme["fg"],
                activebackground=theme["btn_accent_bg"],
                activeforeground="#FFFFFF",
                font=use_font,
            )

        for w in (self, self._inner, self._label, self._arrow):
            w.bind("<Enter>", self._on_enter)
            w.bind("<Leave>", self._on_leave)
            w.bind("<ButtonPress-1>", self._on_press)
            w.bind("<ButtonRelease-1>", self._on_release)

        self._trace_id = self.variable.trace_add("write", lambda *_: self._sync_display())
        self.bind("<Destroy>", self._on_destroy, add="+")
        self.set_options(options)

    def _draw_chevron(self, color: str):
        if not self._arrow.winfo_exists():
            return
        self._arrow.delete("all")
        self._arrow.create_line(
            1.5, 4.2, 4.5, 7.2, 7.5, 4.2,
            fill=color,
            width=1.4,
            capstyle="round",
            joinstyle="round",
        )

    def _on_destroy(self, event=None):
        if event is None or event.widget is self:
            try:
                self.variable.trace_remove("write", self._trace_id)
            except Exception:
                pass

    def _pointer_inside_self(self) -> bool:
        try:
            px, py = self.winfo_pointerxy()
            rx, ry = self.winfo_rootx(), self.winfo_rooty()
            return (rx <= px < rx + self.winfo_width()) and (ry <= py < ry + self.winfo_height())
        except Exception:
            return False

    def _on_enter(self, event=None):
        if not self.is_disabled:
            hv = self.theme["btn_hover"]
            self._inner.config(bg=hv)
            self._label.config(bg=hv)
            self._arrow.config(bg=hv)
            self._draw_chevron(self.theme["fg"])

    def _on_leave(self, event=None):
        if not self.is_disabled and not self._pointer_inside_self():
            bg = self.theme["btn_bg"]
            self._inner.config(bg=bg)
            self._label.config(bg=bg)
            self._arrow.config(bg=bg)
            self._draw_chevron(self.theme["fg_muted"])

    def _on_press(self, event=None):
        if not self.is_disabled:
            ToolTip.hide_active()
            self._pressed = True

    def _on_release(self, event=None):
        if self.is_disabled or not self._pressed:
            self._pressed = False
            return
        self._pressed = False
        if not self._pointer_inside_self():
            return
        x = self.winfo_rootx()
        y = self.winfo_rooty() + self.winfo_height() + 2
        self._menu.tk_popup(x, y)

    def set_options(self, options: list[tuple[str, str]], on_select=None):
        self._dropdown_options = list(options)
        self._label_map = {val: lbl for lbl, val in self._dropdown_options}
        if on_select is not None:
            self._on_select_cb = on_select
        self._menu.delete(0, "end")
        for lbl, val in self._dropdown_options:
            self._menu.add_radiobutton(
                label=lbl,
                variable=self._display_var,
                value=lbl,
                command=lambda v=val: self._select_value(v),
            )
        self._sync_display()

    def _sync_display(self):
        if not self.winfo_exists():
            return
        cur = self.variable.get()
        self._display_var.set(self._label_map.get(cur, cur))

    def _select_value(self, val: str):
        if self.is_disabled:
            return
        self.variable.set(val)
        cb = self._on_select_cb or self.command
        if cb:
            try:
                cb(val)
            except TypeError:
                cb()

    def set_state(self, state: str):
        self.is_disabled = state == "disabled"
        self._pressed = False
        t = self.theme
        if self.is_disabled:
            super().config(bg=t.get("disabled_border", t["border"]), cursor="arrow")
            self._inner.config(bg=t["btn_disabled_bg"], cursor="arrow")
            self._label.config(bg=t["btn_disabled_bg"], fg=t["btn_disabled_fg"], cursor="arrow")
            self._arrow.config(bg=t["btn_disabled_bg"], cursor="arrow")
            self._draw_chevron(t["btn_disabled_fg"])
        else:
            cur = "pointinghand" if platform.system() == "Darwin" else "hand2"
            super().config(bg=t["border"], cursor=cur)
            self._inner.config(bg=t["btn_bg"], cursor=cur)
            self._label.config(bg=t["btn_bg"], fg=t["fg"], cursor=cur)
            self._arrow.config(bg=t["btn_bg"], cursor=cur)
            self._draw_chevron(t["fg_muted"])

    def config(self, cnf=None, **kwargs):
        if isinstance(cnf, dict):
            merged = dict(cnf)
            merged.update(kwargs)
            kwargs = merged
            cnf = None
        if "state" in kwargs:
            self.set_state(kwargs.pop("state"))
            if cnf is None and not kwargs:
                return None
        if cnf is not None or kwargs:
            return super().configure(cnf, **kwargs)
        return super().configure()

    configure = config


class CustomCheckbutton(tk.Frame):
    """
    Vector-drawn macOS-style checkbox backed by a Retina-sharp 16x16 Canvas rounded box
    so checkboxes inside hidden/tabbed panels never lose their active blue tint or turn
    inactive grey on macOS Tk 9.0 when frames are packed/unpacked.
    """

    def __init__(
        self,
        master,
        text: str,
        variable: tk.BooleanVar,
        command=None,
        bg: str = "#222531",
        fg: str = "#F3F4F6",
        disabled_fg: str = "#64697D",
        disabled_bg: str = "#1F222D",
        accent_bg: str | None = None,
        font=(UI_FONT, 9, "bold"),
        wraplength: int = 296,
        justify: str = "left",
        anchor: str = "w",
        selectcolor=None,
        activebackground=None,
        activeforeground=None,
        **kwargs,
    ):
        self.variable = variable
        self.command = command
        self.bg_color = bg
        self.normal_fg = fg
        self.disabled_fg = disabled_fg
        self.disabled_bg = disabled_bg
        self.is_dark = (
            len(bg) == 7 and bg.startswith("#") and int(bg[1:3], 16) < 128
        )
        self.accent_bg = accent_bg or ("#0A84FF" if self.is_dark else "#2563EB")
        self.is_disabled = False
        self._hovered = False

        cursor = "pointinghand" if platform.system() == "Darwin" else "hand2"
        super().__init__(master, bg=bg, bd=0, highlightthickness=0, cursor=cursor)

        self._canvas = tk.Canvas(
            self,
            width=16,
            height=16,
            bg=bg,
            bd=0,
            highlightthickness=0,
            cursor=cursor,
        )
        self._canvas.pack(side="left", anchor="nw", padx=(0, 7), pady=(1, 0))

        lbl_kw: dict = {
            "text": text,
            "bg": bg,
            "fg": fg,
            "font": font,
            "anchor": anchor,
            "justify": justify,
            "bd": 0,
            "highlightthickness": 0,
            "padx": 0,
            "pady": 0,
            "cursor": cursor,
        }
        if wraplength:
            lbl_kw["wraplength"] = wraplength
        lbl_kw.update(kwargs)
        self._label = tk.Label(self, **lbl_kw)
        lbl_top = 0 if platform.system() == "Darwin" else 1
        self._label.pack(side="left", fill="x", expand=True, anchor="nw", pady=(lbl_top, 0))

        for w in (self, self._canvas, self._label):
            w.bind("<Button-1>", self._on_click)
            w.bind("<Enter>", self._on_enter)
            w.bind("<Leave>", self._on_leave)

        self._trace_id = self.variable.trace_add("write", lambda *_: self._redraw())
        self.bind("<Destroy>", self._on_destroy, add="+")
        self._redraw()

    def _on_destroy(self, event=None):
        if event is None or event.widget is self:
            try:
                self.variable.trace_remove("write", self._trace_id)
            except Exception:
                pass

    def _pointer_inside_self(self) -> bool:
        try:
            px, py = self.winfo_pointerxy()
            rx, ry = self.winfo_rootx(), self.winfo_rooty()
            return (rx <= px < rx + self.winfo_width()) and (ry <= py < ry + self.winfo_height())
        except Exception:
            return False

    def _draw_rounded_rect(self, x1: float, y1: float, x2: float, y2: float, r: float, fill: str):
        d = 2 * r
        self._canvas.create_oval(x1, y1, x1 + d, y1 + d, fill=fill, outline="")
        self._canvas.create_oval(x2 - d, y1, x2, y1 + d, fill=fill, outline="")
        self._canvas.create_oval(x1, y2 - d, x1 + d, y2, fill=fill, outline="")
        self._canvas.create_oval(x2 - d, y2 - d, x2, y2, fill=fill, outline="")
        self._canvas.create_rectangle(x1 + r, y1, x2 - r, y2, fill=fill, outline="")
        self._canvas.create_rectangle(x1, y1 + r, x2, y2 - r, fill=fill, outline="")

    def _redraw(self):
        if not self.winfo_exists() or not self._canvas.winfo_exists():
            return
        self._canvas.delete("all")
        checked = bool(self.variable.get())

        if self.is_disabled:
            self._draw_rounded_rect(1, 1, 15, 15, 3.5, fill=self.disabled_fg)
            self._draw_rounded_rect(2, 2, 14, 14, 2.5, fill=self.disabled_bg)
            if checked:
                self._canvas.create_line(
                    4.2, 8.2, 6.8, 10.8, 11.8, 5.2,
                    fill=self.disabled_fg, width=2.0, capstyle="round", joinstyle="round",
                )
            self._label.config(fg=self.disabled_fg)
        elif checked:
            if self._hovered:
                box_col = "#2B95FF" if self.is_dark else "#3B82F6"
            else:
                box_col = self.accent_bg
            self._draw_rounded_rect(1, 1, 15, 15, 3.5, fill=box_col)
            self._canvas.create_line(
                4.2, 8.2, 6.8, 10.8, 11.8, 5.2,
                fill="#FFFFFF", width=2.0, capstyle="round", joinstyle="round",
            )
            self._label.config(fg=self.normal_fg)
        else:
            if self.is_dark:
                bdr_col = "#FFFFFF" if self._hovered else "#A1A8B8"
                inner_col = "#F3F4F6" if self._hovered else "#E5E7EB"
            else:
                bdr_col = "#475569" if self._hovered else "#94A3B8"
                inner_col = "#F8FAFC" if self._hovered else "#FFFFFF"
            self._draw_rounded_rect(1, 1, 15, 15, 3.5, fill=bdr_col)
            self._draw_rounded_rect(2, 2, 14, 14, 2.5, fill=inner_col)
            self._label.config(fg=self.normal_fg)

    def _on_enter(self, event=None):
        if not self.is_disabled and not self._hovered:
            self._hovered = True
            self._redraw()

    def _on_leave(self, event=None):
        if self._hovered and not self._pointer_inside_self():
            self._hovered = False
            self._redraw()

    def _on_click(self, event=None):
        if self.is_disabled:
            return
        self.variable.set(not bool(self.variable.get()))
        if self.command:
            self.command()

    def cget(self, key: str):
        if key in ("text", "font", "fg", "foreground", "anchor", "justify", "wraplength"):
            return self._label.cget(key)
        if key == "state":
            return "disabled" if self.is_disabled else "normal"
        return super().cget(key)

    def config(self, cnf=None, **kwargs):
        if isinstance(cnf, dict):
            merged = dict(cnf)
            merged.update(kwargs)
            kwargs = merged
            cnf = None
        if not kwargs and cnf is None:
            return super().configure()
        if isinstance(cnf, str):
            return self._label.configure(cnf) if cnf in (
                "text", "font", "fg", "foreground", "anchor", "justify", "wraplength"
            ) else super().configure(cnf)

        for ignored in ("selectcolor", "activebackground", "activeforeground"):
            kwargs.pop(ignored, None)

        req_state = kwargs.pop("state", None)
        if req_state is not None:
            self.is_disabled = req_state == "disabled"
            cur = "arrow" if self.is_disabled else ("pointinghand" if platform.system() == "Darwin" else "hand2")
            super().config(cursor=cur)
            self._canvas.config(cursor=cur)
            self._label.config(cursor=cur)

        if "fg" in kwargs or "foreground" in kwargs:
            new_fg = kwargs.pop("fg", kwargs.pop("foreground", None))
            if new_fg is not None and not self.is_disabled:
                self.normal_fg = new_fg

        if "bg" in kwargs or "background" in kwargs:
            new_bg = kwargs.pop("bg", kwargs.pop("background", None))
            if new_bg is not None:
                self.bg_color = new_bg
                super().config(bg=new_bg)
                self._canvas.config(bg=new_bg)
                self._label.config(bg=new_bg)

        lbl_keys = ("text", "font", "anchor", "justify", "wraplength")
        lbl_kw = {k: kwargs.pop(k) for k in list(kwargs.keys()) if k in lbl_keys}
        if lbl_kw:
            self._label.config(**lbl_kw)
        if kwargs:
            super().configure(**kwargs)
        self._redraw()
        return None

    configure = config


class ToolTip:
    """
    Hover tooltip for displaying file paths or detailed extension explanations.
    Uses a hover delay, normal-level transient windowing (never macOS kHelpWindowClass),
    and active-application + containment watchdogs so tooltips never remain stuck above
    other macOS windows or top menu bars.
    """

    _active_tip = None
    _bound_toplevels: set[str] = set()
    _open_tip_windows: set = set()
    # Tracks ToolTip instances with an armed hover timer so hide_active() cancels queued popups too.
    _pending_tips: set["ToolTip"] = set()
    # External tooltip cleanup callbacks (e.g., Preview Tree tooltip timers/state).
    _hide_callbacks: list = []
    _app_active: bool = True

    def __init__(
        self,
        widget,
        text: str,
        theme: dict,
        wraplength: int = 380,
        delay_ms: int = 400,
    ):
        self.widget = widget
        self.text = text
        self.theme = theme
        self.wraplength = wraplength
        self.delay_ms = delay_ms
        self.tipwindow = None
        self._after_id = None
        self._watch_id = None
        self._leave_id = None
        self._shown_at = 0.0

        targets = [widget]
        if isinstance(widget, tk.Frame):
            stack = list(widget.winfo_children())
            while stack:
                child = stack.pop(0)
                targets.append(child)
                if isinstance(child, tk.Frame):
                    stack.extend(child.winfo_children())
        for target in targets:
            target.bind("<Enter>", self._schedule_tip, add="+")
            target.bind("<Leave>", self._on_leave, add="+")
            target.bind("<Button-1>", self.hide_tip, add="+")
            target.bind("<ButtonPress>", self.hide_tip, add="+")
            target.bind("<MouseWheel>", self.hide_tip, add="+")
        widget.bind("<Destroy>", self.hide_tip, add="+")
        widget.bind("<Unmap>", self.hide_tip, add="+")
        ToolTip._bind_toplevel_dismiss(widget)
        ToolTip._bind_toplevel_dismiss(widget)

    @classmethod
    def _is_app_active(cls) -> bool:
        if platform.system() == "Darwin":
            try:
                from AppKit import NSApplication

                active = bool(NSApplication.sharedApplication().isActive())
                cls._app_active = active
                return active
            except Exception:
                pass
        return cls._app_active

    @classmethod
    def register_hide_callback(cls, cb):
        if cb not in cls._hide_callbacks:
            cls._hide_callbacks.append(cb)

    @classmethod
    def unregister_hide_callback(cls, cb):
        try:
            cls._hide_callbacks.remove(cb)
        except ValueError:
            pass

    @classmethod
    def hide_active(cls, event=None):
        # Cancel pending hover timers so swept widgets cannot pop up after focus/app switches.
        for tip in list(cls._pending_tips):
            tip._cancel_scheduled()
        cls._pending_tips.clear()
        for cb in list(cls._hide_callbacks):
            try:
                cb()
            except Exception:
                pass
        active = cls._active_tip
        if active is not None:
            active.hide_tip()
        # Destroy any tracked tooltip windows (including Preview Tree tooltips) in one sweep.
        for tw in list(cls._open_tip_windows):
            cls._open_tip_windows.discard(tw)
            try:
                if tw.winfo_exists():
                    if isinstance(tw, tk.Toplevel):
                        tw.withdraw()
                    tw.destroy()
            except Exception:
                pass

    @classmethod
    def _bind_toplevel_dismiss(cls, widget):
        try:
            top = widget.winfo_toplevel()
            top_id = str(top)
            if top_id not in cls._bound_toplevels:
                cls._bound_toplevels.add(top_id)
                # Restrict window-level lifecycle events to `top` itself: in Tk, child events
                # (including placing an in-window tooltip Label) propagate to `top` via bindtags.
                top.bind("<Activate>", lambda e, t=top: setattr(cls, "_app_active", True) if e.widget is t else None, add="+")
                top.bind("<Deactivate>", lambda e, t=top: (setattr(cls, "_app_active", False), cls.hide_active()) if e.widget is t else None, add="+")
                top.bind("<FocusOut>", lambda e, t=top: cls.hide_active() if e.widget is t else None, add="+")
                top.bind("<Unmap>", lambda e, t=top: cls.hide_active() if e.widget is t else None, add="+")
                top.bind("<Configure>", lambda e, t=top: cls.hide_active() if e.widget is t else None, add="+")
                top.bind("<Destroy>", lambda e, tid=top_id, t=top: cls._bound_toplevels.discard(tid) if e.widget is t else None, add="+")
                top.bind("<ButtonPress>", lambda e: cls.hide_active(), add="+")
                top.bind("<KeyPress>", lambda e: cls.hide_active(), add="+")
        except Exception:
            pass

    def _is_pointer_inside(self) -> bool:
        try:
            if not ToolTip._is_app_active():
                return False
            if not self.widget.winfo_exists() or not self.widget.winfo_ismapped():
                return False
            # Immediately dismiss when focus leaves the app (e.g. Cmd+Tab or native OS file dialog)
            if self.widget.focus_displayof() is None:
                return False
            px, py = self.widget.winfo_pointerxy()
            under = self.widget.winfo_containing(px, py)
            if under is None:
                return False
            cur = under
            while cur is not None:
                if cur is self.widget:
                    return True
                cur = getattr(cur, "master", None)
            return False
        except Exception:
            return False

    def _schedule_tip(self, event=None):
        if not self.text:
            return
        ToolTip._bind_toplevel_dismiss(self.widget)
        self._cancel_leave_check()
        self._cancel_scheduled()
        self._after_id = self.widget.after(self.delay_ms, self.show_tip)
        ToolTip._pending_tips.add(self)

    def _cancel_scheduled(self):
        ToolTip._pending_tips.discard(self)
        if self._after_id is not None:
            try:
                self.widget.after_cancel(self._after_id)
            except Exception:
                pass
            self._after_id = None

    def _cancel_leave_check(self):
        if self._leave_id is not None:
            try:
                self.widget.after_cancel(self._leave_id)
            except Exception:
                pass
            self._leave_id = None

    def _cancel_watchdog(self):
        if self._watch_id is not None:
            try:
                self.widget.after_cancel(self._watch_id)
            except Exception:
                pass
            self._watch_id = None

    def _verify_still_hovered(self):
        self._leave_id = None
        if not self._is_pointer_inside():
            self.hide_tip()

    def _on_leave(self, event=None):
        # For Frame-based controls (SegmentedControl / FlatDropdown), delay slightly so moving
        # between child labels inside the same Frame does not flicker, while leaving to another
        # window, another app, or the tooltip itself still hides immediately.
        if isinstance(self.widget, tk.Frame):
            self._cancel_leave_check()
            try:
                self._leave_id = self.widget.after(40, self._verify_still_hovered)
                return
            except Exception:
                pass
        self.hide_tip()

    def _watchdog_check(self):
        self._watch_id = None
        if not self.tipwindow:
            return
        if not self._is_pointer_inside() or (time.monotonic() - self._shown_at) >= 5.0:
            self.hide_tip()
            return
        try:
            self._watch_id = self.widget.after(150, self._watchdog_check)
        except Exception:
            self.hide_tip()

    def show_tip(self, event=None):
        self._after_id = None
        ToolTip._pending_tips.discard(self)
        ToolTip._bind_toplevel_dismiss(self.widget)
        if self.tipwindow or not self.text or not self._is_pointer_inside():
            return
        ToolTip.hide_active()

        px, py = self.widget.winfo_pointerxy()
        wx = self.widget.winfo_rootx()
        wy = self.widget.winfo_rooty()
        ww = self.widget.winfo_width()
        wh = self.widget.winfo_height()

        top = self.widget.winfo_toplevel()
        if platform.system() == "Darwin":
            # Render macOS tooltips as an in-window placed Label inside `top` instead of a
            # separate wm_overrideredirect Toplevel so they can never float above other apps.
            top_rx = top.winfo_rootx()
            top_ry = top.winfo_rooty()
            top_w = max(top.winfo_width(), 1)
            top_h = max(top.winfo_height(), 1)
            eff_wrap = min(self.wraplength, max(120, top_w - 36))

            tw = tk.Label(
                top,
                text=self.text,
                justify="left",
                wraplength=eff_wrap,
                background=self.theme["card_bg"],
                foreground=self.theme["fg"],
                relief="flat",
                borderwidth=0,
                highlightthickness=1,
                highlightbackground=self.theme["border"],
                font=self.theme.get("fonts", {}).get("control", (UI_FONT, 9)),
                padx=10,
                pady=6,
            )
            self.tipwindow = tw
            ToolTip._active_tip = self
            ToolTip._open_tip_windows.add(tw)
            try:
                tw_w = tw.winfo_reqwidth()
                tw_h = tw.winfo_reqheight()
                rel_px = px - top_rx
                rel_py = py - top_ry
                rel_wx = wx - top_rx
                rel_wy = wy - top_ry
                x = max(rel_wx + 8, min(rel_px + 12, rel_wx + max(ww - 24, 8)))
                y = (rel_py + 18) if wh > 60 else (rel_wy + wh + 6)
                if x + tw_w > top_w - 8:
                    x = max(8, top_w - tw_w - 8)
                if y + tw_h > top_h - 8:
                    y = max(8, (rel_py - tw_h - 10) if wh > 60 else (rel_wy - tw_h - 6))
                tw.place(x=x, y=y)
                tw.lift()
                tw.bind("<Enter>", self.hide_tip, add="+")
                tw.bind("<Leave>", self.hide_tip, add="+")
                tw.bind("<ButtonPress>", self.hide_tip, add="+")
                self._shown_at = time.monotonic()
                self._watch_id = self.widget.after(150, self._watchdog_check)
            except Exception:
                self.hide_tip()
            return

        self.tipwindow = tw = tk.Toplevel(self.widget)
        # Register before update_idletasks() so focus/deactivate callbacks cannot miss `tw`.
        ToolTip._active_tip = self
        ToolTip._open_tip_windows.add(tw)
        try:
            tw.withdraw()
            tw.wm_overrideredirect(True)
            tw.transient(top)
            label = tk.Label(
                tw,
                text=self.text,
                justify="left",
                wraplength=self.wraplength,
                background=self.theme["card_bg"],
                foreground=self.theme["fg"],
                relief="flat",
                borderwidth=0,
                highlightthickness=1,
                highlightbackground=self.theme["border"],
                font=self.theme.get("fonts", {}).get("control", (UI_FONT, 9)),
                padx=10,
                pady=6,
            )
            label.pack()
            tw.update_idletasks()
            if self.tipwindow is not tw or not tw.winfo_exists() or not self._is_pointer_inside():
                self.hide_tip()
                return

            tw_w = tw.winfo_reqwidth()
            tw_h = tw.winfo_reqheight()
            scr_w = tw.winfo_screenwidth()
            scr_h = tw.winfo_screenheight()

            x = max(wx + 8, min(px + 12, wx + max(ww - 24, 8)))
            y = (py + 18) if wh > 60 else (wy + wh + 6)
            if x + tw_w > scr_w - 8:
                x = max(8, scr_w - tw_w - 8)
            if y + tw_h > scr_h - 12:
                y = max(8, (py - tw_h - 10) if wh > 60 else (wy - tw_h - 6))

            tw.wm_geometry(f"+{x}+{y}")
            tw.deiconify()
            # Only inherit -topmost when the parent dialog itself is topmost so tooltips never float over other apps
            try:
                if bool(top.wm_attributes("-topmost")):
                    tw.wm_attributes("-topmost", True)
            except Exception:
                pass
            tw.lift(top)
            tw.bind("<Enter>", self.hide_tip, add="+")
            tw.bind("<Leave>", self.hide_tip, add="+")
            tw.bind("<ButtonPress>", self.hide_tip, add="+")
            label.bind("<Enter>", self.hide_tip, add="+")
            self._shown_at = time.monotonic()
            self._watch_id = self.widget.after(150, self._watchdog_check)
        except Exception:
            self.hide_tip()

    def hide_tip(self, event=None):
        self._cancel_scheduled()
        self._cancel_leave_check()
        self._cancel_watchdog()
        if ToolTip._active_tip is self:
            ToolTip._active_tip = None
        if self.tipwindow:
            tw = self.tipwindow
            self.tipwindow = None
            ToolTip._open_tip_windows.discard(tw)
            try:
                if tw.winfo_exists():
                    if isinstance(tw, tk.Toplevel):
                        tw.withdraw()
                    tw.destroy()
            except Exception:
                pass


class ProgressLoader:
    """
    Modal popup progress window providing real-time feedback, Run-in-Background
    minimization, cancel confirmation guard, and milestone terminal mirroring.
    """

    def __init__(self, parent, title="Processing...", on_cancel=None, theme=None):
        self.parent = parent
        self.on_cancel = on_cancel
        self.theme = theme
        self._last_term_pct = -5
        self._in_confirm = False
        self._pending_close = False
        self.window = tk.Toplevel(parent)
        self.window.title(title)
        self.window.geometry("500x190")
        self.window.attributes("-topmost", True)
        self.window.transient(parent)
        self.window.resizable(False, False)

        bg_color = self.theme["bg"] if self.theme else "#F7F9FA"
        fg_color = self.theme["fg"] if self.theme else "#1A202C"
        fonts = self.theme.get("fonts", {}) if self.theme else {}
        self.window.configure(bg=bg_color)

        main_frame = tk.Frame(self.window, bg=bg_color, padx=20, pady=15)
        main_frame.pack(fill="both", expand=True)

        self.lbl_status = tk.Label(
            main_frame,
            text="Initializing...",
            font=fonts.get("heading", (UI_FONT, 11)),
            bg=bg_color,
            fg=fg_color,
            anchor="w",
            justify="left",
            wraplength=460,
        )
        self.lbl_status.pack(fill="x", pady=(0, 8))

        self.progress_bar = ttk.Progressbar(
            main_frame,
            orient="horizontal",
            length=460,
            mode="determinate",
            maximum=100,
        )
        self.progress_bar.pack(fill="x", pady=(0, 12))

        btn_frame = tk.Frame(main_frame, bg=bg_color)
        btn_frame.pack(fill="x")

        self.bg_btn = CustomButton(
            btn_frame,
            text="Minimize (Background)",
            command=self.minimize_window,
            bg=self.theme["btn_bg"] if self.theme else "#E2E8F0",
            fg=self.theme["btn_fg"] if self.theme else "#1A202C",
            hover_bg=self.theme["btn_hover"] if self.theme else "#CBD5E0",
            border_color=self.theme["border"] if self.theme else None,
            font=fonts.get("control", (UI_FONT, 9)),
            padx=10,
            pady=4,
        )
        self.bg_btn.pack(side="left")
        if self.theme:
            ToolTip(self.bg_btn, "Minimize this progress popup while the operation continues in the background", self.theme)

        if self.on_cancel:
            self.cancel_btn = CustomButton(
                btn_frame,
                text="🛑 Cancel",
                command=self.request_cancel,
                bg=self.theme["stop_bg"] if self.theme else "#E53E3E",
                fg=self.theme["stop_fg"] if self.theme else "#FFFFFF",
                hover_bg=self.theme["stop_hover"] if self.theme else "#C53030",
                disabled_bg=self.theme["btn_disabled_bg"] if self.theme else "#262630",
                disabled_fg=self.theme["btn_disabled_fg"] if self.theme else "#656575",
                border_color=self.theme["stop_bg"] if self.theme else None,
                font=fonts.get("cta", (UI_FONT, 10, "bold")),
                padx=12,
                pady=4,
            )
            self.cancel_btn.pack(side="right")
            if self.theme:
                ToolTip(self.cancel_btn, "Stop the active operation safely after the current file completes", self.theme)

        self.window.protocol(
            "WM_DELETE_WINDOW",
            self.request_cancel if self.on_cancel else lambda: None,
        )
        self.center_window()

    def center_window(self):
        self.window.update_idletasks()
        w = max(self.window.winfo_width(), 500)
        h = max(self.window.winfo_height(), 190)
        try:
            x = self.parent.winfo_rootx() + (self.parent.winfo_width() // 2) - (w // 2)
            y = self.parent.winfo_rooty() + (self.parent.winfo_height() // 2) - (h // 2)
        except Exception:
            x = (self.window.winfo_screenwidth() // 2) - (w // 2)
            y = (self.window.winfo_screenheight() // 2) - (h // 2)
        self.window.geometry(f"{w}x{h}+{x}+{y}")

    def minimize_window(self):
        """Minimizes the modal progress popup so the user can continue working."""
        try:
            self.window.attributes("-topmost", False)
            self.window.iconify()
        except Exception:
            pass

    def request_cancel(self):
        """Prompts for confirmation before aborting long-running operations."""
        if not self.on_cancel or self._in_confirm:
            return
        self._in_confirm = True
        try:
            confirmed = messagebox.askyesno(
                "Confirm Cancel",
                "Are you sure you want to stop the current operation?",
                parent=self.window if self.window.winfo_exists() else self.parent,
            )
        finally:
            self._in_confirm = False
        if self._pending_close:
            self.close()
            return
        if confirmed:
            self.on_cancel()

    def update_progress(self, message: str, percent: float):
        pct_int = int(percent)
        if pct_int - self._last_term_pct >= 5 or pct_int == 100:
            self._last_term_pct = pct_int
            print(f"[Progress {pct_int}%] {message}")
        try:
            if self.window.winfo_exists():
                self.lbl_status.config(text=message)
                self.progress_bar["value"] = percent
                self.window.update_idletasks()
        except Exception:
            pass

    def close(self):
        if getattr(self, "_in_confirm", False):
            self._pending_close = True
            return
        try:
            if self.window.winfo_exists():
                self.window.destroy()
        except Exception:
            pass

class CompletionReportWindow:
    """
    Copyable modal completion window with statistical summary, detailed per-item
    outcomes/errors, log export, and multi-tabbed Finder reveal.
    """

    def __init__(
        self,
        master,
        title: str,
        header_text: str,
        summary_text: str,
        log_lines: list[str],
        reveal_paths: list[str] | None = None,
        has_errors: bool = False,
        on_download_log=None,
        theme: dict | None = None,
    ):
        self.master = master
        self.theme = theme or get_theme_palette(is_macos_dark_mode())
        self.header_text = header_text
        self.summary_text = summary_text
        self.log_lines = log_lines
        self.reveal_paths = reveal_paths or []
        self.has_errors = has_errors
        self.on_download_log = on_download_log

        self.window = tk.Toplevel(master)
        self.window.title(title)
        self.window.configure(bg=self.theme["bg"])
        self.window.transient(master)
        self.window.attributes("-topmost", True)
        self._build_ui()
        self._center_window()

    def _center_window(self):
        self.window.update_idletasks()
        w = 740
        h = min(max(self.window.winfo_reqheight(), 320), 640)
        self.window.minsize(640, 300)
        try:
            x = self.master.winfo_rootx() + (self.master.winfo_width() // 2) - (w // 2)
            y = self.master.winfo_rooty() + (self.master.winfo_height() // 2) - (h // 2)
        except Exception:
            x = (self.window.winfo_screenwidth() // 2) - (w // 2)
            y = (self.window.winfo_screenheight() // 2) - (h // 2)
        self.window.geometry(f"{w}x{h}+{x}+{y}")

    def _build_ui(self):
        t = self.theme
        fonts = t.get("fonts", {})
        header_fg = t["warn_fg"] if self.has_errors else t["success_fg"]
        tk.Label(
            self.window,
            text=self.header_text,
            font=fonts.get("app_title", (UI_FONT, 14, "bold")),
            bg=t["bg"],
            fg=header_fg,
            pady=12,
        ).pack(side="top")

        stats_frame = tk.Frame(
            self.window,
            bg=t["card_bg"],
            padx=16,
            pady=10,
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
        )
        stats_frame.pack(side="top", fill="x", padx=16, pady=(0, 10))
        tk.Label(
            stats_frame,
            text=self.summary_text,
            justify="left",
            font=fonts.get("mono", (MONO_FONT, 10)),
            bg=t["card_bg"],
            fg=t["fg"],
        ).pack(anchor="w")

        tk.Label(
            self.window,
            text="Detailed Outcomes & Errors (Selectable / Copyable):",
            font=fonts.get("control_bold", (UI_FONT, 10, "bold")),
            bg=t["bg"],
            fg=t["fg_muted"],
        ).pack(side="top", anchor="w", padx=16, pady=(4, 2))

        btn_bar = tk.Frame(self.window, bg=t["bg"], padx=16, pady=12)
        btn_bar.pack(side="bottom", fill="x")

        valid_reveals = [p for p in self.reveal_paths if p and os.path.lexists(p)]
        if valid_reveals:
            btn_rev = CustomButton(
                btn_bar,
                text="📂 Reveal in Finder (Tabs)" if platform.system() == "Darwin" else "📂 Open Destination",
                command=lambda p_list=valid_reveals: reveal_paths_in_finder(p_list, open_dirs_directly=True),
                bg=t["btn_accent_bg"],
                fg="#FFFFFF",
                hover_bg=t["btn_accent_hover"],
                border_color=t["btn_accent_bg"],
                font=fonts.get("control_bold", (UI_FONT, 10, "bold")),
                padx=12,
                pady=6,
            )
            btn_rev.pack(side="left", padx=(0, 6))
            ToolTip(btn_rev, "Open affected destination folder(s) in Finder / File Manager", t)

        if self.on_download_log:
            btn_dl = CustomButton(
                btn_bar,
                text="💾 Download Log (.txt)",
                command=self.on_download_log,
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=fonts.get("control", (UI_FONT, 10)),
                padx=12,
                pady=6,
            )
            btn_dl.pack(side="left", padx=(0, 6))
            ToolTip(btn_dl, "Save the full activity log to a .txt file", t)

        btn_cls = CustomButton(
            btn_bar,
            text="Close",
            command=self.window.destroy,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=fonts.get("control_bold", (UI_FONT, 10, "bold")),
            padx=16,
            pady=6,
        )
        btn_cls.pack(side="right")
        ToolTip(btn_cls, "Close this completion summary", t)

        text_rows = min(max(len(self.log_lines) + 1, 5), 14)
        log_container = tk.Frame(self.window, bg=t["bg"], padx=16)
        txt_box = tk.Text(
            log_container,
            height=text_rows,
            bg=t.get("log_bg", t["entry_bg"]),
            fg=t.get("log_fg", t["entry_fg"]),
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            font=fonts.get("log", (MONO_FONT, 8)),
            wrap="none",
        )
        txt_box.pack(side="left", fill="both", expand=True)

        scroll_y = ttk.Scrollbar(log_container, orient="vertical", command=txt_box.yview)
        scroll_y.pack(side="right", fill="y")
        txt_box.config(yscrollcommand=scroll_y.set)

        scroll_x = ttk.Scrollbar(self.window, orient="horizontal", command=txt_box.xview)
        scroll_x.pack(side="bottom", fill="x", padx=16, pady=(0, 4))
        txt_box.config(xscrollcommand=scroll_x.set)
        log_container.pack(side="top", fill="both", expand=True)

        if self.log_lines:
            txt_box.insert("end", "\n".join(self.log_lines) + "\n")
        txt_box.config(state="disabled")

class PersistentHashCache:
    """
    Thread-safe SQLite-backed SHA-256 hash cache stored on SSD at HASH_CACHE_DB.
    Cache entries are keyed by canonical path and invalidated automatically whenever
    file byte size or st_mtime_ns changes, allowing near-instant re-scans.
    """

    def __init__(self, db_path: str = HASH_CACHE_DB, log_fn=None):
        self.db_path = db_path
        self.log_fn = log_fn
        self.enabled = True
        self._lock = threading.Lock()
        self._mem: dict[str, tuple[int, int, str]] = {}
        self._dirty: dict[str, tuple[int, int, str]] = {}

    def _log(self, msg: str):
        if self.log_fn:
            self.log_fn(msg)

    def _ensure_table(self, conn: sqlite3.Connection):
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS file_hashes (
                path_key TEXT PRIMARY KEY,
                size INTEGER NOT NULL,
                mtime_ns INTEGER NOT NULL,
                sha256 TEXT NOT NULL,
                updated_at REAL NOT NULL
            )
            """
        )

    def load_into_memory(self, enabled: bool = True):
        self.enabled = enabled
        with self._lock:
            self._mem.clear()
            self._dirty.clear()
            if not enabled or not os.path.exists(self.db_path):
                return
            try:
                conn = sqlite3.connect(self.db_path, timeout=10)
                try:
                    self._ensure_table(conn)
                    cur = conn.execute("SELECT path_key, size, mtime_ns, sha256 FROM file_hashes")
                    for pkey, sz, mt_ns, sha in cur:
                        self._mem[pkey] = (sz, mt_ns, sha)
                finally:
                    conn.close()
            except Exception as e:
                self._log(f"[Hash DB Error] Failed loading persistent hash cache: {e}")

    def flush_to_disk(self):
        with self._lock:
            if not self.enabled or not self._dirty:
                return
            pending = list(self._dirty.items())
            self._dirty.clear()
        try:
            os.makedirs(os.path.dirname(self.db_path), exist_ok=True)
            conn = sqlite3.connect(self.db_path, timeout=10)
            try:
                self._ensure_table(conn)
                now_ts = time.time()
                conn.executemany(
                    """
                    INSERT INTO file_hashes (path_key, size, mtime_ns, sha256, updated_at)
                    VALUES (?, ?, ?, ?, ?)
                    ON CONFLICT(path_key) DO UPDATE SET
                        size=excluded.size,
                        mtime_ns=excluded.mtime_ns,
                        sha256=excluded.sha256,
                        updated_at=excluded.updated_at
                    """,
                    [(k, v[0], v[1], v[2], now_ts) for k, v in pending],
                )
                conn.commit()
            finally:
                conn.close()
        except Exception as e:
            self._log(f"[Hash DB Error] Failed saving persistent hash cache: {e}")

    def get_if_valid(self, file_path: str, st: os.stat_result | None = None) -> str | None:
        if not self.enabled:
            return None
        try:
            if st is None:
                st = os.stat(file_path)
            pkey = os.path.realpath(file_path)
            with self._lock:
                entry = self._mem.get(pkey)
                if entry and entry[0] == st.st_size and entry[1] == st.st_mtime_ns:
                    return entry[2]
        except OSError:
            pass
        return None

    def get_or_compute(self, file_path: str, stop_check=None) -> str:
        st = os.stat(file_path)
        cached = self.get_if_valid(file_path, st)
        if cached is not None:
            return cached
        digest = compute_sha256(file_path, stop_check=stop_check)
        if self.enabled:
            pkey = os.path.realpath(file_path)
            val = (st.st_size, st.st_mtime_ns, digest)
            with self._lock:
                self._mem[pkey] = val
                self._dirty[pkey] = val
        return digest

    def get_stats(self) -> tuple[int, int]:
        """Returns (disk_bytes, entry_count)."""
        if not os.path.exists(self.db_path):
            return 0, 0
        try:
            sz = os.path.getsize(self.db_path)
            conn = sqlite3.connect(self.db_path, timeout=5)
            try:
                self._ensure_table(conn)
                row = conn.execute("SELECT COUNT(*) FROM file_hashes").fetchone()
                cnt = int(row[0]) if row else 0
            finally:
                conn.close()
            return sz, cnt
        except Exception:
            try:
                return os.path.getsize(self.db_path), 0
            except OSError:
                return 0, 0

    def clear_db(self) -> int:
        """Deletes the hash cache SQLite file from SSD and returns reclaimed bytes."""
        reclaimed = 0
        with self._lock:
            self._mem.clear()
            self._dirty.clear()
        for suffix in ("", "-wal", "-shm", "-journal"):
            target = self.db_path + suffix
            if os.path.exists(target):
                try:
                    reclaimed += os.path.getsize(target)
                    os.remove(target)
                except OSError as e:
                    self._log(f"[Hash DB Error] Could not remove {target}: {e}")
        return reclaimed


class CacheAndHistoryManager:
    """
    Manages persistent merge history (no time expiration), presets, recent paths,
    and the size-capped FIFO rollback cache stored inside APP_DATA_DIR.
    """

    def __init__(self, log_fn=None):
        self.log_fn = log_fn
        self._history_lock = threading.RLock()
        if not os.path.exists(APP_DATA_DIR):
            for legacy_dir in LEGACY_APP_DATA_DIRS:
                if os.path.isdir(legacy_dir):
                    try:
                        os.rename(legacy_dir, APP_DATA_DIR)
                        break
                    except OSError:
                        pass
        os.makedirs(APP_DATA_DIR, exist_ok=True)
        os.makedirs(CACHE_DIR, exist_ok=True)
        self.history = self._load_history()
        self.config = self._load_config()

    def _log(self, msg: str):
        if self.log_fn:
            self.log_fn(msg)
        else:
            print(msg)

    def _load_history(self) -> list[dict]:
        if not os.path.exists(HISTORY_FILE):
            return []
        try:
            with open(HISTORY_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                return data if isinstance(data, list) else []
        except Exception as e:
            self._log(f"[Error] Failed to load history.json: {e}")
            return []

    def save_history(self):
        # Atomic temp-file write + os.replace ensures power loss or crash during a periodic
        # checkpoint never truncates or corrupts existing Undo history on disk.
        tmp_path = HISTORY_FILE + ".tmp"
        with self._history_lock:
            try:
                with open(tmp_path, "w", encoding="utf-8") as f:
                    json.dump(self.history, f, indent=2, ensure_ascii=False)
                    f.flush()
                    os.fsync(f.fileno())
                os.replace(tmp_path, HISTORY_FILE)
            except Exception as e:
                self._log(f"[Error] Failed to save history.json: {e}")
                if os.path.exists(tmp_path):
                    try:
                        os.remove(tmp_path)
                    except OSError:
                        pass

    def _load_config(self) -> dict:
        defaults = {
            "cache_limit_gb": DEFAULT_CACHE_LIMIT_GB,
            "recent_sources": [],
            "recent_dests": [],
            "presets": {},
            "ui_prefs": {},
        }
        if not os.path.exists(CONFIG_FILE):
            return defaults
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                data = json.load(f)
                if not isinstance(data, dict):
                    return defaults
                for k, v in defaults.items():
                    # Guard against explicit JSON null or mismatched types from corrupted configs
                    cur_v = data.get(k)
                    if cur_v is None:
                        data[k] = v
                    elif isinstance(v, float):
                        if not isinstance(cur_v, (int, float)) or isinstance(cur_v, bool):
                            data[k] = v
                    elif not isinstance(cur_v, type(v)):
                        data[k] = v
                return data
        except Exception as e:
            self._log(f"[Error] Failed to load config.json: {e}")
            return defaults

    def _write_config(self):
        try:
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump(self.config, f, indent=2, ensure_ascii=False)
        except Exception as e:
            self._log(f"[Error] Failed to save config.json: {e}")

    def save_config(self, cache_limit_gb: float):
        self.config["cache_limit_gb"] = cache_limit_gb
        self._write_config()

    def get_ui_prefs(self) -> dict:
        return dict(self.config.get("ui_prefs", {}))

    def save_ui_prefs(self, prefs: dict):
        self.config["ui_prefs"] = dict(prefs)
        self._write_config()

    def record_recent_path(self, kind: str, path: str):
        key = "recent_sources" if kind == "source" else "recent_dests"
        lst = list(self.config.get(key, []))
        norm_new = os.path.realpath(path)
        lst = [p for p in lst if os.path.realpath(p) != norm_new]
        lst.insert(0, path)
        self.config[key] = lst[:MAX_RECENT_PATHS]
        self._write_config()

    def get_recent_paths(self, kind: str) -> list[str]:
        key = "recent_sources" if kind == "source" else "recent_dests"
        return [p for p in self.config.get(key, []) if os.path.isdir(p)]

    def save_preset(self, name: str, payload: dict):
        presets = self.config.setdefault("presets", {})
        presets[name] = payload
        self._write_config()

    def delete_preset(self, name: str):
        presets = self.config.get("presets", {})
        if name in presets:
            del presets[name]
            self._write_config()

    def get_presets(self) -> dict[str, dict]:
        return dict(self.config.get("presets", {}))

    def get_cache_usage_bytes(self) -> int:
        """Calculates total disk space currently occupied by cached backup files/packages."""
        total = 0
        if not os.path.exists(CACHE_DIR):
            return 0
        for dirpath, _, filenames in os.walk(CACHE_DIR):
            for fname in filenames:
                fpath = os.path.join(dirpath, fname)
                try:
                    if os.path.isfile(fpath) and not os.path.islink(fpath):
                        total += os.path.getsize(fpath)
                except OSError:
                    pass
        return total

    def store_file_in_cache(
        self,
        src_path: str,
        batch_id: str,
        max_cache_bytes: int,
        move_to_cache: bool = False,
        is_package: bool = False,
    ) -> tuple[str | None, list[str]]:
        """
        Stores a backup copy (or moves a removed duplicate) into the FIFO Undo Cache
        while strictly enforcing the configured byte cap. Supports regular files,
        preserved symlinks, and atomic macOS package directories.

        Returns:
            tuple[str | None, list[str]]: (cached_item_path_or_None, log_notes).
        """
        notes = []
        if max_cache_bytes <= 0:
            return None, ["Cache cap is 0 GB; skipped caching."]

        is_link = os.path.islink(src_path)
        pkg_flag = (is_package or os.path.isdir(src_path)) and not is_link
        try:
            file_size = get_path_size_bytes(src_path, is_package=pkg_flag, is_symlink=is_link)
        except OSError as e:
            return None, [f"Could not stat item for cache ({e})."]

        # Do not blow past the entire cache cap for a single oversized item
        if file_size > max_cache_bytes:
            notes.append(
                f"Item size ({format_bytes(file_size)}) exceeds cache cap "
                f"({format_bytes(max_cache_bytes)}); skipped caching."
            )
            return None, notes

        # FIFO eviction: delete oldest cached entries until new item fits within limit
        current_used = self.get_cache_usage_bytes()
        if current_used + file_size > max_cache_bytes:
            evicted_bytes, evicted_count = self._prune_oldest_cache(
                bytes_needed=(current_used + file_size) - max_cache_bytes
            )
            if evicted_count > 0:
                notes.append(
                    f"FIFO cache prune evicted {evicted_count} oldest backup(s) "
                    f"({format_bytes(evicted_bytes)}) to stay under limit."
                )

        batch_cache_dir = os.path.join(CACHE_DIR, batch_id)
        os.makedirs(batch_cache_dir, exist_ok=True)
        base = os.path.basename(src_path.rstrip(os.sep))
        cache_name = f"{uuid.uuid4().hex[:8]}_{base}"
        cache_dst = os.path.join(batch_cache_dir, cache_name)

        try:
            if is_link:
                target = os.readlink(src_path)
                os.symlink(target, cache_dst)
                if move_to_cache:
                    os.unlink(src_path)
            elif move_to_cache and are_on_same_volume(src_path, batch_cache_dir):
                shutil.move(src_path, cache_dst)
            else:
                # Use atomic chunked/tree copy + guarded copystat for cache backups and cross-volume
                # cache moves so unsupported BSD st_flags (chflags EINVAL) never abort caching.
                if pkg_flag:
                    _copy_dir_tree_with_progress(src_path, cache_dst, follow_links=False)
                else:
                    _copy_regular_file_chunked(src_path, cache_dst)
                if move_to_cache:
                    if pkg_flag:
                        shutil.rmtree(src_path)
                    else:
                        os.remove(src_path)
            return cache_dst, notes
        except Exception as e:
            if os.path.lexists(cache_dst):
                try:
                    if os.path.islink(cache_dst):
                        os.unlink(cache_dst)
                    elif os.path.isdir(cache_dst):
                        shutil.rmtree(cache_dst, ignore_errors=True)
                    else:
                        os.remove(cache_dst)
                except OSError:
                    pass
            notes.append(f"Cache write error for '{base}': {e}")
            return None, notes

    def _prune_oldest_cache(self, bytes_needed: int) -> tuple[int, int]:
        """
        Deletes the oldest cached top-level entries inside batch cache folders (FIFO)
        until at least bytes_needed is freed, keeping cached package directories atomic
        and marking any affected history entries as cache_evicted=True.
        """
        candidates = []
        if os.path.exists(CACHE_DIR):
            for batch_dir_name in os.listdir(CACHE_DIR):
                batch_dir_path = os.path.join(CACHE_DIR, batch_dir_name)
                if not os.path.isdir(batch_dir_path):
                    continue
                for entry_name in os.listdir(batch_dir_path):
                    entry_path = os.path.join(batch_dir_path, entry_name)
                    try:
                        st = os.lstat(entry_path)
                        is_link = os.path.islink(entry_path)
                        is_dir = os.path.isdir(entry_path) and not is_link
                        esize = get_path_size_bytes(entry_path, is_package=is_dir, is_symlink=is_link)
                        candidates.append((st.st_mtime, esize, entry_path, is_dir, is_link))
                    except OSError:
                        pass

        candidates.sort(key=lambda item: item[0])  # Oldest first
        freed = 0
        count = 0
        evicted_paths = set()

        for _, fsize, fpath, is_dir, is_link in candidates:
            if freed >= bytes_needed:
                break
            try:
                if is_link:
                    os.unlink(fpath)
                elif is_dir:
                    shutil.rmtree(fpath)
                else:
                    os.remove(fpath)
                freed += fsize
                count += 1
                evicted_paths.add(os.path.abspath(fpath))
            except OSError as e:
                self._log(f"[Cache Error] Failed to evict {fpath}: {e}")

        # Clean up empty batch cache subdirectories
        for dirpath, dirnames, filenames in os.walk(CACHE_DIR, topdown=False):
            if dirpath != CACHE_DIR and not dirnames and not filenames:
                try:
                    os.rmdir(dirpath)
                except OSError:
                    pass

        if evicted_paths:
            for batch in self.history:
                for act in batch.get("actions", []):
                    cp = act.get("cache_path")
                    if cp and os.path.abspath(cp) in evicted_paths:
                        act["cache_path"] = None
                        act["cache_evicted"] = True
            self.save_history()

        return freed, count

    def clear_all_cache(self) -> int:
        """
        Deletes all cached files on disk and updates affected history records.

        Returns:
            int: Bytes reclaimed.
        """
        reclaimed = self.get_cache_usage_bytes()
        if os.path.exists(CACHE_DIR):
            shutil.rmtree(CACHE_DIR, ignore_errors=True)
        os.makedirs(CACHE_DIR, exist_ok=True)

        for batch in self.history:
            for act in batch.get("actions", []):
                if act.get("cache_path"):
                    act["cache_path"] = None
                    act["cache_evicted"] = True
        self.save_history()
        return reclaimed

    def delete_batch_record(self, batch_id: str) -> int:
        """
        Removes a specific batch record from history.json and cleans its cache directory if present.

        Returns:
            int: Cached bytes freed from that batch's cache directory.
        """
        freed = 0
        batch_cache_dir = os.path.join(CACHE_DIR, batch_id)
        if os.path.exists(batch_cache_dir):
            freed = get_path_size_bytes(batch_cache_dir, is_package=True)
            shutil.rmtree(batch_cache_dir, ignore_errors=True)
        self.history = [b for b in self.history if b.get("batch_id") != batch_id]
        self.save_history()
        return freed

    def delete_undone_batches(self) -> int:
        """Deletes all history batch records whose status is 'Undone' or 'Empty'."""
        removed = 0
        kept = []
        for b in self.history:
            status = self.get_batch_status(b)
            if status in ("Undone", "Empty"):
                batch_cache_dir = os.path.join(CACHE_DIR, b.get("batch_id", ""))
                if os.path.exists(batch_cache_dir):
                    shutil.rmtree(batch_cache_dir, ignore_errors=True)
                removed += 1
            else:
                kept.append(b)
        self.history = kept
        if removed:
            self.save_history()
        return removed

    def add_batch_record(self, batch_record: dict):
        with self._history_lock:
            self.history.append(batch_record)
            self.save_history()

    def upsert_batch_record(self, batch_record: dict):
        """
        Inserts or updates an in-progress batch record in history.json so periodic
        checkpoints during a large merge preserve Undo metadata for completed items.
        """
        bid = batch_record.get("batch_id")
        with self._history_lock:
            for idx, existing in enumerate(self.history):
                if existing.get("batch_id") == bid:
                    self.history[idx] = batch_record
                    self.save_history()
                    return
            self.history.append(batch_record)
            self.save_history()

    def get_batch_status(self, batch: dict) -> str:
        actions = batch.get("actions", [])
        if not actions:
            return "Empty"
        undone_count = sum(1 for a in actions if a.get("undone"))
        if undone_count == 0:
            return "Active"
        if undone_count == len(actions):
            return "Undone"
        return f"Partial ({undone_count}/{len(actions)} undone)"


class DirUnifyFrame(tk.Frame):
    """
    Modular DirUnify workspace supporting standalone window execution.
    """

    def __init__(self, master, root_window=None, theme=None):
        super().__init__(master)
        self.root_window = root_window or master
        self.is_dark = (theme.get("bg") == "#14151B") if theme else is_macos_dark_mode()
        self.theme = dict(theme or get_theme_palette(self.is_dark))
        self.fonts = build_font_palette(self.root_window)
        self.theme["fonts"] = self.fonts
        self.configure(bg=self.theme["bg"])

        # Initialize log buffer & disk logger before CacheAndHistoryManager so early config/history errors never AttributeError
        self.full_log_lines: list[str] = []
        self._setup_disk_logger()
        self.cache_mgr = CacheAndHistoryManager(log_fn=self.append_log)
        self.hash_cache = PersistentHashCache(log_fn=self.append_log)

        # State variables
        self.source_folders: list[str] = []
        self.dest_folder = tk.StringVar(value="")
        self.dest_folder.trace_add("write", lambda *_: self._on_dest_changed())
        self.op_mode = tk.StringVar(value="move")

        # Structure & macOS safety toggles
        self.var_structure_mode = tk.StringVar(value="nested")  # "nested" | "flatten"
        # Default False cleans empty project/batch Source roots after Move while
        # is_protected_source_root() spares Home/Desktop/Downloads/external drive roots.
        self.var_keep_empty_src_root = tk.BooleanVar(value=False)
        self.var_include_empty_dirs = tk.BooleanVar(value=True)
        self.var_protect_packages = tk.BooleanVar(value=True)
        self.var_apfs_clone = tk.BooleanVar(value=True)
        self.var_hardlink_mode = tk.BooleanVar(value=False)
        self.var_verify_cross_vol = tk.BooleanVar(value=True)
        self.var_symlink_policy = tk.StringVar(value="preserve")  # "skip" | "preserve" | "follow"

        # Mutually protected conflict rules: at least one must ALWAYS remain True
        self.var_rename_older = tk.BooleanVar(value=True)
        self.var_check_identical = tk.BooleanVar(value=True)
        self.var_strict_media_meta = tk.BooleanVar(value=True)
        self.var_global_dedup = tk.BooleanVar(value=False)
        self.var_global_dedup_above = tk.BooleanVar(value=False)
        self.var_global_dedup_levels = tk.StringVar(value="1")
        self.var_conflict_suffix = tk.StringVar(value="numbered")  # "numbered" | "underscore" | "source_tag"

        # Global UI font zoom & async source-queue folder size caches
        self.ui_zoom_pct: int = 100
        self.var_ui_zoom = tk.StringVar(value="100%")
        self._src_size_cache: dict[str, tuple[int, int]] = {}
        self._src_size_inflight: set[str] = set()
        self._src_size_lock = threading.Lock()
        self._src_size_results: dict[str, tuple[int, int]] = {}
        self._src_size_poll_scheduled: bool = False
        self._active_source_realpaths: set[str] = set()

        # Verification speed / engine options
        self.var_verify_engine = tk.StringVar(value="dual")  # "dual" | "fast"
        self.var_quick_prehash = tk.BooleanVar(value=True)
        self.var_use_hash_cache = tk.BooleanVar(value=True)

        # Exclusion / filter & auto-sanitization options
        self.var_skip_hidden = tk.BooleanVar(value=False)
        self.var_skip_partial_dl = tk.BooleanVar(value=True)
        self.var_skip_office_temp = tk.BooleanVar(value=True)
        self.var_auto_sanitize_names = tk.BooleanVar(value=True)
        self.var_exclude_patterns = tk.StringVar(value="")

        # Preview table filtering, sorting, pagination & search
        self.var_table_filter = tk.StringVar(value="all")
        self.var_table_search = tk.StringVar(value="")
        self.var_table_search.trace_add("write", lambda *_: self._on_filter_or_search_changed())
        self.sort_col: str | None = None
        self.sort_reverse: bool = False
        self.src_queue_sort_col: str | None = None
        self.src_queue_sort_reverse: bool = False
        self.current_page: int = 0
        self.filtered_rows: list[dict] = []
        self.rendered_rows: list[dict] = []
        self.last_clicked_row_uid: int | None = None

        # Main workspace view ("sources" | "preview") and per-Treeview macOS scroll accumulator
        self.var_workspace_view = tk.StringVar(value="sources")
        self._tree_scroll_acc: dict[object, tuple[float, float]] = {}

        # Folder Tree View state
        self.var_view_mode = tk.StringVar(value="flat")
        self.tree_expanded_nodes: dict[tuple[str, str], bool] = {}
        self.tree_item_to_row: dict[str, dict] = {}
        self.tree_row_to_iid: dict[int, str] = {}
        self.tree_folder_meta: dict[str, dict] = {}
        self.uid_to_row: dict[int, dict] = {}
        self.last_tree_clicked_uid: int | None = None

        # Inline Multi-Source Tree Picker state (replaces modal popup inside right workspace)
        self._multi_picker_active: bool = False
        self._multi_picker_root: str = ""
        self._multi_picker_checked: set[str] = set()
        self._multi_picker_iid_to_path: dict[str, tuple[str, bool]] = {}
        self._multi_picker_path_to_iid: dict[str, str] = {}
        self._multi_picker_anchor_iid: str | None = None
        self._multi_picker_seq: int = 0
        self._mp_search_after_id = None
        self._mp_size_cache: dict[str, tuple[int, int]] = {}
        self._mp_size_queue: list[tuple[str, str, int]] = []
        self._mp_size_inflight: set[tuple[str, int]] = set()
        self._mp_size_lock = threading.Lock()
        self._mp_size_results: list[tuple[str, str, int, tuple[int, int] | None]] = []
        self._mp_size_active_workers: int = 0
        self._mp_size_poll_scheduled: bool = False
        self._mp_size_gen: int = 0
        self.mp_sort_col: str | None = None
        self.mp_sort_reverse: bool = False
        self._mp_mtime_cache: dict[str, float] = {}

        # Presets & export format state
        self.var_selected_preset = tk.StringVar(value="(Select Preset)")
        self.var_export_format = tk.StringVar(value="xlsx")
        self._last_space_info: tuple[int, int | None, bool] = (0, None, False)

        # Undo cache & uncached Trash fallback settings
        self.var_cache_enabled = tk.BooleanVar(value=True)
        self.var_trash_uncached = tk.BooleanVar(value=True)
        saved_limit = self.cache_mgr.config.get("cache_limit_gb", DEFAULT_CACHE_LIMIT_GB)
        try:
            limit_val = max(float(saved_limit), 0.0)
        except (TypeError, ValueError):
            limit_val = DEFAULT_CACHE_LIMIT_GB
        self.var_cache_limit_gb = tk.StringVar(value=f"{limit_val:.1f}")
        self._cache_trim_prompt_active = False
        self._last_checked_cache_limit = int(limit_val * 1024 * 1024 * 1024)

        # Preview rows, differential re-scan memory, verification cache & execution state
        self.rows: list[dict] = []
        self.scan_verify_cache: dict[tuple, tuple[bool, str, str]] = {}
        self.prev_scan_snapshot: dict[str, tuple[int, int, str]] = {}
        # Keyed by (realpath(dest_root), realpath(src_file)) so switching Destinations never leaks stale badges
        self.prev_merged_map: dict[tuple[str, str], str] = {}
        self.last_scan_signature: tuple | None = None
        self.scan_stale: bool = False
        self.selected_row_uid: int | None = None
        self.sidebar_visible: bool = True
        self.log_visible: bool = True
        self.log_drawer_height: int = 126
        self._log_paned_initialized: bool = False
        self._log_sash_dragging: bool = False
        self._pre_drag_log_height: int = 126
        self.last_scan_skipped_details: dict[str, list[str]] = {
            "icloud": [],
            "symlinks": [],
            "broken_aliases": [],
            "excluded": [],
            "partial": [],
            "office_temp": [],
            "locked": [],
            "compat": [],
        }
        self.is_busy = False
        self.stop_requested = False
        self._close_after_stop = False
        self.progress_popup = None
        self._modal_scroll_canvases: list[tk.Canvas] = []
        self._last_table_canvas_w: int = 0
        self._dest_probe_after_id = None
        self._conflict_flash_after_id = None
        self._user_explicit_structure_mode: bool = False
        self._tree_tip_after_id = None
        self._tree_tip_watch_id = None
        self._tree_tip_shown_at: float = 0.0
        self._tree_tip_win = None
        self._tree_tip_item: str | None = None
        self._placeholder_items: list[tuple[tk.Entry, tk.StringVar, tk.Label]] = []

        self._load_ui_prefs()
        if self.ui_zoom_pct != 100:
            self.fonts = build_font_palette(self.root_window, zoom_pct=self.ui_zoom_pct)
            self.theme["fonts"] = self.fonts
        self.var_ui_zoom.set(f"{self.ui_zoom_pct}%")
        self.var_sidebar_visible = tk.BooleanVar(value=self.sidebar_visible)
        self.var_log_visible = tk.BooleanVar(value=self.log_visible)
        self._setup_ui()
        self._build_menu_bar()
        self._bind_scan_option_traces()
        self._bind_shortcuts()
        self._refresh_presets_menu()
        self._sync_zoom_ui_metrics()
        self._sync_mode_suboptions()
        self._sync_subtoggle_state()
        self._sync_workspace_view()
        self._sync_view_mode_controls()
        self._refresh_storage_stats_async()
        self.refresh_swap_button_state()
        self._refresh_retry_button_state()
        self._refresh_source_listbox()
        self._refresh_source_empty_hint()
        self._refresh_dest_info()
        self._update_sidebar_tab_badges()
        self._refresh_action_states()
        ToolTip.register_hide_callback(self._hide_tree_tooltip)
        self.bind(
            "<Destroy>",
            lambda e: ToolTip.unregister_hide_callback(self._hide_tree_tooltip) if e.widget is self else None,
            add="+",
        )
        self.append_log("DirUnify ready. Add Source folder(s), choose Destination, then click Scan & Preview.")

    # --- UI Construction ---
    def _setup_ui(self):
        t = self.theme

        # Main split container: Left Navigator Panel + Right Workspace
        self.main_split = tk.Frame(self, bg=t["bg"], padx=12, pady=12)
        self.main_split.pack(fill="both", expand=True)

        # 1. Left Navigator Sidebar (scroll-capable fallback on compact heights; fits cleanly at 680px+)
        self.sidebar_outer = tk.Frame(
            self.main_split,
            bg=t["card_bg"],
            width=self._calc_sidebar_width(self.ui_zoom_pct),
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
        )
        self.sidebar_outer.pack(side="left", fill="y", padx=(0, 12))
        self.sidebar_outer.pack_propagate(False)
        self.sidebar_outer.grid_propagate(False)

        self.sidebar_canvas = tk.Canvas(
            self.sidebar_outer, bg=t["card_bg"], highlightthickness=0, bd=0
        )
        self.sidebar_canvas.grid(row=0, column=0, sticky="nsew")

        sidebar_scroll = AutoScrollbar(
            self.sidebar_outer, orient="vertical", command=self.sidebar_canvas.yview
        )
        sidebar_scroll.grid(row=0, column=1, sticky="ns")
        self.sidebar_outer.grid_rowconfigure(0, weight=1)
        self.sidebar_outer.grid_columnconfigure(0, weight=1)
        self.sidebar_canvas.configure(yscrollcommand=sidebar_scroll.set)

        self.sidebar_inner = tk.Frame(self.sidebar_canvas, bg=t["card_bg"], padx=12, pady=10)
        self.sidebar_win = self.sidebar_canvas.create_window(
            (0, 0), window=self.sidebar_inner, anchor="nw"
        )
        self.sidebar_inner.bind("<Configure>", self._update_sidebar_scroll)
        self.sidebar_canvas.bind("<Configure>", self._on_sidebar_resize)

        self._build_left_navigator(self.sidebar_inner)

        # 2. Right Workspace Panel
        self.right_panel = tk.Frame(self.main_split, bg=t["bg"])
        self.right_panel.pack(side="left", fill="both", expand=True)

        self._build_right_workspace(self.right_panel)

        if not self.sidebar_visible:
            self.sidebar_outer.pack_forget()
            self._sync_sidebar_toggle_button()

    def _update_sidebar_scroll(self, event=None):
        bbox = self.sidebar_canvas.bbox("all")
        if bbox and getattr(self, "_last_sidebar_bbox", None) != bbox:
            self._last_sidebar_bbox = bbox
            self.sidebar_canvas.configure(scrollregion=bbox)

    def _on_sidebar_resize(self, event):
        if getattr(self, "_last_sidebar_w", None) != event.width:
            self._last_sidebar_w = event.width
            self.sidebar_canvas.itemconfig(self.sidebar_win, width=event.width)

    def _create_popup_menu(self, parent=None) -> tk.Menu:
        if platform.system() == "Darwin":
            return tk.Menu(parent or self.root_window, tearoff=0)
        t = self.theme
        return tk.Menu(
            parent or self.root_window,
            tearoff=0,
            bg=t["card_bg"],
            fg=t["fg"],
            activebackground=t["btn_accent_bg"],
            activeforeground="#FFFFFF",
            font=self.fonts["control"],
        )

    def _make_sidebar_card(
        self,
        parent,
        title: str | None = None,
        accent_color: str | None = None,
        bg_color: str | None = None,
        border_color: str | None = None,
    ) -> tk.Frame:
        t = self.theme
        card_bg = bg_color or t["subcard_bg"]
        card_bdr = border_color or t["border"]
        card = tk.Frame(
            parent,
            bg=card_bg,
            highlightthickness=1,
            highlightbackground=card_bdr,
            bd=0,
            padx=11,
            pady=9,
        )
        card.pack(fill="x", pady=(0, 10))
        if title:
            title_row = tk.Frame(card, bg=card_bg)
            title_row.pack(fill="x", pady=(0, 7))
            if accent_color:
                tk.Frame(title_row, bg=accent_color, width=3, height=13).pack(side="left", padx=(0, 6))
            tk.Label(
                title_row,
                text=title,
                font=self.fonts["section"],
                bg=card_bg,
                fg=accent_color or t["fg_muted"],
                anchor="w",
            ).pack(side="left", fill="x", expand=True)
        return card

    def _attach_placeholder(self, entry: tk.Entry, text_var: tk.StringVar, placeholder: str, drop_cb=None):
        # Overlay a passive Label inside the Entry rather than writing placeholder text
        # into text_var, preventing placeholders from leaking into scan/validation paths.
        t = self.theme
        ph_lbl = tk.Label(
            entry,
            text=placeholder,
            bg=t["entry_bg"],
            fg=t["fg_muted"],
            font=entry.cget("font"),
            anchor="w",
            bd=0,
            padx=0,
            pady=0,
            cursor="xterm",
        )
        ph_lbl.bind("<Button-1>", lambda e: entry.focus_set())
        if drop_cb and HAS_TKINTERDND2 and hasattr(ph_lbl, "drop_target_register"):
            try:
                ph_lbl.drop_target_register(DND_FILES)
                ph_lbl.dnd_bind("<<Drop>>", drop_cb)
            except Exception:
                pass

        last_place_w = [None]

        def _sync(*_):
            if not ph_lbl.winfo_exists() or not entry.winfo_exists():
                return
            is_focused = False
            try:
                is_focused = (entry.focus_get() is entry)
            except Exception:
                pass
            is_placed = ph_lbl.winfo_manager() == "place"
            if text_var.get() or getattr(self, "is_busy", False) or is_focused:
                if is_placed:
                    last_place_w[0] = None
                    ph_lbl.place_forget()
            else:
                w = entry.winfo_width()
                if w <= 1:
                    return
                target_w = (w - 11) if w > 24 else 0
                if not is_placed or last_place_w[0] != target_w:
                    last_place_w[0] = target_w
                    if target_w > 0:
                        ph_lbl.place(x=7, rely=0.5, anchor="w", width=target_w)
                    else:
                        ph_lbl.place(x=7, rely=0.5, anchor="w")

        trace_id = text_var.trace_add("write", _sync)

        def _cleanup_trace(event=None):
            try:
                text_var.trace_remove("write", trace_id)
            except Exception:
                pass

        entry.bind("<Destroy>", _cleanup_trace, add="+")
        entry.bind("<Configure>", _sync, add="+")
        entry.bind("<FocusIn>", _sync, add="+")
        entry.bind("<FocusOut>", _sync, add="+")
        self._placeholder_items.append((entry, text_var, ph_lbl))
        _sync()

    def _sync_placeholders(self):
        alive: list[tuple[tk.Entry, tk.StringVar, tk.Label]] = []
        for entry, text_var, ph_lbl in self._placeholder_items:
            if not ph_lbl.winfo_exists() or not entry.winfo_exists():
                continue
            alive.append((entry, text_var, ph_lbl))
            is_focused = False
            try:
                is_focused = (entry.focus_get() is entry)
            except Exception:
                pass
            if text_var.get() or getattr(self, "is_busy", False) or is_focused:
                ph_lbl.place_forget()
            else:
                w = entry.winfo_width()
                if w > 24:
                    ph_lbl.place(x=7, rely=0.5, anchor="w", width=w - 11)
                else:
                    ph_lbl.place(x=7, rely=0.5, anchor="w")
        self._placeholder_items = alive

    def _refresh_source_empty_hint(self):
        if not hasattr(self, "src_empty_overlay") or not self.src_empty_overlay.winfo_exists():
            return
        if self.source_folders:
            self.src_empty_overlay.place_forget()
            if (
                hasattr(self, "src_ready_card")
                and self.src_ready_card.winfo_exists()
                and self.src_ready_card.winfo_manager() != "pack"
            ):
                # Re-pack the bottom bar before src_tree_wrap so tree expansion keeps it anchored at the bottom.
                self.src_ready_card.pack(side="bottom", fill="x", before=self.src_tree_wrap)
                self.src_ready_sep.pack(side="bottom", fill="x", before=self.src_tree_wrap)
        else:
            # Show only the centered card under the drop hint when 0 sources are queued (unless Browse Tree shrinks the pane).
            if hasattr(self, "src_ready_card") and self.src_ready_card.winfo_exists():
                self.src_ready_card.pack_forget()
                self.src_ready_sep.pack_forget()
            if hasattr(self, "src_empty_card") and self.src_empty_card.winfo_exists():
                if getattr(self, "_multi_picker_active", False):
                    self.src_empty_card.pack_forget()
                elif self.src_empty_card.winfo_manager() != "pack":
                    self.src_empty_card.pack()
            self.src_empty_overlay.place(relx=0.5, rely=0.5, anchor="center")

    def switch_sidebar_tab(self):
        tab = self.var_sidebar_tab.get()
        for f in (self.tab_rules_frame, self.tab_filters_frame, self.tab_cache_frame):
            f.pack_forget()
        target = {
            "rules": self.tab_rules_frame,
            "filters": self.tab_filters_frame,
            "cache": self.tab_cache_frame,
        }.get(tab, self.tab_rules_frame)
        target.pack(fill="x", expand=True)
        self._update_sidebar_scroll()
        self.sidebar_canvas.yview_moveto(0)

    def _build_left_navigator(self, parent):
        t = self.theme
        sub_bg = t["subcard_bg"]
        self.var_sidebar_tab = tk.StringVar(value="rules")

        # --- Header ---
        nav_hdr = tk.Frame(parent, bg=t["card_bg"])
        nav_hdr.pack(fill="x", pady=(0, 2))

        tk.Label(
            nav_hdr,
            text="DirUnify",
            font=self.fonts["app_title"],
            bg=t["card_bg"],
            fg=t["fg"],
            anchor="w",
        ).pack(side="left")

        zoom_bar = tk.Frame(nav_hdr, bg=t["card_bg"])
        zoom_bar.pack(side="right")

        self.btn_zoom_out = CustomButton(
            zoom_bar,
            text="−",
            command=lambda: self.step_ui_zoom(-1),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=6,
            pady=2,
        )
        self.btn_zoom_out.pack(side="left", padx=(0, 3))
        ToolTip(self.btn_zoom_out, "Decrease global UI font size (Cmd+- / Ctrl+-)", t)

        self.zoom_dropdown = FlatDropdown(
            zoom_bar,
            variable=self.var_ui_zoom,
            options=[(f"{z}%", f"{z}%") for z in UI_ZOOM_LEVELS],
            theme=t,
            command=self.set_ui_zoom,
            font=self.fonts["control_bold"],
            padx=5,
            pady=2,
            width=4,
        )
        self.zoom_dropdown.pack(side="left", padx=(0, 3))
        ToolTip(self.zoom_dropdown, "Global UI zoom level (75%–150%; Cmd+0 / Ctrl+0 resets to 100%)", t)

        self.btn_zoom_in = CustomButton(
            zoom_bar,
            text="+",
            command=lambda: self.step_ui_zoom(1),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=6,
            pady=2,
        )
        self.btn_zoom_in.pack(side="left")
        ToolTip(self.btn_zoom_in, "Increase global UI font size (Cmd+= / Ctrl+=)", t)

        tk.Label(
            parent,
            text="Merge 1 or more folders into 1 target safely",
            font=self.fonts["caption"],
            bg=t["card_bg"],
            fg=t["fg_muted"],
            anchor="w",
        ).pack(fill="x", pady=(0, 8))

        # --- Presets Bar ---
        preset_frame = tk.Frame(parent, bg=t["card_bg"])
        preset_frame.pack(fill="x", pady=(0, 8))

        tk.Label(
            preset_frame,
            text="Preset:",
            font=self.fonts["control_bold"],
            bg=t["card_bg"],
            fg=t["fg_muted"],
        ).pack(side="left", padx=(0, 6))

        self.preset_menubtn = FlatDropdown(
            preset_frame,
            variable=self.var_selected_preset,
            options=[("(No Saved Presets)", "(No Saved Presets)")],
            theme=t,
            font=self.fonts["control"],
            padx=8,
            pady=4,
            width=12,
        )
        self.preset_menubtn.pack(side="left", fill="x", expand=True, padx=(0, 6))
        ToolTip(self.preset_menubtn, "Load a saved Source, Destination, and rules preset", t)

        self.btn_save_preset = CustomButton(
            preset_frame,
            text="Save",
            command=self.save_current_preset,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=8,
            pady=4,
        )
        self.btn_save_preset.pack(side="left", padx=(0, 4))
        ToolTip(self.btn_save_preset, "Save current Source(s), Destination, and rule settings as a preset", t)

        self.btn_del_preset = CustomButton(
            preset_frame,
            text="Del",
            command=self.delete_selected_preset,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_del_preset.pack(side="left")
        ToolTip(self.btn_del_preset, "Delete the currently selected preset", t)

        tk.Frame(parent, bg=t["border"], height=1).pack(fill="x", pady=(0, 10))

        # --- Compact Source Folders Summary Card (full queue & browser live in Main Window) ---
        src_bg = t["src_card_bg"]
        src_card = self._make_sidebar_card(
            parent, bg_color=src_bg, border_color=t["src_card_border"]
        )

        src_header = tk.Frame(src_card, bg=src_bg)
        src_header.pack(fill="x", pady=(0, 6))
        tk.Frame(src_header, bg=t["grp_source_fg"], width=3, height=13).pack(side="left", padx=(0, 6))
        tk.Label(
            src_header,
            text="SOURCES — FOLDERS & FILES (A)",
            font=self.fonts["section"],
            bg=src_bg,
            fg=t["grp_source_fg"],
        ).pack(side="left")
        self.lbl_src_count = tk.Label(
            src_header,
            text="(0 queued)",
            font=self.fonts["caption"],
            bg=src_bg,
            fg=t["grp_source_fg"],
        )
        self.lbl_src_count.pack(side="right")

        self.lbl_sidebar_sources_summary = tk.Label(
            src_card,
            text="No source folders or files queued yet",
            bg=src_bg,
            fg=t["fg_muted"],
            font=self.fonts["control"],
            anchor="w",
            wraplength=310,
            justify="left",
        )
        self.lbl_sidebar_sources_summary.pack(fill="x", pady=(0, 8))

        if HAS_TKINTERDND2 and hasattr(src_card, "drop_target_register"):
            try:
                src_card.drop_target_register(DND_FILES)
                src_card.dnd_bind("<<Drop>>", self._on_dnd_drop_source)
                self.lbl_sidebar_sources_summary.drop_target_register(DND_FILES)
                self.lbl_sidebar_sources_summary.dnd_bind("<<Drop>>", self._on_dnd_drop_source)
            except Exception:
                pass

        src_btns_row = tk.Frame(src_card, bg=src_bg)
        src_btns_row.pack(fill="x")

        self.btn_add_src = CustomButton(
            src_btns_row,
            text="+ Folders",
            command=self.browse_add_source_folder,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=6,
            pady=4,
        )
        self.btn_add_src.grid(row=0, column=0, sticky="ew", padx=(0, 5), pady=(0, 5))
        ToolTip(
            self.btn_add_src,
            "Browse and add one or multiple Source folders (or items inside) into the queue",
            t,
        )

        self.btn_add_files_src = CustomButton(
            src_btns_row,
            text="+ Files",
            command=self.browse_add_source_files,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=6,
            pady=4,
        )
        self.btn_add_files_src.grid(row=0, column=1, sticky="ew", pady=(0, 5))
        ToolTip(
            self.btn_add_files_src,
            "Browse and add one or multiple individual files (or packages) into the Source queue",
            t,
        )

        self.btn_add_multi_src = CustomButton(
            src_btns_row,
            text="Browse Tree",
            command=self.browse_pick_multiple_subfolders,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_add_multi_src.grid(row=1, column=0, sticky="ew", padx=(0, 5))
        ToolTip(
            self.btn_add_multi_src,
            "Toggle the expandable Folder Tree inside the Main Window to pick folders or files",
            t,
        )

        self.btn_clr_src = CustomButton(
            src_btns_row,
            text="Clear",
            command=self.clear_sources,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_clr_src.grid(row=1, column=1, sticky="ew")
        ToolTip(self.btn_clr_src, "Clear all folders and files from the Source queue", t)
        for c_i in range(2):
            src_btns_row.grid_columnconfigure(c_i, weight=1, uniform="sb_src")

        # --- Reverse / Swap Button (Strictly 1 Source <-> 1 Destination only) ---
        self.btn_swap = CustomButton(
            parent,
            text="Swap Source ↔ Dest (A ↔ B)",
            command=self.swap_single_source_and_dest,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_swap.pack(fill="x", pady=(0, 10))
        ToolTip(
            self.btn_swap,
            "Swaps Source and Destination — only enabled when exactly 1 Source folder and Destination are set",
            t,
        )

        # --- Destination Folder Card (Folder B) ---
        dst_bg = t["dst_card_bg"]
        dst_card = self._make_sidebar_card(
            parent,
            "DESTINATION FOLDER (B)",
            accent_color=t["grp_dest_fg"],
            bg_color=dst_bg,
            border_color=t["dst_card_border"],
        )

        dest_row = tk.Frame(dst_card, bg=dst_bg)
        dest_row.pack(fill="x", pady=(0, 7))

        self.ent_dest = tk.Entry(
            dest_row,
            textvariable=self.dest_folder,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            highlightcolor=t["btn_accent_bg"],
            font=self.fonts["body"],
        )
        self.ent_dest.pack(side="left", fill="x", expand=True, ipady=4, padx=(0, 6))
        dest_ph = "Choose, paste, or drop folder..." if HAS_TKINTERDND2 else "Choose or paste folder..."
        self._attach_placeholder(self.ent_dest, self.dest_folder, dest_ph, drop_cb=self._on_dnd_drop_dest)
        ToolTip(
            self.ent_dest,
            "Destination folder path (Folder B) — type, paste, browse, or drag a folder here",
            t,
        )
        if HAS_TKINTERDND2 and hasattr(self.ent_dest, "drop_target_register"):
            try:
                self.ent_dest.drop_target_register(DND_FILES)
                self.ent_dest.dnd_bind("<<Drop>>", self._on_dnd_drop_dest)
            except Exception:
                pass

        self.btn_browse_dest = CustomButton(
            dest_row,
            text="Browse...",
            command=self.browse_destination,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=4,
        )
        self.btn_browse_dest.pack(side="right")
        ToolTip(self.btn_browse_dest, "Browse to choose the target Destination folder (Folder B)", t)

        dest_quick_row = tk.Frame(dst_card, bg=dst_bg)
        dest_quick_row.pack(fill="x")

        self.btn_paste_dest = CustomButton(
            dest_quick_row,
            text="Paste",
            command=self.paste_path_to_dest,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_paste_dest.grid(row=0, column=0, sticky="ew", padx=(0, 4))
        ToolTip(self.btn_paste_dest, "Paste a copied folder path from clipboard as Destination", t)

        self.btn_recent_dest = CustomButton(
            dest_quick_row,
            text="Recent ▾",
            command=lambda: self.show_recent_menu("dest", self.btn_recent_dest),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_recent_dest.grid(row=0, column=1, sticky="ew", padx=(0, 4))
        ToolTip(self.btn_recent_dest, "Pick from recently used Destination folders", t)

        self.btn_drives_dest = CustomButton(
            dest_quick_row,
            text="Drives ▾",
            command=lambda: self.show_drives_menu("dest", self.btn_drives_dest),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_drives_dest.grid(row=0, column=2, sticky="ew", padx=(0, 4))
        ToolTip(self.btn_drives_dest, "Quick-select a mounted external drive from /Volumes as Destination", t)

        self.btn_date_dest = CustomButton(
            dest_quick_row,
            text="+ Dated",
            command=self.append_date_to_dest,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=4,
        )
        self.btn_date_dest.grid(row=0, column=3, sticky="ew")
        ToolTip(self.btn_date_dest, "Appends a dated subfolder (Merged_YYYY-MM-DD) inside Destination", t)
        for c_i in range(4):
            dest_quick_row.grid_columnconfigure(c_i, weight=1, uniform="dq")

        self.lbl_dest_status = tk.Label(
            dst_card,
            text="No destination folder selected",
            bg=dst_bg,
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="w",
            wraplength=310,
            justify="left",
        )
        self.lbl_dest_status.pack(fill="x", pady=(7, 0))

        tk.Frame(parent, bg=t["border"], height=1).pack(fill="x", pady=(0, 10))

        # --- Always-Visible Transfer Mode Segmented Switch (Reactive Warm Amber Move / Cool Teal Copy) ---
        is_move_init = self.op_mode.get() == "move"
        init_mode_bg = t["mode_move_card_bg"] if is_move_init else t["mode_copy_card_bg"]
        init_mode_bdr = t["mode_move_card_border"] if is_move_init else t["mode_copy_card_border"]
        init_mode_fg = t["mode_move_fg"] if is_move_init else t["mode_copy_fg"]

        self.mode_card = tk.Frame(
            parent,
            bg=init_mode_bg,
            highlightthickness=1,
            highlightbackground=init_mode_bdr,
            bd=0,
            padx=11,
            pady=8,
        )
        self.mode_card.pack(fill="x", pady=(0, 10))
        self.mode_accent_bar = tk.Frame(self.mode_card, bg=init_mode_fg, width=3, height=16)
        self.mode_accent_bar.pack(side="left", padx=(0, 6))
        self.lbl_mode_title = tk.Label(
            self.mode_card,
            text="Mode:",
            font=self.fonts["control_bold"],
            bg=init_mode_bg,
            fg=init_mode_fg,
        )
        self.lbl_mode_title.pack(side="left", padx=(0, 8))

        self.seg_op_mode = SegmentedControl(
            self.mode_card,
            variable=self.op_mode,
            options=[("Move", "move"), ("Copy", "copy")],
            theme=t,
            command=self._sync_mode_suboptions,
            font=self.fonts["control_bold"],
            padx=8,
            pady=4,
            active_bg=t["mode_copy_active_bg"],
            inactive_bg=init_mode_bg,
            border_color=init_mode_bdr,
        )
        self.seg_op_mode.set_option_active_bg("move", t["mode_move_active_bg"])
        self.seg_op_mode.set_option_active_bg("copy", t["mode_copy_active_bg"])
        self.seg_op_mode.pack(side="left", fill="x", expand=True)
        self.seg_op_mode.set_tooltips({
            "move": "Transfers items into Destination, caches/removes verified duplicates, and cleans empty Source folders",
            "copy": "Copies unique/conflicting items into Destination while leaving Source folders untouched",
        })

        # --- Sidebar Settings Tab Bar (Slate Navigation Group) ---
        self.seg_sidebar_tabs = SegmentedControl(
            parent,
            variable=self.var_sidebar_tab,
            options=[
                ("Rules", "rules"),
                ("Filters & Speed", "filters"),
                ("Cache & Safety", "cache"),
            ],
            theme=t,
            command=self.switch_sidebar_tab,
            font=self.fonts["control_bold"],
            padx=6,
            pady=5,
            equal_width=False,
            active_bg=t["grp_nav_bg"],
        )
        self.seg_sidebar_tabs.pack(fill="x", pady=(0, 10))
        self._sidebar_tab_tips = self.seg_sidebar_tabs.set_tooltips({
            "rules": "Merge Rules: Folder Structure, Conflict & Duplicate Protection, Packages & Symlinks",
            "filters": "Filters & Speed: Exclusion globs, hidden/partial guards, verification engine & Hash DB",
            "cache": "Cache & Safety: Cross-volume Move check, APFS clones/hardlinks & FIFO Undo Cache",
        })

        self.sidebar_tab_body = tk.Frame(parent, bg=t["card_bg"])
        self.sidebar_tab_body.pack(fill="x")

        # =====================================================================
        # TAB 1: RULES (Structure, Conflicts, Packages & Symlinks)
        # =====================================================================
        self.tab_rules_frame = tk.Frame(self.sidebar_tab_body, bg=t["card_bg"])

        struct_card = self._make_sidebar_card(
            self.tab_rules_frame, "FOLDER STRUCTURE", accent_color=t["grp_struct_fg"]
        )
        self.seg_structure_mode = SegmentedControl(
            struct_card,
            variable=self.var_structure_mode,
            options=[
                ("Match Folders", "match_folders"),
                ("Contents Only", "nested"),
                ("Flatten", "flatten"),
            ],
            theme=t,
            command=self._on_user_structure_mode_changed,
            font=self.fonts["control_bold"],
            padx=4,
            pady=4,
            equal_width=False,
            active_bg=t["grp_struct_bg"],
        )
        self.seg_structure_mode.pack(fill="x")
        self.seg_structure_mode.set_tooltips({
            "match_folders": (
                "Keeps each Source folder's own name inside Destination\n"
                "(Src/Photos/a.jpg → Dest/Photos/a.jpg) so matching Level-2 folders merge together"
            ),
            "nested": (
                "Merges contents inside Source directly into Destination\n"
                "(Src/a.jpg → Dest/a.jpg) while preserving internal subfolders"
            ),
            "flatten": "Places every file directly inside Destination root (strips all subfolders)",
        })

        conflict_card = self._make_sidebar_card(self.tab_rules_frame)
        conflict_hdr = tk.Frame(conflict_card, bg=sub_bg)
        conflict_hdr.pack(fill="x", pady=(0, 7))
        tk.Frame(conflict_hdr, bg=t["warn_fg"], width=3, height=13).pack(side="left", padx=(0, 6))
        self.lbl_conflict_card_title = tk.Label(
            conflict_hdr,
            text="CONFLICT & DUPLICATE PROTECTION (≥ 1)",
            font=self.fonts["section"],
            bg=sub_bg,
            fg=t["fg_muted"],
            anchor="w",
        )
        self.lbl_conflict_card_title.pack(side="left", fill="x", expand=True)

        self.chk_rename_older = CustomCheckbutton(
            conflict_card,
            text="Rename older file with suffix (keep both; newer clean)",
            variable=self.var_rename_older,
            command=self.on_ticker_1_toggle,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_rename_older.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_rename_older,
            "When two colliding files differ, keeps the newer copy with its original name and adds a suffix to the older file",
            t,
        )

        sfx_row = tk.Frame(conflict_card, bg=sub_bg, padx=16)
        sfx_row.pack(fill="x", pady=(0, 8))
        tk.Label(
            sfx_row,
            text="Suffix:",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["control"],
        ).pack(side="left", padx=(0, 6))

        self.suffix_style_menu = FlatDropdown(
            sfx_row,
            variable=self.var_conflict_suffix,
            options=[
                ("name (2).ext → (3)", "numbered"),
                ("name_2.ext → _3", "underscore"),
                ("name (from Src).ext", "source_tag"),
            ],
            theme=t,
            font=self.fonts["control"],
            padx=7,
            pady=3,
            width=None,
        )
        self.suffix_style_menu.pack(side="left", fill="x", expand=True)
        ToolTip(
            self.suffix_style_menu,
            "Choose how older differing collisions are renamed (e.g. 'photo (2).jpg', 'photo_2.jpg', or 'photo (from Src).jpg')",
            t,
        )

        tk.Frame(conflict_card, bg=t["border"], height=1).pack(fill="x", pady=(0, 7))

        self.chk_check_identical = CustomCheckbutton(
            conflict_card,
            text="Verify 100% same content & metadata (skip)",
            variable=self.var_check_identical,
            command=self.on_ticker_2_toggle,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_check_identical.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_check_identical,
            "Verifies whether colliding files are 100% identical (Size + optional 64KB pre-hash + SHA-256 + optional openrsync/metadata) before deduplicating or skipping",
            t,
        )

        sub_frame = tk.Frame(conflict_card, bg=sub_bg, padx=16)
        sub_frame.pack(fill="x")

        self.chk_global_dedup = CustomCheckbutton(
            sub_frame,
            text="Global Dedup (check ALL Dest subfolders)",
            variable=self.var_global_dedup,
            command=self._sync_subtoggle_state,
            bg=sub_bg,
            fg=t["prev_batch_fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=280,
            justify="left",
        )
        self.chk_global_dedup.pack(fill="x", pady=(0, 4))
        ToolTip(
            self.chk_global_dedup,
            "Scans all subfolders of Destination (and earlier Sources) via a size-bucketed SHA-256 index\n"
            "Catches identical files sitting in different subfolders or under different filenames\n"
            "(0-byte files are skipped from cross-folder matching so empty markers don't false-match)",
            t,
        )

        self.chk_global_dedup_above = CustomCheckbutton(
            sub_frame,
            text="Check parent folder levels above Dest",
            variable=self.var_global_dedup_above,
            command=self._sync_subtoggle_state,
            bg=sub_bg,
            fg=t["prev_batch_fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control"],
            wraplength=280,
            justify="left",
        )
        self.chk_global_dedup_above.pack(fill="x", pady=(0, 3))
        ToolTip(
            self.chk_global_dedup_above,
            "Also scan sibling/parent directories N levels above the selected Destination folder for existing copies\n"
            "(Queued Source folders, ~/.dirunify, Trash, and system/other volume roots are safely excluded)",
            t,
        )

        g_lvl_row = tk.Frame(sub_frame, bg=sub_bg, padx=16)
        g_lvl_row.pack(fill="x", pady=(0, 2))
        tk.Label(
            g_lvl_row,
            text="Levels above:",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["control"],
        ).pack(side="left", padx=(0, 6))

        self.global_levels_menu = FlatDropdown(
            g_lvl_row,
            variable=self.var_global_dedup_levels,
            options=[
                ("1 level up", "1"),
                ("2 levels up", "2"),
                ("3 levels up", "3"),
                ("4 levels up", "4"),
                ("5 levels up", "5"),
            ],
            theme=t,
            command=lambda *_: self._refresh_global_scope_label(),
            font=self.fonts["control"],
            padx=7,
            pady=2,
            width=11,
        )
        self.global_levels_menu.pack(side="left", fill="x", expand=True)
        ToolTip(
            self.global_levels_menu,
            "How many parent directory levels above Destination to index during Global Dedup",
            t,
        )

        self.lbl_global_scope = tk.Label(
            sub_frame,
            text="",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="w",
            wraplength=264,
            justify="left",
            padx=16,
        )
        self.lbl_global_scope.pack(fill="x", pady=(0, 4))

        self.chk_strict_media_meta = CustomCheckbutton(
            sub_frame,
            text="Strict dates/tags for media & macOS files only",
            variable=self.var_strict_media_meta,
            bg=sub_bg,
            fg=t["fg_muted"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control"],
            wraplength=280,
            justify="left",
        )
        self.chk_strict_media_meta.pack(fill="x")

        tooltip_text = (
            "Strict metadata matching (Modified Date + Finder tags/xattrs + bytes) "
            "applies ONLY to metadata-sensitive filetypes:\n\n"
            "• Photos & RAW: .jpg, .jpeg, .png, .heic, .heif, .tif, .tiff, .raw, .cr2, .cr3, .nef, .arw, .dng\n"
            "• Video & Audio: .mov, .mp4, .m4v, .avi, .mkv, .mts, .wav, .aiff, .flac, .m4a, .mp3\n"
            "• macOS & Design Docs: .psd, .ai, .sketch, .fig, .pages, .numbers, .key, .rtfd, .webloc, .scpt\n\n"
            "Standard filetypes (.pdf, .docx, .txt, .csv, .zip, code, etc.) ignore download/copy date drift "
            "and match on Size + SHA-256 + openrsync -c\n"
            "When UNchecked, all filetypes match on Size + SHA-256 + openrsync -c"
        )
        ToolTip(self.chk_strict_media_meta, tooltip_text, t, wraplength=420)

        mac_card = self._make_sidebar_card(
            self.tab_rules_frame, "PACKAGES & SYMLINKS", accent_color=t["grp_nav_fg"]
        )

        self.chk_protect_packages = CustomCheckbutton(
            mac_card,
            text="Protect macOS bundles (.app, .rtfd, etc.) as atomic",
            variable=self.var_protect_packages,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=290,
            justify="left",
        )
        self.chk_protect_packages.pack(fill="x", pady=(0, 8))
        ToolTip(
            self.chk_protect_packages,
            "Treats macOS bundle directories (.app, .rtfd, .xcodeproj, .pages, etc.) as atomic units so internal resources are never renamed or split",
            t,
        )

        sym_row = tk.Frame(mac_card, bg=sub_bg)
        sym_row.pack(fill="x")
        tk.Label(
            sym_row,
            text="Symlinks:",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        ).pack(side="left", padx=(0, 6))

        self.sym_policy_menu = FlatDropdown(
            sym_row,
            variable=self.var_symlink_policy,
            options=[
                ("Skip (Safe)", "skip"),
                ("Preserve Symlink As-Is", "preserve"),
                ("Follow & Copy Target", "follow"),
            ],
            theme=t,
            font=self.fonts["control"],
            padx=7,
            pady=3,
            width=None,
        )
        self.sym_policy_menu.pack(side="left", fill="x", expand=True)
        ToolTip(
            self.sym_policy_menu,
            "• skip: Safely skip all symbolic links\n"
            "• preserve: Keep symlinks as symbolic links (compare by target path)\n"
            "• follow: Dereference symlinks and copy target file/folder contents (in Move mode, removes only the source symlink safely)",
            t,
        )

        # =====================================================================
        # TAB 2: FILTERS & SPEED (Exclusions, Engine & Hash DB)
        # =====================================================================
        self.tab_filters_frame = tk.Frame(self.sidebar_tab_body, bg=t["card_bg"])

        excl_card = self._make_sidebar_card(
            self.tab_filters_frame, "SCAN EXCLUSIONS & GUARDS", accent_color=t["grp_nav_fg"]
        )

        self.chk_skip_hidden = CustomCheckbutton(
            excl_card,
            text="Skip hidden dotfiles & dotfolders (.*)",
            variable=self.var_skip_hidden,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_skip_hidden.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_skip_hidden,
            "Skip hidden files and folders starting with '.' (such as .git, .env, .htaccess)",
            t,
        )

        self.chk_skip_partial_dl = CustomCheckbutton(
            excl_card,
            text="Skip partial downloads (.crdownload, .part, .tmp)",
            variable=self.var_skip_partial_dl,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_skip_partial_dl.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_skip_partial_dl,
            "Skip incomplete browser or transfer download files (.crdownload, .part, .download, .partial, .tmp, .!qb, .bc!)",
            t,
        )

        self.chk_skip_office_temp = CustomCheckbutton(
            excl_card,
            text="Skip Office/LibreOffice locks (~$*, .~lock.*)",
            variable=self.var_skip_office_temp,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_skip_office_temp.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_skip_office_temp,
            "Skip temporary Microsoft Office (~$*) and LibreOffice (.~lock.*) lock files created while documents are open",
            t,
        )

        self.chk_auto_sanitize_names = CustomCheckbutton(
            excl_card,
            text="Auto-sanitize FAT/exFAT/NTFS/SMB names (: ? * → _)",
            variable=self.var_auto_sanitize_names,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_auto_sanitize_names.pack(fill="x", pady=(0, 4))
        ToolTip(
            self.chk_auto_sanitize_names,
            "Checked by default, and utilized automatically ONLY when a FAT32/exFAT/NTFS/SMB destination is detected\n"
            "Replaces characters illegal on those volumes (< > : \" \\ | ? *) with '_'\n"
            "and trims trailing spaces/dots instead of blocking those files as errors",
            t,
        )

        tk.Frame(excl_card, bg=t["border"], height=1).pack(fill="x", pady=(4, 8))

        excl_row = tk.Frame(excl_card, bg=sub_bg)
        excl_row.pack(fill="x", pady=(0, 2))
        tk.Label(
            excl_row,
            text="Exclude globs:",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["control"],
        ).pack(side="left", padx=(0, 6))

        self.ent_exclude_patterns = tk.Entry(
            excl_row,
            textvariable=self.var_exclude_patterns,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            highlightcolor=t["btn_accent_bg"],
            font=self.fonts["control"],
        )
        self.ent_exclude_patterns.pack(side="left", fill="x", expand=True, ipady=3)
        self._attach_placeholder(
            self.ent_exclude_patterns,
            self.var_exclude_patterns,
            "e.g. *.log, node_modules, .git",
        )
        ToolTip(
            self.ent_exclude_patterns,
            "Comma-separated filenames, folders, or globs to skip\nExample: *.log, node_modules, .git, __pycache__",
            t,
        )

        eng_card = self._make_sidebar_card(
            self.tab_filters_frame, "VERIFICATION ENGINE & HASH DB", accent_color=t["grp_verify_fg"]
        )

        self.seg_verify_engine = SegmentedControl(
            eng_card,
            variable=self.var_verify_engine,
            options=[("Dual (SHA-256 + rsync)", "dual"), ("Fast (SHA-256 only)", "fast")],
            theme=t,
            font=self.fonts["control_bold"],
            padx=6,
            pady=4,
            active_bg=t["grp_verify_bg"],
        )
        self.seg_verify_engine.pack(fill="x", pady=(0, 8))
        self.seg_verify_engine.set_tooltips({
            "dual": "Verifies Size, optional 64KB pre-hash, SHA-256, and macOS openrsync -c cross-check",
            "fast": "Verifies Size, optional 64KB pre-hash, and SHA-256 only (skips openrsync subprocesses for speed)",
        })

        self.chk_quick_prehash = CustomCheckbutton(
            eng_card,
            text="Fast 64KB head/tail pre-hash before full SHA-256",
            variable=self.var_quick_prehash,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_quick_prehash.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_quick_prehash,
            "Computes a fast 64KB head + 64KB tail fingerprint on files > 128KB before running full SHA-256",
            t,
        )

        self.chk_use_hash_cache = CustomCheckbutton(
            eng_card,
            text="Persist SHA-256 index across scans (instant re-scan)",
            variable=self.var_use_hash_cache,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_use_hash_cache.pack(fill="x", pady=(0, 8))
        ToolTip(
            self.chk_use_hash_cache,
            "Caches computed SHA-256 digests on SSD (~/.dirunify/hash_cache.db) keyed by size & modification time for near-instant re-scans",
            t,
        )

        tk.Frame(eng_card, bg=t["border"], height=1).pack(fill="x", pady=(0, 7))

        hash_db_row = tk.Frame(eng_card, bg=sub_bg)
        hash_db_row.pack(fill="x")
        self.lbl_hash_cache_usage = tk.Label(
            hash_db_row,
            text="Hash DB: 0.0 MB (0 files)",
            bg=sub_bg,
            fg=t["fg_muted"],
            font=self.fonts["control"],
            anchor="w",
        )
        self.lbl_hash_cache_usage.pack(side="left")

        self.btn_clear_hash_cache = CustomButton(
            hash_db_row,
            text="Clear Hash DB",
            command=self.clear_hash_cache_clicked,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=8,
            pady=3,
        )
        self.btn_clear_hash_cache.pack(side="right")
        ToolTip(
            self.btn_clear_hash_cache,
            "Delete the persistent scan SHA-256 index from SSD (~/.dirunify/hash_cache.db) — does not affect Undo history",
            t,
        )

        # =====================================================================
        # TAB 3: CACHE & SAFETY (Mode Options + Undo FIFO Cache)
        # =====================================================================
        self.tab_cache_frame = tk.Frame(self.sidebar_tab_body, bg=t["card_bg"])

        safety_card = self._make_sidebar_card(
            self.tab_cache_frame, "TRANSFER SAFETY & CLONING", accent_color=t["grp_mode_fg"]
        )

        self.chk_verify_cross_vol = CustomCheckbutton(
            safety_card,
            text="Verify SHA-256 before deleting cross-volume Moves",
            variable=self.var_verify_cross_vol,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_verify_cross_vol.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_verify_cross_vol,
            "When moving files across different drives/volumes, verifies destination SHA-256 matches source before deleting the source",
            t,
        )

        self.chk_keep_empty_src_root = CustomCheckbutton(
            safety_card,
            text="Keep empty Source root folder(s) after Move",
            variable=self.var_keep_empty_src_root,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_keep_empty_src_root.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_keep_empty_src_root,
            "Unchecked by default: empty Source root folder(s) are removed after Move, while OS/system folders "
            "(Home, Desktop, Downloads, Documents, etc.) and external drive roots are always safely preserved.\n"
            "Check this to keep ALL top-level Source root folders intact even when empty",
            t,
        )

        tk.Frame(safety_card, bg=t["border"], height=1).pack(fill="x", pady=(4, 7))

        self.chk_include_empty_dirs = CustomCheckbutton(
            safety_card,
            text="Include empty subfolders (Move & Copy)",
            variable=self.var_include_empty_dirs,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_include_empty_dirs.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_include_empty_dirs,
            "In Move and Copy modes (non-Flattened), preserves genuinely empty source subfolders inside Destination",
            t,
        )

        self.chk_apfs_clone = CustomCheckbutton(
            safety_card,
            text="Use APFS instant clones (cp -c) in Copy mode",
            variable=self.var_apfs_clone,
            command=self._on_copy_method_changed,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_apfs_clone.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_apfs_clone,
            "Uses zero-extra-space APFS copy-on-write clones (cp -c) when copying on the same macOS APFS volume",
            t,
        )

        self.chk_hardlink_mode = CustomCheckbutton(
            safety_card,
            text="Use hardlinks (os.link) on same volume in Copy mode",
            variable=self.var_hardlink_mode,
            command=self._on_copy_method_changed,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_hardlink_mode.pack(fill="x")
        ToolTip(
            self.chk_hardlink_mode,
            "Creates hardlinks for regular files when Source & Destination share the same POSIX/APFS volume (zero extra space)\n"
            "Note: Hardlinked copies share the same underlying file data (edits affect both) — takes priority over APFS clones; "
            "packages, symlinks, and cross-volume files fall back cleanly to clone/copy",
            t,
        )

        cache_card = self._make_sidebar_card(
            self.tab_cache_frame, "UNDO ROLLBACK CACHE (FIFO)", accent_color=t["grp_cache_fg"]
        )

        self.chk_cache = CustomCheckbutton(
            cache_card,
            text="Keep replaced & deduped files in Undo cache",
            variable=self.var_cache_enabled,
            command=self.refresh_cache_display,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_cache.pack(fill="x", pady=(0, 5))
        ToolTip(
            self.chk_cache,
            "Saves displaced older files and removed identical duplicates in the FIFO Undo Cache so you can restore them later",
            t,
        )

        self.chk_trash_uncached = CustomCheckbutton(
            cache_card,
            text="Move uncached deleted duplicates to OS Trash",
            variable=self.var_trash_uncached,
            bg=sub_bg,
            fg=t["fg"],
            disabled_fg=t["btn_disabled_fg"],
            disabled_bg=t["btn_disabled_bg"],
            font=self.fonts["control_bold"],
            wraplength=296,
            justify="left",
        )
        self.chk_trash_uncached.pack(fill="x", pady=(0, 6))
        ToolTip(
            self.chk_trash_uncached,
            "Safety fallback when Cache is disabled, 0 GB, or a file exceeds the cache cap:\n"
            "moves removed duplicates/overwritten targets to OS Trash instead of deleting permanently",
            t,
        )

        limit_row = tk.Frame(cache_card, bg=sub_bg)
        limit_row.pack(fill="x", pady=(4, 7))

        tk.Label(
            limit_row,
            text="Max Cache Size (GB):",
            bg=sub_bg,
            fg=t["fg"],
            font=self.fonts["control"],
        ).pack(side="left")

        self.ent_cache_gb = tk.Entry(
            limit_row,
            textvariable=self.var_cache_limit_gb,
            width=7,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            highlightcolor=t["btn_accent_bg"],
            font=self.fonts["control"],
            justify="center",
        )
        self.ent_cache_gb.pack(side="left", padx=6, ipady=2)
        self.ent_cache_gb.bind("<FocusOut>", self.on_cache_limit_committed)
        self.ent_cache_gb.bind("<Return>", self.on_cache_limit_committed)
        ToolTip(
            self.ent_cache_gb,
            "Maximum disk space (GB) allowed for Undo Cache before oldest backups are FIFO-evicted",
            t,
        )

        self.cache_meter_var = tk.DoubleVar(value=0.0)
        self.cache_meter_bar = ttk.Progressbar(
            cache_card,
            variable=self.cache_meter_var,
            maximum=100,
        )
        self.cache_meter_bar.pack(fill="x", pady=(2, 6))

        self.lbl_cache_usage = tk.Label(
            cache_card,
            text="Cache: 0.0 MB / 4.00 GB (0.0%)",
            bg=sub_bg,
            fg=t["prev_batch_fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        )
        self.lbl_cache_usage.pack(fill="x", pady=(0, 8))

        self.btn_clear_cache = CustomButton(
            cache_card,
            text="Clear Undo Cache",
            command=self.clear_cache_clicked,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_clear_cache.pack(fill="x")
        ToolTip(
            self.btn_clear_cache,
            "Delete all Undo Cache backup files on disk immediately to reclaim space",
            t,
        )

         # Show default Rules tab initially
        self.tab_rules_frame.pack(fill="x", expand=True)

        # --- Pinned Sidebar Footer (anchored outside scroll canvas so it never clips) ---
        tk.Frame(self.sidebar_outer, bg=t["border"], height=1).grid(
            row=1, column=0, columnspan=2, sticky="ew"
        )
        mini_footer = tk.Frame(
            self.sidebar_outer,
            bg=t["header_bg"],
            padx=12,
            pady=6,
        )
        mini_footer.grid(row=2, column=0, columnspan=2, sticky="ew")
        self.lbl_sidebar_cache_mini = tk.Label(
            mini_footer,
            text="Cache: 0.0 MB / 4.00 GB (0.0%)",
            bg=t["header_bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="w",
            cursor="pointinghand" if platform.system() == "Darwin" else "hand2",
        )
        self.lbl_sidebar_cache_mini.pack(side="left", fill="x", expand=True)
        self.lbl_sidebar_cache_mini.bind(
            "<Button-1>",
            lambda e: (self.var_sidebar_tab.set("cache"), self.switch_sidebar_tab()),
        )
        ToolTip(self.lbl_sidebar_cache_mini, "Click to open Cache & Safety tab", t)

        self.left_controls = [
            self.btn_save_preset,
            self.btn_del_preset,
            self.btn_add_src,
            self.btn_add_files_src,
            self.btn_add_multi_src,
            self.btn_clr_src,
            self.btn_browse_dest,
            self.btn_paste_dest,
            self.btn_recent_dest,
            self.btn_drives_dest,
            self.btn_date_dest,
            self.btn_clear_hash_cache,
            self.btn_clear_cache,
        ]

    def _update_empty_state(self):
        t = self.theme
        n_src = len(self.source_folders)
        has_src = n_src > 0
        dest_p = self.dest_folder.get().strip()
        has_dest = bool(dest_p)
        paths_ok = has_src and has_dest and (self._validate_paths() is None)

        step1_txt = f"✓ 1. {n_src} Source(s) added" if has_src else "○ 1. Add Source(s)"
        step1_fg = t["success_fg"] if has_src else t["fg_muted"]
        step2_txt = "✓ 2. Destination set" if has_dest else "○ 2. Choose Destination"
        step2_fg = t["success_fg"] if has_dest else t["fg_muted"]
        step3_txt = "● 3. Click Scan & Preview" if paths_ok else "○ 3. Scan & Preview"
        step3_fg = t["prev_batch_fg"] if paths_ok else t["fg_muted"]
        scan_state = "normal" if (paths_ok and not self.is_busy) else "disabled"

        # Keep the Ready-to-Preview checklists synchronized inside both the centered Sources card and bottom bar.
        if hasattr(self, "lbl_src_card_step1"):
            self.lbl_src_card_step1.config(text=step1_txt, fg=step1_fg)
        if hasattr(self, "lbl_src_card_step2"):
            self.lbl_src_card_step2.config(text=step2_txt, fg=step2_fg)
        if hasattr(self, "lbl_src_card_step3"):
            self.lbl_src_card_step3.config(text=step3_txt, fg=step3_fg)
        if hasattr(self, "btn_src_card_scan"):
            self.btn_src_card_scan.set_state(scan_state)
        if hasattr(self, "lbl_src_step1"):
            self.lbl_src_step1.config(text=step1_txt, fg=step1_fg)
        if hasattr(self, "lbl_src_step2"):
            self.lbl_src_step2.config(text=step2_txt, fg=step2_fg)
        if hasattr(self, "lbl_src_step3"):
            self.lbl_src_step3.config(text=step3_txt, fg=step3_fg)
        if hasattr(self, "btn_src_ready_scan"):
            self.btn_src_ready_scan.set_state(scan_state)

        if not hasattr(self, "empty_state_frame"):
            return
        if self.is_busy or len(self.rows) > 0:
            self.empty_state_frame.place_forget()
            return

        if hasattr(self, "lbl_empty_step1"):
            self.lbl_empty_step1.config(text=step1_txt, fg=step1_fg)
        if hasattr(self, "lbl_empty_step2"):
            self.lbl_empty_step2.config(text=step2_txt, fg=step2_fg)
        if hasattr(self, "lbl_empty_step3"):
            self.lbl_empty_step3.config(text=step3_txt, fg=step3_fg)
        if hasattr(self, "btn_empty_scan"):
            self.btn_empty_scan.set_state(scan_state)

        self.empty_state_frame.place(relx=0.5, rely=0.54, anchor="center")
        self.empty_state_frame.lift()

    def _build_sources_workspace(self, parent):
        """
        Builds the Main Window Sources (A) workspace: a split PanedWindow holding
        the optional expandable Folder Browser above the always-visible Queued
        Source Folders table so adding folders updates the main window immediately.
        """
        t = self.theme
        self.sources_paned = tk.PanedWindow(
            parent,
            orient="vertical",
            bg=t["border"],
            sashwidth=5,
            sashpad=1,
            bd=0,
            relief="flat",
        )
        self.sources_paned.pack(fill="both", expand=True)

        # Build inline expandable folder tree (added as top pane only when Browse Tree is open)
        self._build_inline_multi_picker(self.sources_paned)

        self.src_queue_container = tk.Frame(
            self.sources_paned,
            bg=t["row_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
        )
        self.sources_paned.add(self.src_queue_container, minsize=185, stretch="always")

        hdr_bar = tk.Frame(self.src_queue_container, bg=t["header_bg"], padx=12, pady=8)
        hdr_bar.pack(fill="x")

        tk.Label(
            hdr_bar,
            text="📁 Queued Sources — Folders & Files (A)",
            bg=t["header_bg"],
            fg=t["fg"],
            font=self.fonts["heading"],
            anchor="w",
        ).pack(side="left")

        self.lbl_src_queue_count = tk.Label(
            hdr_bar,
            text="(0 items)",
            bg=t["header_bg"],
            fg=t["grp_source_fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        )
        self.lbl_src_queue_count.pack(side="left", padx=(8, 0))

        tk.Label(
            hdr_bar,
            text="Higher row wins tie-breakers  ·  Double-click to browse/preview",
            bg=t["header_bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="e",
        ).pack(side="right")

        tool_bar = tk.Frame(self.src_queue_container, bg=t["subcard_bg"], padx=12, pady=8)
        tool_bar.pack(fill="x")

        self.btn_q_add = CustomButton(
            tool_bar,
            text="+ Add Folder",
            command=self.browse_add_source_folder,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=4,
        )
        self.btn_q_add.pack(side="left", padx=(0, 5))
        ToolTip(
            self.btn_q_add,
            "Browse and add one or multiple Source folders (use Cmd+Click / Shift+Click on macOS)",
            t,
        )

        self.btn_q_add_files = CustomButton(
            tool_bar,
            text="+ Add Files",
            command=self.browse_add_source_files,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=4,
        )
        self.btn_q_add_files.pack(side="left", padx=(0, 5))
        ToolTip(
            self.btn_q_add_files,
            "Browse and add individual files (or packages) into the Source queue",
            t,
        )

        self.btn_q_multi = CustomButton(
            tool_bar,
            text="📁 Browse Tree",
            command=self.browse_pick_multiple_subfolders,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=4,
        )
        self.btn_q_multi.pack(side="left")
        ToolTip(
            self.btn_q_multi,
            "Toggle the expandable Folder Tree above the queue to inspect and pick folders or files",
            t,
        )

        tk.Frame(tool_bar, bg=t["border"], width=1).pack(side="left", fill="y", padx=9, pady=2)

        self.btn_paste_src = CustomButton(
            tool_bar,
            text="Paste",
            command=self.paste_path_to_source,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_paste_src.pack(side="left", padx=(0, 5))
        ToolTip(self.btn_paste_src, "Paste copied folder path(s) from clipboard", t)

        self.btn_recent_src = CustomButton(
            tool_bar,
            text="Recent ▾",
            command=lambda: self.show_recent_menu("source", self.btn_recent_src),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_recent_src.pack(side="left", padx=(0, 5))
        ToolTip(self.btn_recent_src, "Quick-add from recently used Source folders", t)

        self.btn_drives_src = CustomButton(
            tool_bar,
            text="Drives ▾",
            command=lambda: self.show_drives_menu("source", self.btn_drives_src),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_drives_src.pack(side="left")
        ToolTip(self.btn_drives_src, "Quick-add a mounted external drive from /Volumes", t)

        self.btn_q_clr_src = CustomButton(
            tool_bar,
            text="Clear",
            command=self.clear_sources,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_q_clr_src.pack(side="right")
        ToolTip(self.btn_q_clr_src, "Clear all folders from the Source queue", t)

        self.btn_rem_src = CustomButton(
            tool_bar,
            text="Remove",
            command=self.remove_selected_sources,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_rem_src.pack(side="right", padx=(0, 5))
        ToolTip(self.btn_rem_src, "Remove selected folder(s) from the queue (Delete / Backspace)", t)

        tk.Frame(tool_bar, bg=t["border"], width=1).pack(side="right", fill="y", padx=9, pady=2)

        self.btn_src_down = CustomButton(
            tool_bar,
            text="▼",
            command=self.move_source_down,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_src_down.pack(side="right")
        ToolTip(self.btn_src_down, "Move selected source lower in merge priority", t)

        self.btn_src_up = CustomButton(
            tool_bar,
            text="▲",
            command=self.move_source_up,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_src_up.pack(side="right", padx=(0, 5))
        ToolTip(self.btn_src_up, "Move selected source higher (wins tie-breakers)", t)

        tk.Frame(self.src_queue_container, bg=t["border"], height=1).pack(fill="x")

        # Pack the Ready-to-Preview checklist at the bottom BEFORE the tree expands so it always stays visible.
        self.src_ready_card = tk.Frame(
            self.src_queue_container,
            bg=t["subcard_bg"],
            padx=12,
            pady=9,
        )
        self.src_ready_card.pack(side="bottom", fill="x")
        self.src_ready_sep = tk.Frame(self.src_queue_container, bg=t["border"], height=1)
        self.src_ready_sep.pack(side="bottom", fill="x")

        tk.Label(
            self.src_ready_card,
            text="Ready to Preview Your Merge",
            bg=t["subcard_bg"],
            fg=t["fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        ).pack(fill="x", pady=(0, 5))

        steps_inline = tk.Frame(self.src_ready_card, bg=t["subcard_bg"])
        steps_inline.pack(fill="x", pady=(0, 8))

        self.lbl_src_step1 = tk.Label(
            steps_inline,
            text="○ 1. Add Source(s)",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_step1.pack(side="left")
        tk.Label(steps_inline, text="  →  ", bg=t["subcard_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_src_step2 = tk.Label(
            steps_inline,
            text="○ 2. Choose Destination",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_step2.pack(side="left")
        tk.Label(steps_inline, text="  →  ", bg=t["subcard_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_src_step3 = tk.Label(
            steps_inline,
            text="○ 3. Scan & Preview",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_step3.pack(side="left")

        ready_btns = tk.Frame(self.src_ready_card, bg=t["subcard_bg"])
        ready_btns.pack(fill="x")

        self.btn_src_ready_add_dir = CustomButton(
            ready_btns,
            text="+ Add Source Folder",
            command=lambda: None if self.is_busy else self.browse_add_source_folder(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_src_ready_add_dir.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_src_ready_add_dir, "Browse and add Source folder(s) (Folder A)", t)

        self.btn_src_ready_add_file = CustomButton(
            ready_btns,
            text="+ Add Source Files",
            command=lambda: None if self.is_busy else self.browse_add_source_files(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_src_ready_add_file.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_src_ready_add_file, "Browse and add individual Source file(s) (Folder A)", t)

        self.btn_src_ready_dest = CustomButton(
            ready_btns,
            text="Choose Destination",
            command=lambda: None if self.is_busy else self.browse_destination(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_src_ready_dest.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_src_ready_dest, "Choose the target Destination folder (Folder B)", t)

        self.btn_src_ready_scan = CustomButton(
            ready_btns,
            text="Scan & Preview",
            command=lambda: None if self.is_busy else self.start_scan_thread(),
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=4,
        )
        self.btn_src_ready_scan.pack(side="right")
        ToolTip(self.btn_src_ready_scan, "Scan queued Sources & Destination and preview every action", t)

        src_tree_wrap = tk.Frame(self.src_queue_container, bg=t["row_bg"])
        src_tree_wrap.pack(fill="both", expand=True)
        self.src_tree_wrap = src_tree_wrap
        src_tree_wrap.grid_rowconfigure(0, weight=1)
        src_tree_wrap.grid_columnconfigure(0, weight=1)

        try:
            self.src_queue_tree = ttk.Treeview(
                src_tree_wrap,
                columns=("order", "name", "path", "size", "contents"),
                show="headings",
                selectmode="extended",
                style="FM.Treeview",
            )
        except Exception:
            self.src_queue_tree = ttk.Treeview(
                src_tree_wrap,
                columns=("order", "name", "path", "size", "contents"),
                show="headings",
                selectmode="extended",
            )

        self.src_queue_col_titles = {
            "order": "#",
            "name": "Item / Folder Name",
            "path": "Full Path",
            "size": "Total Size",
            "contents": "Contents",
        }
        for _sq_cid, _sq_title in self.src_queue_col_titles.items():
            self.src_queue_tree.heading(
                _sq_cid,
                text=_sq_title,
                command=lambda c=_sq_cid: self._sort_source_queue(c),
            )

        self.src_queue_tree.column("order", width=38, minwidth=34, stretch=False, anchor=tk.CENTER)
        self.src_queue_tree.column("name", width=155, minwidth=105, stretch=False, anchor=tk.W)
        self.src_queue_tree.column("path", width=285, minwidth=160, stretch=True, anchor=tk.W)
        self.src_queue_tree.column("size", width=108, minwidth=85, stretch=False, anchor=tk.W)
        self.src_queue_tree.column("contents", width=140, minwidth=100, stretch=False, anchor=tk.W)

        zero_fg = "#FCA5A5" if self.is_dark else "#EF4444"
        self.src_queue_tree.tag_configure("zero_size", foreground=zero_fg)

        q_vsb = AutoScrollbar(src_tree_wrap, orient=tk.VERTICAL, command=self.src_queue_tree.yview)
        q_hsb = AutoScrollbar(src_tree_wrap, orient=tk.HORIZONTAL, command=self.src_queue_tree.xview)
        self.src_queue_tree.configure(yscrollcommand=q_vsb.set, xscrollcommand=q_hsb.set)

        self.src_queue_tree.grid(row=0, column=0, sticky="nsew")
        q_vsb.grid(row=0, column=1, sticky="ns")
        q_hsb.grid(row=1, column=0, sticky="ew")

        self.src_queue_tree.bind("<<TreeviewSelect>>", lambda e: self._refresh_action_states())
        self.src_queue_tree.bind(
            "<MouseWheel>",
            lambda e: self._on_treeview_mousewheel(e, self.src_queue_tree),
        )
        self.src_queue_tree.bind("<Double-1>", self._on_src_queue_double_click)
        self.src_queue_tree.bind("<Command-v>", lambda e: self.paste_path_to_source())
        self.src_queue_tree.bind("<Control-v>", lambda e: self.paste_path_to_source())
        self.src_queue_tree.bind("<BackSpace>", lambda e: self.remove_selected_sources())
        self.src_queue_tree.bind("<Delete>", lambda e: self.remove_selected_sources())
        if platform.system() == "Darwin":
            self.src_queue_tree.bind(
                "<Command-a>",
                lambda e: (
                    self.src_queue_tree.selection_set(self.src_queue_tree.get_children()),
                    self._refresh_action_states(),
                    "break",
                )[2],
            )
            for btn in ("<Button-2>", "<Button-3>", "<Control-Button-1>"):
                self.src_queue_tree.bind(btn, self._on_src_queue_right_click)
        else:
            self.src_queue_tree.bind(
                "<Control-a>",
                lambda e: (
                    self.src_queue_tree.selection_set(self.src_queue_tree.get_children()),
                    self._refresh_action_states(),
                    "break",
                )[2],
            )
            self.src_queue_tree.bind("<Button-3>", self._on_src_queue_right_click)

        self.src_empty_overlay = tk.Frame(src_tree_wrap, bg=t["row_bg"], bd=0, highlightthickness=0)

        hint_msg = (
            "Drop folders or files here, or click + Add Folder / + Add Files / Browse Tree above"
            if HAS_TKINTERDND2
            else "Click + Add Folder, + Add Files, Browse Tree, Paste, or Drives ▾ above"
        )
        self.lbl_src_empty_hint = tk.Label(
            self.src_empty_overlay,
            text=hint_msg,
            bg=t["row_bg"],
            fg=t["fg_muted"],
            font=self.fonts["body"],
            cursor="arrow",
        )
        self.lbl_src_empty_hint.pack(pady=(0, 14))
        self.lbl_src_empty_hint.bind("<Button-1>", lambda e: self.src_queue_tree.focus_set())
        self.lbl_src_empty_hint.bind(
            "<Double-Button-1>",
            lambda e: None if self.is_busy else self.browse_add_source_folder(),
        )

        # Centered bordered step card shown straight on startup directly below the drop hint line.
        self.src_empty_card = tk.Frame(
            self.src_empty_overlay,
            bg=t["card_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
            padx=26,
            pady=18,
        )
        self.src_empty_card.pack()

        tk.Label(
            self.src_empty_card,
            text="Ready to Preview Your Merge",
            bg=t["card_bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
        ).pack(pady=(0, 8))

        src_card_steps = tk.Frame(self.src_empty_card, bg=t["card_bg"])
        src_card_steps.pack(pady=(0, 12))
        self.lbl_src_card_step1 = tk.Label(
            src_card_steps,
            text="○ 1. Add Source(s)",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_card_step1.pack(side="left")
        tk.Label(src_card_steps, text="  →  ", bg=t["card_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_src_card_step2 = tk.Label(
            src_card_steps,
            text="○ 2. Choose Destination",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_card_step2.pack(side="left")
        tk.Label(src_card_steps, text="  →  ", bg=t["card_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_src_card_step3 = tk.Label(
            src_card_steps,
            text="○ 3. Scan & Preview",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_src_card_step3.pack(side="left")

        src_card_cta = tk.Frame(self.src_empty_card, bg=t["card_bg"])
        src_card_cta.pack()
        self.btn_src_card_add = CustomButton(
            src_card_cta,
            text="+ Add Source Folder",
            command=lambda: None if self.is_busy else self.browse_add_source_folder(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        self.btn_src_card_add.pack(side="left", padx=(0, 8))
        ToolTip(self.btn_src_card_add, "Browse and add a Source folder (Folder A) to merge", t)

        self.btn_src_card_dest = CustomButton(
            src_card_cta,
            text="Choose Destination",
            command=lambda: None if self.is_busy else self.browse_destination(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        self.btn_src_card_dest.pack(side="left", padx=(0, 8))
        ToolTip(self.btn_src_card_dest, "Choose the target Destination folder (Folder B)", t)

        self.btn_src_card_scan = CustomButton(
            src_card_cta,
            text="Scan & Preview",
            command=lambda: None if self.is_busy else self.start_scan_thread(),
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        self.btn_src_card_scan.pack(side="left")
        ToolTip(self.btn_src_card_scan, "Scan Source(s) & Destination and preview every action before merging", t)

        if HAS_TKINTERDND2 and hasattr(self.src_queue_tree, "drop_target_register"):
            try:
                self.src_queue_tree.drop_target_register(DND_FILES)
                self.src_queue_tree.dnd_bind("<<Drop>>", self._on_dnd_drop_source)
                for _dnd_w in (self.src_empty_overlay, self.lbl_src_empty_hint, self.src_empty_card):
                    _dnd_w.drop_target_register(DND_FILES)
                    _dnd_w.dnd_bind("<<Drop>>", self._on_dnd_drop_source)
            except Exception:
                pass

        self.source_queue_controls = [
            self.btn_q_add,
            self.btn_q_add_files,
            self.btn_q_multi,
            self.btn_paste_src,
            self.btn_recent_src,
            self.btn_drives_src,
            self.btn_src_up,
            self.btn_src_down,
            self.btn_rem_src,
            self.btn_q_clr_src,
            self.btn_src_card_add,
            self.btn_src_card_dest,
            self.btn_src_ready_add_dir,
            self.btn_src_ready_add_file,
            self.btn_src_ready_dest,
        ]

    def _sync_workspace_view(self):
        """Shows either the Sources (A) workspace or the Scan & Preview workspace inside workspace_host."""
        if not hasattr(self, "sources_workspace_frame") or not hasattr(self, "preview_workspace_frame"):
            return
        mode = self.var_workspace_view.get()
        if mode == "preview":
            self.sources_workspace_frame.pack_forget()
            self.preview_workspace_frame.pack(fill="both", expand=True)
            if hasattr(self, "root_window"):
                self.root_window.after_idle(self._sync_table_column_widths)
        else:
            self.preview_workspace_frame.pack_forget()
            self.sources_workspace_frame.pack(fill="both", expand=True)

    def _set_workspace_view(self, view: str):
        if view in ("sources", "preview") and self.var_workspace_view.get() != view:
            self.var_workspace_view.set(view)
        self._sync_workspace_view()
        self._refresh_action_states()
        self._refresh_retry_button_state()

    def _on_workspace_view_changed(self):
        self._sync_workspace_view()
        self._refresh_action_states()
        self._refresh_retry_button_state()

    def _build_right_workspace(self, parent):
        t = self.theme

        # 1. Primary Action & Workspace Switcher Bar
        top_strip = tk.Frame(parent, bg=t["bg"], pady=1)
        top_strip.pack(fill="x", pady=(0, 10))

        self._sidebar_icon_open = self._make_sidebar_icon(True, t["fg"])
        self._sidebar_icon_closed = self._make_sidebar_icon(False, t["prev_batch_fg"])
        sidebar_sc = "Cmd+B" if platform.system() == "Darwin" else "Ctrl+B"
        self.btn_toggle_sidebar = CustomButton(
            top_strip,
            text=" Sidebar" if self.sidebar_visible else " Show Sidebar",
            image=self._sidebar_icon_open if self.sidebar_visible else self._sidebar_icon_closed,
            compound="left",
            command=self.toggle_sidebar,
            bg=t["subcard_bg"] if self.sidebar_visible else t["accent_subtle"],
            fg=t["fg"] if self.sidebar_visible else t["prev_batch_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"] if self.sidebar_visible else t["prev_batch_fg"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=5,
        )
        self.btn_toggle_sidebar.pack(side="left", padx=(0, 8))
        ToolTip(self.btn_toggle_sidebar, f"Show or hide the left sidebar ({sidebar_sc})", t)

        self.seg_workspace_view = SegmentedControl(
            top_strip,
            variable=self.var_workspace_view,
            options=[("Sources (0)", "sources"), ("Merge Preview", "preview")],
            theme=t,
            command=self._on_workspace_view_changed,
            font=self.fonts["control_bold"],
            padx=8,
            pady=5,
            equal_width=False,
            active_bg=t["grp_nav_bg"],
        )
        self.seg_workspace_view.pack(side="left")
        self.seg_workspace_view.set_tooltips({
            "sources": "View and manage Queued Source Folders (A) and the expandable Folder Tree",
            "preview": "View the Scan & Merge Preview table/tree, conflicts, and per-row overrides",
        })

        tk.Frame(top_strip, bg=t["border"], width=1).pack(side="left", fill="y", padx=8, pady=2)

        self.btn_scan = CustomButton(
            top_strip,
            text="Scan & Preview",
            command=self.start_scan_thread,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["cta"],
            padx=12,
            pady=4,
        )
        self.btn_scan.pack(side="left")
        ToolTip(
            self.btn_scan,
            "Scan Source(s) & Destination and preview all planned moves, renames, duplicates, and locks (read-only)",
            t,
        )

        self.btn_clear_all = CustomButton(
            top_strip,
            text="Clear",
            command=self.clear_all_sources_and_dest,
            bg=t["clear_btn_bg"],
            fg=t["clear_btn_fg"],
            hover_bg=t["clear_btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["clear_btn_border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=5,
        )
        self.btn_clear_all.pack(side="left", padx=(6, 0))
        ToolTip(
            self.btn_clear_all,
            "Clear all selected Sources, Destination, and preview results",
            t,
        )

        self.seg_view_mode = SegmentedControl(
            top_strip,
            variable=self.var_view_mode,
            options=[("Flat", "flat"), ("Tree", "tree")],
            theme=t,
            command=self._on_view_mode_changed,
            font=self.fonts["control_bold"],
            padx=8,
            pady=5,
            active_bg=t["grp_struct_bg"],
        )
        self.seg_view_mode.pack(side="right")
        self.seg_view_mode.set_tooltips({
            "flat": "Paginated Flat table — fast column sorting, filtering, and Shift-click range selection",
            "tree": "Hierarchical Folder Tree — expand folders and toggle entire subtrees at once",
        })

        tk.Frame(top_strip, bg=t["border"], width=1).pack(side="right", fill="y", padx=8, pady=2)

        self.btn_open_dest = CustomButton(
            top_strip,
            text="Open Dest",
            command=lambda: open_in_system_file_manager(os.path.expanduser(self.dest_folder.get().strip())),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=8,
            pady=5,
        )
        self.btn_open_dest.pack(side="right", padx=(6, 0))
        ToolTip(self.btn_open_dest, "Open the Destination folder in Finder", t)

        export_grp = tk.Frame(top_strip, bg=t["bg"])
        export_grp.pack(side="right")

        self.btn_export = CustomButton(
            export_grp,
            text="Export",
            command=self.export_scan_plan,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=8,
            pady=5,
        )
        self.btn_export.pack(side="left", padx=(0, 3))
        ToolTip(self.btn_export, "Export the scan preview table in the selected format (Excel .xlsx by default)", t)

        self.export_format_menu = FlatDropdown(
            export_grp,
            variable=self.var_export_format,
            options=[(".xlsx", "xlsx"), (".csv", "csv")],
            theme=t,
            font=self.fonts["control_bold"],
            padx=7,
            pady=5,
            width=5,
        )
        self.export_format_menu.pack(side="left")
        ToolTip(self.export_format_menu, "Select export format: Excel (.xlsx, default) or CSV (.csv)", t)

        # Vertical PanedWindow separating upper workspace + progress from adjustable Activity Log drawer
        self.workspace_log_paned = tk.PanedWindow(
            parent,
            orient="vertical",
            bg=t["border"],
            sashwidth=5,
            sashpad=1,
            bd=0,
            relief="flat",
        )
        self.upper_workspace_pane = tk.Frame(
            self.workspace_log_paned, bg=t["bg"], bd=0, highlightthickness=0
        )

        # Workspace host swapping smoothly between Sources (A) and Merge Preview
        self.workspace_host = tk.Frame(self.upper_workspace_pane, bg=t["bg"])
        self.workspace_host.pack(side="top", fill="both", expand=True)

        self.sources_workspace_frame = tk.Frame(self.workspace_host, bg=t["bg"])
        self.preview_workspace_frame = tk.Frame(self.workspace_host, bg=t["bg"])

        # Preview selection/override/skipped bar inside Preview workspace (full-width balanced row)
        preview_tools_strip = tk.Frame(self.preview_workspace_frame, bg=t["bg"], pady=1)
        preview_tools_strip.pack(fill="x", pady=(0, 8))

        ptools_btns = tk.Frame(preview_tools_strip, bg=t["bg"])
        ptools_btns.pack(side="left", fill="x", expand=True)

        self.btn_sel_all = CustomButton(
            ptools_btns,
            text="Select Visible",
            command=self.select_all_rows,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_sel_all.grid(row=0, column=0, sticky="ew", padx=(0, 6))
        ToolTip(self.btn_sel_all, "Check all currently visible (filtered) rows for Merge Selected", t)

        self.btn_desel_all = CustomButton(
            ptools_btns,
            text="Deselect Visible",
            command=self.deselect_all_rows,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_desel_all.grid(row=0, column=1, sticky="ew", padx=(0, 6))
        ToolTip(self.btn_desel_all, "Uncheck all currently visible (filtered) rows", t)

        self.btn_bulk_override = CustomButton(
            ptools_btns,
            text="Overrides ▾",
            command=self.show_bulk_override_menu,
            bg=t["btn_bg"],
            fg=t["override_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=4,
        )
        self.btn_bulk_override.grid(row=0, column=2, sticky="ew", padx=(0, 6))
        ToolTip(self.btn_bulk_override, "Apply bulk conflict/skip/overwrite overrides to checked visible rows", t)

        self.btn_skipped_summary = CustomButton(
            ptools_btns,
            text="Skipped: 0",
            command=self.open_skipped_details_dialog,
            bg=t["btn_bg"],
            fg=t["fg_muted"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=8,
            pady=4,
        )
        self.btn_skipped_summary.grid(row=0, column=3, sticky="ew")
        ToolTip(self.btn_skipped_summary, "Click to view exact paths of skipped/locked/.icloud/symlink items", t)

        for c_i in range(4):
            ptools_btns.grid_columnconfigure(c_i, weight=1, uniform="ptools")

        self.lbl_filter_match_count = tk.Label(
            preview_tools_strip,
            text="",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="e",
        )

        # 1a-bis. Prominent Stale-Scan Warning Banner (shown only when settings change after Scan)
        self.stale_banner = tk.Frame(
            self.preview_workspace_frame,
            bg=t["warn_subtle"],
            highlightthickness=1,
            highlightbackground=t["warn_fg"],
            bd=0,
            padx=10,
            pady=6,
        )
        tk.Label(
            self.stale_banner,
            text="⚠ Rules or paths changed since the last Scan — preview may be out of date.",
            bg=t["warn_subtle"],
            fg=t["warn_fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        ).pack(side="left", fill="x", expand=True)
        btn_stale_refresh = CustomButton(
            self.stale_banner,
            text="↻ Refresh Scan Now",
            command=lambda: None if self.is_busy else self.start_scan_thread(),
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=3,
        )
        btn_stale_refresh.pack(side="right")
        ToolTip(btn_stale_refresh, "Re-run Scan & Preview so the plan reflects your updated rules", t)

        # 1b. Dedicated Telemetry & Summary Ribbon (2 clean rows -> never clips even at compact widths)
        self.kpi_card = tk.Frame(
            self.preview_workspace_frame,
            bg=t["subcard_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
            padx=12,
            pady=8,
        )
        self.kpi_card.pack(fill="x", pady=(0, 8))
        kpi_card = self.kpi_card

        kpi_row1 = tk.Frame(kpi_card, bg=t["subcard_bg"])
        kpi_row1.pack(fill="x")
        self.lbl_summary_counts = tk.Label(
            kpi_row1,
            text="Files: 0  |  Unique: 0  |  (2): 0  |  Same: 0",
            bg=t["subcard_bg"],
            fg=t["fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        )
        self.lbl_summary_counts.pack(side="left")

        self.lbl_tree_summary = tk.Label(
            kpi_row1,
            text="",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="e",
        )
        self.lbl_tree_summary.pack(side="right")

        kpi_row2 = tk.Frame(kpi_card, bg=t["subcard_bg"])
        kpi_row2.pack(fill="x", pady=(5, 0))
        self.lbl_disk_telemetry = tk.Label(
            kpi_row2,
            text="Payload: 0.0 MB  |  Dedup Saved: 0.0 MB  |  Dest Free: --",
            bg=t["subcard_bg"],
            fg=t["prev_batch_fg"],
            font=self.fonts["mono_bold"],
            anchor="w",
        )
        self.lbl_disk_telemetry.pack(side="left")

        # 1c. Filter Pills Bar (Slate Group)
        filter_strip = tk.Frame(self.preview_workspace_frame, bg=t["bg"], pady=1)
        filter_strip.pack(fill="x", pady=(0, 7))

        self.seg_table_filter = SegmentedControl(
            filter_strip,
            variable=self.var_table_filter,
            options=[
                ("All", "all"),
                ("Unique", "unique"),
                ("(2) Conflicts", "conflict_rename"),
                ("100% Same", "identical"),
                ("Global", "global_dup"),
                ("Overrides", "override"),
                ("Issues", "errors"),
            ],
            theme=t,
            command=self._on_filter_or_search_changed,
            font=self.fonts["control_bold"],
            padx=8,
            pady=4,
            equal_width=False,
            active_bg=t["grp_nav_bg"],
        )
        self.seg_table_filter.pack(fill="x", expand=True)
        self.seg_table_filter.set_tooltips({
            "all": "Show all scanned items in the preview",
            "unique": "Show only Unique items with no collision in Destination",
            "conflict_rename": "Show differing filename collisions (renamed with suffix or skipped if rename is OFF)",
            "identical": "Show 100% identical items (same-path matches and Global duplicates)",
            "global_dup": "Show only Global duplicates matched by content in other Destination subfolders",
            "override": "Show only items with a manual per-row Override applied",
            "errors": "Show items blocked by Pre-Flight locks/permissions or failed during merge",
        })

        # 1d. Dedicated Full-Width Search Bar
        search_strip = tk.Frame(self.preview_workspace_frame, bg=t["bg"], pady=1)
        search_strip.pack(fill="x", pady=(0, 8))

        tk.Label(
            search_strip,
            text="Search:",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        ).pack(side="left", padx=(0, 6))

        self.ent_table_search = tk.Entry(
            search_strip,
            textvariable=self.var_table_search,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            highlightcolor=t["btn_accent_bg"],
            font=self.fonts["control"],
        )
        self.ent_table_search.pack(side="left", fill="x", expand=True, ipady=3, padx=(0, 5))
        search_sc = "⌘F" if platform.system() == "Darwin" else "Ctrl+F"
        self._attach_placeholder(
            self.ent_table_search,
            self.var_table_search,
            f"Search filename, nested path, destination, or verification details... ({search_sc})",
        )
        ToolTip(
            self.ent_table_search,
            "Filter preview rows live by filename, nested path, destination path, planned action, or verification details",
            t,
        )

        self.btn_clear_search = CustomButton(
            search_strip,
            text="✕ Clear",
            command=lambda: self.var_table_search.set(""),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=7,
            pady=3,
        )
        self.btn_clear_search.set_state("disabled")
        self.btn_clear_search.pack(side="right")
        ToolTip(self.btn_clear_search, "Clear the preview search filter", t)

        # 2. Scrollable Preview Table / Folder Tree Container
        self.table_box = tk.Frame(
            self.preview_workspace_frame,
            bg=t["row_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
        )
        self.table_box.pack(fill="both", expand=True)

        self.flat_table_container = tk.Frame(self.table_box, bg=t["row_bg"])
        self.flat_table_container.pack(fill="both", expand=True)
        self.flat_table_container.grid_rowconfigure(2, weight=1)
        self.flat_table_container.grid_columnconfigure(0, weight=1)

        hdr_h = max(30, self.fonts["body"].metrics("linespace") + 12) if hasattr(self.fonts["body"], "metrics") else 30
        self.header_canvas = tk.Canvas(
            self.flat_table_container, bg=t["header_bg"], height=hdr_h, highlightthickness=0, bd=0
        )
        self.header_canvas.grid(row=0, column=0, sticky="ew")

        self.header_frame = tk.Frame(self.header_canvas, bg=t["header_bg"], bd=0)
        self.header_win_id = self.header_canvas.create_window((0, 0), window=self.header_frame, anchor="nw")

        tk.Frame(self.flat_table_container, bg=t["border"], height=1).grid(row=1, column=0, sticky="ew")

        body_wrap = tk.Frame(self.flat_table_container, bg=t["row_bg"])
        body_wrap.grid(row=2, column=0, sticky="nsew")
        body_wrap.grid_rowconfigure(0, weight=1)
        body_wrap.grid_columnconfigure(0, weight=1)

        self.table_canvas = tk.Canvas(body_wrap, bg=t["row_bg"], highlightthickness=0, bd=0)
        self.table_canvas.grid(row=0, column=0, sticky="nsew")

        v_scroll = AutoScrollbar(body_wrap, orient="vertical", command=self.table_canvas.yview)
        v_scroll.grid(row=0, column=1, sticky="ns")
        self.table_canvas.configure(yscrollcommand=v_scroll.set)

        self.h_scroll = AutoScrollbar(
            self.flat_table_container, orient="horizontal", command=self._on_h_scroll
        )
        self.h_scroll.grid(row=3, column=0, sticky="ew")
        self.table_canvas.configure(xscrollcommand=self._sync_h_scroll)

        self.table_frame = tk.Frame(self.table_canvas, bg=t["row_bg"], bd=0)
        self.table_win_id = self.table_canvas.create_window((0, 0), window=self.table_frame, anchor="nw")

        self.table_frame.bind("<Configure>", lambda e: self.update_scroll_region())
        self.table_canvas.bind("<Configure>", self._on_table_canvas_configure)

        self._build_table_headers()

        # Hierarchical Folder Tree container (swapped in when var_view_mode == "tree")
        self.tree_container = tk.Frame(self.table_box, bg=t["row_bg"])
        tree_cols = ("selected", "size", "action", "dest_path", "reason", "status")
        self.tree_col_titles = {
            "#0": "Folder / File Tree",
            "selected": "✓",
            "size": "Size",
            "action": "Planned Action",
            "dest_path": "Resulting Dest Path",
            "reason": "Verification / Details",
            "status": "Status",
        }
        self.tree_col_sort_map = {
            "#0": "rel_path",
            "size": "size",
            "action": "action",
            "dest_path": "dest_path",
            "reason": "reason",
            "status": "status",
        }

        tree_style_name = "Treeview"
        try:
            tree_style = ttk.Style(self.root_window)
            if (
                platform.system() != "Darwin"
                and self.is_dark
                and tree_style.theme_use() in ("vista", "xpnative", "winnative")
            ):
                tree_style.theme_use("clam")
            body_font = self.fonts["body"]
            row_h = max(19, body_font.metrics("linespace") + 5) if hasattr(body_font, "metrics") else 21
            tree_cfg = {"font": body_font, "rowheight": row_h}
            if platform.system() != "Darwin":
                tree_cfg.update({
                    "background": t["row_bg"],
                    "fieldbackground": t["row_bg"],
                    "foreground": t["fg"],
                    "bordercolor": t["border"],
                })
            tree_style.configure("FM.Treeview", **tree_cfg)
            tree_style.map(
                "FM.Treeview",
                background=[("selected", t["btn_accent_bg"])],
                foreground=[("selected", "#FFFFFF")],
            )
            hdr_cfg = {"font": self.fonts["control_bold"]}
            if platform.system() != "Darwin":
                hdr_cfg.update({
                    "background": t["header_bg"],
                    "foreground": t["fg"],
                    "relief": "flat",
                })
            tree_style.configure("FM.Treeview.Heading", **hdr_cfg)
            if platform.system() != "Darwin":
                tree_style.map("FM.Treeview.Heading", background=[("active", t["btn_hover"])])
            tree_style_name = "FM.Treeview"
        except Exception:
            tree_style_name = "Treeview"

        self.tree_view = ttk.Treeview(
            self.tree_container,
            columns=tree_cols,
            show="tree headings",
            selectmode="extended",
            style=tree_style_name,
        )
        self.tree_view.heading(
            "#0",
            text=self.tree_col_titles["#0"],
            command=lambda: self._toggle_sort("rel_path"),
        )
        self.tree_view.heading(
            "selected",
            text=self.tree_col_titles["selected"],
            command=self._toggle_all_visible_from_header,
        )
        for c_id in ("size", "action", "dest_path", "reason", "status"):
            sk = self.tree_col_sort_map[c_id]
            self.tree_view.heading(
                c_id,
                text=self.tree_col_titles[c_id],
                command=lambda k=sk: self._toggle_sort(k),
            )

        self.tree_view.column("#0", width=240, minwidth=170, stretch=True)
        self.tree_view.column("selected", width=36, minwidth=34, stretch=False, anchor=tk.CENTER)
        self.tree_view.column("size", width=68, minwidth=58, stretch=False, anchor=tk.W)
        self.tree_view.column("action", width=152, minwidth=125, stretch=False, anchor=tk.W)
        self.tree_view.column("dest_path", width=164, minwidth=125, stretch=True, anchor=tk.W)
        self.tree_view.column("reason", width=182, minwidth=140, stretch=True, anchor=tk.W)
        self.tree_view.column("status", width=106, minwidth=90, stretch=False, anchor=tk.W)

        self.tree_view.tag_configure("folder", foreground=t["fg"])
        self.tree_view.tag_configure("unique", foreground=t["success_fg"])
        self.tree_view.tag_configure("identical", foreground=t["prev_batch_fg"])
        self.tree_view.tag_configure("conflict", foreground=t["warn_fg"])
        self.tree_view.tag_configure("override", foreground=t["override_fg"])
        self.tree_view.tag_configure("error", foreground=t["error_fg"])
        self.tree_view.tag_configure("success", foreground=t["success_fg"])
        self.tree_view.tag_configure("prev_batch", foreground=t["prev_batch_fg"])
        self.tree_view.tag_configure("warn", foreground=t["warn_fg"])
        self.tree_view.tag_configure("muted", foreground=t["fg_muted"])

        tree_vsb = AutoScrollbar(self.tree_container, orient=tk.VERTICAL, command=self.tree_view.yview)
        tree_hsb = AutoScrollbar(self.tree_container, orient=tk.HORIZONTAL, command=self.tree_view.xview)
        self.tree_view.configure(yscrollcommand=tree_vsb.set, xscrollcommand=tree_hsb.set)

        self.tree_view.grid(row=0, column=0, sticky="nsew")
        tree_vsb.grid(row=0, column=1, sticky="ns")
        tree_hsb.grid(row=1, column=0, sticky="ew")
        self.tree_container.grid_rowconfigure(0, weight=1)
        self.tree_container.grid_columnconfigure(0, weight=1)

        self.tree_view.bind(
            "<MouseWheel>",
            lambda e: self._on_treeview_mousewheel(e, self.tree_view),
        )
        self.tree_view.bind("<Button-1>", self._on_tree_click)
        self.tree_view.bind("<Button-1>", lambda e: self._hide_tree_tooltip(), add="+")
        if platform.system() == "Darwin":
            self.tree_view.bind("<Command-Button-1>", self._on_tree_cmd_click)
        self.tree_view.bind("<Shift-Button-1>", self._on_tree_shift_click)
        self.tree_view.bind("<Double-1>", self._on_tree_double_click)
        self.tree_view.bind("<<TreeviewOpen>>", self._on_tree_open_close)
        self.tree_view.bind("<<TreeviewClose>>", self._on_tree_open_close)
        self.tree_view.bind("<Motion>", self._on_tree_motion)
        self.tree_view.bind("<Leave>", lambda e: self._hide_tree_tooltip())
        self.tree_view.bind("<ButtonPress>", lambda e: self._hide_tree_tooltip(), add="+")
        self.tree_view.bind("<MouseWheel>", lambda e: self._hide_tree_tooltip(), add="+")
        self.tree_view.bind("<Destroy>", lambda e: self._hide_tree_tooltip(), add="+")
        self.tree_view.bind("<FocusOut>", lambda e: self._hide_tree_tooltip(), add="+")
        self.root_window.bind("<Deactivate>", lambda e: self._hide_tree_tooltip(), add="+")
        self.root_window.bind("<FocusOut>", lambda e: self._hide_tree_tooltip(), add="+")
        self.root_window.bind("<KeyPress>", lambda e: self._hide_tree_tooltip(), add="+")
        for btn in ("<Button-2>", "<Button-3>", "<Control-Button-1>"):
            self.tree_view.bind(btn, self._on_tree_right_click)

        self._build_sources_workspace(self.sources_workspace_frame)

        # Clean Empty-State Overlay inside Preview Box with live step checklist
        self.empty_state_frame = tk.Frame(
            self.table_box,
            bg=t["card_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
            padx=26,
            pady=18,
        )
        tk.Label(
            self.empty_state_frame,
            text="Ready to Preview Your Merge",
            bg=t["card_bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
        ).pack(pady=(0, 8))

        steps_row = tk.Frame(self.empty_state_frame, bg=t["card_bg"])
        steps_row.pack(pady=(0, 12))
        self.lbl_empty_step1 = tk.Label(
            steps_row,
            text="○ 1. Add Source folder(s)",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_empty_step1.pack(side="left")
        tk.Label(steps_row, text="  →  ", bg=t["card_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_empty_step2 = tk.Label(
            steps_row,
            text="○ 2. Choose Destination",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_empty_step2.pack(side="left")
        tk.Label(steps_row, text="  →  ", bg=t["card_bg"], fg=t["fg_muted"], font=self.fonts["control"]).pack(side="left")
        self.lbl_empty_step3 = tk.Label(
            steps_row,
            text="○ 3. Scan & Preview",
            bg=t["card_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_empty_step3.pack(side="left")

        empty_cta = tk.Frame(self.empty_state_frame, bg=t["card_bg"])
        empty_cta.pack()
        btn_empty_add = CustomButton(
            empty_cta,
            text="+ Add Source Folder",
            command=lambda: None if self.is_busy else self.browse_add_source_folder(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        btn_empty_add.pack(side="left", padx=(0, 8))
        ToolTip(btn_empty_add, "Browse and add a Source folder (Folder A) to merge", t)

        btn_empty_dest = CustomButton(
            empty_cta,
            text="Choose Destination",
            command=lambda: None if self.is_busy else self.browse_destination(),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        btn_empty_dest.pack(side="left", padx=(0, 8))
        ToolTip(btn_empty_dest, "Choose the target Destination folder (Folder B)", t)

        self.btn_empty_scan = CustomButton(
            empty_cta,
            text="Scan & Preview",
            command=lambda: None if self.is_busy else self.start_scan_thread(),
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        self.btn_empty_scan.pack(side="left")
        ToolTip(self.btn_empty_scan, "Scan Source(s) & Destination and preview every action before merging", t)
        self._update_empty_state()

        # 2b. Pagination / Tree Controls Strip
        page_bar = tk.Frame(self.preview_workspace_frame, bg=t["bg"], pady=6)
        page_bar.pack(fill="x")

        self.flat_page_frame = tk.Frame(page_bar, bg=t["bg"])
        self.flat_page_frame.pack(side="left", padx=(0, 5))

        self.btn_prev_page = CustomButton(
            self.flat_page_frame,
            text="◀ Prev",
            command=self.prev_page,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        self.btn_prev_page.pack(side="left", padx=(0, 4))
        ToolTip(self.btn_prev_page, "Go to previous page of preview rows", t)

        self.btn_next_page = CustomButton(
            self.flat_page_frame,
            text="Next ▶",
            command=self.next_page,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        self.btn_next_page.pack(side="left")
        ToolTip(self.btn_next_page, "Go to next page of preview rows", t)

        self.tree_actions_frame = tk.Frame(page_bar, bg=t["bg"])
        self.btn_expand_all = CustomButton(
            self.tree_actions_frame,
            text="Expand All",
            command=self.expand_all_tree,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        self.btn_expand_all.pack(side="left", padx=(0, 4))
        ToolTip(self.btn_expand_all, "Expand every folder in Tree View", t)

        self.btn_collapse_all = CustomButton(
            self.tree_actions_frame,
            text="Collapse All",
            command=self.collapse_all_tree,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        self.btn_collapse_all.pack(side="left")
        ToolTip(self.btn_collapse_all, "Collapse every folder in Tree View", t)

        self.lbl_page_info = tk.Label(
            page_bar,
            text="Page 1 / 1  (0 matching)",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        )
        self.lbl_page_info.pack(side="left", padx=6)

        self.lbl_table_hints = tk.Label(
            page_bar,
            text="Headers sort  ·  Shift-click checkbox range  ·  Double/Right-click to Inspect",
            anchor="e",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
        )
        self.lbl_table_hints.pack(side="right")

        # Smart mousewheel routing (only scrolls the hovered region)
        self.root_window.bind_all("<MouseWheel>", self._on_mousewheel)
        self.root_window.bind_all("<Shift-MouseWheel>", self._on_horizontal_mousewheel)

        # 3. Progress Bar
        prog_frame = tk.Frame(self.upper_workspace_pane, bg=t["bg"], pady=4)
        prog_frame.pack(side="bottom", fill="x", pady=(4, 2))

        self.progress_var = tk.DoubleVar(value=0)
        self.progress_bar = ttk.Progressbar(
            prog_frame, variable=self.progress_var, maximum=100
        )
        self.progress_bar.pack(fill="x", pady=(1, 3))

        self.status_label = tk.Label(
            prog_frame,
            text="Ready.",
            anchor="w",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["control"],
        )
        self.status_label.pack(fill="x")

        # 4. Collapsible & Height-Adjustable Live Activity Log Drawer + Clear & Download Buttons
        self.log_pane = tk.Frame(self.workspace_log_paned, bg=t["bg"], bd=0, highlightthickness=0)
        self.log_header_frame = tk.Frame(self.log_pane, bg=t["bg"])
        log_header = self.log_header_frame
        log_header.pack(side="top", fill="x", pady=(4, 4))

        self.btn_toggle_log = CustomButton(
            log_header,
            text="▾ Activity & Verification Log",
            command=self.toggle_activity_log,
            bg=t["btn_bg"],
            fg=t["fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=9,
            pady=3,
        )
        self.btn_toggle_log.pack(side="left")
        ToolTip(self.btn_toggle_log, "Show or collapse the live verification & activity log drawer (Cmd+L / Ctrl+L)", t)

        self.btn_download_log = CustomButton(
            log_header,
            text="Save Log (.txt)",
            command=self.download_log_txt,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=3,
        )
        self.btn_download_log.pack(side="right")
        ToolTip(self.btn_download_log, "Save the complete session activity log to a .txt file", t)

        self.btn_clear_log = CustomButton(
            log_header,
            text="Clear",
            command=self.clear_activity_log,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=9,
            pady=3,
        )
        self.btn_clear_log.pack(side="right", padx=(0, 6))
        ToolTip(self.btn_clear_log, "Clear the visible log drawer (disk log & export history remain intact)", t)

        self.log_box_frame = tk.Frame(
            self.log_pane,
            bg=t["log_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
        )
        self.log_box_frame.pack(side="top", fill="both", expand=True, pady=(0, 4))
        self.log_box_frame.grid_rowconfigure(0, weight=1)
        self.log_box_frame.grid_columnconfigure(0, weight=1)

        # height=1 keeps requested minimum small so the PanedWindow sash can push down to collapse cleanly
        self.txt_log = tk.Text(
            self.log_box_frame,
            height=1,
            bg=t["log_bg"],
            fg=t["log_fg"],
            insertbackground=t["insert_bg"],
            font=self.fonts["log"],
            wrap="word",
            bd=0,
            highlightthickness=0,
            state="disabled",
        )
        self.txt_log.tag_configure("log_err", foreground=t["error_fg"])
        self.txt_log.tag_configure("log_warn", foreground=t["warn_fg"])
        self.txt_log.tag_configure("log_ok", foreground=t["success_fg"])
        self.txt_log.grid(row=0, column=0, sticky="nsew", padx=(6, 0), pady=4)

        log_sb = AutoScrollbar(self.log_box_frame, orient="vertical", command=self.txt_log.yview)
        log_sb.grid(row=0, column=1, sticky="ns", pady=2)
        self.txt_log.configure(yscrollcommand=log_sb.set)

        if not self.log_visible:
            self.log_box_frame.pack_forget()
            self.btn_toggle_log.config(text="▸ Activity & Verification Log")

        # 5. Bottom Execution Bar (packed at bottom before workspace_log_paned so buttons never clip)
        bottom_bar = tk.Frame(parent, bg=t["bg"], pady=4)
        bottom_bar.pack(side="bottom", fill="x", pady=(2, 0))

        self.btn_merge_selected = CustomButton(
            bottom_bar,
            text="Merge Selected",
            command=lambda: self.start_merge_thread("selected"),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["cta"],
            padx=13,
            pady=7,
        )
        self.btn_merge_selected.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_merge_selected, "Execute merge only for the checked pending items in the preview", t)

        self.btn_merge_all = CustomButton(
            bottom_bar,
            text="⚡ Merge All",
            command=lambda: self.start_merge_thread("all"),
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["cta"],
            padx=14,
            pady=7,
        )
        self.btn_merge_all.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_merge_all, "Execute merge for ALL pending items in the preview (ignores checkboxes)", t)

        self.btn_retry_failed = CustomButton(
            bottom_bar,
            text="↻ Retry Failed",
            command=lambda: self.start_merge_thread("failed"),
            bg=t["btn_bg"],
            fg=t["warn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["cta"],
            padx=11,
            pady=7,
        )
        self.btn_retry_failed.pack(side="left")
        ToolTip(self.btn_retry_failed, "Re-attempt only the items that failed during the previous merge run", t)

        tk.Frame(bottom_bar, bg=t["border"], width=1).pack(side="left", fill="y", padx=10, pady=3)

        undo_shortcut_label = "Cmd+Z" if platform.system() == "Darwin" else "Ctrl+Z"
        self.btn_undo = CustomButton(
            bottom_bar,
            text=f"↩ Undo ({undo_shortcut_label})",
            command=self.open_undo_dialog,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["cta"],
            padx=13,
            pady=7,
        )
        self.btn_undo.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_undo, "Open persistent Merge History to selectively or fully restore previous batches", t)

        self.btn_stop = CustomButton(
            bottom_bar,
            text="■ Stop",
            command=self.stop_processing,
            bg=t["stop_bg"],
            fg=t["stop_fg"],
            hover_bg=t["stop_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["stop_bg"],
            font=self.fonts["cta"],
            padx=16,
            pady=7,
        )
        self.btn_stop.set_state("disabled")
        self.btn_stop.pack(side="right")
        ToolTip(self.btn_stop, "Stop the active scan or merge safely after cleaning up any in-flight file", t)

        init_hdr_h = self._get_log_collapsed_height()
        self.workspace_log_paned.add(self.upper_workspace_pane, minsize=220, stretch="always")
        self.workspace_log_paned.add(self.log_pane, minsize=init_hdr_h, stretch="never")
        self.workspace_log_paned.pack(side="top", fill="both", expand=True)

        self.workspace_log_paned.bind("<Configure>", self._on_workspace_log_paned_configure)
        self.workspace_log_paned.bind("<ButtonPress-1>", self._on_log_sash_press)
        self.workspace_log_paned.bind("<B1-Motion>", self._on_log_sash_motion)
        self.workspace_log_paned.bind("<ButtonRelease-1>", self._on_log_sash_release)

        self.right_action_buttons = [
            self.btn_scan,
            self.btn_clear_all,
            self.btn_sel_all,
            self.btn_desel_all,
            self.btn_bulk_override,
            self.btn_skipped_summary,
            self.btn_export,
            self.btn_merge_selected,
            self.btn_merge_all,
            self.btn_undo,
        ]

    def _build_table_headers(self):
        t = self.theme
        self.header_defs = [
            ("✓", 38, "checked"),
            ("Source", 88, "source"),
            ("Nested Path / File", 172, "rel_path"),
            ("Size", 68, "size"),
            ("Planned Action", 150, "action"),
            ("Resulting Dest Path", 166, "dest_path"),
            ("Verification / Details", 184, "reason"),
            ("Status", 108, "status"),
        ]
        # Stretch weights allocated to variable-length columns when viewport exceeds min widths
        self.header_weights = (0, 0, 2, 0, 1, 2, 2, 0)
        self.header_labels: dict[str, tk.Label] = {}
        self.header_frame.grid_rowconfigure(0, weight=1)
        for idx, (title, min_w, sort_key) in enumerate(self.header_defs):
            # Apply padding inside the Label itself so every pixel of the header cell registers sort clicks
            lbl = tk.Label(
                self.header_frame,
                text=title,
                anchor="center" if sort_key == "checked" else "w",
                bg=t["header_bg"],
                fg=t["fg"],
                font=self.fonts["control_bold"],
                padx=2 if sort_key == "checked" else 6,
                pady=4,
                cursor=("pointinghand" if platform.system() == "Darwin" else "hand2") if sort_key else "arrow",
            )
            lbl.grid(row=0, column=idx, sticky="nsew", padx=0, pady=0)
            if sort_key:
                lbl.bind("<Button-1>", lambda e, sk=sort_key: self._toggle_sort(sk))
                lbl.bind("<Enter>", lambda e, w=lbl: w.config(bg=t["btn_hover"]))
                lbl.bind("<Leave>", lambda e, w=lbl: w.config(bg=t["header_bg"]))
                self.header_labels[sort_key] = lbl
            self.header_frame.grid_columnconfigure(idx, minsize=min_w)
            self.table_frame.grid_columnconfigure(idx, minsize=min_w)

    def _menu_guard(self, fn):
        """Returns a wrapper that blocks destructive/scan menu actions while busy."""
        def _run():
            if not self.is_busy:
                fn()
        return _run

    def _focus_table_search(self, event=None):
        self.ent_table_search.focus_set()
        self.ent_table_search.select_range(0, "end")
        return "break"

    def open_about_dialog(self):
        messagebox.showinfo(
            "About DirUnify",
            "DirUnify\n"
            "Safe Multi-Folder Merger & Cache Undo\n\n"
            "• Author: Vitalii Starosta\n"
            "• License: GNU General Public License v3 (GPLv3)\n"
            f"• Platform: {platform.system()} {platform.release()}\n"
            f"• Python: {platform.python_version()}  |  Tk: {tk.TkVersion}\n"
            f"• Data Dir: {APP_DATA_DIR}",
            parent=self.root_window,
        )

    def _build_menu_bar(self):
        """
        Constructs a native top menu bar (File, Edit, View, Help, plus macOS Application
        About menu) with postcommand state syncing and platform-native accelerators.
        """
        if not isinstance(self.root_window, (tk.Tk, tk.Toplevel)):
            return

        is_mac = platform.system() == "Darwin"
        mod = "Command" if is_mac else "Ctrl"
        menubar = tk.Menu(self.root_window)

        if is_mac:
            apple_menu = tk.Menu(menubar, name="apple", tearoff=0)
            menubar.add_cascade(menu=apple_menu)
            apple_menu.add_command(label="About DirUnify", command=self.open_about_dialog)
            apple_menu.add_separator()

        # --- File Menu ---
        file_menu = tk.Menu(menubar, tearoff=0)
        file_menu.add_command(
            label="Add Source Folder...",
            accelerator=f"{mod}+O",
            command=self._menu_guard(self.browse_add_source_folder),
        )
        idx_f_add = file_menu.index("end")
        file_menu.add_command(
            label="Add Source File(s)...",
            command=self._menu_guard(self.browse_add_source_files),
        )
        idx_f_add_files = file_menu.index("end")
        file_menu.add_command(
            label="Add Multiple Subfolders / Files (Browse Tree)...",
            command=self._menu_guard(self.browse_pick_multiple_subfolders),
        )
        idx_f_add_multi = file_menu.index("end")
        file_menu.add_command(
            label="Choose Destination Folder...",
            accelerator=f"{mod}+Shift+O",
            command=self._menu_guard(self.browse_destination),
        )
        idx_f_dest = file_menu.index("end")
        file_menu.add_command(
            label="Swap Source ↔ Dest (A ↔ B)",
            command=self._menu_guard(self.swap_single_source_and_dest),
        )
        idx_f_swap = file_menu.index("end")
        file_menu.add_separator()
        file_menu.add_command(
            label="Scan & Preview",
            accelerator=f"{mod}+R",
            command=self._menu_guard(self.start_scan_thread),
        )
        idx_f_scan = file_menu.index("end")
        file_menu.add_command(
            label="Merge Selected",
            command=self._menu_guard(lambda: self.start_merge_thread("selected")),
        )
        idx_f_m_sel = file_menu.index("end")
        file_menu.add_command(
            label="Merge All",
            command=self._menu_guard(lambda: self.start_merge_thread("all")),
        )
        idx_f_m_all = file_menu.index("end")
        file_menu.add_command(
            label="Retry Failed",
            command=self._menu_guard(lambda: self.start_merge_thread("failed")),
        )
        idx_f_retry = file_menu.index("end")
        file_menu.add_command(
            label="Stop Current Operation",
            command=self.stop_processing,
        )
        idx_f_stop = file_menu.index("end")
        file_menu.add_separator()
        file_menu.add_command(
            label="Export Scan Plan (.xlsx)...",
            accelerator=f"{mod}+E",
            command=self._menu_guard(self.export_scan_plan_xlsx),
        )
        idx_f_xlsx = file_menu.index("end")
        file_menu.add_command(
            label="Export Scan Plan (.csv)...",
            command=self._menu_guard(self.export_scan_plan_csv),
        )
        idx_f_csv = file_menu.index("end")
        file_menu.add_command(
            label="Download Activity Log (.txt)...",
            command=self.download_log_txt,
        )
        idx_f_log = file_menu.index("end")
        file_menu.add_separator()
        file_menu.add_command(
            label="Close Window" if is_mac else "Exit",
            accelerator=f"{mod}+W",
            command=self.on_close_requested,
        )

        def _sync_file_menu():
            idle = "normal" if not self.is_busy else "disabled"
            has_rows = "normal" if (not self.is_busy and bool(self.rows)) else "disabled"
            can_swap = (
                "normal"
                if (
                    not self.is_busy
                    and len(self.source_folders) == 1
                    and os.path.isdir(self.source_folders[0])
                    and not os.path.islink(self.source_folders[0])
                    and not (self.var_protect_packages.get() and is_macos_package(self.source_folders[0]))
                    and bool(self.dest_folder.get().strip())
                )
                else "disabled"
            )
            can_retry = (
                "normal"
                if (not self.is_busy and any(r.get("failed") for r in self.rows))
                else "disabled"
            )
            can_stop = "normal" if self.is_busy else "disabled"
            has_log = "normal" if bool(self.full_log_lines) else "disabled"
            for i in (idx_f_add, idx_f_add_files, idx_f_add_multi, idx_f_dest, idx_f_scan):
                file_menu.entryconfigure(i, state=idle)
            file_menu.entryconfigure(idx_f_swap, state=can_swap)
            for i in (idx_f_m_sel, idx_f_m_all, idx_f_xlsx, idx_f_csv):
                file_menu.entryconfigure(i, state=has_rows)
            file_menu.entryconfigure(idx_f_retry, state=can_retry)
            file_menu.entryconfigure(idx_f_stop, state=can_stop)
            file_menu.entryconfigure(idx_f_log, state=has_log)

        file_menu.config(postcommand=_sync_file_menu)
        menubar.add_cascade(label="File", menu=file_menu)

        # --- Edit Menu ---
        edit_menu = tk.Menu(menubar, tearoff=0)
        edit_menu.add_command(
            label="Undo / Restore History...",
            accelerator=f"{mod}+Z",
            command=self._menu_guard(self.open_undo_dialog),
        )
        idx_e_undo = edit_menu.index("end")
        edit_menu.add_separator()
        edit_menu.add_command(
            label="Paste Path(s) to Source",
            command=self._menu_guard(self.paste_path_to_source),
        )
        idx_e_p_src = edit_menu.index("end")
        edit_menu.add_command(
            label="Paste Path to Destination",
            command=self._menu_guard(self.paste_path_to_dest),
        )
        idx_e_p_dst = edit_menu.index("end")
        edit_menu.add_separator()
        edit_menu.add_command(
            label="Select All Visible Rows",
            accelerator=f"{mod}+A",
            command=self._menu_guard(self.select_all_rows),
        )
        idx_e_sel = edit_menu.index("end")
        edit_menu.add_command(
            label="Deselect All Visible Rows",
            command=self._menu_guard(self.deselect_all_rows),
        )
        idx_e_desel = edit_menu.index("end")
        edit_menu.add_command(
            label="Remove Selected Source(s)",
            command=self._menu_guard(self.remove_selected_sources),
        )
        idx_e_rem_src = edit_menu.index("end")
        edit_menu.add_command(
            label="Clear All Sources",
            command=self._menu_guard(self.clear_sources),
        )
        idx_e_clr_src = edit_menu.index("end")
        edit_menu.add_separator()
        edit_menu.add_command(
            label="Filter Preview Table...",
            accelerator=f"{mod}+F",
            command=self._focus_table_search,
        )
        edit_menu.add_command(
            label="Save Current Settings as Preset...",
            command=self._menu_guard(self.save_current_preset),
        )
        idx_e_preset = edit_menu.index("end")

        def _sync_edit_menu():
            idle = "normal" if not self.is_busy else "disabled"
            has_rows = "normal" if (not self.is_busy and bool(self.rows)) else "disabled"
            has_src = "normal" if (not self.is_busy and bool(self.source_folders)) else "disabled"
            for i in (idx_e_undo, idx_e_p_src, idx_e_p_dst, idx_e_preset):
                edit_menu.entryconfigure(i, state=idle)
            for i in (idx_e_sel, idx_e_desel):
                edit_menu.entryconfigure(i, state=has_rows)
            for i in (idx_e_rem_src, idx_e_clr_src):
                edit_menu.entryconfigure(i, state=has_src)

        edit_menu.config(postcommand=_sync_edit_menu)
        menubar.add_cascade(label="Edit", menu=edit_menu)

        # --- View Menu ---
        view_menu = tk.Menu(menubar, tearoff=0)
        view_menu.add_radiobutton(
            label="Flat Table View",
            variable=self.var_view_mode,
            value="flat",
            command=self._on_view_mode_changed,
        )
        idx_v_flat = view_menu.index("end")
        view_menu.add_radiobutton(
            label="Folder Tree View",
            variable=self.var_view_mode,
            value="tree",
            command=self._on_view_mode_changed,
        )
        idx_v_tree = view_menu.index("end")
        view_menu.add_separator()
        view_menu.add_command(
            label="Expand All Tree Folders",
            command=self._menu_guard(self.expand_all_tree),
        )
        idx_v_exp = view_menu.index("end")
        view_menu.add_command(
            label="Collapse All Tree Folders",
            command=self._menu_guard(self.collapse_all_tree),
        )
        idx_v_col = view_menu.index("end")
        view_menu.add_separator()
        view_menu.add_command(
            label="Zoom In",
            accelerator=f"{mod}+=",
            command=lambda: self.step_ui_zoom(1),
        )
        view_menu.add_command(
            label="Zoom Out",
            accelerator=f"{mod}+-",
            command=lambda: self.step_ui_zoom(-1),
        )
        view_menu.add_command(
            label="Reset Zoom (100%)",
            accelerator=f"{mod}+0",
            command=lambda: self.apply_ui_zoom(100),
        )
        view_menu.add_separator()
        view_menu.add_checkbutton(
            label="Show Left Sidebar",
            accelerator=f"{mod}+B",
            variable=self.var_sidebar_visible,
            command=self.toggle_sidebar,
        )
        view_menu.add_checkbutton(
            label="Show Activity Log",
            accelerator=f"{mod}+L",
            variable=self.var_log_visible,
            command=self.toggle_activity_log,
        )
        view_menu.add_command(
            label="Clear Activity Log",
            command=self.clear_activity_log,
        )
        view_menu.add_separator()
        view_menu.add_command(
            label="Skipped & Guarded Items...",
            command=self._menu_guard(self.open_skipped_details_dialog),
        )
        idx_v_skip = view_menu.index("end")
        view_menu.add_command(
            label="Open Destination Folder",
            command=lambda: open_in_system_file_manager(os.path.expanduser(self.dest_folder.get().strip())),
        )
        idx_v_open_dest = view_menu.index("end")

        def _sync_view_menu():
            self.var_sidebar_visible.set(self.sidebar_visible)
            self.var_log_visible.set(self.log_visible)
            idle = "normal" if not self.is_busy else "disabled"
            tree_ready = (
                "normal"
                if (not self.is_busy and self.var_view_mode.get() == "tree")
                else "disabled"
            )
            dest_p = os.path.expanduser(self.dest_folder.get().strip())
            has_dest = "normal" if (dest_p and os.path.lexists(dest_p)) else "disabled"
            for i in (idx_v_flat, idx_v_tree, idx_v_skip):
                view_menu.entryconfigure(i, state=idle)
            for i in (idx_v_exp, idx_v_col):
                view_menu.entryconfigure(i, state=tree_ready)
            view_menu.entryconfigure(idx_v_open_dest, state=has_dest)

        view_menu.config(postcommand=_sync_view_menu)
        menubar.add_cascade(label="View", menu=view_menu)

        # --- Help Menu (using Tk's special "help" name on macOS enables Spotlight Help search) ---
        help_menu = tk.Menu(menubar, name="help" if is_mac else "fm_help", tearoff=0)
        help_menu.add_command(
            label="Open App Data Folder (~/.dirunify)",
            command=lambda: open_in_system_file_manager(APP_DATA_DIR),
        )
        if not is_mac:
            help_menu.add_separator()
            help_menu.add_command(label="About DirUnify", command=self.open_about_dialog)
        menubar.add_cascade(label="Help", menu=help_menu)

        self.root_window.config(menu=menubar)

    def _bind_shortcuts(self):
        if platform.system() == "Darwin":
            self.root_window.bind("<Command-z>", self._on_cmd_z)
            self.root_window.bind("<Command-f>", self._on_cmd_f)
            self.root_window.bind("<Command-o>", lambda e: (self._menu_guard(self.browse_add_source_folder)(), "break")[1])
            self.root_window.bind("<Command-Shift-O>", lambda e: (self._menu_guard(self.browse_destination)(), "break")[1])
            self.root_window.bind("<Command-Shift-o>", lambda e: (self._menu_guard(self.browse_destination)(), "break")[1])
            self.root_window.bind("<Command-r>", lambda e: (self._menu_guard(self.start_scan_thread)(), "break")[1])
            self.root_window.bind("<Command-e>", lambda e: (self._menu_guard(self.export_scan_plan)(), "break")[1])
            self.root_window.bind("<Command-b>", lambda e: (self.toggle_sidebar(), "break")[1])
            self.root_window.bind("<Command-l>", lambda e: (self.toggle_activity_log(), "break")[1])
            self.root_window.bind("<Command-a>", self._on_cmd_a)
            self.root_window.bind("<Command-w>", lambda e: (self.on_close_requested(), "break")[1])
            self.root_window.bind("<Command-equal>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Command-plus>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Command-KP_Add>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Command-minus>", lambda e: (self.step_ui_zoom(-1), "break")[1])
            self.root_window.bind("<Command-KP_Subtract>", lambda e: (self.step_ui_zoom(-1), "break")[1])
            self.root_window.bind("<Command-0>", lambda e: (self.apply_ui_zoom(100), "break")[1])
        else:
            self.root_window.bind("<Control-z>", self._on_cmd_z)
            self.root_window.bind("<Control-f>", self._on_cmd_f)
            self.root_window.bind("<Control-o>", lambda e: (self._menu_guard(self.browse_add_source_folder)(), "break")[1])
            self.root_window.bind("<Control-Shift-O>", lambda e: (self._menu_guard(self.browse_destination)(), "break")[1])
            self.root_window.bind("<Control-Shift-o>", lambda e: (self._menu_guard(self.browse_destination)(), "break")[1])
            self.root_window.bind("<Control-r>", lambda e: (self._menu_guard(self.start_scan_thread)(), "break")[1])
            self.root_window.bind("<Control-e>", lambda e: (self._menu_guard(self.export_scan_plan)(), "break")[1])
            self.root_window.bind("<Control-b>", lambda e: (self.toggle_sidebar(), "break")[1])
            self.root_window.bind("<Control-l>", lambda e: (self.toggle_activity_log(), "break")[1])
            self.root_window.bind("<Control-a>", self._on_cmd_a)
            self.root_window.bind("<Control-w>", lambda e: (self.on_close_requested(), "break")[1])
            self.root_window.bind("<Control-equal>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Control-plus>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Control-KP_Add>", lambda e: (self.step_ui_zoom(1), "break")[1])
            self.root_window.bind("<Control-minus>", lambda e: (self.step_ui_zoom(-1), "break")[1])
            self.root_window.bind("<Control-KP_Subtract>", lambda e: (self.step_ui_zoom(-1), "break")[1])
            self.root_window.bind("<Control-0>", lambda e: (self.apply_ui_zoom(100), "break")[1])
        self.root_window.bind("<space>", self._on_space_toggle_row)
        self.root_window.bind("<Escape>", self._on_escape_clear)

    def _on_cmd_a(self, event=None):
        """Selects all queued sources or visible preview rows depending on active workspace."""
        focused = self.root_window.focus_get()
        if isinstance(focused, (tk.Entry, tk.Text, tk.Listbox)):
            return None
        if focused is getattr(self, "src_queue_tree", None):
            self.src_queue_tree.selection_set(self.src_queue_tree.get_children())
            self._refresh_action_states()
            return "break"
        if not self.is_busy and self.var_workspace_view.get() == "preview" and self.rows:
            self.select_all_rows()
        return "break"

    def _on_cmd_z(self, event=None):
        """
        Triggers Undo dialog via Cmd+Z / Ctrl+Z unless focus is inside an editable
        text field (e.g., Destination path or Cache GB input), preserving normal typing undo.
        """
        focused = self.root_window.focus_get()
        if isinstance(focused, (tk.Entry, tk.Text)):
            return None
        if not self.is_busy:
            self.open_undo_dialog()
        return "break"

    def _on_cmd_f(self, event=None):
        """Focuses the preview table Filter box via Cmd+F / Ctrl+F."""
        self.ent_table_search.focus_set()
        self.ent_table_search.select_range(0, "end")
        return "break"

    def _on_space_toggle_row(self, event=None):
        """Toggles checkbox of the currently focused/selected preview row, tree folder, or inline picker folder when Space is pressed."""
        focused = self.root_window.focus_get()
        if isinstance(focused, (tk.Entry, tk.Text, tk.Listbox, tk.Checkbutton)):
            return None
        if self.is_busy:
            return None
        if focused is getattr(self, "src_queue_tree", None):
            return None
        if (
            getattr(self, "_multi_picker_active", False)
            and self.var_workspace_view.get() == "sources"
            and hasattr(self, "mp_tree")
        ):
            sel = self.mp_tree.selection() or ((self.mp_tree.focus(),) if self.mp_tree.focus() else ())
            sel_set = set(sel)
            toggled = False
            for iid in sel:
                anc = self.mp_tree.parent(iid)
                has_sel_anc = False
                while anc:
                    if anc in sel_set:
                        has_sel_anc = True
                        break
                    anc = self.mp_tree.parent(anc)
                if has_sel_anc:
                    continue
                path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
                if path:
                    self._mp_toggle_item_check(path, is_dir)
                    toggled = True
            return "break" if toggled else None
        if self.var_workspace_view.get() != "preview":
            return None
        if self.var_view_mode.get() == "tree" and hasattr(self, "tree_view"):
            sel = self.tree_view.selection()
            if not sel:
                return None
            # Skip any selected item whose ancestor folder is also selected so Spacebar never double-toggles
            sel_set = set(sel)
            for iid in sel:
                anc = self.tree_view.parent(iid)
                has_selected_anc = False
                while anc:
                    if anc in sel_set:
                        has_selected_anc = True
                        break
                    anc = self.tree_view.parent(anc)
                if not has_selected_anc:
                    self._toggle_tree_item_checkbox(iid)
            return "break"
        if self.selected_row_uid is None:
            return None
        for r in self.rendered_rows:
            if r["uid"] == self.selected_row_uid and r.get("selectable", True):
                new_val = not bool(r.get("checked"))
                r["checked"] = new_val
                if r.get("chk_var"):
                    r["chk_var"].set(new_val)
                self._refresh_checked_telemetry()
                return "break"
        return None

    def _on_escape_clear(self, event=None):
        """Clears search/highlights, or closes the inline Multi-Source Tree Picker if open."""
        if getattr(self, "_multi_picker_active", False) and self.var_workspace_view.get() == "sources":
            if hasattr(self, "var_mp_search") and self.var_mp_search.get():
                self.var_mp_search.set("")
            else:
                self._close_inline_multi_picker()
            return "break"
        self._select_table_row(None)
        if hasattr(self, "tree_view"):
            try:
                self.tree_view.selection_remove(self.tree_view.selection())
            except Exception:
                pass
        if self.var_table_search.get():
            self.var_table_search.set("")
        return None

    def _on_dnd_drop_source(self, event):
        if self.is_busy:
            return
        try:
            dropped = self.root_window.tk.splitlist(event.data)
        except Exception:
            dropped = [event.data]
        added_paths: list[str] = []
        for p in dropped:
            s_p = str(p)
            if self._add_source_path(s_p):
                kind_lbl = "folder" if os.path.isdir(s_p) else "file"
                self.append_log(f"Dropped Source {kind_lbl}: {s_p}")
                added_paths.append(s_p)
        if not added_paths:
            messagebox.showwarning(
                "Invalid Drop",
                "Dropped item(s) were not valid non-overlapping files or directories.",
                parent=self.root_window,
            )
        else:
            self._maybe_auto_switch_match_folders(added_paths, via_multi=(len(added_paths) > 1))

    def _on_dnd_drop_dest(self, event):
        if self.is_busy:
            return
        try:
            dropped = self.root_window.tk.splitlist(event.data)
        except Exception:
            dropped = [event.data]
        if not dropped:
            return
        cand = os.path.expanduser(str(dropped[0]).strip())
        if os.path.isdir(cand):
            self.dest_folder.set(cand)
            self.cache_mgr.record_recent_path("dest", cand)
            self.append_log(f"Dropped Destination folder: {cand}")
            self.refresh_swap_button_state()
        else:
            messagebox.showwarning(
                "Invalid Drop",
                f"Destination must be a directory:\n{cand}",
                parent=self.root_window,
            )

    def _collect_ui_prefs(self) -> dict:
        return {
            "prefs_version": 3,
            "op_mode": self.op_mode.get(),
            "structure_mode": self.var_structure_mode.get(),
            "keep_empty_src_root": self.var_keep_empty_src_root.get(),
            "include_empty_dirs": self.var_include_empty_dirs.get(),
            "protect_packages": self.var_protect_packages.get(),
            "apfs_clone": self.var_apfs_clone.get(),
            "hardlink_mode": self.var_hardlink_mode.get(),
            "verify_cross_vol": self.var_verify_cross_vol.get(),
            "symlink_policy": self.var_symlink_policy.get(),
            "rename_older": self.var_rename_older.get(),
            "conflict_suffix": self.var_conflict_suffix.get(),
            "check_identical": self.var_check_identical.get(),
            "global_dedup": self.var_global_dedup.get(),
            "global_dedup_above": self.var_global_dedup_above.get(),
            "global_dedup_levels": self.var_global_dedup_levels.get(),
            "strict_media_meta": self.var_strict_media_meta.get(),
            "verify_engine": self.var_verify_engine.get(),
            "quick_prehash": self.var_quick_prehash.get(),
            "use_hash_cache": self.var_use_hash_cache.get(),
            "skip_hidden": self.var_skip_hidden.get(),
            "skip_partial_dl": self.var_skip_partial_dl.get(),
            "skip_office_temp": self.var_skip_office_temp.get(),
            "auto_sanitize_names": self.var_auto_sanitize_names.get(),
            "exclude_patterns": self.var_exclude_patterns.get(),
            "cache_enabled": self.var_cache_enabled.get(),
            "trash_uncached": self.var_trash_uncached.get(),
            "view_mode": self.var_view_mode.get(),
            "ui_zoom_pct": self.ui_zoom_pct,
            "sidebar_visible": self.sidebar_visible,
            "log_visible": self.log_visible,
            "log_drawer_height": self.log_drawer_height,
        }

    def _load_ui_prefs(self):
        prefs = self.cache_mgr.get_ui_prefs()
        if not prefs:
            return
        prefs_ver = int(prefs.get("prefs_version", 1) or 1)
        if prefs.get("op_mode") in ("move", "copy"):
            self.op_mode.set(prefs["op_mode"])
        if prefs.get("structure_mode") in ("match_folders", "nested", "flatten"):
            self.var_structure_mode.set(prefs["structure_mode"])
        self.var_keep_empty_src_root.set(bool(prefs.get("keep_empty_src_root", False)))
        self.var_include_empty_dirs.set(bool(prefs.get("include_empty_dirs", True)))
        self.var_protect_packages.set(bool(prefs.get("protect_packages", True)))
        self.var_apfs_clone.set(bool(prefs.get("apfs_clone", True)))
        self.var_hardlink_mode.set(bool(prefs.get("hardlink_mode", False)))
        self.var_verify_cross_vol.set(bool(prefs.get("verify_cross_vol", True)))
        if prefs.get("symlink_policy") in ("skip", "preserve", "follow"):
            self.var_symlink_policy.set(prefs["symlink_policy"])
        self.var_rename_older.set(bool(prefs.get("rename_older", True)))
        if prefs.get("conflict_suffix") in ("numbered", "underscore", "source_tag"):
            self.var_conflict_suffix.set(prefs["conflict_suffix"])
        self.var_check_identical.set(bool(prefs.get("check_identical", True)))
        # Enforce mutually protected rule so silent overwrites can never load.
        if not self.var_rename_older.get() and not self.var_check_identical.get():
            self.var_rename_older.set(True)
        self.var_global_dedup.set(bool(prefs.get("global_dedup", False)))
        self.var_global_dedup_above.set(bool(prefs.get("global_dedup_above", False)))
        g_lvl = str(prefs.get("global_dedup_levels", "1"))
        self.var_global_dedup_levels.set(g_lvl if g_lvl in ("1", "2", "3", "4", "5") else "1")
        self.var_strict_media_meta.set(bool(prefs.get("strict_media_meta", True)))
        if prefs.get("verify_engine") in ("dual", "fast"):
            self.var_verify_engine.set(prefs["verify_engine"])
        self.var_quick_prehash.set(bool(prefs.get("quick_prehash", True)))
        self.var_use_hash_cache.set(bool(prefs.get("use_hash_cache", True)))
        self.var_skip_hidden.set(bool(prefs.get("skip_hidden", False)))
        self.var_skip_partial_dl.set(bool(prefs.get("skip_partial_dl", True)))
        self.var_skip_office_temp.set(bool(prefs.get("skip_office_temp", True)))
        self.var_auto_sanitize_names.set(bool(prefs.get("auto_sanitize_names", True)))
        if isinstance(prefs.get("exclude_patterns"), str):
            self.var_exclude_patterns.set(prefs["exclude_patterns"])
        self.var_cache_enabled.set(bool(prefs.get("cache_enabled", True)))
        self.var_trash_uncached.set(bool(prefs.get("trash_uncached", True)))
        if prefs.get("view_mode") in ("flat", "tree"):
            self.var_view_mode.set(prefs["view_mode"])
        try:
            z_pct = int(prefs.get("ui_zoom_pct", 100))
            self.ui_zoom_pct = max(75, min(150, z_pct))
        except (TypeError, ValueError):
            self.ui_zoom_pct = 100
        self.sidebar_visible = bool(prefs.get("sidebar_visible", True))
        self.log_visible = bool(prefs.get("log_visible", True))
        try:
            lh = int(prefs.get("log_drawer_height", 126))
            self.log_drawer_height = max(78, min(600, lh))
        except (TypeError, ValueError):
            self.log_drawer_height = 126
        self._pre_drag_log_height = self.log_drawer_height
        # One-time migrations for legacy ui_prefs so updated defaults apply automatically,
        # while honoring any user toggles saved in v3+ thereafter.
        if prefs_ver < 3:
            if prefs_ver < 2:
                if prefs.get("symlink_policy") == "skip":
                    self.var_symlink_policy.set("preserve")
                self.var_auto_sanitize_names.set(True)
            self.var_include_empty_dirs.set(True)
            self.var_keep_empty_src_root.set(False)
            self.cache_mgr.save_ui_prefs(self._collect_ui_prefs())

    def _save_ui_prefs(self):
        self.cache_mgr.save_ui_prefs(self._collect_ui_prefs())

    def on_close_requested(self):
        """
        Prevents abrupt termination mid-merge before history.json is flushed:
        prompts to stop cleanly and exits as soon as the current item completes.
        """
        if not self.is_busy:
            self._save_ui_prefs()
            self.root_window.destroy()
            return
        if self._close_after_stop:
            if messagebox.askyesno(
                "Force Quit?",
                "DirUnify is finishing the current file so history stays consistent.\n\n"
                "Force quit immediately anyway?",
                parent=self.root_window,
            ):
                self._save_ui_prefs()
                self.root_window.destroy()
            return
        if messagebox.askyesno(
            "Operation in Progress",
            "A scan or merge is currently running.\n\n"
            "Stop safely after the current file, save Undo history, and exit?",
            parent=self.root_window,
        ):
            self._close_after_stop = True
            self.stop_processing()

    # --- Scroll & Wheel Helpers ---
    def _on_table_canvas_configure(self, event):
        if event.width > 100 and event.width != self._last_table_canvas_w:
            self._last_table_canvas_w = event.width
            self._sync_table_column_widths()
        self.update_scroll_region()

    def update_scroll_region(self):
        if getattr(self, "_updating_scroll_region", False):
            return
        self._updating_scroll_region = True
        try:
            self.table_frame.update_idletasks()
            self.header_frame.update_idletasks()
            bbox = self.table_canvas.bbox("all")
            if not bbox:
                return
            c_w = self.table_canvas.winfo_width()
            c_h = self.table_canvas.winfo_height()
            content_w = max(bbox[2], self.header_frame.winfo_width(), c_w)
            content_h = max(bbox[3], c_h)
            sr_table = (0, 0, content_w, content_h)
            sr_header = (0, 0, content_w, self.header_canvas.winfo_height())
            if getattr(self, "_last_table_sr", None) != sr_table:
                self._last_table_sr = sr_table
                self.table_canvas.configure(scrollregion=sr_table)
            if getattr(self, "_last_header_sr", None) != sr_header:
                self._last_header_sr = sr_header
                self.header_canvas.configure(scrollregion=sr_header)
        finally:
            self._updating_scroll_region = False

    def _on_h_scroll(self, *args):
        self.table_canvas.xview(*args)
        self.header_canvas.xview(*args)

    def _sync_h_scroll(self, *args):
        self.h_scroll.set(*args)
        self.header_canvas.xview_moveto(args[0])

    def _is_descendant(self, widget, ancestor) -> bool:
        cur = widget
        while cur is not None:
            if cur == ancestor:
                return True
            cur = getattr(cur, "master", None)
        return False

    def _mousewheel_steps(self, delta: int) -> int:
        if platform.system() == "Darwin":
            return int(-1 * delta)
        # Windows precision touchpads send deltas smaller than 120; clamp non-zero deltas to +/-1.
        steps = int(-1 * (delta / 120))
        if steps == 0 and delta != 0:
            return -1 if delta > 0 else 1
        return steps

    def _on_treeview_mousewheel(self, event, tree: ttk.Treeview):
        """
        Normalizes Treeview mouse-wheel and trackpad scrolling to standard OS-default speed.
        On macOS Aqua, NSScrollWheel emits rapid delta events and Tk's built-in Treeview
        class binding scrolls 1 full row per delta unit, causing lists to jump rapidly.
        A discrete first tick moves 1 row immediately, while rapid continuous events are
        damped via a 4-unit threshold and clamped to <= 2 rows per event.
        """
        if platform.system() != "Darwin":
            steps = self._mousewheel_steps(event.delta)
            if steps != 0:
                tree.yview_scroll(steps, "units")
            return "break"

        raw = -float(event.delta)
        if raw == 0.0:
            return "break"

        now = time.monotonic()
        prev_acc, prev_t = self._tree_scroll_acc.get(tree, (0.0, 0.0))
        is_new_gesture = (now - prev_t) > 0.18
        dir_reversed = (prev_acc != 0.0) and ((prev_acc > 0) != (raw > 0))

        if is_new_gesture or dir_reversed:
            tree.yview_scroll(1 if raw > 0 else -1, "units")
            self._tree_scroll_acc[tree] = (0.0, now)
            return "break"

        threshold = 4.0
        acc = prev_acc + raw
        steps = int(acc / threshold)
        if steps != 0:
            acc -= steps * threshold
            steps = max(-2, min(2, steps))
            tree.yview_scroll(steps, "units")
        self._tree_scroll_acc[tree] = (acc, now)
        return "break"

    def _on_mousewheel(self, event):
        steps = self._mousewheel_steps(event.delta)
        w = event.widget
        for sc_canvas in list(self._modal_scroll_canvases):
            if not sc_canvas.winfo_exists():
                self._modal_scroll_canvases.remove(sc_canvas)
                continue
            if self._is_descendant(w, sc_canvas):
                bbox = sc_canvas.bbox("all")
                c_h = sc_canvas.winfo_height()
                if bbox and bbox[3] > c_h:
                    sc_canvas.yview_scroll(steps, "units")
                return "break"
        if self._is_descendant(w, self.txt_log):
            self.txt_log.yview_scroll(steps, "units")
            return "break"
        elif self._is_descendant(w, self.sidebar_canvas):
            bbox = self.sidebar_canvas.bbox("all")
            c_h = self.sidebar_canvas.winfo_height()
            if bbox and bbox[3] > c_h:
                self.sidebar_canvas.yview_scroll(steps, "units")
        elif self._is_descendant(w, self.table_canvas):
            bbox = self.table_canvas.bbox("all")
            c_h = self.table_canvas.winfo_height()
            if bbox and bbox[3] > c_h:
                self.table_canvas.yview_scroll(steps, "units")

    def _on_horizontal_mousewheel(self, event):
        w = event.widget
        if self._is_descendant(w, self.table_canvas):
            steps = self._mousewheel_steps(event.delta)
            if steps != 0:
                lo, hi = self.table_canvas.xview()
                if not ((lo <= 0.0 and steps < 0) or (hi >= 1.0 and steps > 0)):
                    self.table_canvas.xview_scroll(steps, "units")
                    self.header_canvas.xview_scroll(steps, "units")
            return "break"

    # --- Logging Helpers ---
    def _setup_disk_logger(self):
        """Configures a rotating 2 MB disk log at ~/.dirunify/dirunify.log."""
        self.disk_logger = logging.getLogger("DirUnify")
        self.disk_logger.setLevel(logging.INFO)
        if not self.disk_logger.handlers:
            try:
                os.makedirs(APP_DATA_DIR, exist_ok=True)
                fh = RotatingFileHandler(LOG_FILE, maxBytes=2 * 1024 * 1024, backupCount=3, encoding="utf-8")
                fh.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s", "%Y-%m-%d %H:%M:%S"))
                self.disk_logger.addHandler(fh)
            except Exception:
                pass

    def _make_sidebar_icon(self, sidebar_open: bool, color: str) -> tk.PhotoImage:
        """Draws a crisp 15x11 pixel sidebar glyph centered vertically with button text."""
        img = tk.PhotoImage(master=self.root_window, width=15, height=11)
        for x in range(1, 14):
            img.put(color, (x, 1))
            img.put(color, (x, 9))
        for y in range(1, 10):
            img.put(color, (0, y))
            img.put(color, (14, y))
            img.put(color, (5, y))
        if sidebar_open:
            for y in (3, 5, 7):
                for x in (2, 3):
                    img.put(color, (x, y))
        else:
            for px, py in ((8, 3), (9, 4), (10, 5), (9, 6), (8, 7)):
                img.put(color, (px, py))
        return img

    def _sync_sidebar_toggle_button(self):
        if not hasattr(self, "btn_toggle_sidebar") or not self.btn_toggle_sidebar.winfo_exists():
            return
        t = self.theme
        if self.sidebar_visible:
            self.btn_toggle_sidebar.set_image(self._sidebar_icon_open)
            self.btn_toggle_sidebar.set_text(" Sidebar")
            self.btn_toggle_sidebar.set_palette(t["subcard_bg"], t["fg"], t["btn_hover"], t["border"])
        else:
            self.btn_toggle_sidebar.set_image(self._sidebar_icon_closed)
            self.btn_toggle_sidebar.set_text(" Show Sidebar")
            self.btn_toggle_sidebar.set_palette(
                t["accent_subtle"], t["prev_batch_fg"], t["btn_hover"], t["prev_batch_fg"]
            )

    def toggle_sidebar(self):
        """Shows or hides the left navigator sidebar to give more horizontal workspace."""
        ToolTip.hide_active()
        self._hide_tree_tooltip()
        if self.sidebar_visible:
            self.sidebar_outer.pack_forget()
            self.sidebar_visible = False
        else:
            self.sidebar_outer.pack(side="left", fill="y", padx=(0, 12), before=self.right_panel)
            self.sidebar_visible = True
        self._sync_sidebar_toggle_button()
        if hasattr(self, "var_sidebar_visible"):
            self.var_sidebar_visible.set(self.sidebar_visible)
        if hasattr(self, "root_window") and self.var_workspace_view.get() == "preview":
            self.root_window.after_idle(self._sync_table_column_widths)

    def _get_log_collapsed_height(self) -> int:
        if hasattr(self, "log_header_frame") and self.log_header_frame.winfo_exists():
            return max(28, self.log_header_frame.winfo_reqheight() + 8)
        return 34

    def _get_log_sash_gap(self) -> int:
        try:
            tot_h = self.workspace_log_paned.winfo_height()
            pane_h = self.log_pane.winfo_height()
            coord = self.workspace_log_paned.sash_coord(0)
            if tot_h > 10 and pane_h > 1 and coord:
                gap = tot_h - coord[1] - pane_h
                if 1 <= gap <= 20:
                    return gap
        except (tk.TclError, AttributeError):
            return 7
        return 7

    def _on_workspace_log_paned_configure(self, event=None):
        if not hasattr(self, "workspace_log_paned") or not self.workspace_log_paned.winfo_exists():
            return
        total_h = event.height if event is not None else self.workspace_log_paned.winfo_height()
        if total_h <= 200:
            return
        hdr_h = self._get_log_collapsed_height()
        sash_gap = self._get_log_sash_gap()

        if not self._log_paned_initialized:
            self._log_paned_initialized = True
            self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
            if self.log_visible:
                target_h = max(hdr_h + 44, min(self.log_drawer_height, max(hdr_h + 44, total_h - 220)))
                self.workspace_log_paned.sash_place(0, 0, max(120, total_h - target_h - sash_gap))
            else:
                self.workspace_log_paned.sash_place(0, 0, max(120, total_h - hdr_h - sash_gap))
            return

        # Keep collapsed log header snug to a single line across window resizes
        if not self._log_sash_dragging and not self.log_visible:
            if abs(self.log_pane.winfo_height() - hdr_h) > 3:
                self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
                self.workspace_log_paned.sash_place(0, 0, max(120, total_h - hdr_h - sash_gap))

    def _on_log_sash_press(self, event):
        if event.widget is not self.workspace_log_paned:
            self._log_sash_dragging = False
            return
        try:
            elem = self.workspace_log_paned.identify(event.x, event.y)
        except (tk.TclError, AttributeError):
            elem = ()
        if isinstance(elem, str):
            elem = elem.split()
        is_sash = bool(elem) and len(elem) >= 2 and str(elem[1]) in ("sash", "handle")
        self._log_sash_dragging = is_sash
        if is_sash:
            hdr_h = self._get_log_collapsed_height()
            if self.log_visible:
                cur_h = self.log_pane.winfo_height()
                if cur_h > hdr_h + 30:
                    self._pre_drag_log_height = cur_h
            else:
                self._pre_drag_log_height = self.log_drawer_height

    def _on_log_sash_motion(self, event):
        if not self._log_sash_dragging:
            return
        total_h = self.workspace_log_paned.winfo_height()
        if total_h <= 100:
            return
        hdr_h = self._get_log_collapsed_height()
        sash_gap = self._get_log_sash_gap()
        est_pane_h = total_h - max(0, event.y) - sash_gap

        # Hysteresis prevents flicker near boundary: collapse at <= hdr_h+18, re-expand at >= hdr_h+28
        if self.log_visible and est_pane_h <= hdr_h + 18:
            self.log_box_frame.pack_forget()
            self.btn_toggle_log.config(text="▸ Activity & Verification Log")
            self.log_visible = False
            if hasattr(self, "var_log_visible"):
                self.var_log_visible.set(False)
        elif (not self.log_visible) and est_pane_h >= hdr_h + 28:
            self.log_box_frame.pack(side="top", fill="both", expand=True, pady=(0, 4))
            self.btn_toggle_log.config(text="▾ Activity & Verification Log")
            self.log_visible = True
            if hasattr(self, "var_log_visible"):
                self.var_log_visible.set(True)

    def _on_log_sash_release(self, event):
        if not self._log_sash_dragging:
            return
        self._log_sash_dragging = False
        self.root_window.after_idle(self._finalize_log_sash_drop)

    def _finalize_log_sash_drop(self):
        if not self.winfo_exists() or not self.workspace_log_paned.winfo_exists():
            return
        self.workspace_log_paned.update_idletasks()
        total_h = self.workspace_log_paned.winfo_height()
        hdr_h = self._get_log_collapsed_height()
        sash_gap = self._get_log_sash_gap()
        cur_h = self.log_pane.winfo_height()

        if (not self.log_visible) or (cur_h <= hdr_h + 18):
            if self.log_visible:
                self.log_box_frame.pack_forget()
                self.btn_toggle_log.config(text="▸ Activity & Verification Log")
                self.log_visible = False
                if hasattr(self, "var_log_visible"):
                    self.var_log_visible.set(False)
            # Restore pre-drag expanded height so clicking the toggle button later re-opens comfortably
            self.log_drawer_height = max(hdr_h + 56, getattr(self, "_pre_drag_log_height", self.log_drawer_height))
            self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
            if total_h > 120:
                self.workspace_log_paned.sash_place(0, 0, max(120, total_h - hdr_h - sash_gap))
        else:
            self.log_drawer_height = max(hdr_h + 44, cur_h)
            self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)

        if self.var_workspace_view.get() == "preview":
            self.root_window.after_idle(self._sync_table_column_widths)

    def toggle_activity_log(self):
        """Expands or collapses the bottom activity log drawer to maximize table space."""
        hdr_h = self._get_log_collapsed_height()
        has_paned = hasattr(self, "workspace_log_paned") and self.workspace_log_paned.winfo_exists()
        sash_gap = self._get_log_sash_gap() if has_paned else 7

        if self.log_visible:
            if has_paned and self.log_pane.winfo_height() > hdr_h + 24:
                self.log_drawer_height = self.log_pane.winfo_height()
            self.log_box_frame.pack_forget()
            self.btn_toggle_log.config(text="▸ Activity & Verification Log")
            self.log_visible = False
            if has_paned:
                self.workspace_log_paned.update_idletasks()
                total_h = self.workspace_log_paned.winfo_height()
                self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
                if total_h > 120:
                    self.workspace_log_paned.sash_place(0, 0, max(120, total_h - hdr_h - sash_gap))
        else:
            self.log_box_frame.pack(side="top", fill="both", expand=True, pady=(0, 4))
            self.btn_toggle_log.config(text="▾ Activity & Verification Log")
            self.log_visible = True
            if has_paned:
                self.workspace_log_paned.update_idletasks()
                total_h = self.workspace_log_paned.winfo_height()
                self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
                if total_h > 120:
                    target_h = max(hdr_h + 56, min(self.log_drawer_height, max(hdr_h + 56, total_h - 220)))
                    self.workspace_log_paned.sash_place(0, 0, max(120, total_h - target_h - sash_gap))

        if hasattr(self, "var_log_visible"):
            self.var_log_visible.set(self.log_visible)
        if self.var_workspace_view.get() == "preview":
            self.root_window.after_idle(self._sync_table_column_widths)

    def clear_activity_log(self):
        """Clears the visible activity log drawer."""
        self.txt_log.config(state="normal")
        self.txt_log.delete("1.0", "end")
        self.txt_log.config(state="disabled")

    def append_log(self, message: str):
        ts = datetime.now().strftime("%H:%M:%S")
        line = f"[{ts}] {message}"
        self.full_log_lines.append(line)
        print(line)
        is_zero_error_summary = (
            message.startswith(("Merge complete", "Scan complete", "Headless merge complete"))
            and "Errors: 0" in message
            and "✖" not in message
        )
        has_real_error = (
            not is_zero_error_summary
            and any(k in message for k in ("Error", "✖", "FAIL", "FATAL", "Cancelled"))
        )

        try:
            if hasattr(self, "disk_logger"):
                if has_real_error:
                    self.disk_logger.error(message)
                else:
                    self.disk_logger.info(message)
        except Exception:
            pass

        def _ui_append():
            if not hasattr(self, "txt_log") or not self.txt_log.winfo_exists():
                return
            self.txt_log.config(state="normal")
            tag = None
            if is_zero_error_summary:
                tag = "log_ok"
            elif has_real_error:
                tag = "log_err"
            elif any(k in message for k in ("⚠", "Warning", "Skipped", "Stop requested")):
                tag = "log_warn"
            elif message.startswith(("[Moved", "[Copied", "[Undo]", "Saved ", "Exported ", "Merge complete", "Scan complete")):
                tag = "log_ok"
            self.txt_log.insert("end", line + "\n", tag)
            self.txt_log.see("end")
            self.txt_log.config(state="disabled")
            if not self.is_busy and hasattr(self, "btn_download_log") and self.btn_download_log.is_disabled:
                self.btn_download_log.set_state("normal")

        if threading.current_thread() is threading.main_thread():
            _ui_append()
        else:
            self.root_window.after(0, _ui_append)

    def download_log_txt(self):
        if not self.full_log_lines:
            messagebox.showinfo("Empty Log", "No log entries recorded yet.", parent=self.root_window)
            return
        ToolTip.hide_active()
        self.root_window.update_idletasks()
        ts = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
        out_path = filedialog.asksaveasfilename(
            title="Save Merge Log as .txt",
            defaultextension=".txt",
            initialfile=f"dirunify_log_{ts}.txt",
            filetypes=[("Text Files", "*.txt"), ("All Files", "*.*")],
            parent=self.root_window,
        )
        if not out_path:
            return
        try:
            with open(out_path, "w", encoding="utf-8") as f:
                f.write("\n".join(self.full_log_lines) + "\n")
            self.append_log(f"Saved full activity log to: {out_path}")
            messagebox.showinfo("Log Saved", f"Saved log to:\n{out_path}", parent=self.root_window)
        except Exception as e:
            self.append_log(f"[Error] Failed to save log: {e}")
            messagebox.showerror("Error", f"Failed to save log: {e}", parent=self.root_window)

    def _build_scan_plan_export_rows(self) -> tuple[list[str], list[list]]:
        headers = [
            "Selected",
            "Source Root",
            "Source Item",
            "Relative Path",
            "Resulting Dest Path",
            "Size (Bytes)",
            "Type",
            "Planned Action",
            "Manual Override",
            "Verification / Details",
            "Pre-Flight Guard",
            "Status",
        ]
        export_rows: list[list] = []
        for r in self.rows:
            item_type = (
                "Symlink"
                if r.get("is_symlink")
                else ("macOS Package" if r.get("is_package") else ("Empty Dir" if r.get("is_empty_dir") else "File"))
            )
            export_rows.append([
                "Yes" if r.get("checked") else "No",
                r["src_root"],
                r["src_file"],
                r["rel_path"],
                r.get("planned_dst_display", r.get("dst_rel_path", "")),
                r.get("size_bytes", 0),
                item_type,
                r["plan_label"],
                r.get("override_action") or "Auto",
                r["reason"],
                r.get("preflight_error") or "OK",
                r.get("status_text", "Ready"),
            ])
        return headers, export_rows

    def export_scan_plan(self):
        """Exports the scan preview using the selected dropdown format (XLSX default or CSV)."""
        if self.var_export_format.get() == "csv":
            self.export_scan_plan_csv()
        else:
            self.export_scan_plan_xlsx()

    def _build_full_export_bundle(self) -> tuple[list[list], list[list], list[list]]:
        dest_root = os.path.expanduser(self.dest_folder.get().strip())
        extra_req_b, dest_free_b, _ = getattr(self, "_last_space_info", (0, None, False))
        try:
            cache_lim_gb = self.get_cache_limit_bytes(save=False) / (1024 * 1024 * 1024)
        except Exception:
            cache_lim_gb = None
        cfg_snapshot = {
            "exec_context": "GUI",
            "sources": list(self.source_folders),
            "dest_root": dest_root,
            "op_mode": self.op_mode.get(),
            "structure_mode": self.var_structure_mode.get(),
            "rename_older": self.var_rename_older.get(),
            "conflict_suffix": self.var_conflict_suffix.get(),
            "check_identical": self.var_check_identical.get(),
            "global_dedup": self.var_global_dedup.get(),
            "global_dedup_above": self.var_global_dedup_above.get(),
            "global_dedup_levels": self.var_global_dedup_levels.get(),
            "strict_meta_types": self.var_strict_media_meta.get(),
            "protect_packages": self.var_protect_packages.get(),
            "symlink_policy": self.var_symlink_policy.get(),
            "skip_hidden": self.var_skip_hidden.get(),
            "skip_partial_dl": self.var_skip_partial_dl.get(),
            "skip_office_temp": self.var_skip_office_temp.get(),
            "auto_sanitize": self.var_auto_sanitize_names.get(),
            "exclude_patterns_raw": self.var_exclude_patterns.get().strip(),
            "use_openrsync": self.var_verify_engine.get() == "dual",
            "use_quick_prehash": self.var_quick_prehash.get(),
            "use_hash_cache": self.var_use_hash_cache.get(),
            "verify_cross_vol": self.var_verify_cross_vol.get(),
            "keep_empty_src_root": self.var_keep_empty_src_root.get(),
            "include_empty_dirs": self.var_include_empty_dirs.get(),
            "apfs_clone": self.var_apfs_clone.get(),
            "hardlink_mode": self.var_hardlink_mode.get(),
            "cache_enabled": self.var_cache_enabled.get(),
            "trash_uncached": self.var_trash_uncached.get(),
        }
        preset_name = self.var_selected_preset.get()
        if preset_name.startswith("("):
            preset_name = ""
        return _build_settings_summary_export_data(
            cfg=cfg_snapshot,
            rows=self.rows,
            skipped_details=self.last_scan_skipped_details,
            preset_name=preset_name,
            view_mode=self.var_view_mode.get(),
            table_filter=self.var_table_filter.get(),
            search_query=self.var_table_search.get().strip(),
            ui_zoom_pct=self.ui_zoom_pct,
            dest_free_bytes=dest_free_b,
            extra_req_bytes=extra_req_b,
            cache_limit_gb=cache_lim_gb,
            log_lines=self.full_log_lines,
        )

    def export_scan_plan_xlsx(self):
        if not self.rows:
            messagebox.showinfo(
                "No Scan Data",
                "Run 'Scan & Preview' first before exporting a plan.",
                parent=self.root_window,
            )
            return
        ToolTip.hide_active()
        self.root_window.update_idletasks()
        ts = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
        out_path = filedialog.asksaveasfilename(
            title="Export Scan Plan as Excel (.xlsx)",
            defaultextension=".xlsx",
            initialfile=f"dirunify_plan_{ts}.xlsx",
            filetypes=[("Excel Workbook", "*.xlsx"), ("All Files", "*.*")],
            parent=self.root_window,
        )
        if not out_path:
            return
        try:
            headers, export_rows = self._build_scan_plan_export_rows()
            settings_rows, skipped_rows, log_rows = self._build_full_export_bundle()
            write_xlsx_workbook(
                out_path,
                sheet_title="Merge Plan & Outputs",
                headers=headers,
                rows_data=export_rows,
                numeric_cols={5},
                extra_sheets=[
                    (
                        "Applied Settings & Summary",
                        ["Section", "Setting / Output Metric", "Selected Value / Output"],
                        settings_rows,
                        set(),
                    ),
                    (
                        "Skipped & Guarded Items",
                        ["Category", "Path / Detail"],
                        skipped_rows,
                        set(),
                    ),
                    (
                        "Activity & Verification Log",
                        ["Line #", "Log Entry"],
                        log_rows,
                        {0},
                    ),
                ],
            )
            self.append_log(f"Exported scan plan + settings & outputs XLSX to: {out_path}")
            messagebox.showinfo("Exported", f"Saved Excel scan plan & settings to:\n{out_path}", parent=self.root_window)
        except Exception as e:
            self.append_log(f"[Error] Failed to export XLSX: {e}")
            messagebox.showerror("Error", f"Failed to export XLSX: {e}", parent=self.root_window)

    def export_scan_plan_csv(self):
        if not self.rows:
            messagebox.showinfo(
                "No Scan Data",
                "Run 'Scan & Preview' first before exporting a plan.",
                parent=self.root_window,
            )
            return
        ts = datetime.now().strftime("%Y-%m-%d_%H-%M-%S")
        out_path = filedialog.asksaveasfilename(
            title="Export Scan Plan as CSV",
            defaultextension=".csv",
            initialfile=f"dirunify_plan_{ts}.csv",
            filetypes=[("CSV Files", "*.csv"), ("All Files", "*.*")],
            parent=self.root_window,
        )
        if not out_path:
            return
        try:
            headers, export_rows = self._build_scan_plan_export_rows()
            settings_rows, skipped_rows, log_rows = self._build_full_export_bundle()
            with open(out_path, "w", newline="", encoding="utf-8") as f:
                writer = csv.writer(f)
                writer.writerow(headers)
                writer.writerows(export_rows)
                writer.writerow([])
                writer.writerow(["[APPLIED SETTINGS & SUMMARY]"])
                writer.writerow(["Section", "Setting / Output Metric", "Selected Value / Output"])
                writer.writerows(settings_rows)
                writer.writerow([])
                writer.writerow(["[SKIPPED & GUARDED ITEMS]"])
                writer.writerow(["Category", "Path / Detail"])
                writer.writerows(skipped_rows)
                writer.writerow([])
                writer.writerow(["[ACTIVITY & VERIFICATION LOG]"])
                writer.writerow(["Line #", "Log Entry"])
                writer.writerows(log_rows)
            self.append_log(f"Exported scan plan + settings & outputs CSV to: {out_path}")
            messagebox.showinfo("Exported", f"Saved scan plan & settings to:\n{out_path}", parent=self.root_window)
        except Exception as e:
            self.append_log(f"[Error] Failed to export CSV: {e}")
            messagebox.showerror("Error", f"Failed to export CSV: {e}", parent=self.root_window)

    # --- Mutually Enforced Ticker & Mode Sub-option Handlers ---
    def _flash_conflict_card_notice(self, message: str):
        t = self.theme
        self.status_label.config(text=f"🛡 {message}", fg=t["warn_fg"])
        if hasattr(self, "lbl_conflict_card_title") and self.lbl_conflict_card_title.winfo_exists():
            self.lbl_conflict_card_title.config(
                text="CONFLICT & DUPLICATE PROTECTION (≥ 1 REQUIRED)",
                fg=t["warn_fg"],
            )
            if self._conflict_flash_after_id:
                try:
                    self.root_window.after_cancel(self._conflict_flash_after_id)
                except Exception:
                    pass
            self._conflict_flash_after_id = self.root_window.after(
                2400,
                lambda: self.lbl_conflict_card_title.winfo_exists()
                and self.lbl_conflict_card_title.config(
                    text="CONFLICT & DUPLICATE PROTECTION (≥ 1)",
                    fg=t["fg_muted"],
                ),
            )

    def on_ticker_1_toggle(self):
        # Never allow both tickers to be False simultaneously
        if not self.var_rename_older.get() and not self.var_check_identical.get():
            self.var_check_identical.set(True)
            msg = "Auto-enabled 100%-same check (at least one protection rule must remain active)."
            self.append_log(msg)
            self._flash_conflict_card_notice(msg)
        self._sync_subtoggle_state()

    def on_ticker_2_toggle(self):
        # Never allow both tickers to be False simultaneously
        if not self.var_check_identical.get() and not self.var_rename_older.get():
            self.var_rename_older.set(True)
            msg = "Auto-enabled suffix rename rule (at least one protection rule must remain active)."
            self.append_log(msg)
            self._flash_conflict_card_notice(msg)
        self._sync_subtoggle_state()

    def _calc_sidebar_width(self, zoom_pct: int) -> int:
        # Scale sidebar gently with zoom so zoomed labels stay wrapped cleanly without starving preview space
        return max(340, min(500, int(round(386 * (1.0 + (zoom_pct - 100) * 0.006)))))

    def _update_sidebar_wraplengths(self, sidebar_w: int):
        if hasattr(self, "lbl_sidebar_sources_summary") and self.lbl_sidebar_sources_summary.winfo_exists():
            self.lbl_sidebar_sources_summary.config(wraplength=max(180, sidebar_w - 76))
        if hasattr(self, "lbl_dest_status") and self.lbl_dest_status.winfo_exists():
            self.lbl_dest_status.config(wraplength=max(180, sidebar_w - 76))
        if hasattr(self, "lbl_global_scope") and self.lbl_global_scope.winfo_exists():
            self.lbl_global_scope.config(wraplength=max(150, sidebar_w - 122))
        if hasattr(self, "sidebar_inner") and self.sidebar_inner.winfo_exists():
            sub_parent = self.chk_global_dedup.master if hasattr(self, "chk_global_dedup") else None
            stack = list(self.sidebar_inner.winfo_children())
            while stack:
                w = stack.pop(0)
                if isinstance(w, CustomCheckbutton):
                    wl = max(160, sidebar_w - 106) if w.master is sub_parent else max(170, sidebar_w - 90)
                    w.config(wraplength=wl)
                elif isinstance(w, tk.Frame):
                    stack.extend(w.winfo_children())

    def _sync_zoom_ui_metrics(self):
        """Synchronizes Treeview rowheight, header height, sidebar width, wraplengths, and zoom buttons."""
        body_font = self.fonts["body"]
        row_h = max(19, body_font.metrics("linespace") + 5) if hasattr(body_font, "metrics") else 21
        try:
            style = ttk.Style(self.root_window)
            style.configure("FM.Treeview", rowheight=row_h)
            style.configure("FM.Treeview.Heading", font=self.fonts["control_bold"])
        except Exception:
            pass
        if hasattr(self, "header_canvas") and self.header_canvas.winfo_exists():
            hdr_h = max(30, body_font.metrics("linespace") + 12) if hasattr(body_font, "metrics") else 30
            self.header_canvas.config(height=hdr_h)
        sb_w = self._calc_sidebar_width(self.ui_zoom_pct)
        if hasattr(self, "sidebar_outer") and self.sidebar_outer.winfo_exists():
            self.sidebar_outer.config(width=sb_w)
        self._update_sidebar_wraplengths(sb_w)
        if hasattr(self, "btn_zoom_out") and hasattr(self, "btn_zoom_in"):
            self.btn_zoom_out.set_state("disabled" if self.ui_zoom_pct <= UI_ZOOM_LEVELS[0] else "normal")
            self.btn_zoom_in.set_state("disabled" if self.ui_zoom_pct >= UI_ZOOM_LEVELS[-1] else "normal")
        if hasattr(self, "workspace_log_paned") and self.workspace_log_paned.winfo_exists():
            def _sync_log_minsize_on_zoom():
                if not self.workspace_log_paned.winfo_exists():
                    return
                hdr_h = self._get_log_collapsed_height()
                self.workspace_log_paned.paneconfigure(self.log_pane, minsize=hdr_h)
                if not self.log_visible:
                    tot_h = self.workspace_log_paned.winfo_height()
                    if tot_h > 120:
                        self.workspace_log_paned.sash_place(
                            0, 0, max(120, tot_h - hdr_h - self._get_log_sash_gap())
                        )
            self.root_window.after_idle(_sync_log_minsize_on_zoom)
        if hasattr(self, "root_window"):
            self.root_window.after_idle(self._sync_table_column_widths)
            self.root_window.after_idle(self.update_scroll_region)
            self.root_window.after_idle(self._update_sidebar_scroll)

    def apply_ui_zoom(self, pct: int, save: bool = True):
        pct = max(75, min(150, int(pct)))
        self.ui_zoom_pct = pct
        self.var_ui_zoom.set(f"{pct}%")
        self.fonts = build_font_palette(self.root_window, zoom_pct=pct)
        self.theme["fonts"] = self.fonts
        self._sync_zoom_ui_metrics()
        if save:
            self._save_ui_prefs()

    def step_ui_zoom(self, delta: int):
        levels = list(UI_ZOOM_LEVELS)
        cur = self.ui_zoom_pct
        if delta > 0:
            nxt = next((z for z in levels if z > cur), levels[-1])
        else:
            nxt = next((z for z in reversed(levels) if z < cur), levels[0])
        if nxt != cur:
            self.apply_ui_zoom(nxt)

    def set_ui_zoom(self, val_str: str):
        try:
            pct = int(str(val_str).strip().rstrip("%"))
        except ValueError:
            return
        self.apply_ui_zoom(pct)

    def _refresh_global_scope_label(self):
        if not hasattr(self, "lbl_global_scope") or not self.lbl_global_scope.winfo_exists():
            return
        t = self.theme
        if (
            not self.var_check_identical.get()
            or not self.var_global_dedup.get()
            or not self.var_global_dedup_above.get()
        ):
            self.lbl_global_scope.config(text="", fg=t["fg_muted"])
            return
        dest_raw = self.dest_folder.get().strip()
        if not dest_raw:
            self.lbl_global_scope.config(text="Scope: (choose Destination first)", fg=t["fg_muted"])
            return
        try:
            lvls = max(1, int(self.var_global_dedup_levels.get()))
        except ValueError:
            lvls = 1
        g_root, climbed, clamp_note = resolve_global_dedup_root(dest_raw, lvls)
        base_disp = os.path.basename(g_root.rstrip(os.sep)) or g_root
        if clamp_note:
            self.lbl_global_scope.config(
                text=f"⚠ Scope ({climbed} up): .../{base_disp}",
                fg=t["warn_fg"],
            )
        else:
            self.lbl_global_scope.config(
                text=f"Scope ({climbed} up): .../{base_disp}",
                fg=t["prev_batch_fg"],
            )

    def _sync_subtoggle_state(self):
        t = self.theme
        if hasattr(self, "suffix_style_menu"):
            self.suffix_style_menu.set_state("normal" if self.var_rename_older.get() else "disabled")
        if self.var_check_identical.get():
            self.chk_global_dedup.config(state="normal", fg=t["prev_batch_fg"])
            g_on = bool(self.var_global_dedup.get())
            if hasattr(self, "chk_global_dedup_above"):
                self.chk_global_dedup_above.config(
                    state="normal" if g_on else "disabled",
                    fg=t["prev_batch_fg"] if g_on else t["btn_disabled_fg"],
                )
            if hasattr(self, "global_levels_menu"):
                self.global_levels_menu.set_state(
                    "normal" if (g_on and self.var_global_dedup_above.get()) else "disabled"
                )
            self.chk_strict_media_meta.config(state="normal", fg=t["fg_muted"])
            self.chk_quick_prehash.config(state="normal", fg=t["fg"])
            self.seg_verify_engine.set_state("normal")
            self.chk_use_hash_cache.config(state="normal", fg=t["fg"])
        else:
            self.chk_global_dedup.config(state="disabled", fg=t["btn_disabled_fg"])
            if hasattr(self, "chk_global_dedup_above"):
                self.chk_global_dedup_above.config(state="disabled", fg=t["btn_disabled_fg"])
            if hasattr(self, "global_levels_menu"):
                self.global_levels_menu.set_state("disabled")
            self.chk_strict_media_meta.config(state="disabled", fg=t["btn_disabled_fg"])
            self.chk_quick_prehash.config(state="disabled", fg=t["btn_disabled_fg"])
            self.seg_verify_engine.set_state("disabled")
            self.chk_use_hash_cache.config(state="disabled", fg=t["btn_disabled_fg"])
        self._refresh_global_scope_label()

    def _sync_mode_suboptions(self):
        t = self.theme
        is_move = self.op_mode.get() == "move"
        is_flatten = self.var_structure_mode.get() == "flatten"

        # Shift the Mode card's subtle tint & accent between Warm Amber (Move) and Cool Teal (Copy).
        if hasattr(self, "mode_card") and self.mode_card.winfo_exists():
            m_bg = t["mode_move_card_bg"] if is_move else t["mode_copy_card_bg"]
            m_bdr = t["mode_move_card_border"] if is_move else t["mode_copy_card_border"]
            m_fg = t["mode_move_fg"] if is_move else t["mode_copy_fg"]
            self.mode_card.config(bg=m_bg, highlightbackground=m_bdr)
            self.mode_accent_bar.config(bg=m_fg)
            self.lbl_mode_title.config(bg=m_bg, fg=m_fg)
            self.seg_op_mode.set_inactive_bg(m_bg)
            self.seg_op_mode.set_border_color(m_bdr)

        if is_flatten:
            self.chk_include_empty_dirs.config(state="disabled", fg=t["btn_disabled_fg"])
        else:
            self.chk_include_empty_dirs.config(state="normal", fg=t["fg"])

        if is_move:
            self.chk_check_identical.config(
                text="Verify 100% same content & metadata (clean up Src)"
            )
            self.chk_keep_empty_src_root.config(state="normal", fg=t["fg"])
            self.chk_verify_cross_vol.config(state="normal", fg=t["fg"])
            self.chk_apfs_clone.config(state="disabled", fg=t["btn_disabled_fg"])
            self.chk_hardlink_mode.config(state="disabled", fg=t["btn_disabled_fg"])
        else:
            self.chk_check_identical.config(
                text="Verify 100% same content & metadata (skip copy)"
            )
            self.chk_keep_empty_src_root.config(state="disabled", fg=t["btn_disabled_fg"])
            self.chk_verify_cross_vol.config(state="disabled", fg=t["btn_disabled_fg"])
            self.chk_apfs_clone.config(state="normal", fg=t["fg"])
            self.chk_hardlink_mode.config(state="normal", fg=t["fg"])
        self._update_sidebar_tab_badges()

    # --- Presets / Profiles Management ---
    def _refresh_presets_menu(self):
        presets = self.cache_mgr.get_presets()
        if not presets:
            self.var_selected_preset.set("(No Saved Presets)")
            self.preset_menubtn.set_options(
                [("(No Saved Presets)", "(No Saved Presets)")],
                on_select=lambda _: None,
            )
            return
        opts = [(pname, pname) for pname in sorted(presets.keys())]
        self.preset_menubtn.set_options(opts, on_select=self.load_preset_by_name)

    def save_current_preset(self):
        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.withdraw()
        dlg.title("Save Merge Preset")
        dlg.configure(bg=t["bg"])
        dlg.resizable(False, False)
        dlg.transient(self.root_window)

        def close_dlg(event=None):
            try:
                dlg.grab_release()
            except Exception:
                pass
            if dlg.winfo_exists():
                dlg.destroy()
            return "break"

        dlg.protocol("WM_DELETE_WINDOW", close_dlg)
        dlg.bind("<Escape>", close_dlg)

        tk.Label(
            dlg,
            text="Preset Name (e.g., SD Card -> Archive):",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["control_bold"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(12, 6))

        name_var = tk.StringVar(
            value="" if self.var_selected_preset.get().startswith("(") else self.var_selected_preset.get()
        )
        ent = tk.Entry(
            dlg,
            textvariable=name_var,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="solid",
            borderwidth=1,
            font=self.fonts["body"],
        )
        ent.pack(fill="x", padx=14)

        def do_save(event=None):
            pname = name_var.get().strip()
            if not pname:
                return
            if pname in self.cache_mgr.get_presets():
                if not messagebox.askyesno(
                    "Overwrite Preset",
                    f"A preset named '{pname}' already exists. Overwrite it with the current settings?",
                    parent=dlg,
                ):
                    return
            payload = {
                "sources": list(self.source_folders),
                "dest": self.dest_folder.get().strip(),
                "op_mode": self.op_mode.get(),
                "structure_mode": self.var_structure_mode.get(),
                "keep_empty_src_root": self.var_keep_empty_src_root.get(),
                "include_empty_dirs": self.var_include_empty_dirs.get(),
                "protect_packages": self.var_protect_packages.get(),
                "apfs_clone": self.var_apfs_clone.get(),
                "hardlink_mode": self.var_hardlink_mode.get(),
                "verify_cross_vol": self.var_verify_cross_vol.get(),
                "symlink_policy": self.var_symlink_policy.get(),
                "rename_older": self.var_rename_older.get(),
                "conflict_suffix": self.var_conflict_suffix.get(),
                "check_identical": self.var_check_identical.get(),
                "global_dedup": self.var_global_dedup.get(),
                "global_dedup_above": self.var_global_dedup_above.get(),
                "global_dedup_levels": self.var_global_dedup_levels.get(),
                "strict_media_meta": self.var_strict_media_meta.get(),
                "verify_engine": self.var_verify_engine.get(),
                "quick_prehash": self.var_quick_prehash.get(),
                "use_hash_cache": self.var_use_hash_cache.get(),
                "skip_hidden": self.var_skip_hidden.get(),
                "skip_partial_dl": self.var_skip_partial_dl.get(),
                "skip_office_temp": self.var_skip_office_temp.get(),
                "auto_sanitize_names": self.var_auto_sanitize_names.get(),
                "exclude_patterns": self.var_exclude_patterns.get(),
                "cache_enabled": self.var_cache_enabled.get(),
                "trash_uncached": self.var_trash_uncached.get(),
            }
            self.cache_mgr.save_preset(pname, payload)
            self.var_selected_preset.set(pname)
            self._refresh_presets_menu()
            self._refresh_action_states()
            self.append_log(f"Saved merge preset '{pname}'.")
            close_dlg()

        ent.bind("<Return>", do_save)
        btn_row = tk.Frame(dlg, bg=t["bg"], pady=10)
        btn_row.pack(fill="x", padx=14)

        btn_p_save = CustomButton(
            btn_row,
            text="Save Preset",
            command=do_save,
            bg=t["btn_accent_bg"],
            fg="#FFFFFF",
            hover_bg=t["btn_accent_hover"],
            border_color=t["btn_accent_bg"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        btn_p_save.pack(side="right", padx=(6, 0))
        ToolTip(btn_p_save, "Save current Sources, Destination, and rules under this preset name", t)

        btn_p_cancel = CustomButton(
            btn_row,
            text="Cancel",
            command=close_dlg,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=10,
            pady=4,
        )
        btn_p_cancel.pack(side="right")
        ToolTip(btn_p_cancel, "Cancel without saving", t)

        # Center and map the dialog before grab_set() so macOS Aqua delivers
        # mouse clicks reliably to child buttons rather than locking input.
        dlg.update_idletasks()
        w = max(380, dlg.winfo_reqwidth())
        h = max(140, dlg.winfo_reqheight())
        try:
            x = self.root_window.winfo_rootx() + (self.root_window.winfo_width() // 2) - (w // 2)
            y = self.root_window.winfo_rooty() + (self.root_window.winfo_height() // 2) - (h // 2)
        except Exception:
            x = (dlg.winfo_screenwidth() // 2) - (w // 2)
            y = (dlg.winfo_screenheight() // 2) - (h // 2)
        x = max(8, min(x, dlg.winfo_screenwidth() - w - 8))
        y = max(28, min(y, dlg.winfo_screenheight() - h - 20))
        dlg.geometry(f"{w}x{h}+{x}+{y}")
        dlg.deiconify()
        dlg.lift()
        try:
            dlg.wait_visibility()
            dlg.grab_set()
        except Exception:
            pass
        dlg.focus_force()
        ent.focus_set()

    def load_preset_by_name(self, name: str):
        presets = self.cache_mgr.get_presets()
        p = presets.get(name)
        if not p:
            return
        self.var_selected_preset.set(name)
        if self._multi_picker_active:
            self._close_inline_multi_picker()
        self.clear_sources()
        # Set after clear_sources() (which resets it) so adding preset sources does not log a temporary auto-switch
        self._user_explicit_structure_mode = True
        for s in p.get("sources", []):
            if os.path.lexists(s):
                self._add_source_path(s, record_recent=False)
            else:
                self.append_log(f"[Preset '{name}'] Skipped missing source path: {s}")
        self.dest_folder.set(p.get("dest", ""))
        self.op_mode.set(p.get("op_mode", "move"))
        sm = p.get("structure_mode", "nested")
        self.var_structure_mode.set(sm if sm in ("match_folders", "nested", "flatten") else "nested")
        self.var_keep_empty_src_root.set(bool(p.get("keep_empty_src_root", False)))
        self.var_include_empty_dirs.set(bool(p.get("include_empty_dirs", True)))
        self.var_protect_packages.set(bool(p.get("protect_packages", True)))
        self.var_apfs_clone.set(bool(p.get("apfs_clone", True)))
        self.var_hardlink_mode.set(bool(p.get("hardlink_mode", False)))
        self.var_verify_cross_vol.set(bool(p.get("verify_cross_vol", True)))
        self.var_symlink_policy.set(p.get("symlink_policy", "preserve"))
        self.var_rename_older.set(bool(p.get("rename_older", True)))
        self.var_conflict_suffix.set(p.get("conflict_suffix", "numbered"))
        self.var_check_identical.set(bool(p.get("check_identical", True)))
        if not self.var_rename_older.get() and not self.var_check_identical.get():
            self.var_rename_older.set(True)
        self.var_global_dedup.set(bool(p.get("global_dedup", False)))
        self.var_global_dedup_above.set(bool(p.get("global_dedup_above", False)))
        g_lvl = str(p.get("global_dedup_levels", "1"))
        self.var_global_dedup_levels.set(g_lvl if g_lvl in ("1", "2", "3", "4", "5") else "1")
        self.var_strict_media_meta.set(bool(p.get("strict_media_meta", True)))
        self.var_verify_engine.set(p.get("verify_engine", "dual"))
        self.var_quick_prehash.set(bool(p.get("quick_prehash", True)))
        self.var_use_hash_cache.set(bool(p.get("use_hash_cache", True)))
        self.var_skip_hidden.set(bool(p.get("skip_hidden", False)))
        self.var_skip_partial_dl.set(bool(p.get("skip_partial_dl", True)))
        self.var_skip_office_temp.set(bool(p.get("skip_office_temp", True)))
        self.var_auto_sanitize_names.set(bool(p.get("auto_sanitize_names", True)))
        self.var_exclude_patterns.set(p.get("exclude_patterns", ""))
        self.var_cache_enabled.set(bool(p.get("cache_enabled", True)))
        self.var_trash_uncached.set(bool(p.get("trash_uncached", True)))
        self._set_workspace_view("sources")
        self._sync_subtoggle_state()
        self._sync_mode_suboptions()
        self.refresh_cache_display()
        self.refresh_swap_button_state()
        self._refresh_source_empty_hint()
        self._refresh_dest_info()
        self._update_sidebar_tab_badges()
        self._refresh_action_states()
        self._update_empty_state()
        self.append_log(f"Loaded preset '{name}'.")

    def delete_selected_preset(self):
        pname = self.var_selected_preset.get()
        if pname.startswith("(") or pname not in self.cache_mgr.get_presets():
            return
        if not messagebox.askyesno("Delete Preset", f"Delete preset '{pname}'?", parent=self.root_window):
            return
        self.cache_mgr.delete_preset(pname)
        self.var_selected_preset.set("(Select Preset)")
        self._refresh_presets_menu()
        self._refresh_action_states()
        self.append_log(f"Deleted preset '{pname}'.")

    # --- Cache & Hash DB Management ---
    def _refresh_storage_stats_async(self):
        self._cached_undo_usage_bytes = 0
        self._cached_hash_db_has_entries = False
        limit_bytes = self.get_cache_limit_bytes(save=False)
        limit_gb = limit_bytes / (1024 * 1024 * 1024)
        self.lbl_cache_usage.config(text=f"Cache: Checking... / {limit_gb:.2f} GB")
        if hasattr(self, "lbl_sidebar_cache_mini"):
            self.lbl_sidebar_cache_mini.config(text=f"Cache: Checking... / {limit_gb:.2f} GB")
        self.lbl_hash_cache_usage.config(text="Hash DB: Checking...")

        # Compute cache/SQLite stats in pure Python and poll from the main Tk thread;
        # calling root_window.after() from a worker thread before root.mainloop() can stall _tkinter on macOS.
        result_box: dict = {}
        done_evt = threading.Event()

        def _worker():
            try:
                result_box["used_b"] = self.cache_mgr.get_cache_usage_bytes()
                result_box["db_stats"] = self.hash_cache.get_stats()
            except Exception:
                result_box["used_b"] = 0
                result_box["db_stats"] = (0, 0)
            finally:
                done_evt.set()

        def _poll_stats():
            if not self.winfo_exists():
                return
            if not done_evt.is_set():
                self.root_window.after(30, _poll_stats)
                return
            self.refresh_cache_display(used_bytes=result_box.get("used_b", 0))
            self.refresh_hash_cache_display(stats=result_box.get("db_stats", (0, 0)))
            self._refresh_action_states()

        threading.Thread(target=_worker, daemon=True).start()
        self.root_window.after(20, _poll_stats)

    def get_cache_limit_bytes(self, save: bool = False) -> int:
        try:
            val = float(self.var_cache_limit_gb.get().strip())
            if val < 0:
                val = 0.0
        except ValueError:
            val = DEFAULT_CACHE_LIMIT_GB
            self.var_cache_limit_gb.set(f"{val:.1f}")
        if save:
            self.cache_mgr.save_config(val)
        return int(val * 1024 * 1024 * 1024)

    def refresh_cache_display(self, used_bytes: int | None = None):
        limit_bytes = self.get_cache_limit_bytes(save=False)
        limit_gb = limit_bytes / (1024 * 1024 * 1024)
        if used_bytes is None:
            used_bytes = self.cache_mgr.get_cache_usage_bytes()
        self._cached_undo_usage_bytes = used_bytes
        pct = (used_bytes / limit_bytes * 100.0) if limit_bytes > 0 else 0.0

        over_limit = used_bytes > limit_bytes and used_bytes > 0
        status_suffix = "" if self.var_cache_enabled.get() else " [Paused]"
        if over_limit:
            status_suffix += " [Over Limit]"
        msg = f"Cache: {format_bytes(used_bytes)} / {limit_gb:.2f} GB ({pct:.1f}%){status_suffix}"
        self.lbl_cache_usage.config(
            text=msg,
            fg=self.theme["warn_fg"] if over_limit else self.theme["prev_batch_fg"],
        )
        if hasattr(self, "cache_meter_var"):
            self.cache_meter_var.set(min(pct, 100.0))
        if hasattr(self, "lbl_sidebar_cache_mini"):
            self.lbl_sidebar_cache_mini.config(
                text=msg,
                fg=self.theme["warn_fg"] if over_limit else self.theme["fg_muted"],
            )

    def on_cache_limit_committed(self, event=None):
        """
        Prompts to prune oldest FIFO cache entries immediately when the user lowers
        Max Cache Size (GB) below current usage. Uses re-entrancy and change guards
        so hitting Return (which also triggers FocusOut) never double-prompts.
        """
        if self._cache_trim_prompt_active:
            return
        limit_bytes = self.get_cache_limit_bytes(save=True)
        self.refresh_cache_display()
        if self.is_busy or limit_bytes == self._last_checked_cache_limit:
            return
        self._last_checked_cache_limit = limit_bytes
        used_bytes = self.cache_mgr.get_cache_usage_bytes()
        if used_bytes > limit_bytes and used_bytes > 0:
            limit_gb = limit_bytes / (1024 * 1024 * 1024)
            overage = used_bytes - limit_bytes
            self._cache_trim_prompt_active = True
            try:
                trim_now = messagebox.askyesno(
                    "Undo Cache Exceeds New Limit",
                    f"Undo Cache currently holds {format_bytes(used_bytes)}, which exceeds "
                    f"your new {limit_gb:.2f} GB cap by {format_bytes(overage)}.\n\n"
                    "Evict oldest cached backups (FIFO) now to fit within the new limit?",
                    parent=self.root_window,
                )
            finally:
                self._cache_trim_prompt_active = False
            if trim_now:
                freed, evicted_cnt = self.cache_mgr._prune_oldest_cache(bytes_needed=overage)
                self.refresh_cache_display()
                self._refresh_action_states()
                self.append_log(
                    f"[Cache] Enforced {limit_gb:.2f} GB limit: evicted {evicted_cnt} oldest backup(s) "
                    f"({format_bytes(freed)})."
                )

    def refresh_hash_cache_display(self, stats: tuple[int, int] | None = None):
        sz_bytes, entry_cnt = stats if stats is not None else self.hash_cache.get_stats()
        self._cached_hash_db_has_entries = (sz_bytes > 0 or entry_cnt > 0)
        self.lbl_hash_cache_usage.config(
            text=f"Hash DB: {format_bytes(sz_bytes)} ({entry_cnt:,} files)"
        )

    def clear_hash_cache_clicked(self):
        sz_bytes, entry_cnt = self.hash_cache.get_stats()
        if sz_bytes == 0 and entry_cnt == 0:
            messagebox.showinfo("Hash DB Empty", "Persistent scan hash database is already empty.", parent=self.root_window)
            return
        if not messagebox.askyesno(
            "Clear Persistent Hash DB",
            f"Delete {format_bytes(sz_bytes)} ({entry_cnt:,} cached file hashes) from SSD?\n\n"
            "• Next Scan & Preview will re-compute SHA-256 hashes from disk as needed.\n"
            "• Does NOT affect your Undo Cache or merge history.",
            parent=self.root_window,
        ):
            return
        reclaimed = self.hash_cache.clear_db()
        self.refresh_hash_cache_display()
        self._refresh_action_states()
        self.append_log(f"Cleared Persistent Hash DB (reclaimed {format_bytes(reclaimed)}).")

    def clear_cache_clicked(self):
        used = self.cache_mgr.get_cache_usage_bytes()
        if used == 0:
            messagebox.showinfo("Cache Empty", "Undo cache is already empty (0.0 MB).", parent=self.root_window)
            return
        confirm = messagebox.askyesno(
            "Clear Undo Cache",
            f"Clear {format_bytes(used)} of cached backup files?\n\n"
            "• Disk space will be freed immediately.\n"
            "• Regular file moves/copies can still be undone, but removed duplicates "
            "or overwritten files backed up in cache will no longer be restorable.",
            parent=self.root_window,
        )
        if not confirm:
            return
        reclaimed = self.cache_mgr.clear_all_cache()
        self.refresh_cache_display()
        self._refresh_action_states()
        self.append_log(f"Cleared Undo Cache (reclaimed {format_bytes(reclaimed)}).")

    # --- Source & Destination Management ---
    def _add_source_path(self, folder_path: str, record_recent: bool = True) -> bool:
        folder_path = os.path.expanduser(folder_path.strip().strip('"').strip("'"))
        if not os.path.lexists(folder_path):
            return False
        is_new_link = os.path.islink(folder_path)
        is_new_pkg = (
            (not is_new_link)
            and os.path.isdir(folder_path)
            and self.var_protect_packages.get()
            and is_macos_package(folder_path)
        )
        new_is_dir = os.path.isdir(folder_path) and (not is_new_link) and (not is_new_pkg)
        new_raw = os.path.abspath(folder_path) if is_new_link else os.path.realpath(folder_path)
        new_cs = is_path_case_sensitive(new_raw)
        for existing in self.source_folders:
            is_ex_link = os.path.islink(existing)
            is_ex_pkg = (
                (not is_ex_link)
                and os.path.isdir(existing)
                and self.var_protect_packages.get()
                and is_macos_package(existing)
            )
            ex_is_dir = os.path.isdir(existing) and (not is_ex_link) and (not is_ex_pkg)
            ex_raw = os.path.abspath(existing) if is_ex_link else os.path.realpath(existing)
            # Respect volume case-sensitivity + NFC so APFS case-mismatched paths cannot overlap
            pair_cs = new_cs and is_path_case_sensitive(ex_raw)
            norm = normalize_collision_key(new_raw, pair_cs)
            ex_norm = normalize_collision_key(ex_raw, pair_cs)
            if norm == ex_norm:
                return False
            norm_pref = norm if norm.endswith(os.sep) else norm + os.sep
            ex_pref = ex_norm if ex_norm.endswith(os.sep) else ex_norm + os.sep
            # Prevent nested duplicate scanning between queued directories and child items
            if (ex_is_dir and norm.startswith(ex_pref)) or (new_is_dir and ex_norm.startswith(norm_pref)):
                messagebox.showwarning(
                    "Nested Source Conflict",
                    f"Cannot add '{folder_path}' because it overlaps with already added source:\n'{existing}'.",
                    parent=self.root_window,
                )
                return False

        self.source_folders.append(folder_path)
        self._reset_source_queue_sort_indicator()
        self._refresh_source_listbox(select_idx=len(self.source_folders) - 1)
        if record_recent and new_is_dir:
            self.cache_mgr.record_recent_path("source", folder_path)
        self._refresh_source_empty_hint()
        if self.rows:
            self._clear_preview_table()
        self._set_workspace_view("sources")
        self.refresh_swap_button_state()
        self._refresh_dest_info()
        # Check cumulative Source queue length (not just single-call batch size) so adding
        # multiple folders one-by-one also defaults to Match Folders (Level 2).
        self._maybe_auto_switch_match_folders([folder_path], via_multi=False)
        self._update_empty_state()
        self._refresh_action_states()
        return True

    def _on_user_structure_mode_changed(self):
        self._user_explicit_structure_mode = True

    def _maybe_auto_switch_match_folders(
        self,
        added_paths: list[str] | None = None,
        via_multi: bool = False,
    ):
        """
        Automatically switches Folder Structure from 'nested' (Contents Only) to
        'match_folders' (Keep Source Folder Name) whenever 2+ Source folders are queued
        or Destination already contains matching Level-2 subfolder names, preventing
        multi-folder moves from dropping files into Destination L1 instead of L2.
        """
        if not self.source_folders or self._user_explicit_structure_mode:
            return
        if self.var_structure_mode.get() != "nested":
            return
        dir_sources = [
            sp for sp in self.source_folders
            if os.path.isdir(sp)
            and not os.path.islink(sp)
            and not (self.var_protect_packages.get() and is_macos_package(sp))
        ]
        if not dir_sources:
            return
        dest_raw = os.path.expanduser(self.dest_folder.get().strip())
        has_matching_dest_sub = False
        if dest_raw and os.path.isdir(dest_raw):
            dest_cs = is_path_case_sensitive(dest_raw)
            try:
                dest_dirs = {
                    (d if dest_cs else d.lower())
                    for d in os.listdir(dest_raw)
                    if os.path.isdir(os.path.join(dest_raw, d))
                }
                for sp in dir_sources:
                    bname = os.path.basename(sp.rstrip(os.sep))
                    key = bname if dest_cs else bname.lower()
                    if bname and key in dest_dirs:
                        has_matching_dest_sub = True
                        break
            except OSError:
                pass

        if has_matching_dest_sub or (via_multi and len(dir_sources) >= 1) or len(dir_sources) >= 2:
            self.var_structure_mode.set("match_folders")
            reason = (
                "Destination already contains matching subfolder name(s)"
                if has_matching_dest_sub
                else "multiple Source folders are queued"
            )
            self.append_log(
                f"[Structure] Auto-selected 'Match Folders' ({reason}; switchable anytime in Rules)."
            )

    def _on_tree_cmd_click(self, event):
        """Provides native macOS Cmd+Click row selection toggling in the Preview TreeView."""
        self._hide_tree_tooltip()
        region = self.tree_view.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.tree_view.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        row_id = self.tree_view.identify_row(event.y)
        if not row_id:
            return "break"
        col = self.tree_view.identify_column(event.x)
        if col == "#1":
            if not self.is_busy:
                self._toggle_tree_item_checkbox(row_id)
            return "break"
        self.tree_view.selection_toggle((row_id,))
        self.tree_view.focus(row_id)
        return "break"

    def _quick_dir_contents_label(self, folder_path: str) -> str:
        """Fast single-level scandir count for the Main Window Sources queue."""
        dir_cnt = 0
        file_cnt = 0
        capped = False
        try:
            with os.scandir(folder_path) as it:
                for i, entry in enumerate(it):
                    if i >= 5000:
                        capped = True
                        break
                    if is_ignored_junk_file(entry.name):
                        continue
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            dir_cnt += 1
                        else:
                            file_cnt += 1
                    except OSError:
                        pass
        except OSError:
            return "Unreadable"
        parts = []
        if dir_cnt:
            parts.append(f"{dir_cnt:,} folder{'s' if dir_cnt != 1 else ''}")
        if file_cnt:
            parts.append(f"{file_cnt:,} file{'s' if file_cnt != 1 else ''}")
        txt = ", ".join(parts) if parts else "Empty"
        return f"{txt}+" if capped else txt

    def _get_selected_source_indices(self) -> list[int]:
        if not hasattr(self, "src_queue_tree") or not self.src_queue_tree.winfo_exists():
            return []
        indices: list[int] = []
        for iid in self.src_queue_tree.selection():
            if iid.startswith("srcq_"):
                try:
                    idx = int(iid.split("_", 1)[1])
                    if 0 <= idx < len(self.source_folders):
                        indices.append(idx)
                except ValueError:
                    pass
        return sorted(set(indices))

    def _on_src_queue_double_click(self, event=None):
        if self.is_busy:
            return
        if event and not self.src_queue_tree.identify_row(event.y):
            return
        sel = self._get_selected_source_indices()
        if not sel:
            return
        item_p = self.source_folders[sel[0]]
        is_pkg = self.var_protect_packages.get() and is_macos_package(item_p)
        if os.path.isdir(item_p) and not os.path.islink(item_p) and not is_pkg:
            self._open_inline_multi_picker(item_p)
        else:
            open_quick_look(item_p)

    def _on_src_queue_right_click(self, event):
        if self.is_busy:
            return
        iid = self.src_queue_tree.identify_row(event.y)
        if not iid:
            return
        if iid not in self.src_queue_tree.selection():
            self.src_queue_tree.selection_set((iid,))
        self.src_queue_tree.focus(iid)
        sel = self._get_selected_source_indices()
        if not sel:
            return
        first_p = self.source_folders[sel[0]]
        first_is_pkg = self.var_protect_packages.get() and is_macos_package(first_p)
        first_is_dir = os.path.isdir(first_p) and not os.path.islink(first_p) and not first_is_pkg
        menu = self._create_popup_menu()
        if len(sel) == 1:
            if first_is_dir:
                menu.add_command(
                    label="📁 Browse Subfolders in Tree",
                    command=lambda p=first_p: self._open_inline_multi_picker(p),
                )
            else:
                menu.add_command(
                    label="👁 Quick Look",
                    command=lambda p=first_p: open_quick_look(p),
                )
            menu.add_command(
                label="📂 Reveal in Finder",
                command=lambda p=first_p: open_in_system_file_manager(p, reveal_item=not first_is_dir),
            )
            menu.add_command(
                label="📋 Copy Path",
                command=lambda p=first_p: self._copy_text_to_clipboard(p, "Source Path"),
            )
            menu.add_separator()
            if sel[0] > 0:
                menu.add_command(label="▲ Move Up (Higher Priority)", command=self.move_source_up)
            if sel[0] < len(self.source_folders) - 1:
                menu.add_command(label="▼ Move Down", command=self.move_source_down)
        menu.add_command(
            label=f"🗑 Remove Selected ({len(sel)})",
            command=self.remove_selected_sources,
        )
        menu.tk_popup(event.x_root, event.y_root)

    def _inspect_dir_for_subfolders(self, folder_path: str) -> tuple[list[str], list[str]]:
        """
        Inspects a single directory for top-level non-package subfolders and loose files/packages.
        Returns (sorted_subfolder_paths, sorted_loose_item_paths).
        """
        if self.var_protect_packages.get() and is_macos_package(folder_path):
            return [], []
        subfolders: list[str] = []
        loose_items: list[str] = []
        skip_hidden = self.var_skip_hidden.get()
        skip_partial = self.var_skip_partial_dl.get()
        skip_office = self.var_skip_office_temp.get()
        protect_pkg = self.var_protect_packages.get()
        try:
            with os.scandir(folder_path) as it:
                for entry in it:
                    name = entry.name
                    if is_ignored_junk_file(name) or is_icloud_placeholder(name):
                        continue
                    if skip_hidden and name.startswith("."):
                        continue
                    if skip_partial and is_partial_download_file(name):
                        continue
                    if skip_office and is_office_temp_file(name):
                        continue
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            if protect_pkg and is_macos_package(entry.path):
                                loose_items.append(os.path.abspath(entry.path))
                            else:
                                subfolders.append(os.path.abspath(entry.path))
                        else:
                            loose_items.append(os.path.abspath(entry.path))
                    except OSError:
                        pass
        except OSError:
            return [], []
        subfolders.sort(key=lambda p: self._tree_natural_sort_key(os.path.basename(p)))
        loose_items.sort(key=lambda p: self._tree_natural_sort_key(os.path.basename(p)))
        return subfolders, loose_items

    def _ask_folder_vs_subfolders_dialog(
        self,
        parent_folder: str,
        subfolders: list[str],
        loose_items: list[str],
    ) -> str:
        """
        Resolves macOS chooseFolder ambiguity: when nothing inside an opened folder is
        highlighted, macOS returns the opened folder itself. Prompts the user to add all
        items inside (folders + files), subfolders only, the whole folder, or pick in Browse Tree.
        """
        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.withdraw()
        dlg.title("Add Whole Folder or Items Inside?")
        dlg.configure(bg=t["bg"])
        dlg.resizable(False, False)
        dlg.transient(self.root_window)

        n_sub = len(subfolders)
        n_loose = len(loose_items)
        default_choice = "all_items" if n_loose > 0 else "subfolders"
        result = {"choice": "cancel"}

        def _finish(choice: str):
            result["choice"] = choice
            try:
                dlg.grab_release()
            except Exception:
                pass
            if dlg.winfo_exists():
                dlg.destroy()

        dlg.protocol("WM_DELETE_WINDOW", lambda: _finish("cancel"))
        dlg.bind("<Escape>", lambda e: (_finish("cancel"), "break")[1])
        dlg.bind("<Return>", lambda e: (_finish(default_choice), "break")[1])

        folder_name = os.path.basename(parent_folder.rstrip(os.sep)) or parent_folder
        hdr_summary = f"{n_sub} Subfolder(s) & {n_loose} File(s)" if n_loose > 0 else f"{n_sub} Subfolder(s)"

        tk.Label(
            dlg,
            text=f"Folder '{folder_name}' Contains {hdr_summary}",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
            anchor="w",
        ).pack(fill="x", padx=16, pady=(14, 2))

        tk.Label(
            dlg,
            text=parent_folder,
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["mono"],
            anchor="w",
            wraplength=540,
            justify="left",
        ).pack(fill="x", padx=16, pady=(0, 8))

        card = tk.Frame(
            dlg,
            bg=t["subcard_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
            padx=12,
            pady=10,
        )
        card.pack(fill="x", padx=16, pady=(0, 10))

        preview_names = ", ".join(os.path.basename(p) for p in subfolders[:6])
        if n_sub > 6:
            preview_names += f" (+{n_sub - 6} more)"
        tk.Label(
            card,
            text=f"Subfolders inside: {preview_names}",
            bg=t["subcard_bg"],
            fg=t["fg"],
            font=self.fonts["control"],
            anchor="w",
            wraplength=516,
            justify="left",
        ).pack(fill="x", pady=(0, 6))

        if n_loose > 0:
            loose_preview = ", ".join(os.path.basename(p) for p in loose_items[:4])
            if n_loose > 4:
                loose_preview += f" (+{n_loose - 4} more)"
            tk.Label(
                card,
                text=f"Top-level files/items inside ({n_loose}): {loose_preview}",
                bg=t["subcard_bg"],
                fg=t["prev_batch_fg"],
                font=self.fonts["control_bold"],
                anchor="w",
                wraplength=516,
                justify="left",
            ).pack(fill="x", pady=(0, 6))

        tk.Label(
            card,
            text="macOS folder dialogs return the opened folder when nothing inside is highlighted.",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="w",
            wraplength=516,
            justify="left",
        ).pack(fill="x")

        btn_bar = tk.Frame(dlg, bg=t["bg"], padx=16, pady=12)
        btn_bar.pack(fill="x")

        if n_loose > 0:
            row1 = tk.Frame(btn_bar, bg=t["bg"])
            row1.pack(fill="x", pady=(0, 6))
            row2 = tk.Frame(btn_bar, bg=t["bg"])
            row2.pack(fill="x")

            btn_all = CustomButton(
                row1,
                text=f"📂 Add All {n_sub + n_loose} Items ({n_sub} Folders + {n_loose} Files)",
                command=lambda: _finish("all_items"),
                bg=t["grp_source_bg"],
                fg="#FFFFFF",
                hover_bg=t["grp_source_hover"],
                border_color=t["grp_source_bg"],
                font=self.fonts["control_bold"],
                padx=11,
                pady=5,
            )
            btn_all.pack(side="left", padx=(0, 6))
            ToolTip(btn_all, "Add every subfolder and every top-level file inside this directory to the queue", t)

            btn_whole = CustomButton(
                row1,
                text=f"📁 Add Whole '{folder_name}'",
                command=lambda: _finish("whole"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control_bold"],
                padx=10,
                pady=5,
            )
            btn_whole.pack(side="left")
            ToolTip(btn_whole, "Add the parent folder itself (keeps everything together under one Source entry)", t)

            btn_subs = CustomButton(
                row2,
                text=f"Subfolders Only ({n_sub})",
                command=lambda: _finish("subfolders"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=5,
            )
            btn_subs.pack(side="left", padx=(0, 6))
            ToolTip(btn_subs, "Add only the subfolders (skipping the loose top-level files)", t)

            btn_tree = CustomButton(
                row2,
                text="🌲 Pick in Browse Tree...",
                command=lambda: _finish("tree"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=5,
            )
            btn_tree.pack(side="left", padx=(0, 6))
            ToolTip(btn_tree, "Open this folder inside Browse Tree to inspect sizes and check folders or files", t)

            btn_cancel = CustomButton(
                row2,
                text="Cancel",
                command=lambda: _finish("cancel"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=5,
            )
            btn_cancel.pack(side="right")
        else:
            sub_lbl = f"📂 Add {n_sub} Subfolder" if n_sub == 1 else f"📂 Add All {n_sub} Subfolders"
            btn_subs = CustomButton(
                btn_bar,
                text=sub_lbl,
                command=lambda: _finish("subfolders"),
                bg=t["grp_source_bg"],
                fg="#FFFFFF",
                hover_bg=t["grp_source_hover"],
                border_color=t["grp_source_bg"],
                font=self.fonts["control_bold"],
                padx=11,
                pady=5,
            )
            btn_subs.pack(side="left", padx=(0, 6))
            ToolTip(btn_subs, "Add every subfolder inside this directory as separate queued Sources", t)

            btn_whole = CustomButton(
                btn_bar,
                text=f"📁 Add Whole '{folder_name}'",
                command=lambda: _finish("whole"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control_bold"],
                padx=10,
                pady=5,
            )
            btn_whole.pack(side="left", padx=(0, 6))
            ToolTip(btn_whole, "Add the parent folder itself as one Source entry", t)

            btn_tree = CustomButton(
                btn_bar,
                text="🌲 Browse Tree...",
                command=lambda: _finish("tree"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=9,
                pady=5,
            )
            btn_tree.pack(side="left", padx=(0, 6))
            ToolTip(btn_tree, "Open this folder inside Browse Tree to inspect sizes and check specific subfolders", t)

            btn_cancel = CustomButton(
                btn_bar,
                text="Cancel",
                command=lambda: _finish("cancel"),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=5,
            )
            btn_cancel.pack(side="right")

        dlg.update_idletasks()
        w = max(560, dlg.winfo_reqwidth())
        h = max(210, dlg.winfo_reqheight())
        try:
            x = self.root_window.winfo_rootx() + (self.root_window.winfo_width() // 2) - (w // 2)
            y = self.root_window.winfo_rooty() + (self.root_window.winfo_height() // 2) - (h // 2)
        except Exception:
            x = (dlg.winfo_screenwidth() // 2) - (w // 2)
            y = (dlg.winfo_screenheight() // 2) - (h // 2)
        x = max(8, min(x, dlg.winfo_screenwidth() - w - 8))
        y = max(28, min(y, dlg.winfo_screenheight() - h - 20))
        dlg.geometry(f"{w}x{h}+{x}+{y}")
        dlg.deiconify()
        dlg.lift()
        try:
            dlg.wait_visibility()
            dlg.grab_set()
        except Exception:
            pass
        dlg.focus_force()
        dlg.wait_window()
        return result["choice"]

    def browse_add_source_folder(self):
        folders = ask_multiple_directories(
            parent=self.root_window,
            title="Add Source Folder(s) — Use Cmd+Click or Shift+Click for Multiple",
        )
        if not folders:
            return

        # macOS chooseFolder returns the opened directory itself when nothing inside is highlighted.
        # Offer adding subfolders/items inside whenever a single directory with subfolders is returned.
        if len(folders) == 1:
            chosen = folders[0]
            subfolders, loose_items = self._inspect_dir_for_subfolders(chosen)
            if subfolders:
                choice = self._ask_folder_vs_subfolders_dialog(chosen, subfolders, loose_items)
                if choice == "cancel":
                    return
                if choice == "tree":
                    self._open_inline_multi_picker(chosen)
                    return
                if choice == "all_items":
                    folders = subfolders + loose_items
                elif choice == "subfolders":
                    folders = subfolders

        if self._multi_picker_active:
            self._close_inline_multi_picker()

        added_paths: list[str] = []
        for item_p in folders:
            if self._add_source_path(item_p):
                kind_lbl = "folder" if os.path.isdir(item_p) else "file"
                self.append_log(f"Added Source {kind_lbl}: {item_p}")
                added_paths.append(item_p)
        if added_paths:
            self._maybe_auto_switch_match_folders(added_paths, via_multi=(len(added_paths) > 1))

    def browse_add_source_files(self):
        files = ask_multiple_files(
            parent=self.root_window,
            title="Add Source File(s) — Use Cmd+Click or Shift+Click for Multiple",
        )
        if not files:
            return
        if self._multi_picker_active:
            self._close_inline_multi_picker()
        for fpath in files:
            if self._add_source_path(fpath):
                self.append_log(f"Added Source file: {fpath}")

    def paste_path_to_source(self):
        if self.is_busy:
            return
        try:
            clip = self.root_window.clipboard_get()
        except tk.TclError:
            messagebox.showinfo("Clipboard Empty", "No text path found in clipboard.", parent=self.root_window)
            return
        added = 0
        for raw_line in clip.splitlines():
            cand = raw_line.strip().strip('"').strip("'")
            if cand and self._add_source_path(cand):
                kind_lbl = "folder" if os.path.isdir(cand) else "file"
                self.append_log(f"Pasted Source {kind_lbl}: {cand}")
                added += 1
        if added == 0:
            messagebox.showwarning(
                "Invalid Path",
                "Clipboard text did not contain a valid, non-overlapping file or directory path.",
                parent=self.root_window,
            )

    def paste_path_to_dest(self):
        try:
            clip = self.root_window.clipboard_get().strip().splitlines()[0].strip().strip('"').strip("'")
        except Exception:
            messagebox.showinfo("Clipboard Empty", "No text path found in clipboard.", parent=self.root_window)
            return
        clip = os.path.expanduser(clip)
        if os.path.isdir(clip):
            self.dest_folder.set(clip)
            self.cache_mgr.record_recent_path("dest", clip)
            self.append_log(f"Pasted Destination folder: {clip}")
            self.refresh_swap_button_state()
        else:
            messagebox.showwarning(
                "Invalid Directory",
                f"Clipboard path does not exist as a directory:\n{clip}",
                parent=self.root_window,
            )

    def show_recent_menu(self, kind: str, anchor_widget):
        paths = self.cache_mgr.get_recent_paths(kind)
        menu = self._create_popup_menu()
        if not paths:
            menu.add_command(label="(No recent folders yet)", state="disabled")
        else:
            for p in paths:
                if kind == "source":
                    menu.add_command(
                        label=p,
                        command=lambda path=p: (
                            self._add_source_path(path)
                            and self.append_log(f"Added recent Source: {path}")
                        ),
                    )
                else:
                    menu.add_command(
                        label=p,
                        command=lambda path=p: (
                            self.dest_folder.set(path),
                            self.cache_mgr.record_recent_path("dest", path),
                            self.append_log(f"Selected recent Destination: {path}"),
                            self.refresh_swap_button_state(),
                        ),
                    )
        x = anchor_widget.winfo_rootx()
        y = anchor_widget.winfo_rooty() + anchor_widget.winfo_height()
        menu.tk_popup(x, y)

    def show_drives_menu(self, kind: str, anchor_widget):
        """Lists mounted external volumes from /Volumes for 1-click Source or Destination selection."""
        drives = get_external_volumes()
        menu = self._create_popup_menu()
        if not drives:
            menu.add_command(label="(No external drives mounted in /Volumes)", state="disabled")
        else:
            for drv in drives:
                disp = f"💾 {os.path.basename(drv)}  ({drv})"
                if kind == "source":
                    menu.add_command(
                        label=disp,
                        command=lambda p=drv: (
                            self._add_source_path(p)
                            and self.append_log(f"Added external drive Source: {p}")
                        ),
                    )
                else:
                    menu.add_command(
                        label=disp,
                        command=lambda p=drv: (
                            self.dest_folder.set(p),
                            self.cache_mgr.record_recent_path("dest", p),
                            self.append_log(f"Selected external drive Destination: {p}"),
                            self.refresh_swap_button_state(),
                        ),
                    )
        x = anchor_widget.winfo_rootx()
        y = anchor_widget.winfo_rooty() + anchor_widget.winfo_height()
        menu.tk_popup(x, y)

    def append_date_to_dest(self):
        """Appends a dated target subfolder (Merged_YYYY-MM-DD) inside Destination cleanly."""
        cur = self.dest_folder.get().strip()
        if not cur:
            cur = os.path.expanduser("~/Downloads")
        stamp = f"Merged_{datetime.now().strftime('%Y-%m-%d')}"
        if os.path.basename(cur.rstrip(os.sep)) == stamp:
            return
        new_dest = os.path.join(cur, stamp)
        self.dest_folder.set(new_dest)
        self.append_log(f"Set dated Destination folder: {new_dest}")

    def _reset_source_queue_sort_indicator(self):
        self.src_queue_sort_col = None
        self.src_queue_sort_reverse = False
        if hasattr(self, "src_queue_tree") and self.src_queue_tree.winfo_exists() and hasattr(self, "src_queue_col_titles"):
            for cid, base_t in self.src_queue_col_titles.items():
                self.src_queue_tree.heading(cid, text=base_t)

    def _sort_source_queue(self, col_id: str, toggle: bool = True):
        if self.is_busy:
            return
        if toggle:
            if self.src_queue_sort_col == col_id:
                self.src_queue_sort_reverse = not self.src_queue_sort_reverse
            else:
                self.src_queue_sort_col = col_id
                # Default Size descending (largest first) and # to flip priority on first click
                self.src_queue_sort_reverse = col_id in ("size", "order")

        if hasattr(self, "src_queue_tree") and self.src_queue_tree.winfo_exists() and hasattr(self, "src_queue_col_titles"):
            for cid, base_t in self.src_queue_col_titles.items():
                if cid == self.src_queue_sort_col:
                    arrow = " ▼" if self.src_queue_sort_reverse else " ▲"
                    self.src_queue_tree.heading(cid, text=f"{base_t}{arrow}")
                else:
                    self.src_queue_tree.heading(cid, text=base_t)

        if len(self.source_folders) < 2:
            return

        old_order = list(self.source_folders)
        selected_paths = {self.source_folders[i] for i in self._get_selected_source_indices()}

        if col_id == "order":
            if toggle:
                self.source_folders.reverse()
        elif col_id == "name":
            self.source_folders.sort(
                key=lambda p: self._tree_natural_sort_key(os.path.basename(p.rstrip(os.sep)) or p),
                reverse=self.src_queue_sort_reverse,
            )
        elif col_id == "path":
            self.source_folders.sort(
                key=lambda p: self._tree_natural_sort_key(p),
                reverse=self.src_queue_sort_reverse,
            )
        elif col_id == "size":
            # Keep still-calculating items anchored at the bottom while known byte sizes sort cleanly
            def _src_sz(p: str) -> int | None:
                is_l = os.path.islink(p)
                rp = os.path.abspath(p) if is_l else os.path.realpath(p)
                cached = self._src_size_cache.get(rp)
                if cached is not None:
                    return cached[0]
                if is_l or not os.path.isdir(p):
                    return get_path_size_bytes(p, is_symlink=is_l)
                return None

            known = [p for p in self.source_folders if _src_sz(p) is not None]
            unknown = [p for p in self.source_folders if _src_sz(p) is None]
            known.sort(
                key=lambda p: (
                    _src_sz(p),
                    self._tree_natural_sort_key(os.path.basename(p.rstrip(os.sep)) or p),
                ),
                reverse=self.src_queue_sort_reverse,
            )
            self.source_folders = known + unknown
        elif col_id == "contents":
            contents_map: dict[str, str] = {}
            for iid in self.src_queue_tree.get_children():
                vals = self.src_queue_tree.item(iid, "values")
                if len(vals) >= 5:
                    contents_map[vals[2]] = vals[4]

            def _contents_key(p: str):
                txt = contents_map.get(p, "")
                low = txt.lower()
                if low == "empty":
                    return (0, 0, self._tree_natural_sort_key(txt))
                nums = [int(m.replace(",", "")) for m in re.findall(r"\b(\d[\d,]*)\s+(?:folder|file)", low)]
                if nums:
                    return (1, sum(nums), self._tree_natural_sort_key(txt))
                return (2, 0, self._tree_natural_sort_key(txt))

            self.source_folders.sort(key=_contents_key, reverse=self.src_queue_sort_reverse)

        self._refresh_source_listbox()
        if selected_paths:
            sel_iids = [f"srcq_{i}" for i, p in enumerate(self.source_folders) if p in selected_paths]
            if sel_iids:
                self.src_queue_tree.selection_set(sel_iids)
                self.src_queue_tree.focus(sel_iids[0])
                self.src_queue_tree.see(sel_iids[0])
        if self.rows and self.source_folders != old_order:
            self._on_scan_option_changed()
        self._refresh_action_states()

    def move_source_up(self):
        sel = self._get_selected_source_indices()
        if len(sel) != 1 or sel[0] == 0:
            return
        idx = sel[0]
        self.source_folders[idx - 1], self.source_folders[idx] = (
            self.source_folders[idx],
            self.source_folders[idx - 1],
        )
        self._reset_source_queue_sort_indicator()
        self._refresh_source_listbox(select_idx=idx - 1)
        if self.rows:
            self._clear_preview_table()
        self._refresh_action_states()

    def move_source_down(self):
        sel = self._get_selected_source_indices()
        if len(sel) != 1 or sel[0] >= len(self.source_folders) - 1:
            return
        idx = sel[0]
        self.source_folders[idx + 1], self.source_folders[idx] = (
            self.source_folders[idx],
            self.source_folders[idx + 1],
        )
        self._reset_source_queue_sort_indicator()
        self._refresh_source_listbox(select_idx=idx + 1)
        if self.rows:
            self._clear_preview_table()
        self._refresh_action_states()

    def _compute_folder_size_and_count(self, folder_path: str, stop_check=None) -> tuple[int, int]:
        """
        Recursively sums total non-junk byte size inside `folder_path` using an iterative
        os.scandir stack (avoids following directory symlinks so cycles never occur).
        """
        total_bytes = 0
        total_files = 0
        stack = [folder_path]
        visited = 0
        while stack:
            cur_dir = stack.pop()
            if stop_check is not None and stop_check():
                break
            try:
                with os.scandir(cur_dir) as it:
                    for entry in it:
                        visited += 1
                        if visited % 256 == 0 and stop_check is not None and stop_check():
                            return total_bytes, total_files
                        name = entry.name
                        if is_ignored_junk_file(name) or is_icloud_placeholder(name):
                            continue
                        try:
                            if entry.is_dir(follow_symlinks=False):
                                stack.append(entry.path)
                            else:
                                total_bytes += entry.stat(follow_symlinks=False).st_size
                                total_files += 1
                        except OSError:
                            pass
            except OSError:
                pass
        return total_bytes, total_files

    def _refresh_source_queue_header_summary(self):
        n = len(self.source_folders)
        if not hasattr(self, "lbl_src_queue_count") or not self.lbl_src_queue_count.winfo_exists():
            return
        if n == 0:
            self.lbl_src_queue_count.config(text="(0 items)")
            return
        dir_cnt = 0
        file_cnt = 0
        known_bytes = 0
        pending = False
        for item_p in self.source_folders:
            is_link = os.path.islink(item_p)
            is_pkg = (
                (not is_link)
                and os.path.isdir(item_p)
                and self.var_protect_packages.get()
                and is_macos_package(item_p)
            )
            if os.path.isdir(item_p) and (not is_link) and (not is_pkg):
                dir_cnt += 1
            else:
                file_cnt += 1
            rp = os.path.abspath(item_p) if is_link else os.path.realpath(item_p)
            if rp in self._src_size_cache:
                known_bytes += self._src_size_cache[rp][0]
            else:
                pending = True

        parts = []
        if dir_cnt:
            parts.append(f"{dir_cnt} folder{'s' if dir_cnt != 1 else ''}")
        if file_cnt:
            parts.append(f"{file_cnt} file{'s' if file_cnt != 1 else ''}")
        count_lbl = ", ".join(parts) if parts else f"{n} item(s)"
        if pending:
            self.lbl_src_queue_count.config(
                text=f"({count_lbl} · {format_bytes(known_bytes)}+ calculating...)"
            )
        else:
            sz_lbl = "0 B" if known_bytes == 0 else format_bytes(known_bytes)
            self.lbl_src_queue_count.config(text=f"({count_lbl} · {sz_lbl})")
    def _poll_source_size_results(self):
        self._src_size_poll_scheduled = False
        if not self.winfo_exists():
            return
        with self._src_size_lock:
            done_items = list(self._src_size_results.items())
            self._src_size_results.clear()

        updated_any = False
        reschedule_reals: set[str] = set()
        for real_p, res_val in done_items:
            self._src_size_inflight.discard(real_p)
            if res_val is not None:
                self._src_size_cache[real_p] = res_val
                updated_any = True
            elif real_p in self._active_source_realpaths:
                reschedule_reals.add(real_p)

        if reschedule_reals:
            for folder_p in self.source_folders:
                rp = os.path.realpath(folder_p)
                if rp in reschedule_reals:
                    self._schedule_source_size_worker(folder_p, rp)

        if updated_any and hasattr(self, "src_queue_tree") and self.src_queue_tree.winfo_exists():
            for iid in self.src_queue_tree.get_children():
                vals = self.src_queue_tree.item(iid, "values")
                if len(vals) >= 5:
                    rp = os.path.realpath(vals[2])
                    if rp in self._src_size_cache:
                        sz_b = self._src_size_cache[rp][0]
                        self.src_queue_tree.set(iid, "size", "0 B" if sz_b == 0 else format_bytes(sz_b))
                        self.src_queue_tree.item(iid, tags=("zero_size",) if sz_b == 0 else ())

        if updated_any and self.src_queue_sort_col == "size" and not self.rows and not self.is_busy:
            self._sort_source_queue("size", toggle=False)
        self._refresh_source_queue_header_summary()
        if self._src_size_inflight:
            self._src_size_poll_scheduled = True
            self.root_window.after(60, self._poll_source_size_results)

    def _schedule_source_size_worker(self, folder_p: str, real_p: str):
        if real_p in self._src_size_inflight:
            return
        self._src_size_inflight.add(real_p)

        def _worker():
            aborted = False
            res = (0, 0)
            try:
                res = self._compute_folder_size_and_count(
                    folder_p,
                    stop_check=lambda: real_p not in self._active_source_realpaths,
                )
                if real_p not in self._active_source_realpaths:
                    aborted = True
            except Exception:
                res = (0, 0)
            with self._src_size_lock:
                self._src_size_results[real_p] = None if aborted else res

        threading.Thread(target=_worker, daemon=True).start()
        if not self._src_size_poll_scheduled:
            self._src_size_poll_scheduled = True
            self.root_window.after(50, self._poll_source_size_results)

    def _refresh_source_listbox(self, select_idx: int | None = None):
        t = self.theme
        n = len(self.source_folders)
        self._active_source_realpaths = {
            (os.path.abspath(p) if os.path.islink(p) else os.path.realpath(p))
            for p in self.source_folders
        }
        if hasattr(self, "lbl_src_count"):
            self.lbl_src_count.config(text=f"({n} queued)")
        if hasattr(self, "seg_workspace_view"):
            self.seg_workspace_view.set_option_label("sources", f"Sources ({n})")
        if hasattr(self, "lbl_sidebar_sources_summary"):
            if n == 0:
                self.lbl_sidebar_sources_summary.config(
                    text="No source folders or files queued yet",
                    fg=t["fg_muted"],
                )
            else:
                names = [os.path.basename(p.rstrip(os.sep)) or p for p in self.source_folders]
                summary = ", ".join(names[:2]) + (f" (+{n - 2} more)" if n > 2 else "")
                self.lbl_sidebar_sources_summary.config(text=summary, fg=t["fg"])

        if hasattr(self, "src_queue_tree") and self.src_queue_tree.winfo_exists():
            prev_sel_paths: set[str] = set()
            if select_idx is None:
                for iid in self.src_queue_tree.selection():
                    vals = self.src_queue_tree.item(iid, "values")
                    if len(vals) >= 3:
                        prev_sel_paths.add(vals[2])
            self.src_queue_tree.delete(*self.src_queue_tree.get_children())
            to_select: list[str] = []
            for idx, item_p in enumerate(self.source_folders):
                iid = f"srcq_{idx}"
                bname = os.path.basename(item_p.rstrip(os.sep)) or item_p
                is_link = os.path.islink(item_p)
                is_pkg = (
                    (not is_link)
                    and os.path.isdir(item_p)
                    and self.var_protect_packages.get()
                    and is_macos_package(item_p)
                )
                is_dir = os.path.isdir(item_p) and (not is_link) and (not is_pkg)

                if is_dir:
                    icon = "📁"
                    contents_str = self._quick_dir_contents_label(item_p)
                elif is_pkg:
                    icon = "📦"
                    contents_str = "macOS Package"
                elif is_link:
                    icon = "🔗"
                    contents_str = "Symlink"
                else:
                    icon = "📄"
                    contents_str = "File"

                real_p = os.path.abspath(item_p) if is_link else os.path.realpath(item_p)
                if (not is_dir) and (not is_pkg) and (real_p not in self._src_size_cache):
                    self._src_size_cache[real_p] = (
                        get_path_size_bytes(item_p, is_symlink=is_link),
                        1,
                    )

                row_tags: tuple[str, ...] = ()
                if real_p in self._src_size_cache:
                    sz_b = self._src_size_cache[real_p][0]
                    size_str = "0 B" if sz_b == 0 else format_bytes(sz_b)
                    if sz_b == 0:
                        row_tags = ("zero_size",)
                else:
                    size_str = "Calculating..."
                    self._schedule_source_size_worker(item_p, real_p)

                self.src_queue_tree.insert(
                    "",
                    "end",
                    iid=iid,
                    values=(f"{idx + 1}", f"{icon} {bname}", item_p, size_str, contents_str),
                    tags=row_tags,
                )
                if select_idx is not None and idx == select_idx:
                    to_select.append(iid)
                elif select_idx is None and item_p in prev_sel_paths:
                    to_select.append(iid)
            if to_select:
                self.src_queue_tree.selection_set(to_select)
                self.src_queue_tree.focus(to_select[0])
                self.src_queue_tree.see(to_select[0])

        self._refresh_source_queue_header_summary()

    def _build_inline_multi_picker(self, parent=None):
        """
        Builds the inline expandable Folder Tree Picker inside the Main Window Sources
        workspace so browsing & adding subfolders updates the queue directly below.
        """
        t = self.theme
        self.multi_picker_container = tk.Frame(
            parent or self.sources_workspace_frame,
            bg=t["row_bg"],
            highlightthickness=1,
            highlightbackground=t["border"],
            bd=0,
        )

        hdr = tk.Frame(self.multi_picker_container, bg=t["header_bg"], padx=12, pady=7)
        hdr.pack(fill="x")

        title_col = tk.Frame(hdr, bg=t["header_bg"])
        title_col.pack(side="left", fill="x", expand=True)

        tk.Label(
            title_col,
            text="📁 Browse & Expand Subfolders to Add to Sources (A)",
            bg=t["header_bg"],
            fg=t["fg"],
            font=self.fonts["heading"],
            anchor="w",
        ).pack(fill="x")

        self.lbl_multi_root = tk.Label(
            title_col,
            text="Root: --",
            bg=t["header_bg"],
            fg=t["grp_source_fg"],
            font=self.fonts["mono"],
            anchor="w",
        )
        self.lbl_multi_root.pack(fill="x")

        hdr_btns = tk.Frame(hdr, bg=t["header_bg"])
        hdr_btns.pack(side="right")

        self.btn_mp_up = CustomButton(
            hdr_btns,
            text="⬆ Up",
            command=self._mp_up_level,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=4,
        )
        self.btn_mp_up.pack(side="left", padx=(0, 5))
        ToolTip(self.btn_mp_up, "Navigate one folder level higher", t)

        self.btn_mp_change = CustomButton(
            hdr_btns,
            text="Change Root...",
            command=self._mp_change_root,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=9,
            pady=4,
        )
        self.btn_mp_change.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_mp_change, "Browse for a different parent directory", t)

        self.btn_mp_cancel = CustomButton(
            hdr_btns,
            text="✕ Close Tree",
            command=self._close_inline_multi_picker,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=4,
        )
        self.btn_mp_cancel.pack(side="left", padx=(0, 6))
        ToolTip(self.btn_mp_cancel, "Close the Folder Tree browser and return to normal Source Queue view (Esc)", t)

        self.btn_mp_confirm = CustomButton(
            hdr_btns,
            text="✓ Add to Queue (0)",
            command=self._confirm_inline_multi_picker,
            bg=t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["grp_source_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["grp_source_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=4,
        )
        self.btn_mp_confirm.pack(side="left")
        ToolTip(self.btn_mp_confirm, "Add checked (or highlighted) folders to the Source queue below", t)

        tk.Frame(self.multi_picker_container, bg=t["border"], height=1).pack(fill="x")

        # Controls Bar Row 1: Filter & View Options
        ctrl1 = tk.Frame(self.multi_picker_container, bg=t["subcard_bg"], padx=12, pady=7)
        ctrl1.pack(fill="x")

        tk.Label(
            ctrl1,
            text="Filter:",
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["control_bold"],
        ).pack(side="left", padx=(0, 5))

        if not hasattr(self, "var_mp_search"):
            self.var_mp_search = tk.StringVar(value="")
            self.var_mp_search.trace_add("write", lambda *_: self._mp_schedule_search_refresh())
        self.ent_mp_search = tk.Entry(
            ctrl1,
            textvariable=self.var_mp_search,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="flat",
            borderwidth=0,
            highlightthickness=1,
            highlightbackground=t["border"],
            highlightcolor=t["btn_accent_bg"],
            font=self.fonts["control"],
        )
        self.ent_mp_search.pack(side="left", fill="x", expand=True, ipady=3, padx=(0, 4))
        self._attach_placeholder(
            self.ent_mp_search,
            self.var_mp_search,
            "Filter subfolder names across tree...",
        )
        ToolTip(self.ent_mp_search, "Filter subfolder and file names across the expanded tree", t)

        btn_mp_clr = CustomButton(
            ctrl1,
            text="✕",
            command=lambda: self.var_mp_search.set(""),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=6,
            pady=2,
        )
        btn_mp_clr.pack(side="left", padx=(0, 8))
        ToolTip(btn_mp_clr, "Clear the folder tree filter", t)

        if not hasattr(self, "var_mp_show_files"):
            self.var_mp_show_files = tk.BooleanVar(value=True)
        chk_mp_files = tk.Checkbutton(
            ctrl1,
            text="Show files inside",
            variable=self.var_mp_show_files,
            command=self._mp_refresh_tree,
            bg=t["subcard_bg"],
            fg=t["fg"],
            selectcolor=t["entry_bg"],
            activebackground=t["subcard_bg"],
            activeforeground=t["fg"],
            font=self.fonts["control"],
        )
        chk_mp_files.pack(side="left", padx=(0, 8))
        ToolTip(chk_mp_files, "Show files inside folders so you can inspect, check, and add individual files too", t)

        if not hasattr(self, "var_mp_show_hidden"):
            self.var_mp_show_hidden = tk.BooleanVar(value=False)
        chk_mp_hidden = tk.Checkbutton(
            ctrl1,
            text="Hidden (.*)",
            variable=self.var_mp_show_hidden,
            command=self._mp_refresh_tree,
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            selectcolor=t["entry_bg"],
            activebackground=t["subcard_bg"],
            activeforeground=t["fg"],
            font=self.fonts["control"],
        )
        chk_mp_hidden.pack(side="left", padx=(0, 8))
        ToolTip(chk_mp_hidden, "Show hidden dotfiles and dotfolders (.*)", t)

        btn_mp_unchk = CustomButton(
            ctrl1,
            text="Uncheck All",
            command=self._mp_clear_checked,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=7,
            pady=2,
        )
        btn_mp_unchk.pack(side="right", padx=(4, 0))
        ToolTip(btn_mp_unchk, "Uncheck all checked folders in the tree", t)

        btn_mp_sel_all = CustomButton(
            ctrl1,
            text="Select All",
            command=self._mp_select_all,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=7,
            pady=2,
        )
        btn_mp_sel_all.pack(side="right", padx=(4, 0))
        ToolTip(
            btn_mp_sel_all,
            "Check all eligible folders/files in the current root (or matching filter)",
            t,
        )

        btn_mp_col = CustomButton(
            ctrl1,
            text="Collapse All",
            command=self._mp_collapse_all,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=7,
            pady=2,
        )
        btn_mp_col.pack(side="right")
        ToolTip(btn_mp_col, "Collapse all expanded folders in the tree", t)

        # Controls Bar Row 2: Guidance Hint & Picker Status
        ctrl2 = tk.Frame(self.multi_picker_container, bg=t["subcard_bg"], padx=10, pady=4)
        ctrl2.pack(fill="x")

        mod_lbl = "Cmd/Shift+Click" if platform.system() == "Darwin" else "Ctrl/Shift+Click"
        self._mp_default_hint = (
            f"▸ expand · click ✓ or Space to check folder/file · {mod_lbl} select · Dbl-click Quick Looks file"
        )
        self.lbl_mp_status = tk.Label(
            ctrl2,
            text=self._mp_default_hint,
            bg=t["subcard_bg"],
            fg=t["fg_muted"],
            font=self.fonts["caption"],
            anchor="w",
        )
        self.lbl_mp_status.pack(side="left", fill="x", expand=True)

        tk.Frame(self.multi_picker_container, bg=t["border"], height=1).pack(fill="x")

        # Tree Body
        tree_wrap = tk.Frame(self.multi_picker_container, bg=t["row_bg"])
        tree_wrap.pack(fill="both", expand=True)
        tree_wrap.grid_rowconfigure(0, weight=1)
        tree_wrap.grid_columnconfigure(0, weight=1)

        try:
            mp_style = self.tree_view.cget("style") or "Treeview"
        except Exception:
            mp_style = "Treeview"

        self.mp_tree = ttk.Treeview(
            tree_wrap,
            columns=("checked", "size", "contents", "modified"),
            show="tree headings",
            selectmode="extended",
            style=mp_style,
        )
        self.mp_col_titles = {
            "#0": "Folder / File Tree (▸ Expand to see inside)",
            "checked": "✓",
            "size": "Total Size",
            "contents": "Contents",
            "modified": "Modified",
        }
        self.mp_sort_col = None
        self.mp_sort_reverse = False
        for _mp_cid, _mp_title in self.mp_col_titles.items():
            self.mp_tree.heading(
                _mp_cid,
                text=_mp_title,
                command=lambda c=_mp_cid: self._sort_mp_tree(c),
            )

        self.mp_tree.column("#0", width=290, minwidth=180, stretch=True)
        self.mp_tree.column("checked", width=38, minwidth=34, stretch=False, anchor=tk.CENTER)
        self.mp_tree.column("size", width=108, minwidth=85, stretch=False, anchor=tk.W)
        self.mp_tree.column("contents", width=165, minwidth=115, stretch=False, anchor=tk.W)
        self.mp_tree.column("modified", width=155, minwidth=135, stretch=False, anchor=tk.W)

        zero_fg = "#FCA5A5" if self.is_dark else "#EF4444"
        self.mp_tree.tag_configure("folder", foreground=t["fg"])
        self.mp_tree.tag_configure("checked_folder", foreground=t["success_fg"])
        self.mp_tree.tag_configure("checked_file", foreground=t["success_fg"])
        self.mp_tree.tag_configure("inherited_folder", foreground=t["prev_batch_fg"])
        self.mp_tree.tag_configure("already_src", foreground=t["warn_fg"])
        self.mp_tree.tag_configure("zero_size", foreground=zero_fg)
        self.mp_tree.tag_configure("file_preview", foreground=t["fg_muted"])
        self.mp_tree.tag_configure("muted", foreground=t["fg_muted"])

        mp_vsb = AutoScrollbar(tree_wrap, orient=tk.VERTICAL, command=self.mp_tree.yview)
        mp_hsb = AutoScrollbar(tree_wrap, orient=tk.HORIZONTAL, command=self.mp_tree.xview)
        self.mp_tree.configure(yscrollcommand=mp_vsb.set, xscrollcommand=mp_hsb.set)

        self.mp_tree.grid(row=0, column=0, sticky="nsew")
        mp_vsb.grid(row=0, column=1, sticky="ns")
        mp_hsb.grid(row=1, column=0, sticky="ew")

        self.mp_tree.bind(
            "<MouseWheel>",
            lambda e: self._on_treeview_mousewheel(e, self.mp_tree),
        )
        self.mp_tree.bind("<<TreeviewOpen>>", self._on_mp_tree_open)
        self.mp_tree.bind("<<TreeviewSelect>>", lambda e: self._mp_update_confirm_button())
        self.mp_tree.bind("<Button-1>", self._on_mp_tree_click)
        self.mp_tree.bind("<Shift-Button-1>", self._on_mp_tree_shift_click)
        self.mp_tree.bind("<Double-1>", self._on_mp_tree_double_click)
        if platform.system() == "Darwin":
            self.mp_tree.bind("<Command-Button-1>", self._on_mp_tree_cmd_click)
            for btn in ("<Button-2>", "<Button-3>", "<Control-Button-1>"):
                self.mp_tree.bind(btn, self._on_mp_tree_right_click)
        else:
            self.mp_tree.bind("<Control-Button-1>", self._on_mp_tree_cmd_click)
            self.mp_tree.bind("<Button-3>", self._on_mp_tree_right_click)

    def _sync_browse_tree_toggle_buttons(self):
        t = self.theme
        if self._multi_picker_active:
            if hasattr(self, "btn_add_multi_src") and self.btn_add_multi_src.winfo_exists():
                self.btn_add_multi_src.set_text("✕ Close Tree")
                self.btn_add_multi_src.set_palette(
                    t["accent_subtle"], t["prev_batch_fg"], t["btn_hover"], t["prev_batch_fg"]
                )
            if hasattr(self, "btn_q_multi") and self.btn_q_multi.winfo_exists():
                self.btn_q_multi.set_text("✕ Close Tree")
                self.btn_q_multi.set_palette(
                    t["accent_subtle"], t["prev_batch_fg"], t["btn_hover"], t["prev_batch_fg"]
                )
        else:
            if hasattr(self, "btn_add_multi_src") and self.btn_add_multi_src.winfo_exists():
                self.btn_add_multi_src.set_text("Browse Tree")
                self.btn_add_multi_src.set_palette(t["btn_bg"], t["btn_fg"], t["btn_hover"], t["border"])
            if hasattr(self, "btn_q_multi") and self.btn_q_multi.winfo_exists():
                self.btn_q_multi.set_text("📁 Browse Tree")
                self.btn_q_multi.set_palette(t["btn_bg"], t["btn_fg"], t["btn_hover"], t["border"])

    def _invalidate_mp_size_tasks(self, clear_cache: bool = False):
        # Incrementing _mp_size_gen stops in-flight recursive folder walks on root change or close.
        with self._mp_size_lock:
            self._mp_size_gen += 1
            self._mp_size_queue.clear()
            self._mp_size_inflight.clear()
            self._mp_size_results.clear()
            if clear_cache:
                self._mp_size_cache.clear()
                self._mp_mtime_cache.clear()

    def _schedule_mp_size_worker(self, iid: str, dir_path: str):
        gen = self._mp_size_gen
        key = (iid, gen)
        with self._mp_size_lock:
            if key in self._mp_size_inflight:
                return
            self._mp_size_inflight.add(key)
            self._mp_size_queue.append((iid, dir_path, gen))
            # Cap at 2 concurrent background workers so giant folders don't starve small sibling folders.
            while self._mp_size_active_workers < 2 and self._mp_size_queue:
                self._mp_size_active_workers += 1
                threading.Thread(target=self._mp_size_worker_loop, daemon=True).start()

        if not self._mp_size_poll_scheduled:
            self._mp_size_poll_scheduled = True
            self.root_window.after(50, self._poll_mp_size_results)

    def _mp_size_worker_loop(self):
        try:
            while True:
                with self._mp_size_lock:
                    if not self._mp_size_queue:
                        break
                    iid, dir_path, gen = self._mp_size_queue.pop(0)
                    if gen != self._mp_size_gen or not self._multi_picker_active:
                        continue
                aborted = False
                res = (0, 0)
                try:
                    res = self._compute_folder_size_and_count(
                        dir_path,
                        stop_check=lambda g=gen: (g != self._mp_size_gen) or (not self._multi_picker_active),
                    )
                    if gen != self._mp_size_gen or not self._multi_picker_active:
                        aborted = True
                except Exception:
                    res = (0, 0)
                with self._mp_size_lock:
                    self._mp_size_results.append((iid, dir_path, gen, None if aborted else res))
        finally:
            with self._mp_size_lock:
                self._mp_size_active_workers = max(0, self._mp_size_active_workers - 1)

    def _poll_mp_size_results(self):
        self._mp_size_poll_scheduled = False
        if not self.winfo_exists():
            return
        with self._mp_size_lock:
            done_items = list(self._mp_size_results)
            self._mp_size_results.clear()
            cur_gen = self._mp_size_gen
            still_busy = bool(self._mp_size_queue) or self._mp_size_active_workers > 0

        any_size_applied = False
        if self._multi_picker_active and hasattr(self, "mp_tree") and self.mp_tree.winfo_exists():
            for iid, dir_path, gen, res_val in done_items:
                if gen != cur_gen or res_val is None:
                    continue
                real_p = os.path.realpath(dir_path)
                self._mp_size_cache[real_p] = res_val
                if self.mp_tree.exists(iid):
                    tot_b = res_val[0]
                    size_str = "0 B" if tot_b == 0 else format_bytes(tot_b)
                    self.mp_tree.set(iid, "size", size_str)
                    _, tag = self._mp_get_check_glyph(dir_path, True)
                    if tot_b == 0 and tag == "folder":
                        tag = "zero_size"
                    self.mp_tree.item(iid, tags=(tag,))
                    any_size_applied = True
            if any_size_applied and self.mp_sort_col == "size":
                self._mp_apply_sort_inplace("")

        if self._multi_picker_active and (still_busy or self._mp_size_results):
            self._mp_size_poll_scheduled = True
            self.root_window.after(60, self._poll_mp_size_results)

    def browse_pick_multiple_subfolders(self):
        """
        Opens the inline expandable Tree View inside the Main Window Sources workspace
        so the user can inspect subfolders/files and add them straight to the queue below.
        """
        if self._multi_picker_active:
            self._close_inline_multi_picker()
            return
        if self._multi_picker_root and os.path.isdir(self._multi_picker_root):
            self._open_inline_multi_picker(self._multi_picker_root)
            return
        init_dir = None
        if self.source_folders:
            cand = os.path.dirname(self.source_folders[-1].rstrip(os.sep))
            if cand and os.path.isdir(cand):
                init_dir = cand
        ToolTip.hide_active()
        self.root_window.update_idletasks()
        parent_dir = filedialog.askdirectory(
            title="Select Parent Directory to Browse & Expand",
            initialdir=init_dir,
            parent=self.root_window,
        )
        if not parent_dir:
            return
        self._open_inline_multi_picker(parent_dir)

    def _open_inline_multi_picker(self, parent_dir: str):
        self._invalidate_mp_size_tasks(clear_cache=True)
        self._multi_picker_root = os.path.abspath(parent_dir)
        self._multi_picker_checked.clear()
        self._multi_picker_anchor_iid = None
        if hasattr(self, "var_mp_search"):
            self.var_mp_search.set("")

        if getattr(self, "multi_picker_container", None) is None or not self.multi_picker_container.winfo_exists():
            self._build_inline_multi_picker(self.sources_paned)

        self.lbl_multi_root.config(text=f"Root: {self._multi_picker_root}")
        self.lbl_mp_status.config(text=self._mp_default_hint, fg=self.theme["fg_muted"])

        self.var_workspace_view.set("sources")
        self._sync_workspace_view()
        self._multi_picker_active = True
        self._sync_browse_tree_toggle_buttons()
        self._hide_tree_tooltip()

        pane_ids = {str(p) for p in self.sources_paned.panes()}
        if str(self.multi_picker_container) not in pane_ids:
            self.sources_paned.add(
                self.multi_picker_container,
                before=self.src_queue_container,
                minsize=190,
                stretch="always",
            )
            self.sources_paned.update_idletasks()
            total_h = self.sources_paned.winfo_height()
            if total_h > 400:
                try:
                    self.sources_paned.sash_place(0, 0, max(200, int(total_h * 0.56)))
                except Exception:
                    pass

        self._refresh_source_empty_hint()
        self._mp_refresh_tree()
        self._refresh_action_states()
        self.mp_tree.focus_set()

    def _close_inline_multi_picker(self):
        if not self._multi_picker_active:
            return
        self._multi_picker_active = False
        self._invalidate_mp_size_tasks(clear_cache=False)
        self._sync_browse_tree_toggle_buttons()
        if self._mp_search_after_id:
            try:
                self.root_window.after_cancel(self._mp_search_after_id)
            except Exception:
                pass
            self._mp_search_after_id = None
        mp_box = getattr(self, "multi_picker_container", None)
        if mp_box is not None:
            try:
                self.sources_paned.forget(mp_box)
            except Exception:
                pass
            try:
                if mp_box.winfo_exists():
                    mp_box.destroy()
            except Exception:
                pass
            self.multi_picker_container = None
        if hasattr(self, "mp_tree"):
            self._tree_scroll_acc.pop(self.mp_tree, None)
        self._multi_picker_iid_to_path.clear()
        self._multi_picker_path_to_iid.clear()
        self._multi_picker_anchor_iid = None
        self.sources_paned.update_idletasks()
        self._refresh_source_empty_hint()
        self._refresh_action_states()
        self._refresh_retry_button_state()

    def _mp_up_level(self):
        if not self._multi_picker_root:
            return
        parent = os.path.dirname(self._multi_picker_root.rstrip(os.sep))
        if not parent:
            parent = os.sep
        if parent != self._multi_picker_root and os.path.isdir(parent):
            self._invalidate_mp_size_tasks(clear_cache=True)
            self._multi_picker_root = parent
            self.lbl_multi_root.config(text=f"Root: {self._multi_picker_root}")
            self._mp_refresh_tree()

    def _mp_change_root(self):
        ToolTip.hide_active()
        self.root_window.update_idletasks()
        new_dir = filedialog.askdirectory(
            title="Select Parent Directory",
            initialdir=self._multi_picker_root or None,
            parent=self.root_window,
        )
        if new_dir and os.path.isdir(new_dir):
            self._invalidate_mp_size_tasks(clear_cache=True)
            self._multi_picker_root = os.path.abspath(new_dir)
            self.lbl_multi_root.config(text=f"Root: {self._multi_picker_root}")
            self._mp_refresh_tree()

    def _mp_schedule_search_refresh(self):
        if not self._multi_picker_active:
            return
        if self._mp_search_after_id:
            try:
                self.root_window.after_cancel(self._mp_search_after_id)
            except Exception:
                pass
        self._mp_search_after_id = self.root_window.after(140, self._mp_refresh_tree)

    def _mp_clear_checked(self):
        self._multi_picker_checked.clear()
        self.lbl_mp_status.config(text=self._mp_default_hint, fg=self.theme["fg_muted"])
        self._mp_refresh_all_row_glyphs()
        self._mp_update_confirm_button()

    def _mp_select_all(self):
        if not self._multi_picker_active or not hasattr(self, "mp_tree") or not self.mp_tree.winfo_exists():
            return
        q = self.var_mp_search.get().strip().lower()
        targets: list[tuple[str, bool]] = []

        def collect(parent_iid: str):
            for ch in self.mp_tree.get_children(parent_iid):
                if ch.startswith(("mp_dummy_", "mp_empty_", "mp_nomatch_", "mp_cap_", "mp_err_")):
                    continue
                path, is_dir = self._multi_picker_iid_to_path.get(ch, ("", False))
                if not path:
                    continue
                cov = self._mp_is_covered_by_existing_sources(path)
                if cov:
                    if cov == "Contains existing Source" and self.mp_tree.item(ch, "open"):
                        collect(ch)
                    continue
                if q:
                    bname = os.path.basename(path.rstrip(os.sep)).lower()
                    if q in bname:
                        targets.append((path, is_dir))
                        continue
                    if is_dir and self.mp_tree.item(ch, "open"):
                        collect(ch)
                else:
                    targets.append((path, is_dir))

        collect("")

        added_cnt = 0
        for path, is_dir in targets:
            if path not in self._multi_picker_checked and not self._mp_is_blocked_by_checked_ancestor(path):
                self._mp_toggle_item_check(path, is_dir, force_state=True)
                if path in self._multi_picker_checked:
                    added_cnt += 1

        self._mp_refresh_all_row_glyphs()
        self._mp_update_confirm_button()
        if hasattr(self, "lbl_mp_status") and self.lbl_mp_status.winfo_exists():
            if added_cnt > 0:
                self.lbl_mp_status.config(
                    text=f"✓ Checked {len(self._multi_picker_checked)} item(s) — click '✓ Add Checked' to queue.",
                    fg=self.theme["success_fg"],
                )
            elif not self._multi_picker_checked:
                self.lbl_mp_status.config(
                    text="ℹ No eligible items to select (items already in Sources are skipped).",
                    fg=self.theme["fg_muted"],
                )

    def _mp_collapse_all(self):
        for iid in list(self._multi_picker_iid_to_path.keys()):
            if self.mp_tree.exists(iid):
                self.mp_tree.item(iid, open=False)

    @staticmethod
    def _mp_prefix(real_p: str) -> str:
        return real_p if real_p.endswith(os.sep) else real_p + os.sep

    def _mp_is_covered_by_existing_sources(self, path: str) -> str | None:
        try:
            cand_real = os.path.abspath(path) if os.path.islink(path) else os.path.realpath(path)
        except OSError:
            cand_real = os.path.abspath(path)
        cand_pref = self._mp_prefix(cand_real)
        cand_is_pkg = self.var_protect_packages.get() and is_macos_package(path)
        cand_is_dir = os.path.isdir(path) and (not os.path.islink(path)) and (not cand_is_pkg)
        for existing in self.source_folders:
            try:
                ex_real = os.path.abspath(existing) if os.path.islink(existing) else os.path.realpath(existing)
            except OSError:
                ex_real = os.path.abspath(existing)
            if cand_real == ex_real:
                return "Already in Sources"
            ex_is_pkg = self.var_protect_packages.get() and is_macos_package(existing)
            ex_is_dir = os.path.isdir(existing) and (not os.path.islink(existing)) and (not ex_is_pkg)
            ex_pref = self._mp_prefix(ex_real)
            if ex_is_dir and cand_real.startswith(ex_pref):
                return "Inside existing Source"
            if cand_is_dir and ex_real.startswith(cand_pref):
                return "Contains existing Source"
        return None

    def _mp_is_blocked_by_checked_ancestor(self, path: str) -> str | None:
        try:
            cand_real = os.path.abspath(path) if os.path.islink(path) else os.path.realpath(path)
        except OSError:
            cand_real = os.path.abspath(path)
        for chk in self._multi_picker_checked:
            if not os.path.isdir(chk) or os.path.islink(chk):
                continue
            try:
                chk_real = os.path.realpath(chk)
            except OSError:
                chk_real = os.path.abspath(chk)
            if cand_real != chk_real and cand_real.startswith(self._mp_prefix(chk_real)):
                return chk
        return None

    def _mp_get_check_glyph(self, path: str, is_dir: bool) -> tuple[str, str]:
        cov = self._mp_is_covered_by_existing_sources(path)
        if cov:
            return "✓", "already_src"
        if path in self._multi_picker_checked:
            return "☑", ("checked_folder" if is_dir else "checked_file")
        if self._mp_is_blocked_by_checked_ancestor(path):
            return "↳", "inherited_folder"
        return "☐", ("folder" if is_dir else "file_preview")

    def _mp_scan_dir_summary(self, dir_path: str, show_hidden: bool, show_files: bool) -> tuple[str, bool, str]:
        """Single-level scandir summary returning (contents_label, has_expandable_children, modified_str)."""
        dir_cnt = 0
        file_cnt = 0
        try:
            with os.scandir(dir_path) as it:
                for entry in it:
                    name = entry.name
                    if is_ignored_junk_file(name):
                        continue
                    if not show_hidden and name.startswith("."):
                        continue
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            dir_cnt += 1
                        else:
                            file_cnt += 1
                    except OSError:
                        pass
        except OSError:
            return "(Unreadable)", False, "--"

        parts = []
        if dir_cnt:
            parts.append(f"{dir_cnt:,} folder{'s' if dir_cnt != 1 else ''}")
        if file_cnt:
            parts.append(f"{file_cnt:,} file{'s' if file_cnt != 1 else ''}")
        contents = ", ".join(parts) if parts else "Empty"
        is_pkg = self.var_protect_packages.get() and is_macos_package(dir_path)
        has_children = (not is_pkg) and (dir_cnt > 0 or (show_files and file_cnt > 0))
        try:
            mod_str = format_timestamp_str(os.lstat(dir_path).st_mtime)
        except OSError:
            mod_str = "--"
        return contents, has_children, mod_str

    def _mp_insert_folder_node(
        self,
        parent_iid: str,
        dir_path: str,
        display_name: str,
        open_now: bool = False,
        add_dummy_if_expandable: bool = True,
    ) -> str:
        self._multi_picker_seq += 1
        iid = f"mp_dir_{self._multi_picker_seq}"
        show_hidden = self.var_mp_show_hidden.get()
        show_files = self.var_mp_show_files.get()
        contents, has_children, mod_str = self._mp_scan_dir_summary(dir_path, show_hidden, show_files)

        cov = self._mp_is_covered_by_existing_sources(dir_path)
        glyph, tag = self._mp_get_check_glyph(dir_path, True)
        if cov:
            contents = f"[{cov}] {contents}"

        real_p = os.path.realpath(dir_path)
        cached_sz = self._src_size_cache.get(real_p) or self._mp_size_cache.get(real_p)
        if contents == "(Unreadable)":
            size_str = "--"
        elif cached_sz is not None:
            tot_b = cached_sz[0]
            size_str = "0 B" if tot_b == 0 else format_bytes(tot_b)
            if tot_b == 0 and tag == "folder":
                tag = "zero_size"
        else:
            size_str = "Calculating..."

        is_pkg = self.var_protect_packages.get() and is_macos_package(dir_path)
        icon = "📦" if is_pkg else "📁"

        self._multi_picker_iid_to_path[iid] = (dir_path, True)
        self._multi_picker_path_to_iid[dir_path] = iid
        self.mp_tree.insert(
            parent_iid,
            "end",
            iid=iid,
            text=f"{icon} {display_name}",
            values=(glyph, size_str, contents, mod_str),
            tags=(tag,),
            open=open_now,
        )
        if cached_sz is None and contents != "(Unreadable)":
            self._schedule_mp_size_worker(iid, dir_path)
        if add_dummy_if_expandable and has_children:
            self._multi_picker_seq += 1
            self.mp_tree.insert(iid, "end", iid=f"mp_dummy_{self._multi_picker_seq}", text="Loading...")
        return iid

    def _mp_insert_file_node(self, parent_iid: str, file_path: str, display_name: str):
        self._multi_picker_seq += 1
        iid = f"mp_file_{self._multi_picker_seq}"
        f_sz = None
        try:
            st = os.lstat(file_path)
            f_sz = st.st_size
            sz_str = "0 B" if f_sz == 0 else format_bytes(f_sz)
            mod_str = format_timestamp_str(st.st_mtime)
        except OSError:
            sz_str = "--"
            mod_str = "--"
        is_link = os.path.islink(file_path)
        icon = "🔗" if is_link else "📄"
        glyph, file_tag = self._mp_get_check_glyph(file_path, False)
        if f_sz == 0 and file_tag == "file_preview":
            file_tag = "zero_size"
        self._multi_picker_iid_to_path[iid] = (file_path, False)
        self._multi_picker_path_to_iid[file_path] = iid
        self.mp_tree.insert(
            parent_iid,
            "end",
            iid=iid,
            text=f"{icon} {display_name}",
            values=(glyph, sz_str, "Symlink" if is_link else "File", mod_str),
            tags=(file_tag,),
        )

    def _mp_populate_children(self, parent_iid: str, dir_path: str):
        show_hidden = self.var_mp_show_hidden.get()
        show_files = self.var_mp_show_files.get()
        subdirs: list[tuple[str, str]] = []
        files: list[tuple[str, str]] = []
        try:
            with os.scandir(dir_path) as it:
                for entry in it:
                    name = entry.name
                    if is_ignored_junk_file(name):
                        continue
                    if not show_hidden and name.startswith("."):
                        continue
                    full_p = os.path.abspath(entry.path)
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            subdirs.append((name, full_p))
                        elif show_files:
                            files.append((name, full_p))
                    except OSError:
                        pass
        except OSError as e:
            self._multi_picker_seq += 1
            self.mp_tree.insert(
                parent_iid,
                "end",
                iid=f"mp_err_{self._multi_picker_seq}",
                text=f"⚠ Unreadable ({e.strerror or e})",
                values=("—", "", "", ""),
                tags=("muted",),
            )
            return

        subdirs.sort(key=lambda x: self._tree_natural_sort_key(x[0]))
        files.sort(key=lambda x: self._tree_natural_sort_key(x[0]))

        for dname, dpath in subdirs:
            self._mp_insert_folder_node(parent_iid, dpath, dname, open_now=False, add_dummy_if_expandable=True)

        if show_files and files:
            max_preview = 250
            for fname, fpath in files[:max_preview]:
                self._mp_insert_file_node(parent_iid, fpath, fname)
            if len(files) > max_preview:
                self._multi_picker_seq += 1
                self.mp_tree.insert(
                    parent_iid,
                    "end",
                    iid=f"mp_cap_{self._multi_picker_seq}",
                    text=f"… +{len(files) - max_preview:,} more file(s) (preview capped at {max_preview})",
                    values=("—", "", "", ""),
                    tags=("muted",),
                )

    def _mp_refresh_tree(self):
        if not self._multi_picker_active or not self._multi_picker_root:
            return
        self._invalidate_mp_size_tasks(clear_cache=False)
        self.mp_tree.delete(*self.mp_tree.get_children())
        self._multi_picker_iid_to_path.clear()
        self._multi_picker_path_to_iid.clear()

        root_dir = self._multi_picker_root
        q = self.var_mp_search.get().strip().lower()
        show_hidden = self.var_mp_show_hidden.get()
        show_files = self.var_mp_show_files.get()

        if not q:
            self._mp_populate_children("", root_dir)
            if not self.mp_tree.get_children(""):
                self._multi_picker_seq += 1
                self.mp_tree.insert(
                    "",
                    "end",
                    iid=f"mp_empty_{self._multi_picker_seq}",
                    text="(No visible subfolders or files inside this directory)",
                    values=("—", "", "", ""),
                    tags=("muted",),
                )
            elif self.mp_sort_col:
                self._mp_apply_sort_inplace("")
            self._mp_update_confirm_button()
            return

        # Search mode: bounded walk (max 2,500 dirs / depth 6) keeping ancestor chain open
        matched_dirs: set[str] = set()
        matched_files: dict[str, list[tuple[str, str]]] = {}
        dirs_scanned = 0
        max_dirs = 2500
        max_depth = 6
        root_depth = root_dir.rstrip(os.sep).count(os.sep)

        for dp, dirnames, filenames in os.walk(root_dir, topdown=True, followlinks=False):
            dirs_scanned += 1
            cur_depth = dp.rstrip(os.sep).count(os.sep) - root_depth
            kept_d = []
            for dn in sorted(dirnames):
                if is_ignored_junk_file(dn) or (not show_hidden and dn.startswith(".")):
                    continue
                full_d = os.path.abspath(os.path.join(dp, dn))
                if q in dn.lower():
                    matched_dirs.add(full_d)
                if self.var_protect_packages.get() and is_macos_package(full_d):
                    continue
                if cur_depth < max_depth and dirs_scanned < max_dirs:
                    kept_d.append(dn)
            dirnames[:] = kept_d

            if show_files:
                for fn in sorted(filenames):
                    if is_ignored_junk_file(fn) or (not show_hidden and fn.startswith(".")):
                        continue
                    if q in fn.lower():
                        matched_files.setdefault(os.path.abspath(dp), []).append(
                            (fn, os.path.abspath(os.path.join(dp, fn)))
                        )
            if dirs_scanned >= max_dirs:
                break

        # Build visible ancestor nodes connecting matched items back to root_dir
        visible_folders: set[str] = set()
        for m_p in list(matched_dirs) + list(matched_files.keys()):
            cur = m_p
            while cur and cur != root_dir and cur.startswith(self._mp_prefix(root_dir)):
                visible_folders.add(cur)
                cur = os.path.dirname(cur)

        children_map: dict[str, list[str]] = {}
        for vf in visible_folders:
            par = os.path.dirname(vf)
            children_map.setdefault(par, []).append(vf)

        def insert_filtered_branch(parent_iid: str, folder_path: str):
            sub_paths = sorted(
                children_map.get(folder_path, []),
                key=lambda p: self._tree_natural_sort_key(os.path.basename(p)),
            )
            for sp in sub_paths:
                has_matched_kids = bool(children_map.get(sp) or matched_files.get(sp))
                sp_iid = self._mp_insert_folder_node(
                    parent_iid,
                    sp,
                    os.path.basename(sp),
                    open_now=has_matched_kids,
                    add_dummy_if_expandable=(not has_matched_kids),
                )
                if has_matched_kids:
                    insert_filtered_branch(sp_iid, sp)
            for fn, fp in matched_files.get(folder_path, [])[:100]:
                self._mp_insert_file_node(parent_iid, fp, fn)

        insert_filtered_branch("", root_dir)
        if not self.mp_tree.get_children(""):
            self._multi_picker_seq += 1
            self.mp_tree.insert(
                "",
                "end",
                iid=f"mp_nomatch_{self._multi_picker_seq}",
                text=f"(No folders matching '{q}')",
                values=("—", "", "", ""),
                tags=("muted",),
            )
        elif self.mp_sort_col:
            self._mp_apply_sort_inplace("")
        self._mp_update_confirm_button()

    def _mp_contents_sort_key(self, txt: str):
        clean = re.sub(r"^\[[^\]]+\]\s*", "", txt or "").strip()
        low = clean.lower()
        if low == "empty":
            return (0, 0, self._tree_natural_sort_key(clean))
        nums = [int(m.replace(",", "")) for m in re.findall(r"\b(\d[\d,]*)\s+(?:folder|file)", low)]
        if nums:
            return (1, sum(nums), self._tree_natural_sort_key(clean))
        if low in ("(unreadable)", ""):
            return (3, 0, self._tree_natural_sort_key(clean))
        return (2, 0, self._tree_natural_sort_key(clean))

    def _mp_sort_iid_list(self, iids: list[str]) -> list[str]:
        col = self.mp_sort_col
        if not col or len(iids) <= 1:
            return iids
        rev = self.mp_sort_reverse
        specials = [i for i in iids if i.startswith(("mp_dummy_", "mp_empty_", "mp_nomatch_", "mp_cap_", "mp_err_"))]
        regular = [i for i in iids if i not in specials]

        if col == "#0":
            # Keep directories grouped above files in both ascending and descending natural order
            dirs = [i for i in regular if self._multi_picker_iid_to_path.get(i, ("", False))[1]]
            files = [i for i in regular if not self._multi_picker_iid_to_path.get(i, ("", False))[1]]

            def _name_key(iid: str):
                p, _ = self._multi_picker_iid_to_path.get(iid, ("", False))
                return self._tree_natural_sort_key(os.path.basename(p.rstrip(os.sep)) or p)

            dirs.sort(key=_name_key, reverse=rev)
            files.sort(key=_name_key, reverse=rev)
            return dirs + files + specials

        if col == "checked":
            rank_map = {"☑": 0, "↳": 1, "☐": 2, "✓": 3}

            def _chk_key(iid: str):
                vals = self.mp_tree.item(iid, "values")
                glyph = vals[0] if vals else ""
                p, is_d = self._multi_picker_iid_to_path.get(iid, ("", False))
                return (
                    rank_map.get(glyph, 4),
                    0 if is_d else 1,
                    self._tree_natural_sort_key(os.path.basename(p.rstrip(os.sep)) or p),
                )

            regular.sort(key=_chk_key, reverse=rev)
            return regular + specials

        if col == "size":
            # Place uncalculated or unreadable entries at the bottom regardless of sort direction
            known: list[tuple[int, str]] = []
            unknown: list[str] = []
            for iid in regular:
                p, is_d = self._multi_picker_iid_to_path.get(iid, ("", False))
                if not p:
                    unknown.append(iid)
                    continue
                if is_d:
                    rp = os.path.realpath(p)
                    cached = self._src_size_cache.get(rp) or self._mp_size_cache.get(rp)
                    if cached is not None:
                        known.append((cached[0], iid))
                    else:
                        unknown.append(iid)
                else:
                    try:
                        known.append((os.lstat(p).st_size, iid))
                    except OSError:
                        unknown.append(iid)
            known.sort(
                key=lambda item: (
                    item[0],
                    self._tree_natural_sort_key(
                        os.path.basename(self._multi_picker_iid_to_path[item[1]][0].rstrip(os.sep))
                    ),
                ),
                reverse=rev,
            )
            return [iid for _, iid in known] + unknown + specials

        if col == "contents":
            def _cnt_key(iid: str):
                vals = self.mp_tree.item(iid, "values")
                txt = vals[2] if len(vals) >= 3 else ""
                return self._mp_contents_sort_key(txt)

            regular.sort(key=_cnt_key, reverse=rev)
            return regular + specials

        if col == "modified":
            known_m: list[tuple[float, str]] = []
            unknown_m: list[str] = []
            for iid in regular:
                p, _ = self._multi_picker_iid_to_path.get(iid, ("", False))
                if not p:
                    unknown_m.append(iid)
                    continue
                mt = self._mp_mtime_cache.get(p)
                if mt is None:
                    try:
                        mt = os.lstat(p).st_mtime
                        self._mp_mtime_cache[p] = mt
                    except OSError:
                        mt = None
                if mt is not None:
                    known_m.append((mt, iid))
                else:
                    unknown_m.append(iid)
            known_m.sort(
                key=lambda item: (
                    item[0],
                    self._tree_natural_sort_key(
                        os.path.basename(self._multi_picker_iid_to_path[item[1]][0].rstrip(os.sep))
                    ),
                ),
                reverse=rev,
            )
            return [iid for _, iid in known_m] + unknown_m + specials

        return iids

    def _mp_apply_sort_inplace(self, parent_iid: str = ""):
        # Reorder children via tree.move() so open subtrees and background size-worker IIDs stay intact
        if not self.mp_sort_col or not hasattr(self, "mp_tree") or not self.mp_tree.winfo_exists():
            return
        children = list(self.mp_tree.get_children(parent_iid))
        if not children or (len(children) == 1 and children[0].startswith("mp_dummy_")):
            return
        ordered = self._mp_sort_iid_list(children)
        for idx, ch_iid in enumerate(ordered):
            self.mp_tree.move(ch_iid, parent_iid, idx)
            if self.mp_tree.item(ch_iid, "open"):
                self._mp_apply_sort_inplace(ch_iid)

    def _sort_mp_tree(self, col_id: str):
        if self.is_busy or not self._multi_picker_active or not hasattr(self, "mp_tree") or not self.mp_tree.winfo_exists():
            return
        if self.mp_sort_col == col_id:
            self.mp_sort_reverse = not self.mp_sort_reverse
        else:
            self.mp_sort_col = col_id
            # Default descending for Size and Modified so largest/newest appear first
            self.mp_sort_reverse = col_id in ("size", "modified")

        for cid, base_t in self.mp_col_titles.items():
            if cid == self.mp_sort_col:
                arrow = " ▼" if self.mp_sort_reverse else " ▲"
                self.mp_tree.heading(cid, text=f"{base_t}{arrow}")
            else:
                self.mp_tree.heading(cid, text=base_t)

        self._mp_apply_sort_inplace("")

    def _on_mp_tree_open(self, event=None):
        iid = self.mp_tree.focus()
        if not iid or not self.mp_tree.exists(iid):
            return
        children = self.mp_tree.get_children(iid)
        if children and children[0].startswith("mp_dummy_"):
            for ch in children:
                self.mp_tree.delete(ch)
            path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
            if is_dir and path:
                self._mp_populate_children(iid, path)
        if self.mp_sort_col:
            self._mp_apply_sort_inplace(iid)

    def _mp_toggle_item_check(self, path: str, is_dir: bool, force_state: bool | None = None):
        t = self.theme
        cov = self._mp_is_covered_by_existing_sources(path)
        if cov:
            self.lbl_mp_status.config(
                text=f"⚠ '{os.path.basename(path)}' cannot be added ({cov}).",
                fg=t["warn_fg"],
            )
            return

        currently_checked = path in self._multi_picker_checked
        target_state = (not currently_checked) if force_state is None else force_state

        if not target_state:
            self._multi_picker_checked.discard(path)
            self.lbl_mp_status.config(text=self._mp_default_hint, fg=t["fg_muted"])
        else:
            anc = self._mp_is_blocked_by_checked_ancestor(path)
            if anc:
                self.lbl_mp_status.config(
                    text=f"ℹ Already included inside checked parent '{os.path.basename(anc)}'.",
                    fg=t["prev_batch_fg"],
                )
                return
            removed_desc: list[str] = []
            if is_dir and not os.path.islink(path):
                parent_real = os.path.realpath(path)
                path_pref = self._mp_prefix(parent_real)
                for p in self._multi_picker_checked:
                    p_clean = p.rstrip(os.sep)
                    if os.path.islink(p_clean):
                        p_key = os.path.join(os.path.realpath(os.path.dirname(p_clean)), os.path.basename(p_clean))
                    else:
                        p_key = os.path.realpath(p_clean)
                    if p_key != parent_real and p_key.startswith(path_pref):
                        removed_desc.append(p)
                for rd in removed_desc:
                    self._multi_picker_checked.discard(rd)
            self._multi_picker_checked.add(path)
            if removed_desc:
                self.lbl_mp_status.config(
                    text=f"✓ Checked '{os.path.basename(path)}' (absorbed {len(removed_desc)} nested check(s)).",
                    fg=t["success_fg"],
                )
            else:
                self.lbl_mp_status.config(text=self._mp_default_hint, fg=t["fg_muted"])

        self._mp_refresh_all_row_glyphs()
        self._mp_update_confirm_button()

    def _mp_refresh_all_row_glyphs(self):
        for iid, (path, is_dir) in list(self._multi_picker_iid_to_path.items()):
            if not path or not self.mp_tree.exists(iid):
                continue
            glyph, tag = self._mp_get_check_glyph(path, is_dir)
            if is_dir and tag == "folder":
                real_p = os.path.realpath(path)
                cached_sz = self._src_size_cache.get(real_p) or self._mp_size_cache.get(real_p)
                if cached_sz is not None and cached_sz[0] == 0:
                    tag = "zero_size"
            elif (not is_dir) and tag == "file_preview":
                try:
                    if os.lstat(path).st_size == 0:
                        tag = "zero_size"
                except OSError:
                    pass
            vals = list(self.mp_tree.item(iid, "values"))
            if vals:
                vals[0] = glyph
                self.mp_tree.item(iid, values=vals, tags=(tag,))

    def _mp_collect_effective_targets(self) -> tuple[list[str], bool]:
        """Returns (paths_to_add, used_checked_boxes)."""
        if self._multi_picker_checked:
            return sorted(self._multi_picker_checked, key=self._tree_natural_sort_key), True
        # If no checkboxes are ticked, allow confirming highlighted folders/files (Cmd+Click / Shift+Click)
        raw_sel: list[tuple[str, bool]] = []
        for iid in self.mp_tree.selection():
            path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
            if path and not self._mp_is_covered_by_existing_sources(path):
                raw_sel.append((path, is_dir))
        if not raw_sel:
            return [], False
        raw_sel.sort(
            key=lambda item: len(os.path.abspath(item[0]) if os.path.islink(item[0]) else os.path.realpath(item[0]))
        )
        selected_dir_prefixes: list[str] = []
        filtered: list[str] = []
        seen_reals: set[str] = set()
        for p, is_d in raw_sel:
            rp = os.path.abspath(p) if os.path.islink(p) else os.path.realpath(p)
            if rp in seen_reals:
                continue
            if any(rp.startswith(pref) for pref in selected_dir_prefixes):
                continue
            seen_reals.add(rp)
            filtered.append(p)
            if is_d and not (self.var_protect_packages.get() and is_macos_package(p)):
                selected_dir_prefixes.append(self._mp_prefix(rp))
        return sorted(filtered, key=self._tree_natural_sort_key), False

    def _mp_update_confirm_button(self):
        if (
            not self._multi_picker_active
            or not hasattr(self, "btn_mp_confirm")
            or not self.btn_mp_confirm.winfo_exists()
        ):
            return
        targets, used_checks = self._mp_collect_effective_targets()
        n = len(targets)
        if n == 0:
            self.btn_mp_confirm.set_text("✓ Add to Queue (0)")
            self.btn_mp_confirm.set_state("disabled")
        elif used_checks:
            self.btn_mp_confirm.set_text(f"✓ Add Checked ({n})")
            self.btn_mp_confirm.set_state("normal")
        else:
            self.btn_mp_confirm.set_text(f"✓ Add Highlighted ({n})")
            self.btn_mp_confirm.set_state("normal")

    def _mp_visible_iids(self) -> list[str]:
        visible: list[str] = []

        def walk(parent_iid: str):
            for ch in self.mp_tree.get_children(parent_iid):
                if ch.startswith(("mp_dummy_", "mp_empty_", "mp_nomatch_", "mp_cap_", "mp_err_")):
                    continue
                visible.append(ch)
                if self.mp_tree.item(ch, "open"):
                    walk(ch)

        walk("")
        return visible

    def _on_mp_tree_click(self, event):
        region = self.mp_tree.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.mp_tree.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        iid = self.mp_tree.identify_row(event.y)
        if not iid:
            self.mp_tree.selection_remove(self.mp_tree.selection())
            self._mp_update_confirm_button()
            return "break"
        col = self.mp_tree.identify_column(event.x)
        if col == "#1":
            path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
            if path:
                self._mp_toggle_item_check(path, is_dir)
            return "break"
        self._multi_picker_anchor_iid = iid
        self.root_window.after(1, self._mp_update_confirm_button)

    def _on_mp_tree_cmd_click(self, event):
        """Native Cmd+Click (macOS) / Ctrl+Click (Win/Linux) multi-select toggle inside inline picker."""
        region = self.mp_tree.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.mp_tree.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        iid = self.mp_tree.identify_row(event.y)
        if not iid:
            return "break"
        col = self.mp_tree.identify_column(event.x)
        if col == "#1":
            path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
            if path:
                self._mp_toggle_item_check(path, is_dir)
            return "break"
        self.mp_tree.selection_toggle((iid,))
        self.mp_tree.focus(iid)
        self._multi_picker_anchor_iid = iid
        self._mp_update_confirm_button()
        return "break"

    def _on_mp_tree_shift_click(self, event):
        region = self.mp_tree.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.mp_tree.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        iid = self.mp_tree.identify_row(event.y)
        if not iid:
            return "break"
        visible = self._mp_visible_iids()
        anchor = self._multi_picker_anchor_iid
        if anchor in visible and iid in visible:
            i1, i2 = visible.index(anchor), visible.index(iid)
            self.mp_tree.selection_set(visible[min(i1, i2): max(i1, i2) + 1])
        else:
            self.mp_tree.selection_set((iid,))
            self._multi_picker_anchor_iid = iid
        self.mp_tree.focus(iid)
        self._mp_update_confirm_button()
        return "break"

    def _on_mp_tree_double_click(self, event):
        iid = self.mp_tree.identify_row(event.y)
        if not iid:
            return
        if self.mp_tree.identify_column(event.x) == "#1":
            return "break"
        path, is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))
        if not path:
            return
        if not is_dir:
            open_quick_look(path)
            return "break"

    def _on_mp_tree_right_click(self, event):
        iid = self.mp_tree.identify_row(event.y)
        if not iid:
            return
        if iid not in self.mp_tree.selection():
            self.mp_tree.selection_set((iid,))
        self.mp_tree.focus(iid)
        sel = self.mp_tree.selection() or (iid,)
        sel_items = [
            self._multi_picker_iid_to_path[s]
            for s in sel
            if self._multi_picker_iid_to_path.get(s, ("", False))[0]
        ]
        first_path, first_is_dir = self._multi_picker_iid_to_path.get(iid, ("", False))

        menu = self._create_popup_menu()
        if sel_items:
            menu.add_command(
                label=f"☑ Check Selected ({len(sel_items)})",
                command=lambda: [self._mp_toggle_item_check(p, d, force_state=True) for p, d in sel_items],
            )
            menu.add_command(
                label=f"☐ Uncheck Selected ({len(sel_items)})",
                command=lambda: [self._mp_toggle_item_check(p, d, force_state=False) for p, d in sel_items],
            )
            menu.add_separator()
        if first_path:
            if not first_is_dir or (self.var_protect_packages.get() and is_macos_package(first_path)):
                menu.add_command(
                    label="👁 Quick Look",
                    command=lambda p=first_path: open_quick_look(p),
                )
            menu.add_command(
                label="📂 Reveal in Finder",
                command=lambda p=first_path: open_in_system_file_manager(p, reveal_item=True),
            )
        menu.tk_popup(event.x_root, event.y_root)

    def _confirm_inline_multi_picker(self):
        targets, _ = self._mp_collect_effective_targets()
        if not targets:
            return
        root_used = self._multi_picker_root
        added_paths: list[str] = []
        for p in targets:
            if self._add_source_path(p):
                added_paths.append(p)
        self._multi_picker_checked.clear()
        if added_paths:
            self.append_log(f"Added {len(added_paths)} Source item(s) from {root_used}")
            self._maybe_auto_switch_match_folders(added_paths, via_multi=True)
            self.lbl_mp_status.config(
                text=f"✓ Added {len(added_paths)} item(s) to Queue below. Add more or click ✕ Close Tree.",
                fg=self.theme["success_fg"],
            )
        self._mp_refresh_all_row_glyphs()
        self._mp_update_confirm_button()

    def remove_selected_sources(self):
        if self.is_busy:
            return
        selected_indices = self._get_selected_source_indices()
        if not selected_indices:
            return
        for idx in reversed(selected_indices):
            removed_p = self.source_folders[idx]
            self._src_size_cache.pop(os.path.realpath(removed_p), None)
            del self.source_folders[idx]
        if not self.source_folders:
            self._user_explicit_structure_mode = False
            self._reset_source_queue_sort_indicator()
        self._refresh_source_listbox()
        self._refresh_source_empty_hint()
        if self.rows:
            self._clear_preview_table()
        self.refresh_swap_button_state()
        self._refresh_dest_info()
        self._update_empty_state()
        self._refresh_action_states()

    def clear_sources(self):
        self.source_folders.clear()
        self._src_size_cache.clear()
        self._user_explicit_structure_mode = False
        self.prev_scan_snapshot.clear()
        self._reset_source_queue_sort_indicator()
        self._refresh_source_listbox()
        self._refresh_source_empty_hint()
        if self.rows:
            self._clear_preview_table()
        self.refresh_swap_button_state()
        self._refresh_dest_info()
        self._update_empty_state()
        self._refresh_action_states()

    def clear_all_sources_and_dest(self):
        """Completely clears all queued Sources, Destination, inline picker, and preview results."""
        if self.is_busy:
            return
        if self._multi_picker_active:
            self._close_inline_multi_picker()
        self._multi_picker_root = ""
        self._multi_picker_checked.clear()
        self.clear_sources()
        self.dest_folder.set("")
        # Cancel the debounced probe triggered by dest_folder.set("") so status updates synchronously.
        if getattr(self, "_dest_probe_after_id", None):
            try:
                self.root_window.after_cancel(self._dest_probe_after_id)
            except Exception:
                pass
            self._dest_probe_after_id = None
        self.var_table_search.set("")
        self.var_table_filter.set("all")
        self._clear_preview_table()
        self._set_workspace_view("sources")
        self._refresh_dest_info()
        self._update_empty_state()
        self._refresh_action_states()
        self.status_label.config(text="Cleared all Sources and Destination.", fg=self.theme["fg_muted"])
        self.append_log("Cleared all selected Sources, Destination, and preview results.")

    def _on_dest_changed(self):
        # Clear stale scan preview & snapshot whenever Destination changes so Merge cannot use old paths.
        if hasattr(self, "prev_scan_snapshot"):
            self.prev_scan_snapshot.clear()
        if hasattr(self, "rows") and self.rows:
            self._clear_preview_table()
        if hasattr(self, "btn_swap"):
            self.refresh_swap_button_state()
        # Debounce filesystem/volume probing so rapid typing into Destination stays lag-free
        if hasattr(self, "root_window") and hasattr(self, "lbl_dest_status"):
            if getattr(self, "_dest_probe_after_id", None):
                try:
                    self.root_window.after_cancel(self._dest_probe_after_id)
                except Exception:
                    pass
            self._dest_probe_after_id = self.root_window.after(220, self._refresh_dest_info)
        if hasattr(self, "empty_state_frame"):
            self._update_empty_state()
        if hasattr(self, "btn_scan"):
            self._refresh_action_states()

    def browse_destination(self):
        ToolTip.hide_active()
        self.root_window.update_idletasks()
        folder = filedialog.askdirectory(title="Select Destination Folder (Folder B)", parent=self.root_window)
        if folder:
            self.dest_folder.set(folder)
            self.cache_mgr.record_recent_path("dest", folder)
            self.append_log(f"Set Destination folder: {folder}")
            self.refresh_swap_button_state()

    def refresh_swap_button_state(self):
        # Strictly allow reversing ONLY when 1 Source folder (not a file/symlink) is present
        can_swap = (
            not self.is_busy
            and len(self.source_folders) == 1
            and os.path.isdir(self.source_folders[0])
            and not os.path.islink(self.source_folders[0])
            and not (self.var_protect_packages.get() and is_macos_package(self.source_folders[0]))
            and bool(self.dest_folder.get().strip())
        )
        if can_swap:
            self.btn_swap.set_state("normal")
        else:
            self.btn_swap.set_state("disabled")

    def _refresh_retry_button_state(self):
        has_failed = any(r.get("failed") for r in getattr(self, "rows", []))
        if not self.is_busy and has_failed:
            self.btn_retry_failed.set_state("normal")
        else:
            self.btn_retry_failed.set_state("disabled")

    def swap_single_source_and_dest(self):
        if (
            len(self.source_folders) != 1
            or not os.path.isdir(self.source_folders[0])
            or os.path.islink(self.source_folders[0])
            or (self.var_protect_packages.get() and is_macos_package(self.source_folders[0]))
        ):
            return
        old_src = self.source_folders[0]
        old_dst = os.path.expanduser(self.dest_folder.get().strip())
        if not old_dst:
            return
        self.source_folders[0] = old_dst
        self._refresh_source_listbox(select_idx=0)
        self.dest_folder.set(old_src)
        self._refresh_source_empty_hint()
        self._refresh_dest_info()
        self._update_empty_state()
        if self.rows:
            self._clear_preview_table()
        self._refresh_action_states()
        self.append_log(f"Swapped A <-> B: Source='{old_dst}' -> Destination='{old_src}' (re-scan required)")

    # --- Path Safety Validation ---
    def _validate_paths(self) -> str | None:
        if not self.source_folders:
            return "Please add at least one Source folder (Folder A)."
        dest_raw = self.dest_folder.get().strip()
        if not dest_raw:
            return "Please select a Destination folder (Folder B)."
        dest = os.path.expanduser(dest_raw)

        if os.path.lexists(dest) and not os.path.isdir(dest):
            return f"Destination path exists and is a file/symlink, not a folder:\n{dest}"
        dest_anc = get_existing_ancestor(dest)
        if not dest_anc or not os.path.isdir(dest_anc):
            return f"Destination parent path is not a valid folder:\n{dest}"

        for src in self.source_folders:
            if not os.path.lexists(src):
                return f"Source item does not exist:\n{src}"

        dest_real_raw = os.path.realpath(dest)
        dest_cs = is_path_case_sensitive(dest_real_raw)
        for src in self.source_folders:
            is_link_s = os.path.islink(src)
            src_real_raw = os.path.abspath(src) if is_link_s else os.path.realpath(src)
            # Respect volume case-sensitivity + NFC so APFS case-mismatched paths cannot self-merge
            pair_cs = dest_cs and is_path_case_sensitive(src_real_raw)
            dest_real = normalize_collision_key(dest_real_raw, pair_cs)
            dest_pref = dest_real if dest_real.endswith(os.sep) else dest_real + os.sep
            src_real = normalize_collision_key(src_real_raw, pair_cs)
            src_pref = src_real if src_real.endswith(os.sep) else src_real + os.sep
            src_is_dir = os.path.isdir(src) and not is_link_s
            if src_real == dest_real:
                return f"Source and Destination cannot be the same folder:\n{src}"
            if src_is_dir and dest_real.startswith(src_pref):
                return f"Destination cannot be inside a Source folder:\nSource: {src}\nDest: {dest}"
            if src_real.startswith(dest_pref):
                return f"Source cannot be inside the Destination folder:\nSource: {src}\nDest: {dest}"
        return None

    # --- Preview Table Filtering, Sorting, Pagination & Telemetry ---
    def _clear_rendered_table_widgets(self):
        for child in self.table_frame.winfo_children():
            child.destroy()
        for r in self.rows:
            r["chk_var"] = None
            r["chk"] = None
            r["lbl_src"] = None
            r["lbl_rel"] = None
            r["lbl_action"] = None
            r["lbl_dest"] = None
            r["lbl_reason"] = None
            r["lbl_status"] = None
        self.rendered_rows.clear()

    def _get_scan_signature(self) -> tuple:
        """Captures all settings that alter Scan & Preview output so stale plans are detected."""
        return (
            tuple(self.source_folders),
            self.dest_folder.get().strip(),
            self.op_mode.get(),
            self.var_structure_mode.get(),
            self.var_include_empty_dirs.get(),
            self.var_protect_packages.get(),
            self.var_symlink_policy.get(),
            self.var_rename_older.get(),
            self.var_conflict_suffix.get(),
            self.var_check_identical.get(),
            self.var_global_dedup.get(),
            self.var_global_dedup_above.get(),
            self.var_global_dedup_levels.get(),
            self.var_strict_media_meta.get(),
            self.var_verify_engine.get(),
            self.var_quick_prehash.get(),
            self.var_use_hash_cache.get(),
            self.var_skip_hidden.get(),
            self.var_skip_partial_dl.get(),
            self.var_skip_office_temp.get(),
            self.var_auto_sanitize_names.get(),
            self.var_exclude_patterns.get().strip(),
        )

    def _bind_scan_option_traces(self):
        scan_vars = [
            self.op_mode,
            self.var_structure_mode,
            self.var_include_empty_dirs,
            self.var_protect_packages,
            self.var_symlink_policy,
            self.var_rename_older,
            self.var_conflict_suffix,
            self.var_check_identical,
            self.var_global_dedup,
            self.var_global_dedup_above,
            self.var_global_dedup_levels,
            self.var_strict_media_meta,
            self.var_verify_engine,
            self.var_quick_prehash,
            self.var_use_hash_cache,
            self.var_skip_hidden,
            self.var_skip_partial_dl,
            self.var_skip_office_temp,
            self.var_auto_sanitize_names,
            self.var_exclude_patterns,
        ]
        for v in scan_vars:
            v.trace_add("write", lambda *_: self._on_scan_option_changed())

        badge_vars = [
            self.var_keep_empty_src_root,
            self.var_verify_cross_vol,
            self.var_hardlink_mode,
            self.var_cache_enabled,
            self.var_trash_uncached,
        ]
        for bv in badge_vars:
            bv.trace_add("write", lambda *_: self._update_sidebar_tab_badges())

    def _on_scan_option_changed(self):
        self._update_sidebar_tab_badges()
        if getattr(self, "is_busy", False):
            return
        if hasattr(self, "chk_include_empty_dirs"):
            self._sync_mode_suboptions()
        if not getattr(self, "rows", None) or self.last_scan_signature is None:
            return
        is_now_stale = self._get_scan_signature() != self.last_scan_signature
        if is_now_stale != self.scan_stale:
            self.scan_stale = is_now_stale
            if is_now_stale:
                if hasattr(self, "stale_banner") and hasattr(self, "kpi_card"):
                    self.stale_banner.pack(fill="x", pady=(0, 6), before=self.kpi_card)
                self.status_label.config(
                    text="⚠ Scan settings changed — click 'Scan & Preview' to refresh plan before merging.",
                    fg=self.theme["warn_fg"],
                )
            else:
                if hasattr(self, "stale_banner"):
                    self.stale_banner.pack_forget()
                self.status_label.config(
                    text="Settings match current scan preview.",
                    fg=self.theme["fg"],
                )
            self._refresh_action_states()

    def _update_sidebar_tab_badges(self):
        if not hasattr(self, "seg_sidebar_tabs"):
            return
        filter_notes = []
        if self.var_skip_hidden.get():
            filter_notes.append("Skip hidden dotfiles")
        if self.var_exclude_patterns.get().strip():
            filter_notes.append(f"Exclusions: {self.var_exclude_patterns.get().strip()}")
        if not self.var_auto_sanitize_names.get():
            filter_notes.append("FAT/exFAT/NTFS/SMB auto-sanitize OFF")
        if self.var_verify_engine.get() == "fast":
            filter_notes.append("Fast SHA-256 only (openrsync OFF)")
        if not self.var_skip_partial_dl.get():
            filter_notes.append("Partial-download guard OFF")
        if not self.var_skip_office_temp.get():
            filter_notes.append("Office lock guard OFF")
        if not self.var_use_hash_cache.get():
            filter_notes.append("Persistent Hash DB OFF")

        f_lbl = f"Filters & Speed •{len(filter_notes)}" if filter_notes else "Filters & Speed"
        self.seg_sidebar_tabs.set_option_label("filters", f_lbl)

        warn_notes = []
        info_notes = []
        if not self.var_cache_enabled.get():
            warn_notes.append("Undo Cache paused")
        if self.op_mode.get() == "move" and not self.var_verify_cross_vol.get():
            warn_notes.append("Cross-volume SHA-256 delete guard OFF")
        if not self.var_trash_uncached.get():
            warn_notes.append("OS Trash fallback OFF")
        if self.op_mode.get() == "copy" and self.var_hardlink_mode.get():
            info_notes.append("Hardlink copy ON")
        if self.op_mode.get() == "move" and self.var_keep_empty_src_root.get():
            info_notes.append("Keep empty Source root after Move ON")
        if (
            self.var_structure_mode.get() != "flatten"
            and not self.var_include_empty_dirs.get()
        ):
            info_notes.append("Include empty subfolders OFF")

        if warn_notes:
            c_lbl = "Cache & Safety ⚠"
        elif info_notes:
            c_lbl = "Cache & Safety •"
        else:
            c_lbl = "Cache & Safety"
        self.seg_sidebar_tabs.set_option_label("cache", c_lbl)

        if hasattr(self, "_sidebar_tab_tips"):
            self._sidebar_tab_tips["filters"].text = (
                "Filters & Speed active:\n  • " + "\n  • ".join(filter_notes)
                if filter_notes
                else "Filters & Speed: Exclusion globs, hidden/partial guards, verification engine & Hash DB"
            )
            self._sidebar_tab_tips["cache"].text = (
                "Cache & Safety:\n  • " + "\n  • ".join(warn_notes + info_notes)
                if (warn_notes or info_notes)
                else "Cache & Safety: Cross-volume Move check, APFS clones/hardlinks & FIFO Undo Cache"
            )

    def _refresh_dest_info(self):
        self._dest_probe_after_id = None
        self._refresh_global_scope_label()
        if not hasattr(self, "lbl_dest_status"):
            return
        t = self.theme
        dest = self.dest_folder.get().strip()

        def _reset_free_if_empty():
            if not self.rows:
                self.lbl_disk_telemetry.config(
                    text="Payload: 0.0 MB  |  Dedup Saved: 0.0 MB  |  Dest Free: --",
                    fg=t["prev_batch_fg"],
                )

        if not dest:
            self.lbl_dest_status.config(text="No destination folder selected", fg=t["fg_muted"])
            _reset_free_if_empty()
            return

        dest_exp = os.path.expanduser(dest)
        if os.path.lexists(dest_exp) and not os.path.isdir(dest_exp):
            self.lbl_dest_status.config(
                text="✖ Destination path is a file/symlink, not a folder",
                fg=t["error_fg"],
            )
            _reset_free_if_empty()
            return

        dest_real_raw = os.path.realpath(dest_exp)
        dest_cs = is_path_case_sensitive(dest_real_raw)
        for src in self.source_folders:
            is_link_s = os.path.islink(src)
            src_real_raw = os.path.abspath(src) if is_link_s else os.path.realpath(src)
            pair_cs = dest_cs and is_path_case_sensitive(src_real_raw)
            dest_real = normalize_collision_key(dest_real_raw, pair_cs)
            dest_pref = dest_real if dest_real.endswith(os.sep) else dest_real + os.sep
            src_real = normalize_collision_key(src_real_raw, pair_cs)
            src_pref = src_real if src_real.endswith(os.sep) else src_real + os.sep
            src_is_dir = os.path.isdir(src) and not is_link_s
            if src_real == dest_real or (src_is_dir and dest_real.startswith(src_pref)) or src_real.startswith(dest_pref):
                self.lbl_dest_status.config(
                    text="✖ Overlaps a Source item (cannot merge into self)",
                    fg=t["error_fg"],
                )
                _reset_free_if_empty()
                return

        anc = get_existing_ancestor(dest_exp)
        if not anc or not os.path.isdir(anc):
            self.lbl_dest_status.config(text="✖ Parent directory does not exist", fg=t["error_fg"])
            _reset_free_if_empty()
            return

        writable = os.access(anc, os.W_OK | os.X_OK)
        if not writable:
            self.lbl_dest_status.config(text="✖ Read-only destination (no write permission)", fg=t["error_fg"])
            _reset_free_if_empty()
            return

        free_b = None
        try:
            free_b = shutil.disk_usage(anc).free
            free_str = format_bytes(free_b)
        except OSError:
            free_str = "--"

        low_free = free_b is not None and free_b < 50 * 1024 * 1024
        fs_type = (get_volume_fs_type(anc) or "Volume").upper()
        case_lbl = "Case-Sensitive" if is_path_case_sensitive(anc) else "Case-Insensitive"
        if os.path.isdir(dest_exp):
            self.lbl_dest_status.config(
                text=(
                    f"⚠ {fs_type} · {case_lbl} · {free_str} free (Very Low Space)"
                    if low_free
                    else f"✓ {fs_type} · {case_lbl} · {free_str} free"
                ),
                fg=t["warn_fg"] if low_free else t["success_fg"],
            )
            # Re-evaluate Match Folders when Destination is chosen after Sources are queued
            self._maybe_auto_switch_match_folders()
        else:
            self.lbl_dest_status.config(
                text=f"ℹ New folder will be created ({fs_type} · {free_str} free)",
                fg=t["warn_fg"] if low_free else t["prev_batch_fg"],
            )
        if not self.rows:
            self.lbl_disk_telemetry.config(
                text=f"Payload: 0.0 MB  |  Dedup Saved: 0.0 MB  |  Dest Free: {free_str}",
                fg=t["prev_batch_fg"],
            )

    def _refresh_action_states(self):
        """
        Aligns button enabled states and primary blue CTA emphasis with current app state
        so users never hit dead clicks before scanning and always see one clear next step.
        Uses cached cache/hash-DB flags so checkbox/search changes stay strictly O(1).
        """
        if not hasattr(self, "btn_scan") or self.is_busy:
            return
        t = self.theme
        in_preview = self.var_workspace_view.get() == "preview"
        has_rows = bool(self.rows)
        has_pending = any(not r.get("merged") for r in self.rows)
        has_checked_pending = any(r.get("checked") and not r.get("merged") for r in self.rows)
        has_sources = bool(self.source_folders)
        src_sel = self._get_selected_source_indices()
        has_src_sel = bool(src_sel)
        can_src_up = len(src_sel) == 1 and src_sel[0] > 0
        can_src_down = len(src_sel) == 1 and src_sel[0] < (len(self.source_folders) - 1)
        dest_p = self.dest_folder.get().strip()
        can_open_dest = bool(dest_p and os.path.lexists(os.path.expanduser(dest_p)))
        preset_val = self.var_selected_preset.get()
        can_del_preset = (not preset_val.startswith("(")) and (preset_val in self.cache_mgr.get_presets())

        self.seg_workspace_view.set_state("normal")
        self.btn_scan.set_state("normal")
        if hasattr(self, "btn_clear_all"):
            has_any_to_clear = has_sources or bool(dest_p) or has_rows or (
                sum(len(v) for v in self.last_scan_skipped_details.values()) > 0
            )
            self.btn_clear_all.set_state("normal" if has_any_to_clear else "disabled")
        self.seg_view_mode.set_state("normal" if in_preview else "disabled")
        self.seg_table_filter.set_state("normal" if in_preview else "disabled")
        self.ent_table_search.config(state="normal" if in_preview else "disabled")
        self._sync_placeholders()

        if not in_preview:
            self.btn_expand_all.set_state("disabled")
            self.btn_collapse_all.set_state("disabled")
            self.btn_prev_page.set_state("disabled")
            self.btn_next_page.set_state("disabled")
        elif self.var_view_mode.get() == "tree":
            self.btn_expand_all.set_state("normal")
            self.btn_collapse_all.set_state("normal")
            self.btn_prev_page.set_state("disabled")
            self.btn_next_page.set_state("disabled")
        else:
            total_pages = max(1, (len(self.filtered_rows) + ROWS_PER_PAGE - 1) // ROWS_PER_PAGE)
            self.btn_expand_all.set_state("disabled")
            self.btn_collapse_all.set_state("disabled")
            self.btn_prev_page.set_state("normal" if self.current_page > 0 else "disabled")
            self.btn_next_page.set_state("normal" if self.current_page < total_pages - 1 else "disabled")

        self.btn_sel_all.set_state("normal" if (in_preview and has_rows) else "disabled")
        self.btn_desel_all.set_state("normal" if (in_preview and has_rows) else "disabled")
        self.btn_bulk_override.set_state("normal" if (in_preview and has_rows) else "disabled")
        self.btn_export.set_state("normal" if has_rows else "disabled")
        if hasattr(self, "export_format_menu"):
            self.export_format_menu.set_state("normal" if has_rows else "disabled")
        self.btn_merge_all.set_state("normal" if has_pending else "disabled")
        self.btn_merge_selected.set_state("normal" if has_checked_pending else "disabled")
        self.btn_open_dest.set_state("normal" if can_open_dest else "disabled")
        self.btn_del_preset.set_state("normal" if can_del_preset else "disabled")
        self.btn_clr_src.set_state("normal" if has_sources else "disabled")
        if hasattr(self, "btn_q_clr_src"):
            self.btn_q_clr_src.set_state("normal" if has_sources else "disabled")
        self.btn_rem_src.set_state("normal" if has_src_sel else "disabled")
        self.btn_src_up.set_state("normal" if can_src_up else "disabled")
        self.btn_src_down.set_state("normal" if can_src_down else "disabled")
        self.btn_undo.set_state("normal" if bool(self.cache_mgr.history) else "disabled")
        self.btn_clear_cache.set_state("normal" if getattr(self, "_cached_undo_usage_bytes", 0) > 0 else "disabled")
        self.btn_clear_hash_cache.set_state("normal" if getattr(self, "_cached_hash_db_has_entries", False) else "disabled")
        self.btn_download_log.set_state("normal" if bool(self.full_log_lines) else "disabled")
        if hasattr(self, "btn_clear_search"):
            self.btn_clear_search.set_state("normal" if (in_preview and bool(self.var_table_search.get())) else "disabled")
        if getattr(self, "_multi_picker_active", False):
            self._mp_refresh_all_row_glyphs()
            self._mp_update_confirm_button()

        # Keep single primary-accent focus: Scan & Preview before scanning (or when stale),
        # shifting primary emphasis to Merge All once a valid pending preview is loaded.
        if self.scan_stale:
            self.btn_scan.set_text("↻ Re-Scan Needed")
            self.btn_scan.set_palette(t["grp_source_bg"], "#FFFFFF", t["grp_source_hover"], t["warn_fg"])
            self.btn_merge_all.set_palette(t["btn_bg"], t["btn_fg"], t["btn_hover"], t["border"])
        elif has_pending:
            self.btn_scan.set_text("↻ Re-Scan")
            self.btn_scan.set_palette(t["btn_bg"], t["btn_fg"], t["btn_hover"], t["border"])
            self.btn_merge_all.set_palette(t["grp_source_bg"], "#FFFFFF", t["grp_source_hover"], t["grp_source_bg"])
        else:
            self.btn_scan.set_text("Scan & Preview")
            self.btn_scan.set_palette(t["grp_source_bg"], "#FFFFFF", t["grp_source_hover"], t["grp_source_bg"])
            self.btn_merge_all.set_palette(t["btn_bg"], t["btn_fg"], t["btn_hover"], t["border"])

    def _on_copy_method_changed(self):
        if getattr(self, "rows", None):
            self._recalculate_summary_counts()

    def _clear_preview_table(self):
        self._clear_rendered_table_widgets()
        if hasattr(self, "tree_view"):
            try:
                self.tree_view.delete(*self.tree_view.get_children())
            except Exception:
                pass
        self.tree_item_to_row.clear()
        self.tree_row_to_iid.clear()
        self.tree_folder_meta.clear()
        self.uid_to_row.clear()
        self.tree_expanded_nodes.clear()
        self.last_tree_clicked_uid = None
        self.rows.clear()
        self.filtered_rows.clear()
        self.current_page = 0
        self.last_clicked_row_uid = None
        self.scan_verify_cache.clear()
        self.last_scan_signature = None
        self.scan_stale = False
        if hasattr(self, "stale_banner"):
            self.stale_banner.pack_forget()
        self.selected_row_uid = None
        self.last_scan_skipped_details = {
            "icloud": [],
            "symlinks": [],
            "broken_aliases": [],
            "excluded": [],
            "partial": [],
            "office_temp": [],
            "locked": [],
            "compat": [],
        }
        self._refresh_skipped_badge()
        self._base_summary_text = "Files: 0  |  Unique: 0  |  (2): 0  |  Same: 0"
        self.lbl_summary_counts.config(text=self._base_summary_text)
        self.lbl_disk_telemetry.config(
            text="Payload: 0.0 MB  |  Dedup Saved: 0.0 MB  |  Dest Free: --",
            fg=self.theme["prev_batch_fg"],
        )
        if hasattr(self, "lbl_tree_summary"):
            self.lbl_tree_summary.config(text="")
        self.lbl_page_info.config(
            text="Tree View: 0 matching item(s)"
            if self.var_view_mode.get() == "tree"
            else "Page 1 / 1  (0 matching)"
        )
        if hasattr(self, "lbl_filter_match_count"):
            self.lbl_filter_match_count.config(text="")
            self.lbl_filter_match_count.pack_forget()
        if hasattr(self, "seg_table_filter"):
            for opt_val, opt_lbl in [
                ("all", "All"),
                ("unique", "Unique"),
                ("conflict_rename", "(2) Conflicts"),
                ("identical", "100% Same"),
                ("global_dup", "Global"),
                ("override", "Overrides"),
                ("errors", "Issues"),
            ]:
                self.seg_table_filter.set_option_label(opt_val, opt_lbl)
                self.seg_table_filter.set_option_fg(opt_val, None, None)
        self._refresh_retry_button_state()
        self._sync_table_column_widths()
        self.update_scroll_region()
        self._update_empty_state()
        self._refresh_action_states()

    def _row_matches_filter(self, item: dict) -> bool:
        flt = self.var_table_filter.get()
        if flt == "override":
            if not item.get("override_action"):
                return False
        elif flt == "errors":
            if not (item.get("preflight_error") or item.get("failed")):
                return False
        elif flt == "identical":
            if item.get("plan_kind") not in ("identical", "global_dup"):
                return False
        elif flt == "conflict_rename":
            if item.get("plan_kind") not in ("conflict_rename", "conflict_skip"):
                return False
        elif flt != "all":
            if item.get("plan_kind") != flt:
                return False

        query = self.var_table_search.get().strip().lower()
        if query:
            hay = (
                f"{item.get('rel_path', '')} {item.get('src_root', '')} "
                f"{item.get('planned_dst_display', '')} "
                f"{item.get('plan_label', '')} {item.get('reason', '')}"
            ).lower()
            if query not in hay:
                return False
        return True

    def _on_filter_or_search_changed(self):
        self.current_page = 0
        if hasattr(self, "btn_clear_search"):
            self.btn_clear_search.set_state(
                "normal" if (bool(self.var_table_search.get()) and not self.is_busy) else "disabled"
            )
        self._apply_table_filter()

    def _sort_rows_in_place(self):
        sort_key = self.sort_col
        if not sort_key or not self.rows:
            return

        def key_fn(r: dict):
            if sort_key == "checked":
                return 1 if r.get("checked") else 0
            if sort_key == "source":
                return self._tree_natural_sort_key(os.path.basename(r["src_root"].rstrip(os.sep)))
            if sort_key == "rel_path":
                return self._tree_natural_sort_key(r.get("rel_path", ""))
            if sort_key == "size":
                return r.get("size_bytes", 0)
            if sort_key == "action":
                return r.get("plan_label", "").lower()
            if sort_key == "dest_path":
                return self._tree_natural_sort_key(r.get("planned_dst_display", ""))
            if sort_key == "reason":
                return r.get("reason", "").lower()
            if sort_key == "status":
                return r.get("status_text", "Ready").lower()
            return 0

        self.rows.sort(key=key_fn, reverse=self.sort_reverse)

    def _toggle_sort(self, sort_key: str):
        if self.is_busy:
            return
        if self.sort_col == sort_key:
            self.sort_reverse = not self.sort_reverse
        else:
            self.sort_col = sort_key
            self.sort_reverse = sort_key in ("size", "checked")  # Default descending for size/checked so largest/checked surface first

        # Update header arrow indicators across both Flat Table and Folder Tree headers
        for _, _, sk in self.header_defs:
            if not sk:
                continue
            base_title = next(t_lbl for t_lbl, _, k in self.header_defs if k == sk)
            if sk == self.sort_col:
                arrow = " ▼" if self.sort_reverse else " ▲"
                self.header_labels[sk].config(text=f"{base_title}{arrow}")
            else:
                self.header_labels[sk].config(text=base_title)

        if hasattr(self, "tree_view"):
            for col_id, sk_tree in self.tree_col_sort_map.items():
                base_t = self.tree_col_titles[col_id]
                is_match = (sk_tree == self.sort_col) or (
                    col_id == "#0" and self.sort_col in ("rel_path", "source")
                )
                if is_match:
                    arrow = " ▼" if self.sort_reverse else " ▲"
                    self.tree_view.heading(col_id, text=f"{base_t}{arrow}")
                else:
                    self.tree_view.heading(col_id, text=base_t)

        if not self.rows:
            return
        self._sort_rows_in_place()
        self.current_page = 0
        self._apply_table_filter()

    def prev_page(self):
        if self.current_page > 0:
            self.current_page -= 1
            self._render_current_page()

    def next_page(self):
        total_pages = max(1, (len(self.filtered_rows) + ROWS_PER_PAGE - 1) // ROWS_PER_PAGE)
        if self.current_page < total_pages - 1:
            self.current_page += 1
            self._render_current_page()

    def _apply_table_filter(self):
        if not self.rows:
            self.filtered_rows = []
            if hasattr(self, "lbl_filter_match_count"):
                self.lbl_filter_match_count.config(text="")
                self.lbl_filter_match_count.pack_forget()
            if self.var_view_mode.get() == "tree":
                self._render_tree_view()
            else:
                self._render_current_page()
            return
        self.filtered_rows = [r for r in self.rows if self._row_matches_filter(r)]
        if hasattr(self, "lbl_filter_match_count"):
            tot_n = len(self.rows)
            flt_n = len(self.filtered_rows)
            self.lbl_filter_match_count.config(
                text=f"{tot_n:,} item(s)" if flt_n == tot_n else f"{flt_n:,} of {tot_n:,} shown"
            )
            if self.lbl_filter_match_count.winfo_manager() != "pack":
                self.lbl_filter_match_count.pack(side="right", padx=(8, 0))
        if self.var_view_mode.get() == "tree":
            self._render_tree_view()
            return
        total_pages = max(1, (len(self.filtered_rows) + ROWS_PER_PAGE - 1) // ROWS_PER_PAGE)
        if self.current_page >= total_pages:
            self.current_page = total_pages - 1
        self._render_current_page()

    def _refresh_checked_telemetry(self):
        """Updates live Checked file count & checked byte size in the top summary bar."""
        checked_cnt = 0
        checked_bytes = 0
        for r in self.rows:
            if r.get("checked") and not r.get("merged"):
                checked_cnt += 1
                checked_bytes += r.get("size_bytes", 0)
        base = getattr(self, "_base_summary_text", "Files: 0  |  Unique: 0  |  (2): 0  |  Same: 0")
        self.lbl_summary_counts.config(
            text=f"{base}  |  Checked: {checked_cnt:,} ({format_bytes(checked_bytes)})"
        )
        self._refresh_action_states()

    def _select_table_row(self, uid: int | None):
        """Highlights a single row for keyboard Space toggling and right-click context actions."""
        t = self.theme
        self.selected_row_uid = uid
        for r in self.rendered_rows:
            base_bg = r.get("base_bg", t["row_bg"])
            bg_col = t.get("row_select_bg", t["header_bg"]) if (uid is not None and r["uid"] == uid) else base_bg
            for w in r.get("row_widgets", []):
                if w and w.winfo_exists():
                    w.config(bg=bg_col)
            chk = r.get("chk")
            if chk and chk.winfo_exists():
                chk.config(bg=bg_col, activebackground=bg_col)

    def _copy_text_to_clipboard(self, text: str, desc: str = "Text"):
        if not text:
            return
        try:
            self.root_window.clipboard_clear()
            self.root_window.clipboard_append(text)
            self.root_window.update()
        except Exception:
            pass
        if platform.system() == "Darwin":
            try:
                p = subprocess.Popen(["/usr/bin/pbcopy"], stdin=subprocess.PIPE)
                p.communicate(text.encode("utf-8"))
            except Exception:
                pass
        self.status_label.config(text=f"Copied {desc}: {text}", fg=self.theme["prev_batch_fg"])

    def _on_row_checkbox_click(self, row: dict):
        row["checked"] = bool(row["chk_var"].get()) if row.get("chk_var") else False
        self.last_clicked_row_uid = row["uid"]
        self._refresh_checked_telemetry()

    def _on_row_checkbox_shift_click(self, event, row: dict):
        """Supports Shift-click range selection across filtered rows cleanly."""
        if self.is_busy:
            return "break"
        target_state = not bool(row.get("checked"))
        start_uid = self.last_clicked_row_uid
        end_uid = row["uid"]

        uid_to_idx = {r["uid"]: i for i, r in enumerate(self.filtered_rows)}
        if start_uid in uid_to_idx and end_uid in uid_to_idx:
            i1, i2 = uid_to_idx[start_uid], uid_to_idx[end_uid]
            lo, hi = min(i1, i2), max(i1, i2)
            for idx in range(lo, hi + 1):
                r = self.filtered_rows[idx]
                if r.get("selectable", True):
                    r["checked"] = target_state
                    if r.get("chk_var"):
                        r["chk_var"].set(target_state)
        else:
            row["checked"] = target_state
            if row.get("chk_var"):
                row["chk_var"].set(target_state)

        self.last_clicked_row_uid = end_uid
        self._refresh_checked_telemetry()
        return "break"

    def _get_action_fg_color(self, item: dict) -> str:
        t = self.theme
        if item.get("preflight_error"):
            return t["error_fg"]
        if item.get("override_action"):
            return t["override_fg"]
        kind = item["plan_kind"]
        if kind == "unique":
            return t["success_fg"]
        if kind in ("identical", "global_dup"):
            return t["prev_batch_fg"]
        return t["warn_fg"]

    def _render_current_page(self):
        """
        Paginated virtual-style renderer: builds Tkinter widgets ONLY for the current
        page slice (up to ROWS_PER_PAGE rows) so 10,000+ file scans stay fast and responsive.
        """
        self._clear_rendered_table_widgets()
        self._update_empty_state()
        t = self.theme

        total_filtered = len(self.filtered_rows)
        total_pages = max(1, (total_filtered + ROWS_PER_PAGE - 1) // ROWS_PER_PAGE)
        self.current_page = max(0, min(self.current_page, total_pages - 1))

        start = self.current_page * ROWS_PER_PAGE
        end = min(start + ROWS_PER_PAGE, total_filtered)
        page_slice = self.filtered_rows[start:end]

        self.lbl_page_info.config(
            text=f"Page {self.current_page + 1} / {total_pages}  ({total_filtered:,} matching)"
        )
        self.btn_prev_page.set_state("normal" if self.current_page > 0 else "disabled")
        self.btn_next_page.set_state("normal" if self.current_page < total_pages - 1 else "disabled")

        alt_bg = t.get("row_alt_bg", t["row_bg"])

        for row_idx, item in enumerate(page_slice):
            action_fg = self._get_action_fg_color(item)
            row_base_bg = t["row_bg"] if row_idx % 2 == 0 else alt_bg
            item["base_bg"] = row_base_bg

            chk_var = tk.BooleanVar(value=bool(item.get("checked", True)))
            chk = tk.Checkbutton(
                self.table_frame,
                variable=chk_var,
                command=lambda r=item: self._on_row_checkbox_click(r),
                bg=row_base_bg,
                activebackground=row_base_bg,
                selectcolor=t["entry_bg"],
                bd=0,
                highlightthickness=0,
                padx=4,
                pady=3,
                anchor="w",
            )
            chk.bind("<Shift-Button-1>", lambda e, r=item: self._on_row_checkbox_shift_click(e, r))
            chk.grid(row=row_idx, column=0, padx=0, pady=0, sticky="nsew")

            src_name = os.path.basename(item["src_root"].rstrip(os.sep)) or item["src_root"]
            lbl_src = tk.Label(
                self.table_frame,
                text=src_name,
                anchor="w",
                bg=row_base_bg,
                fg=t["fg_muted"],
                font=self.fonts["control"],
                wraplength=82,
                justify="left",
                padx=6,
                pady=3,
            )
            lbl_src.grid(row=row_idx, column=1, padx=0, pady=0, sticky="nsew")
            ToolTip(lbl_src, item["src_root"], t)

            display_rel = item["rel_path"]
            if item.get("is_symlink"):
                display_rel = f"🔗 {display_rel}"
            elif item.get("is_alias"):
                display_rel = f"🎭 {display_rel}"
            elif item.get("is_package"):
                display_rel = f"📦 {display_rel}"
            elif item.get("is_empty_dir"):
                display_rel = f"📁 {display_rel}"

            lbl_rel = tk.Label(
                self.table_frame,
                text=display_rel,
                anchor="w",
                bg=row_base_bg,
                fg=t["error_fg"] if item.get("preflight_error") else t["fg"],
                font=self.fonts["body"],
                wraplength=164,
                justify="left",
                padx=6,
                pady=3,
            )
            lbl_rel.grid(row=row_idx, column=2, padx=0, pady=0, sticky="nsew")
            ToolTip(lbl_rel, item["src_file"], t)

            lbl_size = tk.Label(
                self.table_frame,
                text="--" if item.get("is_empty_dir") else format_bytes(item.get("size_bytes", 0)),
                anchor="w",
                bg=row_base_bg,
                fg=t["fg_muted"],
                font=self.fonts["mono"],
                padx=6,
                pady=3,
            )
            lbl_size.grid(row=row_idx, column=3, padx=0, pady=0, sticky="nsew")

            lbl_action = tk.Label(
                self.table_frame,
                text=item["plan_label"],
                anchor="w",
                bg=row_base_bg,
                fg=action_fg,
                font=self.fonts["control_bold"],
                wraplength=142,
                justify="left",
                padx=6,
                pady=3,
            )
            lbl_action.grid(row=row_idx, column=4, padx=0, pady=0, sticky="nsew")

            dest_disp = item.get("planned_dst_display", item.get("dst_rel_path", ""))
            lbl_dest = tk.Label(
                self.table_frame,
                text=dest_disp,
                anchor="w",
                bg=row_base_bg,
                fg=t["fg_muted"] if dest_disp.startswith("(") else t["fg"],
                font=self.fonts["control"],
                wraplength=156,
                justify="left",
                padx=6,
                pady=3,
            )
            lbl_dest.grid(row=row_idx, column=5, padx=0, pady=0, sticky="nsew")
            ToolTip(lbl_dest, item.get("dst_file", ""), t)

            lbl_reason = tk.Label(
                self.table_frame,
                text=item["reason"],
                anchor="w",
                bg=row_base_bg,
                fg=t["error_fg"] if item.get("preflight_error") else t["fg_muted"],
                font=self.fonts["control"],
                wraplength=176,
                justify="left",
                padx=6,
                pady=3,
            )
            lbl_reason.grid(row=row_idx, column=6, padx=0, pady=0, sticky="nsew")
            ToolTip(lbl_reason, item["reason"], t)

            lbl_status = tk.Label(
                self.table_frame,
                text=item.get("status_text", "Ready"),
                anchor="w",
                bg=row_base_bg,
                fg=item.get("status_color", t["fg_muted"]),
                font=self.fonts["control_bold"] if item.get("status_text", "Ready") != "Ready" else self.fonts["control"],
                padx=6,
                pady=3,
            )
            lbl_status.grid(row=row_idx, column=7, padx=0, pady=0, sticky="nsew")

            row_widgets = [lbl_src, lbl_rel, lbl_size, lbl_action, lbl_dest, lbl_reason, lbl_status]
            is_sel = self.selected_row_uid is not None and item["uid"] == self.selected_row_uid
            row_bg_col = t.get("row_select_bg", t["header_bg"]) if is_sel else row_base_bg
            chk.config(bg=row_bg_col, activebackground=row_bg_col)
            for w in row_widgets:
                w.config(bg=row_bg_col)
                w.bind("<Button-1>", lambda e, u=item["uid"]: self._select_table_row(u))
                w.bind("<Double-Button-1>", lambda e, r=item: self.open_row_inspector(r))
                w.bind("<Button-2>", lambda e, r=item: (self._select_table_row(r["uid"]), self._on_row_right_click(e, r)))
                w.bind("<Button-3>", lambda e, r=item: (self._select_table_row(r["uid"]), self._on_row_right_click(e, r)))
                w.bind("<Control-Button-1>", lambda e, r=item: (self._select_table_row(r["uid"]), self._on_row_right_click(e, r)))

            item["chk_var"] = chk_var
            item["chk"] = chk
            item["row_widgets"] = row_widgets
            item["lbl_src"] = lbl_src
            item["lbl_rel"] = lbl_rel
            item["lbl_action"] = lbl_action
            item["lbl_dest"] = lbl_dest
            item["lbl_reason"] = lbl_reason
            item["lbl_status"] = lbl_status
            self.rendered_rows.append(item)

        self._sync_table_column_widths()
        self.table_canvas.yview_moveto(0)
        self.update_scroll_region()

    # --- Folder Tree View & Whole-Folder Selection ---
    def _tree_natural_sort_key(self, text: str):
        if text is None:
            return []
        return [
            (0, int(c)) if c.isdigit() else (1, c.lower())
            for c in re.split(r"(\d+)", str(text))
            if c
        ]

    def _sync_view_mode_controls(self):
        is_tree = self.var_view_mode.get() == "tree"
        if is_tree:
            self.flat_table_container.pack_forget()
            self.tree_container.pack(fill="both", expand=True)
            self.flat_page_frame.pack_forget()
            self.tree_actions_frame.pack(side="left", before=self.lbl_page_info, padx=(0, 6))
            if not self.is_busy:
                self.btn_expand_all.set_state("normal")
                self.btn_collapse_all.set_state("normal")
                self.btn_prev_page.set_state("disabled")
                self.btn_next_page.set_state("disabled")
        else:
            self.tree_container.pack_forget()
            self.flat_table_container.pack(fill="both", expand=True)
            self.tree_actions_frame.pack_forget()
            self.flat_page_frame.pack(side="left", before=self.lbl_page_info, padx=(0, 4))
            self.btn_expand_all.set_state("disabled")
            self.btn_collapse_all.set_state("disabled")
        self._update_empty_state()

    def _on_view_mode_changed(self):
        self._hide_tree_tooltip()
        self._sync_view_mode_controls()
        if hasattr(self, "lbl_table_hints"):
            if self.var_view_mode.get() == "tree":
                self.lbl_table_hints.config(
                    text="Click folder ☑ to toggle subtree  ·  Hover row for details  ·  Double/Right-click to Inspect"
                )
            else:
                self.lbl_table_hints.config(
                    text="Headers sort  ·  Shift-click checkbox range  ·  Double/Right-click to Inspect"
                )
        self._apply_table_filter()

    def _hide_tree_tooltip(self):
        if getattr(self, "_tree_tip_after_id", None):
            try:
                self.root_window.after_cancel(self._tree_tip_after_id)
            except Exception:
                pass
            self._tree_tip_after_id = None
        if getattr(self, "_tree_tip_watch_id", None):
            try:
                self.root_window.after_cancel(self._tree_tip_watch_id)
            except Exception:
                pass
            self._tree_tip_watch_id = None
        if getattr(self, "_tree_tip_win", None):
            tw = self._tree_tip_win
            self._tree_tip_win = None
            ToolTip._open_tip_windows.discard(tw)
            try:
                if tw.winfo_exists():
                    if isinstance(tw, tk.Toplevel):
                        tw.withdraw()
                    tw.destroy()
            except Exception:
                pass
        self._tree_tip_item = None

    def _on_tree_motion(self, event):
        region = self.tree_view.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            self._hide_tree_tooltip()
            return
        iid = self.tree_view.identify_row(event.y)
        if not iid:
            self._hide_tree_tooltip()
            return
        if iid == self._tree_tip_item:
            return
        self._hide_tree_tooltip()
        self._tree_tip_item = iid
        self._tree_tip_after_id = self.root_window.after(
            400,
            lambda i=iid: self._show_tree_tooltip(i),
        )

    def _tree_tooltip_watchdog(self):
        self._tree_tip_watch_id = None
        tw = getattr(self, "_tree_tip_win", None)
        if not tw or not tw.winfo_exists():
            return
        try:
            if (
                not ToolTip._is_app_active()
                or not self.tree_view.winfo_exists()
                or not self.tree_view.winfo_ismapped()
                or self.tree_view.focus_displayof() is None
                or (time.monotonic() - self._tree_tip_shown_at) >= 5.0
            ):
                self._hide_tree_tooltip()
                return
            px, py = self.tree_view.winfo_pointerxy()
            if self.tree_view.winfo_containing(px, py) is not self.tree_view:
                self._hide_tree_tooltip()
                return
            rel_y = py - self.tree_view.winfo_rooty()
            if self.tree_view.identify_row(rel_y) != self._tree_tip_item:
                self._hide_tree_tooltip()
                return
            self._tree_tip_watch_id = self.root_window.after(150, self._tree_tooltip_watchdog)
        except Exception:
            self._hide_tree_tooltip()

    def _show_tree_tooltip(self, iid: str, rx: int | None = None, ry: int | None = None):
        if (
            self.is_busy
            or not ToolTip._is_app_active()
            or not self.tree_view.winfo_exists()
            or not self.tree_view.winfo_ismapped()
            or not self.tree_view.exists(iid)
            or self.tree_view.focus_displayof() is None
        ):
            return
        ToolTip._bind_toplevel_dismiss(self.tree_view)
        px, py = self.tree_view.winfo_pointerxy()
        if self.tree_view.winfo_containing(px, py) is not self.tree_view:
            return
        rel_x = px - self.tree_view.winfo_rootx()
        rel_y = py - self.tree_view.winfo_rooty()
        if rel_x < 0 or rel_y < 0 or rel_x >= self.tree_view.winfo_width() or rel_y >= self.tree_view.winfo_height():
            return
        if self.tree_view.identify_row(rel_y) != iid:
            return
        if iid in self.tree_item_to_row:
            r = self.tree_item_to_row[iid]
            tip_text = (
                f"Source: {r['src_file']}\n"
                f"Dest: {r.get('dst_file', '')}\n"
                f"Action: {r['plan_label']}\n"
                f"Details: {r['reason']}"
            )
        elif iid in self.tree_folder_meta:
            meta = self.tree_folder_meta[iid]
            full_p = meta["src_root"] if not meta["folder_rel"] else os.path.join(meta["src_root"], meta["folder_rel"])
            tip_text = f"Folder: {full_p}\nClick the ✓ column to check or uncheck the entire subtree"
        else:
            return
        ToolTip.hide_active()
        # Restore _tree_tip_item after hide_active() (which calls _hide_tree_tooltip() and clears it).
        self._tree_tip_item = iid
        t = self.theme
        top = self.tree_view.winfo_toplevel()
        if platform.system() == "Darwin":
            # In-window placed Label inside `top` prevents macOS Aqua overrideredirect floating over other apps.
            top_rx = top.winfo_rootx()
            top_ry = top.winfo_rooty()
            top_w = max(top.winfo_width(), 1)
            top_h = max(top.winfo_height(), 1)
            eff_wrap = min(460, max(140, top_w - 36))
            tw = tk.Label(
                top,
                text=tip_text,
                justify="left",
                wraplength=eff_wrap,
                background=t["card_bg"],
                foreground=t["fg"],
                relief="flat",
                borderwidth=0,
                highlightthickness=1,
                highlightbackground=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=6,
            )
            self._tree_tip_win = tw
            ToolTip._open_tip_windows.add(tw)
            try:
                tw_w = tw.winfo_reqwidth()
                tw_h = tw.winfo_reqheight()
                rel_px = px - top_rx
                rel_py = py - top_ry
                tx = rel_px + 14 if (rel_px + 14 + tw_w <= top_w - 8) else max(8, rel_px - tw_w - 10)
                ty = rel_py + 18 if (rel_py + 18 + tw_h <= top_h - 8) else max(8, rel_py - tw_h - 10)
                if tx + tw_w > top_w - 8:
                    tx = max(8, top_w - tw_w - 8)
                tw.place(x=tx, y=ty)
                tw.lift()
                tw.bind("<Enter>", lambda e: self._hide_tree_tooltip(), add="+")
                tw.bind("<Leave>", lambda e: self._hide_tree_tooltip(), add="+")
                tw.bind("<ButtonPress>", lambda e: self._hide_tree_tooltip(), add="+")
                self._tree_tip_shown_at = time.monotonic()
                self._tree_tip_watch_id = self.root_window.after(150, self._tree_tooltip_watchdog)
            except Exception:
                self._hide_tree_tooltip()
            return

        tw = tk.Toplevel(self.tree_view)
        # Register before update_idletasks() so focus/deactivate callbacks cannot miss `tw`.
        self._tree_tip_win = tw
        ToolTip._open_tip_windows.add(tw)
        try:
            tw.withdraw()
            tw.wm_overrideredirect(True)
            tw.transient(top)
            tk.Label(
                tw,
                text=tip_text,
                justify="left",
                wraplength=460,
                background=t["card_bg"],
                foreground=t["fg"],
                relief="flat",
                borderwidth=0,
                highlightthickness=1,
                highlightbackground=t["border"],
                font=self.fonts["control"],
                padx=10,
                pady=6,
            ).pack()
            tw.update_idletasks()
            if (
                self._tree_tip_win is not tw
                or self._tree_tip_item != iid
                or not tw.winfo_exists()
                or not ToolTip._is_app_active()
                or self.tree_view.focus_displayof() is None
            ):
                self._hide_tree_tooltip()
                return
            tw_w = tw.winfo_reqwidth()
            tw_h = tw.winfo_reqheight()
            scr_w = tw.winfo_screenwidth()
            scr_h = tw.winfo_screenheight()
            tx = px + 14 if (px + 14 + tw_w <= scr_w - 8) else max(8, px - tw_w - 10)
            ty = py + 18 if (py + 18 + tw_h <= scr_h - 12) else max(8, py - tw_h - 10)
            tw.wm_geometry(f"+{tx}+{ty}")
            tw.deiconify()
            try:
                if bool(top.wm_attributes("-topmost")):
                    tw.wm_attributes("-topmost", True)
            except Exception:
                pass
            tw.lift(top)
            tw.bind("<Enter>", lambda e: self._hide_tree_tooltip(), add="+")
            tw.bind("<Leave>", lambda e: self._hide_tree_tooltip(), add="+")
            tw.bind("<ButtonPress>", lambda e: self._hide_tree_tooltip(), add="+")
            self._tree_tip_shown_at = time.monotonic()
            self._tree_tip_watch_id = self.root_window.after(150, self._tree_tooltip_watchdog)
        except Exception:
            self._hide_tree_tooltip()
    def _get_tree_item_tag(self, item: dict) -> str:
        if item.get("failed") or item.get("preflight_error"):
            return "error"
        if item.get("merged"):
            st_txt = item.get("status_text", "")
            if "Prev Batch" in st_txt or "Same" in st_txt or "Global Dup" in st_txt:
                return "prev_batch"
            if "->" in st_txt:
                return "warn"
            if "Skipped" in st_txt:
                return "muted"
            return "success"
        if item.get("override_action"):
            return "override"
        kind = item.get("plan_kind")
        if kind == "unique":
            return "unique"
        if kind in ("identical", "global_dup"):
            return "identical"
        return "conflict"

    def _compute_folder_node_visuals(self, meta: dict) -> tuple[str, tuple[str, ...], str]:
        # Roll up checked count, byte size, conflict breakdown, and execution state across all visible items in this folder
        desc_rows = [self.uid_to_row[u] for u in meta["desc_uids"] if u in self.uid_to_row]
        tot = len(desc_rows)
        chk = sum(1 for r in desc_rows if r.get("checked"))
        box = "☑" if (tot > 0 and chk == tot) else ("☐" if chk == 0 else "⊟")
        total_sz = sum(r.get("size_bytes", 0) for r in desc_rows)

        u_cnt = sum(1 for r in desc_rows if r["plan_kind"] == "unique")
        c_cnt = sum(1 for r in desc_rows if r["plan_kind"] in ("conflict_rename", "conflict_skip"))
        s_cnt = sum(1 for r in desc_rows if r["plan_kind"] in ("identical", "global_dup"))
        o_cnt = sum(1 for r in desc_rows if r.get("override_action"))
        parts = []
        if u_cnt:
            parts.append(f"{u_cnt} unique")
        if c_cnt:
            parts.append(f"{c_cnt} (2)")
        if s_cnt:
            parts.append(f"{s_cnt} same")
        if o_cnt:
            parts.append(f"{o_cnt} ovr")
        act_summary = ", ".join(parts) if parts else f"{tot} item(s)"

        err_cnt = sum(1 for r in desc_rows if r.get("failed"))
        lock_cnt = sum(1 for r in desc_rows if r.get("preflight_error") and not r.get("failed"))
        mrg_cnt = sum(1 for r in desc_rows if r.get("merged"))
        if err_cnt:
            st_summary = f"⚠ {err_cnt} failed"
            tag = "error"
        elif tot > 0 and mrg_cnt == tot:
            st_summary = "✔ All Done"
            tag = "success"
        elif mrg_cnt > 0:
            st_summary = f"{mrg_cnt}/{tot} done"
            tag = "prev_batch"
        elif lock_cnt:
            st_summary = f"⚠ {lock_cnt} locked"
            tag = "warn"
        else:
            st_summary = f"{chk}/{tot} checked"
            tag = "folder"

        node_text = f"📁 {meta['display_name']} ({chk}/{tot})"
        values = (box, format_bytes(total_sz), act_summary, meta["dest_disp"], "", st_summary)
        return node_text, values, tag

    def _update_folder_visuals(self, folder_iid: str):
        meta = self.tree_folder_meta.get(folder_iid)
        if not meta or not self.tree_view.exists(folder_iid):
            return
        node_text, values, tag = self._compute_folder_node_visuals(meta)
        self.tree_view.item(folder_iid, text=node_text, values=values, tags=(tag,))

    def _update_ancestor_folder_nodes(self, item_iid: str):
        cur = self.tree_view.parent(item_iid)
        while cur:
            if cur in self.tree_folder_meta:
                self._update_folder_visuals(cur)
            cur = self.tree_view.parent(cur)

    def _update_tree_summary_label(self):
        if not hasattr(self, "lbl_tree_summary"):
            return
        if self.var_view_mode.get() != "tree" or not self.tree_folder_meta:
            self.lbl_tree_summary.config(text="")
            return
        tot_folders = len(self.tree_folder_meta)
        open_folders = sum(
            1 for iid in self.tree_folder_meta
            if self.tree_view.exists(iid) and bool(self.tree_view.item(iid, "open"))
        )
        self.lbl_tree_summary.config(text=f"Folders: {tot_folders:,}  |  Expanded: {open_folders:,}")

    def _render_tree_view(self):
        self._hide_tree_tooltip()
        # Preserve current scroll offset across in-place re-renders (e.g., after overrides/filters)
        prev_y = 0.0
        if self.tree_view.get_children(""):
            try:
                prev_y = self.tree_view.yview()[0]
            except Exception:
                prev_y = 0.0

        self.tree_view.delete(*self.tree_view.get_children())
        self.tree_item_to_row.clear()
        self.tree_row_to_iid.clear()
        self.tree_folder_meta.clear()
        self.uid_to_row = {r["uid"]: r for r in self.rows}

        self.btn_prev_page.set_state("disabled")
        self.btn_next_page.set_state("disabled")
        self._update_empty_state()

        if not self.filtered_rows:
            self.lbl_page_info.config(text="Tree View: 0 matching item(s)")
            self._update_tree_summary_label()
            return

        # Disambiguate source root labels when two selected source directories share the same basename
        base_counts: dict[str, int] = {}
        for s in self.source_folders:
            b = os.path.basename(s.rstrip(os.sep)) or s
            base_counts[b] = base_counts.get(b, 0) + 1

        # Build an in-memory directory hierarchy keyed by (src_root, folder_rel) where "" is the source root
        tree_nodes: dict[tuple[str, str], dict] = {}
        root_order: list[str] = []
        root_seen: set[str] = set()
        top_leaf_rows: list[dict] = []

        def ensure_node(src_r: str, f_rel: str, disp: str) -> dict:
            key = (src_r, f_rel)
            node = tree_nodes.get(key)
            if node is None:
                node = {
                    "key": key,
                    "src_root": src_r,
                    "folder_rel": f_rel,
                    "display_name": disp,
                    "child_keys": [],
                    "child_seen": set(),
                    "leaf_rows": [],
                    "desc_uids": [],
                }
                tree_nodes[key] = node
            return node

        for item in self.filtered_rows:
            src_root = item["src_root"]
            # Display individual queued files/packages directly at root level instead of inside a wrapper folder.
            if src_root == item["src_file"]:
                top_leaf_rows.append(item)
                continue
            if src_root not in root_seen:
                root_seen.add(src_root)
                root_order.append(src_root)
            src_base = os.path.basename(src_root.rstrip(os.sep)) or src_root
            root_disp = f"{src_base} ({src_root})" if base_counts.get(src_base, 0) > 1 else src_base
            ensure_node(src_root, "", root_disp)

            rel_path = item["rel_path"]
            parent_rel = os.path.dirname(rel_path)
            # Strip leading/trailing separators if any and build every ancestor folder node down to parent_rel
            anc_parts = [p for p in parent_rel.split(os.sep) if p and p != "."]
            cur_rel = ""
            chain_keys = [(src_root, "")]
            for seg in anc_parts:
                next_rel = os.path.join(cur_rel, seg) if cur_rel else seg
                parent_node = tree_nodes[(src_root, cur_rel)]
                child_key = (src_root, next_rel)
                ensure_node(src_root, next_rel, seg)
                if child_key not in parent_node["child_seen"]:
                    parent_node["child_seen"].add(child_key)
                    parent_node["child_keys"].append(child_key)
                chain_keys.append(child_key)
                cur_rel = next_rel

            for ak in chain_keys:
                tree_nodes[ak]["desc_uids"].append(item["uid"])
            tree_nodes[(src_root, cur_rel)]["leaf_rows"].append(item)

        def node_sort_key(node_key: tuple[str, str]):
            node = tree_nodes[node_key]
            desc_rows = [self.uid_to_row[u] for u in node["desc_uids"] if u in self.uid_to_row]
            agg = max if self.sort_reverse else min
            if self.sort_col == "size":
                return sum(r.get("size_bytes", 0) for r in desc_rows)
            if self.sort_col == "action":
                return agg((r.get("plan_label", "").lower() for r in desc_rows), default="")
            if self.sort_col == "dest_path":
                target_str = node["display_name"] if node["folder_rel"] == "" else node["folder_rel"]
                return self._tree_natural_sort_key(target_str)
            if self.sort_col == "reason":
                return agg((r.get("reason", "").lower() for r in desc_rows), default="")
            if self.sort_col == "status":
                return agg((r.get("status_text", "Ready").lower() for r in desc_rows), default="")
            return self._tree_natural_sort_key(node["display_name"])

        if self.sort_col in ("source", "rel_path", "size", "action", "dest_path", "reason", "status"):
            root_order.sort(
                key=lambda sr: node_sort_key((sr, "")),
                reverse=self.sort_reverse,
            )

        is_filtering = bool(self.var_table_search.get().strip()) or self.var_table_filter.get() != "all"
        cur_struct = self.var_structure_mode.get()
        is_flatten = cur_struct == "flatten"
        is_match_folders = cur_struct == "match_folders"
        folder_seq = [0]

        def sort_child_keys(keys: list[tuple[str, str]]) -> list[tuple[str, str]]:
            if self.sort_col in ("rel_path", "size", "action", "dest_path", "reason", "status"):
                return sorted(keys, key=node_sort_key, reverse=self.sort_reverse)
            return sorted(
                keys,
                key=lambda k: self._tree_natural_sort_key(tree_nodes[k]["display_name"]),
                reverse=False,
            )

        def sort_leaf_rows(rows: list[dict]) -> list[dict]:
            if self.sort_col == "rel_path":
                return sorted(
                    rows,
                    key=lambda r: self._tree_natural_sort_key(os.path.basename(r["rel_path"].rstrip(os.sep))),
                    reverse=self.sort_reverse,
                )
            if self.sort_col is None:
                return sorted(
                    rows,
                    key=lambda r: self._tree_natural_sort_key(os.path.basename(r["rel_path"].rstrip(os.sep))),
                )
            # For size/action/dest_path/reason/status, keep the order already sorted by _toggle_sort
            return rows

        def insert_folder_subtree(parent_iid: str, node_key: tuple[str, str]):
            node = tree_nodes[node_key]
            folder_seq[0] += 1
            f_iid = f"fdir_{folder_seq[0]}"
            f_rel = node["folder_rel"]
            src_base_name = os.path.basename(node["src_root"].rstrip(os.sep))
            if f_rel == "":
                dest_disp = (
                    f"{node['src_root']}  →  {src_base_name}/"
                    if (is_match_folders and src_base_name)
                    else node["src_root"]
                )
            elif is_flatten:
                dest_disp = "(Flattened into Dest Root)"
            elif is_match_folders and src_base_name:
                dest_disp = os.path.join(src_base_name, f_rel)
            else:
                dest_disp = f_rel

            meta = {
                "node_key": node_key,
                "src_root": node["src_root"],
                "folder_rel": f_rel,
                "display_name": node["display_name"],
                "dest_disp": dest_disp,
                "desc_uids": node["desc_uids"],
                "child_folder_iids": [],
            }
            self.tree_folder_meta[f_iid] = meta
            if parent_iid and parent_iid in self.tree_folder_meta:
                self.tree_folder_meta[parent_iid]["child_folder_iids"].append(f_iid)

            if is_filtering:
                is_open = True
            elif node_key in self.tree_expanded_nodes:
                is_open = self.tree_expanded_nodes[node_key]
            else:
                is_open = f_rel == ""

            node_text, values, tag = self._compute_folder_node_visuals(meta)
            self.tree_view.insert(
                parent_iid,
                "end",
                iid=f_iid,
                text=node_text,
                values=values,
                tags=(tag,),
                open=is_open,
            )

            for child_key in sort_child_keys(node["child_keys"]):
                insert_folder_subtree(f_iid, child_key)

            for item in sort_leaf_rows(node["leaf_rows"]):
                base_name = os.path.basename(item["rel_path"].rstrip(os.sep)) or item["rel_path"]
                if item.get("is_symlink"):
                    prefix, suffix = "🔗 ", ""
                elif item.get("is_alias"):
                    prefix, suffix = "🎭 ", ""
                elif item.get("is_package"):
                    prefix, suffix = "📦 ", ""
                elif item.get("is_empty_dir"):
                    prefix, suffix = "📁 ", " (Empty Dir)"
                else:
                    prefix, suffix = "📄 ", ""

                box = "☑" if item.get("checked") else "☐"
                size_str = "--" if item.get("is_empty_dir") else format_bytes(item.get("size_bytes", 0))
                d_disp = item.get("planned_dst_display", item.get("dst_rel_path", ""))
                st_txt = item.get("status_text", "Ready")
                leaf_iid = f"fitem_{item['uid']}"

                self.tree_item_to_row[leaf_iid] = item
                self.tree_row_to_iid[item["uid"]] = leaf_iid
                self.tree_view.insert(
                    f_iid,
                    "end",
                    iid=leaf_iid,
                    text=f"{prefix}{base_name}{suffix}",
                    values=(box, size_str, item["plan_label"], d_disp, item["reason"], st_txt),
                    tags=(self._get_tree_item_tag(item),),
                )

        def insert_leaf_node(parent_iid: str, item: dict):
            base_name = os.path.basename(item["rel_path"].rstrip(os.sep)) or item["rel_path"]
            if item.get("is_symlink"):
                prefix, suffix = "🔗 ", ""
            elif item.get("is_alias"):
                prefix, suffix = "🎭 ", ""
            elif item.get("is_package"):
                prefix, suffix = "📦 ", ""
            elif item.get("is_empty_dir"):
                prefix, suffix = "📁 ", " (Empty Dir)"
            else:
                prefix, suffix = "📄 ", ""

            box = "☑" if item.get("checked") else "☐"
            size_str = "--" if item.get("is_empty_dir") else format_bytes(item.get("size_bytes", 0))
            d_disp = item.get("planned_dst_display", item.get("dst_rel_path", ""))
            st_txt = item.get("status_text", "Ready")
            leaf_iid = f"fitem_{item['uid']}"

            self.tree_item_to_row[leaf_iid] = item
            self.tree_row_to_iid[item["uid"]] = leaf_iid
            self.tree_view.insert(
                parent_iid,
                "end",
                iid=leaf_iid,
                text=f"{prefix}{base_name}{suffix}",
                values=(box, size_str, item["plan_label"], d_disp, item["reason"], st_txt),
                tags=(self._get_tree_item_tag(item),),
            )

        for sr in root_order:
            insert_folder_subtree("", (sr, ""))
        for item in sort_leaf_rows(top_leaf_rows):
            insert_leaf_node("", item)

        self.lbl_page_info.config(
            text=f"Tree View: {len(self.filtered_rows):,} matching item(s) across {len(self.tree_folder_meta):,} folder(s)"
        )
        self._update_tree_summary_label()
        if prev_y > 0.0:
            try:
                self.tree_view.yview_moveto(prev_y)
            except Exception:
                pass

    def expand_all_tree(self):
        if self.is_busy or not hasattr(self, "tree_view"):
            return
        for iid, meta in self.tree_folder_meta.items():
            if self.tree_view.exists(iid):
                self.tree_view.item(iid, open=True)
            self.tree_expanded_nodes[meta["node_key"]] = True
        self._update_tree_summary_label()

    def collapse_all_tree(self):
        if self.is_busy or not hasattr(self, "tree_view"):
            return
        for iid, meta in self.tree_folder_meta.items():
            if self.tree_view.exists(iid):
                self.tree_view.item(iid, open=False)
            self.tree_expanded_nodes[meta["node_key"]] = False
        self._update_tree_summary_label()

    def _sync_tree_expanded_state(self):
        if not hasattr(self, "tree_view"):
            return
        for iid, meta in self.tree_folder_meta.items():
            if self.tree_view.exists(iid):
                self.tree_expanded_nodes[meta["node_key"]] = bool(self.tree_view.item(iid, "open"))
        self._update_tree_summary_label()

    def _on_tree_open_close(self, event=None):
        # Defer 1ms so Tk finishes flipping the node's open state before reading it
        self.root_window.after(1, self._sync_tree_expanded_state)

    def _toggle_all_visible_from_header(self):
        if self.is_busy or not self.filtered_rows:
            return
        selectable = [r for r in self.filtered_rows if r.get("selectable", True)]
        if selectable and all(r.get("checked") for r in selectable):
            self.deselect_all_rows()
        else:
            self.select_all_rows()

    def _refresh_tree_checkboxes(self):
        if not hasattr(self, "tree_view"):
            return
        for uid, leaf_iid in self.tree_row_to_iid.items():
            row = self.uid_to_row.get(uid)
            if row and self.tree_view.exists(leaf_iid):
                vals = list(self.tree_view.item(leaf_iid, "values"))
                if vals:
                    vals[0] = "☑" if row.get("checked") else "☐"
                    self.tree_view.item(leaf_iid, values=vals)
        for folder_iid in self.tree_folder_meta:
            self._update_folder_visuals(folder_iid)

    def _set_subtree_folder_visuals(self, folder_iid: str):
        meta = self.tree_folder_meta.get(folder_iid)
        if not meta:
            return
        self._update_folder_visuals(folder_iid)
        for child_f_iid in meta.get("child_folder_iids", []):
            self._set_subtree_folder_visuals(child_f_iid)

    def _toggle_tree_item_checkbox(self, row_id: str, force_state: bool | None = None):
        if row_id in self.tree_item_to_row:
            row = self.tree_item_to_row[row_id]
            if not row.get("selectable", True):
                return
            new_val = (not bool(row.get("checked"))) if force_state is None else force_state
            row["checked"] = new_val
            vals = list(self.tree_view.item(row_id, "values"))
            if vals:
                vals[0] = "☑" if new_val else "☐"
                self.tree_view.item(row_id, values=vals)
            self.last_tree_clicked_uid = row["uid"]
            self._update_ancestor_folder_nodes(row_id)
            self._refresh_checked_telemetry()
            return

        if row_id in self.tree_folder_meta:
            meta = self.tree_folder_meta[row_id]
            desc_rows = [
                self.uid_to_row[u]
                for u in meta["desc_uids"]
                if u in self.uid_to_row and self.uid_to_row[u].get("selectable", True)
            ]
            if not desc_rows:
                return
            if force_state is None:
                # Tri-state rule: uncheck only when every item in the folder is checked; otherwise check all
                new_val = not all(r.get("checked") for r in desc_rows)
            else:
                new_val = force_state

            for r in desc_rows:
                r["checked"] = new_val
                leaf_iid = self.tree_row_to_iid.get(r["uid"])
                if leaf_iid and self.tree_view.exists(leaf_iid):
                    vals = list(self.tree_view.item(leaf_iid, "values"))
                    if vals:
                        vals[0] = "☑" if new_val else "☐"
                        self.tree_view.item(leaf_iid, values=vals)

            # Refresh this folder, all descendant subfolders, and all parent folders up to root
            self._set_subtree_folder_visuals(row_id)
            self._update_ancestor_folder_nodes(row_id)
            self._refresh_checked_telemetry()

    def _collect_visible_tree_leaf_order(self) -> list[dict]:
        ordered: list[dict] = []

        def walk_children(parent_iid: str):
            for child_iid in self.tree_view.get_children(parent_iid):
                if child_iid in self.tree_item_to_row:
                    ordered.append(self.tree_item_to_row[child_iid])
                elif child_iid in self.tree_folder_meta and self.tree_view.item(child_iid, "open"):
                    walk_children(child_iid)

        walk_children("")
        return ordered

    def _on_tree_click(self, event):
        region = self.tree_view.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.tree_view.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        row_id = self.tree_view.identify_row(event.y)
        if not row_id:
            self.tree_view.selection_remove(self.tree_view.selection())
            return "break"
        col = self.tree_view.identify_column(event.x)
        if col == "#1":
            if self.is_busy:
                return "break"
            if event.state & 0x0001:
                return self._on_tree_shift_click(event)
            self._toggle_tree_item_checkbox(row_id)
            return "break"

    def _on_tree_shift_click(self, event):
        region = self.tree_view.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        element = self.tree_view.identify_element(event.x, event.y)
        if "indicator" in element:
            return
        row_id = self.tree_view.identify_row(event.y)
        col = self.tree_view.identify_column(event.x)
        # Allow native Shift-click multi-row highlight when clicking outside the checkbox column
        if not row_id or col != "#1":
            return
        if self.is_busy:
            return "break"

        if row_id in self.tree_folder_meta:
            self._toggle_tree_item_checkbox(row_id)
            return "break"

        end_row = self.tree_item_to_row.get(row_id)
        if not end_row:
            return "break"
        target_state = not bool(end_row.get("checked"))
        visible_leaves = self._collect_visible_tree_leaf_order()
        uid_to_pos = {r["uid"]: i for i, r in enumerate(visible_leaves)}
        start_uid = self.last_tree_clicked_uid
        end_uid = end_row["uid"]

        if start_uid in uid_to_pos and end_uid in uid_to_pos:
            i1, i2 = uid_to_pos[start_uid], uid_to_pos[end_uid]
            for pos in range(min(i1, i2), max(i1, i2) + 1):
                r = visible_leaves[pos]
                if r.get("selectable", True):
                    r["checked"] = target_state
            self._refresh_tree_checkboxes()
            self._refresh_checked_telemetry()
        else:
            self._toggle_tree_item_checkbox(row_id, force_state=target_state)
        self.last_tree_clicked_uid = end_uid
        return "break"

    def _on_tree_double_click(self, event):
        region = self.tree_view.identify_region(event.x, event.y)
        if region in ("heading", "separator"):
            return
        row_id = self.tree_view.identify_row(event.y)
        if not row_id:
            return
        if self.tree_view.identify_column(event.x) == "#1":
            return "break"
        row = self.tree_item_to_row.get(row_id)
        if row:
            self.open_row_inspector(row)
            return "break"

    def _on_tree_right_click(self, event):
        if self.is_busy:
            return
        region = self.tree_view.identify_region(event.x, event.y)
        if region == "heading":
            if self.tree_view.identify_column(event.x) == "#1":
                menu = self._create_popup_menu()
                menu.add_command(label="☑ Check All Visible", command=self.select_all_rows)
                menu.add_command(label="☐ Uncheck All Visible", command=self.deselect_all_rows)
                menu.tk_popup(event.x_root, event.y_root)
            return

        row_id = self.tree_view.identify_row(event.y)
        if not row_id:
            return
        if row_id not in self.tree_view.selection():
            self.tree_view.selection_set(row_id)
        self.tree_view.focus(row_id)

        sel = self.tree_view.selection()
        if len(sel) == 1 and row_id in self.tree_item_to_row:
            self._on_row_right_click(event, self.tree_item_to_row[row_id])
            return

        if row_id in self.tree_folder_meta or len(sel) > 1:
            self._open_tree_folder_context_menu(event, row_id)

    def _open_tree_folder_context_menu(self, event, folder_iid: str):
        sel_ids = self.tree_view.selection() or (folder_iid,)
        seen_uids: set[int] = set()
        target_rows: list[dict] = []
        for sid in sel_ids:
            if sid in self.tree_item_to_row:
                r = self.tree_item_to_row[sid]
                if r["uid"] not in seen_uids:
                    seen_uids.add(r["uid"])
                    target_rows.append(r)
            elif sid in self.tree_folder_meta:
                for uid in self.tree_folder_meta[sid]["desc_uids"]:
                    if uid not in seen_uids and uid in self.uid_to_row:
                        seen_uids.add(uid)
                        target_rows.append(self.uid_to_row[uid])

        if not target_rows:
            return

        def set_targets_checked(val: bool):
            for sid in sel_ids:
                self._toggle_tree_item_checkbox(sid, force_state=val)

        def set_subtree_open(iid: str, open_val: bool):
            meta_sub = self.tree_folder_meta.get(iid)
            if not meta_sub:
                return
            if self.tree_view.exists(iid):
                self.tree_view.item(iid, open=open_val)
            self.tree_expanded_nodes[meta_sub["node_key"]] = open_val
            for ch in meta_sub.get("child_folder_iids", []):
                set_subtree_open(ch, open_val)
            self._update_tree_summary_label()

        menu = self._create_popup_menu()
        menu.add_command(
            label=f"☑ Check All ({len(target_rows):,} items)",
            command=lambda: set_targets_checked(True),
        )
        menu.add_command(
            label=f"☐ Uncheck All ({len(target_rows):,} items)",
            command=lambda: set_targets_checked(False),
        )

        if folder_iid in self.tree_folder_meta:
            meta = self.tree_folder_meta[folder_iid]
            full_folder_path = (
                meta["src_root"]
                if not meta["folder_rel"]
                else os.path.join(meta["src_root"], meta["folder_rel"])
            )
            menu.add_separator()
            menu.add_command(
                label="📂 Expand Folder & Subfolders",
                command=lambda: set_subtree_open(folder_iid, True),
            )
            menu.add_command(
                label="📁 Collapse Folder & Subfolders",
                command=lambda: set_subtree_open(folder_iid, False),
            )
            menu.add_separator()
            menu.add_command(
                label="📂 Reveal Folder in Finder",
                command=lambda p=full_folder_path: open_in_system_file_manager(p, reveal_item=False),
            )
            menu.add_command(
                label="📋 Copy Folder Path",
                command=lambda p=full_folder_path: self._copy_text_to_clipboard(p, "Folder Path"),
            )

        menu.add_separator()
        ovr_sub = self._create_popup_menu(menu)
        ovr_sub.add_command(
            label="↺ Reset to Auto (Global Rules)",
            command=lambda: self._apply_bulk_override(target_rows, "auto"),
        )
        ovr_sub.add_command(
            label="⏭ Force Skip All",
            command=lambda: self._apply_bulk_override(target_rows, "force_skip"),
        )
        ovr_sub.add_separator()
        ovr_sub.add_command(
            label="📏 Conflicts: Larger File Clean",
            command=lambda: self._apply_bulk_override(target_rows, "larger_wins"),
        )
        ovr_sub.add_command(
            label="📄 Conflicts: Source Clean / Target -> Suffix",
            command=lambda: self._apply_bulk_override(target_rows, "force_src_clean"),
        )
        ovr_sub.add_command(
            label="📄 Conflicts: Target Clean / Source -> Suffix",
            command=lambda: self._apply_bulk_override(target_rows, "force_dst_clean"),
        )
        ovr_sub.add_command(
            label="⚠ Conflicts: Overwrite Target (Backup to Cache)",
            command=lambda: self._apply_bulk_override(target_rows, "force_overwrite"),
        )
        ovr_sub.add_separator()
        ovr_sub.add_command(
            label="📂 Global Dups: Keep Both Anyway",
            command=lambda: self._apply_bulk_override(target_rows, "force_keep_global"),
        )
        menu.add_cascade(label="⚡ Bulk Override Selection", menu=ovr_sub)
        menu.tk_popup(event.x_root, event.y_root)

    def _sync_table_column_widths(self):
        """
        Synchronizes header_frame and table_frame column widths and expands flexible
        text columns proportionally when the viewport is wider than minimum column widths.
        """
        for idx, (_, min_w, _) in enumerate(self.header_defs):
            self.header_frame.grid_columnconfigure(idx, minsize=min_w)
            self.table_frame.grid_columnconfigure(idx, minsize=min_w)

        # Reset wrapped cell wraplength to base min_w BEFORE measuring grid_bbox so shrinking
        # the window collapses columns cleanly while still honoring unbreakable long tokens.
        base_wrap_map = {
            "lbl_src": self.header_defs[1][1],
            "lbl_rel": self.header_defs[2][1],
            "lbl_action": self.header_defs[4][1],
            "lbl_dest": self.header_defs[5][1],
            "lbl_reason": self.header_defs[6][1],
        }
        for r in self.rendered_rows:
            for key, base_w in base_wrap_map.items():
                lbl_w = r.get(key)
                if lbl_w and lbl_w.winfo_exists():
                    lbl_w.config(wraplength=max(base_w - 14, 60))

        self.header_frame.update_idletasks()
        self.table_frame.update_idletasks()

        has_body_rows = bool(self.table_frame.winfo_children())
        col_widths: list[int] = []
        for idx, (_, min_w, _) in enumerate(self.header_defs):
            hdr_w = 0
            tbl_w = 0
            try:
                hb = self.header_frame.grid_bbox(idx, 0)
                if len(hb) == 4:
                    hdr_w = hb[2]
            except Exception:
                pass
            if has_body_rows:
                try:
                    tb = self.table_frame.grid_bbox(idx, 0)
                    if len(tb) == 4:
                        tbl_w = tb[2]
                except Exception:
                    pass
            col_widths.append(max(min_w, hdr_w, tbl_w))

        # Distribute surplus horizontal canvas space across weighted text columns so the
        # header and row shading span 100% of wide displays cleanly without trailing dead space.
        avail_w = self.table_canvas.winfo_width()
        total_min_w = sum(col_widths)
        weights = getattr(self, "header_weights", (0,) * len(self.header_defs))
        total_weight = sum(weights)
        if avail_w > total_min_w and total_weight > 0:
            extra = avail_w - total_min_w
            stretch_indices = [i for i, w in enumerate(weights) if w > 0]
            given = 0
            for i in stretch_indices:
                share = (extra * weights[i]) // total_weight
                col_widths[i] += share
                given += share
            if stretch_indices and given < extra:
                col_widths[stretch_indices[-1]] += extra - given

        for idx, cw in enumerate(col_widths):
            self.header_frame.grid_columnconfigure(idx, minsize=cw)
            self.table_frame.grid_columnconfigure(idx, minsize=cw)

        final_total_w = max(sum(col_widths), avail_w)
        if hasattr(self, "header_win_id"):
            hdr_h = max(self.header_canvas.winfo_height(), self.header_frame.winfo_reqheight(), 28)
            self.header_canvas.itemconfig(self.header_win_id, width=final_total_w, height=hdr_h)
        if hasattr(self, "table_win_id"):
            self.table_canvas.itemconfig(self.table_win_id, width=final_total_w)

        wrap_col_map = {
            "lbl_src": col_widths[1],
            "lbl_rel": col_widths[2],
            "lbl_action": col_widths[4],
            "lbl_dest": col_widths[5],
            "lbl_reason": col_widths[6],
        }
        for r in self.rendered_rows:
            for key, cw in wrap_col_map.items():
                lbl_w = r.get(key)
                if lbl_w and lbl_w.winfo_exists():
                    lbl_w.config(wraplength=max(cw - 14, 60))

    def _recalculate_summary_counts(self):
        """
        Recomputes item category tallies, total transfer payload bytes, deduplicated bytes
        saved, and net extra destination space needed (accounting for same-volume instant
        renames in Move mode vs byte-copying in Copy/cross-volume modes).
        """
        t = self.theme
        unique_cnt = 0
        conflict_cnt = 0
        same_cnt = 0
        gdup_cnt = 0
        payload_bytes = 0
        extra_dest_bytes_needed = 0
        dedup_saved_bytes = 0

        dest_root = os.path.expanduser(self.dest_folder.get().strip())
        op_mode = self.op_mode.get()
        apfs_clone = self.var_apfs_clone.get() and platform.system() == "Darwin"
        use_hardlink = self.var_hardlink_mode.get()

        for r in self.rows:
            kind = r["plan_kind"]
            ov = r.get("override_action")
            sz = r.get("size_bytes", 0)
            same_vol = are_on_same_volume(r["src_root"], dest_root) if dest_root else False

            if kind == "unique":
                unique_cnt += 1
            elif kind == "identical":
                same_cnt += 1
            elif kind == "global_dup":
                gdup_cnt += 1
            elif kind in ("conflict_rename", "conflict_skip"):
                conflict_cnt += 1

            if ov == "force_skip":
                continue

            if kind == "conflict_skip" and ov not in ("force_src_clean", "force_dst_clean", "force_overwrite"):
                continue

            if kind in ("identical", "global_dup") and ov not in (
                "force_keep_global",
                "force_src_clean",
                "force_dst_clean",
                "force_overwrite",
            ):
                dedup_saved_bytes += sz
                continue

            payload_bytes += sz
            # Same-volume Move is an atomic rename (~0 net space); hardlinks & APFS clones also use ~0 new blocks.
            if op_mode == "move" and same_vol:
                continue
            if (
                op_mode == "copy"
                and use_hardlink
                and same_vol
                and not r.get("is_package")
                and not r.get("is_symlink")
                and not r.get("is_empty_dir")
            ):
                continue
            if op_mode == "copy" and apfs_clone and same_vol and not r.get("is_symlink"):
                continue
            extra_dest_bytes_needed += sz

        ovr_cnt = sum(1 for r in self.rows if r.get("override_action"))
        issue_cnt = sum(1 for r in self.rows if r.get("preflight_error") or r.get("failed"))
        if hasattr(self, "seg_table_filter"):
            if self.rows:
                # Match the existing zero_size light-red palette on inactive pills, and keep #FCA5A5
                # when a zero-count pill is active on the dark slate (#475569) selection background.
                zero_fg = "#FCA5A5" if self.is_dark else "#EF4444"
                zero_active_fg = "#FCA5A5"
                filter_specs = [
                    ("all", f"All ({len(self.rows)})", len(self.rows) == 0),
                    ("unique", f"Unique ({unique_cnt})", unique_cnt == 0),
                    ("conflict_rename", f"(2) ({conflict_cnt})", conflict_cnt == 0),
                    ("identical", f"Same ({same_cnt + gdup_cnt})", (same_cnt + gdup_cnt) == 0),
                    ("global_dup", f"Global ({gdup_cnt})", gdup_cnt == 0),
                    ("override", f"Ovr ({ovr_cnt})", ovr_cnt == 0),
                    ("errors", f"Issues ({issue_cnt})", issue_cnt == 0),
                ]
                for opt_val, opt_lbl, is_zero in filter_specs:
                    self.seg_table_filter.set_option_label(opt_val, opt_lbl)
                    self.seg_table_filter.set_option_fg(
                        opt_val,
                        zero_fg if is_zero else None,
                        zero_active_fg if is_zero else None,
                    )
            else:
                for opt_val, opt_lbl in [
                    ("all", "All"),
                    ("unique", "Unique"),
                    ("conflict_rename", "(2) Conflicts"),
                    ("identical", "100% Same"),
                    ("global_dup", "Global"),
                    ("override", "Overrides"),
                    ("errors", "Issues"),
                ]:
                    self.seg_table_filter.set_option_label(opt_val, opt_lbl)
                    self.seg_table_filter.set_option_fg(opt_val, None, None)

        g_str = f"  |  Global Dup: {gdup_cnt}" if gdup_cnt else ""
        self._base_summary_text = (
            f"Files: {len(self.rows)}  |  Unique: {unique_cnt}  |  "
            f"(2): {conflict_cnt}  |  Same: {same_cnt}{g_str}"
        )
        self._refresh_checked_telemetry()

        dest_free_str = "--"
        free_b: int | None = None
        low_space = False
        if dest_root:
            try:
                anc = get_existing_ancestor(dest_root)
                if anc:
                    free_b = shutil.disk_usage(anc).free
                    dest_free_str = format_bytes(free_b)
                    if extra_dest_bytes_needed > free_b:
                        low_space = True
            except OSError:
                pass

        self._last_space_info = (extra_dest_bytes_needed, free_b, low_space)
        warn_tag = (
            f"  ⚠ NOT ENOUGH SPACE (-{format_bytes(extra_dest_bytes_needed - free_b)})"
            if (low_space and free_b is not None)
            else ""
        )
        self.lbl_disk_telemetry.config(
            text=(
                f"Payload: {format_bytes(payload_bytes)}  |  "
                f"Extra Req: {format_bytes(extra_dest_bytes_needed)}  |  "
                f"Dedup Saved: {format_bytes(dedup_saved_bytes)}  |  "
                f"Dest Free: {dest_free_str}{warn_tag}"
            ),
            fg=t["error_fg"] if low_space else t["prev_batch_fg"],
        )

    def _refresh_skipped_badge(self):
        t = self.theme
        total_skipped = sum(len(v) for v in self.last_scan_skipped_details.values())
        if total_skipped == 0:
            self.btn_skipped_summary.config(text="Skipped: 0", fg=t["fg_muted"])
        else:
            self.btn_skipped_summary.config(
                text=f"⚠ Skipped: {total_skipped}",
                fg=t["warn_fg"],
            )

    def open_skipped_details_dialog(self):
        total_skipped = sum(len(v) for v in self.last_scan_skipped_details.values())
        if total_skipped == 0:
            messagebox.showinfo(
                "No Skipped Items",
                "No files or folders were skipped during the last scan.",
                parent=self.root_window,
            )
            return

        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.title(f"Skipped & Guarded Items ({total_skipped})")
        dlg.geometry("760x480")
        dlg.configure(bg=t["bg"])
        dlg.transient(self.root_window)
        dlg.grab_set()

        tk.Label(
            dlg,
            text="Items flagged or skipped during Scan & Preview:",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(12, 6))

        btm = tk.Frame(dlg, bg=t["bg"], pady=10)
        btm.pack(side="bottom", fill="x", padx=14)

        box = tk.Frame(dlg, bg=t["entry_bg"], relief="solid", borderwidth=1)
        box.pack(fill="both", expand=True, padx=14, pady=4)

        lb = tk.Listbox(
            box,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            selectbackground=t["btn_accent_bg"],
            selectforeground="#FFFFFF",
            font=self.fonts["mono"],
            bd=0,
            highlightthickness=0,
        )
        lb.pack(side="left", fill="both", expand=True)
        sb = ttk.Scrollbar(box, orient="vertical", command=lb.yview)
        sb.pack(side="right", fill="y")
        lb.configure(yscrollcommand=sb.set)

        cat_labels = [
            ("locked", "LOCKED / READ-ONLY"),
            ("compat", "FS COMPATIBILITY"),
            ("broken_aliases", "BROKEN FINDER ALIAS"),
            ("icloud", "iCLOUD PLACEHOLDER"),
            ("partial", "PARTIAL DOWNLOAD"),
            ("office_temp", "OFFICE TEMP LOCK"),
            ("symlinks", "SYMLINK"),
            ("excluded", "EXCLUDED"),
        ]
        entries_paths: list[str] = []
        for key, label in cat_labels:
            for p in self.last_scan_skipped_details.get(key, []):
                lb.insert("end", f"[{label}]  {p}")
                entries_paths.append(p)

        def reveal_sel():
            sel = lb.curselection()
            if not sel:
                return
            raw_p = entries_paths[sel[0]]
            # Strip diagnostic suffixes (" -> target", " (broken)", " (Operation not permitted)") before locating on disk
            p = raw_p.split(" -> ", 1)[0].removesuffix(" (broken)")
            if not os.path.lexists(p) and " (" in p and p.endswith(")"):
                cand_p = p.rsplit(" (", 1)[0]
                if os.path.lexists(cand_p):
                    p = cand_p
            if os.path.lexists(p):
                open_in_system_file_manager(p, reveal_item=True)
            else:
                open_in_system_file_manager(os.path.dirname(p))

        btn_sk_rev = CustomButton(
            btm,
            text="📂 Reveal Selected in Finder",
            command=reveal_sel,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=10,
            pady=5,
        )
        btn_sk_rev.pack(side="left")
        ToolTip(btn_sk_rev, "Highlight the selected skipped item in Finder", t)

        btn_sk_cls = CustomButton(
            btm,
            text="Close",
            command=dlg.destroy,
            bg=t["btn_accent_bg"],
            fg="#FFFFFF",
            hover_bg=t["btn_accent_hover"],
            border_color=t["btn_accent_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        btn_sk_cls.pack(side="right")
        ToolTip(btn_sk_cls, "Close this skipped items list", t)

    def select_all_rows(self):
        for r in self.filtered_rows:
            if r.get("selectable", True):
                r["checked"] = True
                if r.get("chk_var"):
                    r["chk_var"].set(True)
        if self.var_view_mode.get() == "tree":
            self._refresh_tree_checkboxes()
        self._refresh_checked_telemetry()

    def deselect_all_rows(self):
        for r in self.filtered_rows:
            r["checked"] = False
            if r.get("chk_var"):
                r["chk_var"].set(False)
        if self.var_view_mode.get() == "tree":
            self._refresh_tree_checkboxes()
        self._refresh_checked_telemetry()

    def _lock_ui(self, lock: bool):
        self.is_busy = lock
        if lock:
            ToolTip.hide_active()
            self._hide_tree_tooltip()
        self._sync_placeholders()
        self._update_empty_state()
        if lock and hasattr(self, "btn_src_card_scan"):
            self.btn_src_card_scan.set_state("disabled")
        if lock and hasattr(self, "btn_src_ready_scan"):
            self.btn_src_ready_scan.set_state("disabled")
        state = "disabled" if lock else "normal"
        for b in self.left_controls + getattr(self, "source_queue_controls", []) + self.right_action_buttons:
            b.set_state(state)
        self.btn_stop.set_state("normal" if lock else "disabled")
        self.ent_dest.config(state=state)
        self.ent_cache_gb.config(state=state)
        self.ent_exclude_patterns.config(state=state)
        self.preset_menubtn.set_state(state)
        self.sym_policy_menu.set_state(state)
        self.suffix_style_menu.set_state(state)
        self.seg_op_mode.set_state(state)
        self.seg_structure_mode.set_state(state)
        self.seg_workspace_view.set_state(state)
        self.seg_view_mode.set_state(state)
        self.seg_table_filter.set_state(state)
        self.chk_protect_packages.config(state=state)
        self.chk_skip_hidden.config(state=state)
        self.chk_skip_partial_dl.config(state=state)
        self.chk_skip_office_temp.config(state=state)
        self.chk_auto_sanitize_names.config(state=state)
        self.chk_rename_older.config(state=state)
        self.chk_check_identical.config(state=state)
        if not lock:
            self._sync_subtoggle_state()
            self._sync_mode_suboptions()
            self._sync_view_mode_controls()
            if self.var_view_mode.get() == "tree":
                self._render_tree_view()
            else:
                self._render_current_page()
        else:
            self.chk_global_dedup.config(state="disabled")
            if hasattr(self, "chk_global_dedup_above"):
                self.chk_global_dedup_above.config(state="disabled")
            if hasattr(self, "global_levels_menu"):
                self.global_levels_menu.set_state("disabled")
            self.chk_strict_media_meta.config(state="disabled")
            self.chk_quick_prehash.config(state="disabled")
            self.seg_verify_engine.set_state("disabled")
            self.chk_use_hash_cache.config(state="disabled")
            self.chk_keep_empty_src_root.config(state="disabled")
            self.chk_include_empty_dirs.config(state="disabled")
            self.chk_apfs_clone.config(state="disabled")
            self.chk_hardlink_mode.config(state="disabled")
            self.chk_verify_cross_vol.config(state="disabled")
            self.btn_expand_all.set_state("disabled")
            self.btn_collapse_all.set_state("disabled")
            self.btn_prev_page.set_state("disabled")
            self.btn_next_page.set_state("disabled")
        self.chk_cache.config(state=state)
        self.chk_trash_uncached.config(state=state)
        self.refresh_swap_button_state()
        self._refresh_retry_button_state()
        if not lock:
            self._refresh_skipped_badge()
            self._refresh_action_states()
        else:
            self.btn_open_dest.set_state("disabled")
            self.btn_download_log.set_state("disabled")
            if hasattr(self, "export_format_menu"):
                self.export_format_menu.set_state("disabled")
            if hasattr(self, "btn_clear_search"):
                self.btn_clear_search.set_state("disabled")

    def stop_processing(self):
        if self.is_busy:
            self.stop_requested = True
            self.status_label.config(text="Stopping...", fg=self.theme["error_fg"])
            if self.progress_popup:
                self.progress_popup.lbl_status.config(text="Stopping... Please wait.")
            self.append_log("Stop requested by user...")

    # --- Per-Row & Bulk Overrides, Context Menu & Side-by-Side Inspector ---
    def _compute_resulting_dest_display(self, row: dict, override_code: str | None) -> str:
        if override_code == "force_skip":
            return "(Skipped - Override)"
        if row["plan_kind"] == "global_dup" and override_code != "force_keep_global":
            return "(Deduped - Exists Elsewhere)"
        if row["plan_kind"] == "identical" and not override_code:
            return "(Deduped - 100% Same)"
        if override_code == "force_src_clean" or override_code == "force_overwrite" or override_code == "force_keep_global":
            return row.get("dst_rel_path", "")
        if override_code == "force_dst_clean":
            sfx_style = self.var_conflict_suffix.get()
            if row.get("dst_numbered_rel") and (
                sfx_style != "source_tag" or str(row.get("default_plan_label", "")).startswith("Src Older")
            ):
                return row["dst_numbered_rel"]
            # Compute conflict preview path on demand when overriding an identical/skipped/source-tag row
            dst_file = row.get("dst_file", "")
            dest_root = os.path.expanduser(self.dest_folder.get().strip())
            if dst_file and dest_root:
                s_tag = os.path.basename(row.get("src_root", "").rstrip(os.sep)) or "Source"
                cand_path, _ = get_next_numbered_path(
                    os.path.dirname(dst_file),
                    os.path.basename(dst_file),
                    start_index=2,
                    suffix_style=sfx_style,
                    source_tag=s_tag,
                )
                return os.path.relpath(cand_path, dest_root)
            return row.get("dst_rel_path", "")
        return row.get("default_dst_display", row.get("dst_rel_path", ""))

    def _apply_row_override_internal(self, row: dict, override_code: str | None):
        row["override_action"] = override_code
        if override_code is None:
            row["plan_label"] = row["default_plan_label"]
            row["planned_dst_display"] = row.get("default_dst_display", row.get("dst_rel_path", ""))
        else:
            labels = {
                "force_skip": "[OVR] Skip This File",
                "force_src_clean": "[OVR] Src Clean; Dst -> Conflict",
                "force_dst_clean": "[OVR] Dst Clean; Src -> Conflict",
                "force_overwrite": "[OVR] Overwrite Dst (Cached)",
                "force_keep_global": "[OVR] Keep Both (Ignore Global Dup)",
            }
            row["plan_label"] = labels.get(override_code, override_code)
            row["planned_dst_display"] = self._compute_resulting_dest_display(row, override_code)

        t = self.theme
        lbl_act = row.get("lbl_action")
        if lbl_act and lbl_act.winfo_exists():
            lbl_act.config(text=row["plan_label"], fg=self._get_action_fg_color(row))
        lbl_dst = row.get("lbl_dest")
        if lbl_dst and lbl_dst.winfo_exists():
            disp = row["planned_dst_display"]
            lbl_dst.config(text=disp, fg=t["fg_muted"] if disp.startswith("(") else t["fg"])

    def _set_row_override(self, row: dict, override_code: str | None):
        self._apply_row_override_internal(row, override_code)
        self._recalculate_summary_counts()
        self._apply_table_filter()
        self.append_log(f"[Override] '{row['rel_path']}' -> {row['plan_label']}")

    def show_bulk_override_menu(self):
        if self.is_busy or not self.rows:
            return
        checked_rows = [r for r in self.filtered_rows if r.get("checked") and not r.get("merged")]
        if not checked_rows:
            messagebox.showinfo(
                "No Checked Rows",
                "Check one or more visible rows first to apply a Bulk Override.",
                parent=self.root_window,
            )
            return

        menu = self._create_popup_menu()
        menu.add_command(
            label=f"Applying to {len(checked_rows)} Checked Visible Row(s):",
            state="disabled",
        )
        menu.add_separator()
        menu.add_command(
            label="↺ Reset Selected to Auto (Global Rules)",
            command=lambda: self._apply_bulk_override(checked_rows, "auto"),
        )
        menu.add_command(
            label="⏭ Force Skip Selected",
            command=lambda: self._apply_bulk_override(checked_rows, "force_skip"),
        )
        menu.add_separator()
        menu.add_command(
            label="📏 Conflicts: Larger File Clean / Smaller -> Suffix",
            command=lambda: self._apply_bulk_override(checked_rows, "larger_wins"),
        )
        menu.add_command(
            label="📄 Conflicts: Source Clean / Target -> Suffix",
            command=lambda: self._apply_bulk_override(checked_rows, "force_src_clean"),
        )
        menu.add_command(
            label="📄 Conflicts: Target Clean / Source -> Suffix",
            command=lambda: self._apply_bulk_override(checked_rows, "force_dst_clean"),
        )
        menu.add_command(
            label="⚠ Conflicts: Overwrite Target (Backup to Cache)",
            command=lambda: self._apply_bulk_override(checked_rows, "force_overwrite"),
        )
        menu.add_separator()
        menu.add_command(
            label="📂 Global Dups: Keep Both Anyway (Ignore Cross-Folder Match)",
            command=lambda: self._apply_bulk_override(checked_rows, "force_keep_global"),
        )

        x = self.btn_bulk_override.winfo_rootx()
        y = self.btn_bulk_override.winfo_rooty() + self.btn_bulk_override.winfo_height()
        menu.tk_popup(x, y)

    def _apply_bulk_override(self, targets: list[dict], mode: str):
        changed = 0
        for row in targets:
            if row.get("merged"):
                continue
            if mode == "auto":
                self._apply_row_override_internal(row, None)
                changed += 1
            elif mode == "force_skip":
                self._apply_row_override_internal(row, "force_skip")
                changed += 1
            elif mode == "force_keep_global":
                if row["plan_kind"] == "global_dup":
                    self._apply_row_override_internal(row, "force_keep_global")
                    changed += 1
            elif mode in ("force_src_clean", "force_dst_clean", "force_overwrite"):
                if row.get("has_collision") and row["plan_kind"] != "global_dup":
                    self._apply_row_override_internal(row, mode)
                    changed += 1
            elif mode == "larger_wins":
                if row.get("has_collision") and row["plan_kind"] != "global_dup" and row.get("compare_path"):
                    cmp_p = row["compare_path"]
                    follow_links = self.var_symlink_policy.get() == "follow"
                    cmp_is_link = os.path.islink(cmp_p) and not follow_links
                    cmp_sz = get_path_size_bytes(
                        cmp_p,
                        is_package=(os.path.isdir(cmp_p) and not cmp_is_link),
                        is_symlink=cmp_is_link,
                        follow_symlinks=follow_links,
                    )
                    src_sz = row.get("size_bytes", 0)
                    if src_sz > cmp_sz:
                        self._apply_row_override_internal(row, "force_src_clean")
                    elif cmp_sz > src_sz:
                        self._apply_row_override_internal(row, "force_dst_clean")
                    else:
                        self._apply_row_override_internal(row, None)
                    changed += 1

        self._recalculate_summary_counts()
        self._apply_table_filter()
        self.append_log(f"[Bulk Override] Applied '{mode}' to {changed} row(s).")

    def _on_row_right_click(self, event, row: dict):
        if self.is_busy:
            return
        menu = self._create_popup_menu()
        menu.add_command(
            label="🔍 Inspect Side-by-Side / Diff / Capture Date",
            command=lambda: self.open_row_inspector(row),
        )
        menu.add_command(
            label="👁 Quick Look Source",
            command=lambda: open_quick_look(row["src_file"]),
        )
        compare_p = row.get("compare_path")
        if compare_p and os.path.lexists(compare_p):
            menu.add_command(
                label="👁 Quick Look Existing Target",
                command=lambda p=compare_p: open_quick_look(p),
            )
        menu.add_separator()
        menu.add_command(
            label="📂 Reveal Source in Finder",
            command=lambda: open_in_system_file_manager(row["src_file"], reveal_item=True),
        )
        if compare_p and os.path.lexists(compare_p):
            menu.add_command(
                label="📂 Reveal Target in Finder",
                command=lambda p=compare_p: open_in_system_file_manager(p, reveal_item=True),
            )
        menu.add_separator()
        menu.add_command(
            label="📋 Copy Source Path",
            command=lambda: self._copy_text_to_clipboard(row["src_file"], "Source Path"),
        )
        menu.add_command(
            label="📋 Copy Dest Path",
            command=lambda: self._copy_text_to_clipboard(row.get("dst_file", ""), "Dest Path"),
        )
        menu.add_command(
            label="📄 Copy File Name",
            command=lambda: self._copy_text_to_clipboard(os.path.basename(row["src_file"]), "File Name"),
        )
        menu.add_separator()
        menu.add_command(
            label="↺ Override: Auto (Global Rules)",
            command=lambda: self._set_row_override(row, None),
        )
        menu.add_command(
            label="⏭ Override: Skip This File",
            command=lambda: self._set_row_override(row, "force_skip"),
        )
        if row["plan_kind"] == "global_dup":
            menu.add_command(
                label="📂 Override: Keep Both (Ignore Global Match)",
                command=lambda: self._set_row_override(row, "force_keep_global"),
            )
        elif row.get("has_collision"):
            menu.add_command(
                label="📄 Override: Source Clean / Target -> Conflict Suffix",
                command=lambda: self._set_row_override(row, "force_src_clean"),
            )
            menu.add_command(
                label="📄 Override: Target Clean / Source -> Conflict Suffix",
                command=lambda: self._set_row_override(row, "force_dst_clean"),
            )
            menu.add_command(
                label="⚠ Override: Overwrite Target (Backup to Cache)",
                command=lambda: self._set_row_override(row, "force_overwrite"),
            )
        menu.tk_popup(event.x_root, event.y_root)

    def open_row_inspector(self, row: dict):
        if self.is_busy:
            return
        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.title(f"Inspect: {row['rel_path']}")
        scr_w = self.root_window.winfo_screenwidth()
        scr_h = self.root_window.winfo_screenheight()
        dlg_w = min(980, max(760, scr_w - 60))
        dlg_h = min(720, max(540, scr_h - 90))
        dlg.geometry(f"{dlg_w}x{dlg_h}")
        dlg.minsize(740, 500)
        dlg.configure(bg=t["bg"])
        dlg.transient(self.root_window)
        dlg.grab_set()

        temp_preview_files: list[str] = []
        photo_refs: list[tk.PhotoImage] = []

        def cleanup_and_close():
            for tf in temp_preview_files:
                try:
                    if os.path.exists(tf):
                        os.remove(tf)
                except OSError:
                    pass
            dlg.destroy()

        dlg.protocol("WM_DELETE_WINDOW", cleanup_and_close)

        tk.Label(
            dlg,
            text=f"File Comparison & Override — {row['rel_path']}",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(10, 4))

        tk.Label(
            dlg,
            text=f"Verification Verdict: {row['reason']}",
            bg=t["bg"],
            fg=t["prev_batch_fg"],
            font=self.fonts["control"],
            anchor="w",
            wraplength=dlg_w - 40,
            justify="left",
        ).pack(fill="x", padx=14, pady=(0, 6))

        src_p = row["src_file"]
        cmp_p = row.get("compare_path")
        is_pkg = row.get("is_package", False)
        follow_links = self.var_symlink_policy.get() == "follow"
        # In Follow mode, treat symlinks as their dereferenced target payloads during size/SHA comparisons.
        src_is_link = (row.get("is_symlink", False) or os.path.islink(src_p)) and not follow_links

        mdls_cache: dict[str, tuple[str, str, str, str]] = {}

        def cached_mdls(p: str) -> tuple[str, str, str, str]:
            if p not in mdls_cache:
                mdls_cache[p] = get_macos_spotlight_info(p)
            return mdls_cache[p]

        # --- Color-Coded Comparison Delta Badges ---
        delta_bar = tk.Frame(dlg, bg=t["card_bg"], relief="solid", borderwidth=1, padx=10, pady=6)
        delta_bar.pack(fill="x", padx=14, pady=(0, 8))

        def add_badge(text: str, color: str):
            tk.Label(
                delta_bar,
                text=text,
                bg=t["entry_bg"],
                fg=color,
                font=self.fonts["control_bold"],
                padx=8,
                pady=3,
                relief="solid",
                borderwidth=1,
            ).pack(side="left", padx=(0, 6))

        src_exists = os.path.lexists(src_p)
        cmp_exists = bool(cmp_p and os.path.lexists(cmp_p))

        src_digest = None
        cmp_digest = None
        if src_exists and cmp_exists:
            src_sz = get_path_size_bytes(src_p, is_package=is_pkg, is_symlink=src_is_link, follow_symlinks=follow_links)
            cmp_link = os.path.islink(cmp_p) and not follow_links
            cmp_pkg = os.path.isdir(cmp_p) and not cmp_link
            cmp_sz = get_path_size_bytes(cmp_p, is_package=cmp_pkg, is_symlink=cmp_link, follow_symlinks=follow_links)
            if src_sz == cmp_sz:
                add_badge(f"Size: Match ({format_bytes(src_sz)})", t["success_fg"])
            else:
                add_badge(f"Size: Differ ({format_bytes(src_sz)} vs {format_bytes(cmp_sz)})", t["error_fg"])

            try:
                s_st = os.stat(src_p) if follow_links or not src_is_link else os.lstat(src_p)
                c_st = os.stat(cmp_p) if follow_links or not cmp_link else os.lstat(cmp_p)
                if abs(s_st.st_mtime - c_st.st_mtime) <= 1.0:
                    add_badge("Modified: Match", t["success_fg"])
                else:
                    newer_lbl = "Src" if s_st.st_mtime > c_st.st_mtime else "Target"
                    add_badge(
                        f"Modified: {newer_lbl} +{format_time_delta(s_st.st_mtime, c_st.st_mtime)} newer",
                        t["warn_fg"],
                    )
            except OSError:
                pass

            s_x = get_xattr_signature(src_p, follow_symlinks=follow_links)
            c_x = get_xattr_signature(cmp_p, follow_symlinks=follow_links)
            if s_x == c_x:
                add_badge(f"Finder Tags/xattrs: Match ({len(s_x)})", t["success_fg"])
            else:
                add_badge(f"Finder Tags/xattrs: Differ ({len(s_x)} vs {len(c_x)})", t["warn_fg"])

            if not src_is_link and not cmp_link:
                _, _, s_dur, _ = cached_mdls(src_p)
                _, _, c_dur, _ = cached_mdls(cmp_p)
                if s_dur or c_dur:
                    if s_dur == c_dur:
                        add_badge(f"Duration: Match ({s_dur})", t["success_fg"])
                    else:
                        add_badge(f"Duration: Differ ({s_dur or 'N/A'} vs {c_dur or 'N/A'})", t["warn_fg"])

            if max(src_sz, cmp_sz) <= 50 * 1024 * 1024:
                try:
                    src_digest = compute_item_digest(
                        src_p, is_package=is_pkg, is_symlink=src_is_link, follow_symlinks=follow_links, hash_cache=self.hash_cache
                    )
                    cmp_digest = compute_item_digest(
                        cmp_p, is_package=cmp_pkg, is_symlink=cmp_link, follow_symlinks=follow_links, hash_cache=self.hash_cache
                    )
                    if src_digest == cmp_digest:
                        add_badge("SHA-256: 100% Match", t["success_fg"])
                    else:
                        add_badge("SHA-256: Mismatch", t["error_fg"])
                except Exception:
                    add_badge("SHA-256: Error", t["error_fg"])
            else:
                add_badge("SHA-256: >50 MB (Click card button)", t["fg_muted"])
        else:
            add_badge("Status: No Conflict (New Destination Path)", t["success_fg"])

        # --- Side-by-Side Cards (packed after bottom action bars so buttons never clip on 13" screens) ---
        cols_frame = tk.Frame(dlg, bg=t["bg"])
        cols_frame.grid_columnconfigure(0, weight=1)
        cols_frame.grid_columnconfigure(1, weight=1)
        cols_frame.grid_rowconfigure(0, weight=1)

        def make_thumb_if_image(item_path: str, max_px: int = 170) -> tk.PhotoImage | None:
            if platform.system() != "Darwin":
                return None
            ext = os.path.splitext(item_path)[1].lower()
            if ext not in IMAGE_PREVIEW_EXTS or not os.path.isfile(item_path):
                return None
            tmp_png = os.path.join(tempfile.gettempdir(), f"fm_thumb_{uuid.uuid4().hex[:8]}.png")
            try:
                res = subprocess.run(
                    ["/usr/bin/sips", "-s", "format", "png", "-Z", str(max_px), item_path, "--out", tmp_png],
                    capture_output=True,
                    timeout=4,
                )
                if res.returncode == 0 and os.path.exists(tmp_png):
                    temp_preview_files.append(tmp_png)
                    img = tk.PhotoImage(master=dlg, file=tmp_png)
                    photo_refs.append(img)
                    return img
            except Exception:
                pass
            return None

        def open_zoom_image(item_path: str):
            zoom_img = make_thumb_if_image(item_path, max_px=860)
            if zoom_img is None:
                open_quick_look(item_path)
                return
            z_win = tk.Toplevel(dlg)
            z_win.title(f"Zoom Preview — {os.path.basename(item_path)}")
            z_win.configure(bg=t["bg"])
            z_win.transient(dlg)

            # Transfer modal grab from the Inspector dialog to the zoom popup and restore it on close
            def close_zoom(event=None):
                try:
                    z_win.grab_release()
                except Exception:
                    pass
                if z_win.winfo_exists():
                    z_win.destroy()
                if dlg.winfo_exists():
                    dlg.grab_set()
                    dlg.focus_set()

            z_win.protocol("WM_DELETE_WINDOW", close_zoom)
            z_win.bind("<Escape>", close_zoom)
            tk.Label(z_win, image=zoom_img, bg=t["bg"]).pack(padx=10, pady=10)
            btn_z_cls = CustomButton(
                z_win,
                text="Close",
                command=close_zoom,
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=12,
                pady=4,
            )
            btn_z_cls.pack(pady=(0, 10))
            ToolTip(btn_z_cls, "Close full-size image preview (Esc)", t)
            z_win.grab_set()
            z_win.focus_set()

        def build_side_card(col_idx: int, title: str, item_path: str | None, pre_digest: str | None):
            card = tk.Frame(cols_frame, bg=t["card_bg"], relief="solid", borderwidth=1, padx=10, pady=8)
            card.grid(row=0, column=col_idx, sticky="nsew", padx=(0 if col_idx == 0 else 6, 6 if col_idx == 0 else 0))

            tk.Label(
                card,
                text=title,
                bg=t["card_bg"],
                fg=t["fg"],
                font=self.fonts["heading"],
                anchor="w",
            ).pack(fill="x", pady=(0, 4))

            card_wrap = max(240, (dlg_w // 2) - 85)
            if not item_path or not os.path.lexists(item_path):
                tk.Label(
                    card,
                    text="No conflicting file on disk / Destination path is free.",
                    bg=t["card_bg"],
                    fg=t["fg_muted"],
                    font=self.fonts["body"],
                    anchor="w",
                    wraplength=card_wrap,
                    justify="left",
                ).pack(fill="x")
                return

            item_is_link = os.path.islink(item_path)
            # Keep item_is_link for display labeling, but dereference size/digest calls in Follow mode.
            eff_item_is_link = item_is_link and not follow_links
            item_is_dir = os.path.isdir(item_path) and not eff_item_is_link
            item_is_alias = is_macos_alias(item_path)
            try:
                st = os.stat(item_path) if (follow_links or not item_is_link) else os.lstat(item_path)
            except OSError:
                st = os.lstat(item_path)
            sz = get_path_size_bytes(item_path, is_package=item_is_dir, is_symlink=eff_item_is_link, follow_symlinks=follow_links)
            birthtime = getattr(st, "st_birthtime", st.st_ctime if platform.system() == "Windows" else st.st_mtime)
            xattrs = get_xattr_signature(item_path, follow_symlinks=follow_links)
            tags_list = get_file_finder_tags(item_path, follow_symlinks=follow_links)
            cap_date, dims, dur_str, kind_str = cached_mdls(item_path) if not item_is_link else ("N/A", "", "", "")

            type_str = (
                "Symbolic Link"
                if item_is_link
                else ("macOS Finder Alias" if item_is_alias else ("macOS Package/Bundle" if item_is_dir else (kind_str or "Regular File")))
            )
            alias_line = ""
            if item_is_alias:
                a_target, a_stat, _ = resolve_shortcut_target(item_path, is_alias=True)
                alias_line = f"Alias Target ({a_stat}): {a_target}"

            media_parts = []
            if dims:
                media_parts.append(f"Dimensions: {dims}")
            if dur_str:
                media_parts.append(f"Duration: {dur_str}")

            info_lines = [
                f"Path: {item_path}",
                f"Type: {type_str}" + (f" -> {os.readlink(item_path)}" if item_is_link else ""),
            ]
            if alias_line:
                info_lines.append(alias_line)
            info_lines.append(f"Size: {format_bytes(sz)} ({sz:,} bytes)" + (f"  |  {' | '.join(media_parts)}" if media_parts else ""))
            info_lines.append(f"Modified: {format_timestamp_str(st.st_mtime)}  |  Created: {format_timestamp_str(birthtime)}")
            info_lines.append(f"Capture Date (mdls): {cap_date}  |  xattrs: {len(xattrs)}  |  Locked: {'Yes' if is_item_finder_locked(item_path) else 'No'}")
            if tags_list:
                info_lines.append(f"Finder Tags: {', '.join(tags_list)}")

            tk.Label(
                card,
                text="\n".join(info_lines),
                bg=t["card_bg"],
                fg=t["fg"],
                font=self.fonts["mono"],
                anchor="nw",
                justify="left",
                wraplength=card_wrap,
            ).pack(fill="x", pady=(0, 6))

            thumb = make_thumb_if_image(item_path)
            if thumb is not None:
                thumb_lbl = tk.Label(
                    card,
                    image=thumb,
                    bg=t["entry_bg"],
                    relief="solid",
                    borderwidth=1,
                    cursor="pointinghand" if platform.system() == "Darwin" else "hand2",
                )
                thumb_lbl.pack(pady=(0, 4))
                thumb_lbl.bind("<Button-1>", lambda e, p=item_path: open_zoom_image(p))
                ToolTip(thumb_lbl, "Click thumbnail to zoom full-size preview", t)

            def _safe_digest_str(p: str, d_flag: bool, l_flag: bool, truncate: bool = False) -> str:
                try:
                    d_hex = compute_item_digest(
                        p,
                        is_package=d_flag,
                        is_symlink=l_flag,
                        follow_symlinks=follow_links,
                        hash_cache=self.hash_cache,
                    )
                    return (d_hex[:40] + "...") if truncate else d_hex
                except Exception as e:
                    return f"(Unavailable: {e})"

            sha_var = tk.StringVar(
                value=(
                    pre_digest[:40] + "..."
                    if pre_digest
                    else (
                        _safe_digest_str(item_path, item_is_dir, eff_item_is_link, truncate=True)
                        if sz <= 50 * 1024 * 1024
                        else "(Click SHA-256 button to hash >50 MB item)"
                    )
                )
            )
            tk.Label(
                card,
                textvariable=sha_var,
                bg=t["entry_bg"],
                fg=t["prev_batch_fg"],
                font=self.fonts["mono"],
                anchor="w",
                padx=6,
                pady=3,
            ).pack(fill="x", pady=(0, 6))

            btns = tk.Frame(card, bg=t["card_bg"])
            btns.pack(fill="x")

            btn_ql = CustomButton(
                btns,
                text="👁 Quick Look",
                command=lambda p=item_path: open_quick_look(p),
                bg=t["btn_accent_bg"],
                fg="#FFFFFF",
                hover_bg=t["btn_accent_hover"],
                border_color=t["btn_accent_bg"],
                font=self.fonts["control_bold"],
                padx=8,
                pady=4,
            )
            btn_ql.pack(side="left", padx=(0, 4))
            ToolTip(btn_ql, "Open this file in macOS Quick Look", t)

            btn_card_rev = CustomButton(
                btns,
                text="📂 Reveal",
                command=lambda p=item_path: open_in_system_file_manager(p, reveal_item=True),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=8,
                pady=4,
            )
            btn_card_rev.pack(side="left", padx=(0, 4))
            ToolTip(btn_card_rev, "Highlight this item in Finder", t)

            btn_sha = CustomButton(
                btns,
                text="SHA-256",
                command=lambda p=item_path, v=sha_var, d_flag=item_is_dir, l_flag=eff_item_is_link: v.set(
                    _safe_digest_str(p, d_flag, l_flag, truncate=False)
                ),
                bg=t["btn_bg"],
                fg=t["btn_fg"],
                hover_bg=t["btn_hover"],
                border_color=t["border"],
                font=self.fonts["control"],
                padx=8,
                pady=4,
            )
            btn_sha.pack(side="left")
            ToolTip(btn_sha, "Compute and show the full SHA-256 checksum for this item", t)

        build_side_card(0, "📥 Incoming Source (Folder A)", src_p, src_digest)
        compare_title = (
            "🔍 Global Match Elsewhere"
            if row["plan_kind"] == "global_dup"
            else (
                "⚠ Colliding Earlier Source / Dest Target"
                if cmp_p != row["dst_file"]
                else "🎯 Existing Destination (Folder B)"
            )
        )
        build_side_card(1, compare_title, cmp_p, cmp_digest)

        # Anchor action buttons and override selector to the bottom FIRST so smaller screens never clip them
        btm = tk.Frame(dlg, bg=t["bg"], pady=6)
        btm.pack(side="bottom", fill="x", padx=14)

        ov_frame = tk.Frame(dlg, bg=t["card_bg"], relief="solid", borderwidth=1, padx=12, pady=8)
        ov_frame.pack(side="bottom", fill="x", padx=14, pady=(6, 4))

        tk.Label(
            ov_frame,
            text="Per-Row Resolution Override:",
            bg=t["card_bg"],
            fg=t["fg"],
            font=self.fonts["control_bold"],
        ).pack(side="left", padx=(0, 10))

        ov_var = tk.StringVar(value=row.get("override_action") or "auto")
        ov_choices = [("Auto", "auto"), ("Skip", "force_skip")]
        if row["plan_kind"] == "global_dup":
            ov_choices.append(("Keep Both (Ignore Global)", "force_keep_global"))
        elif row.get("has_collision"):
            ov_choices.extend([
                ("Src Clean", "force_src_clean"),
                ("Dst Clean", "force_dst_clean"),
                ("Overwrite (Cache)", "force_overwrite"),
            ])

        SegmentedControl(
            ov_frame,
            variable=ov_var,
            options=ov_choices,
            theme=t,
            font=self.fonts["control_bold"],
            padx=8,
            pady=4,
            equal_width=False,
        ).pack(side="left")

        def apply_and_close():
            chosen = ov_var.get()
            self._set_row_override(row, None if chosen == "auto" else chosen)
            cleanup_and_close()

        btn_ins_apply = CustomButton(
            btm,
            text="Apply Override",
            command=apply_and_close,
            bg=t["btn_accent_bg"],
            fg="#FFFFFF",
            hover_bg=t["btn_accent_hover"],
            border_color=t["btn_accent_bg"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=5,
        )
        btn_ins_apply.pack(side="right", padx=(6, 0))
        ToolTip(btn_ins_apply, "Save the selected resolution override for this row", t)

        btn_ins_cls = CustomButton(
            btm,
            text="Close",
            command=cleanup_and_close,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=12,
            pady=5,
        )
        btn_ins_cls.pack(side="right")
        ToolTip(btn_ins_cls, "Close inspector without changing override", t)

        # --- Inline Unified Text Diff Panel (for text/code/config files <= 1 MB) ---
        if src_exists and cmp_exists and os.path.isfile(src_p) and os.path.isfile(cmp_p):
            ext_s = os.path.splitext(src_p)[1].lower()
            ext_c = os.path.splitext(cmp_p)[1].lower()
            if (ext_s in TEXT_DIFF_EXTS or ext_c in TEXT_DIFF_EXTS) and max(os.path.getsize(src_p), os.path.getsize(cmp_p)) <= 1024 * 1024:
                try:
                    with open(src_p, "r", encoding="utf-8", errors="replace") as fs:
                        src_lines = fs.readlines()
                    with open(cmp_p, "r", encoding="utf-8", errors="replace") as fc:
                        cmp_lines = fc.readlines()
                    diff_lines = list(
                        difflib.unified_diff(
                            cmp_lines,
                            src_lines,
                            fromfile="Existing Target",
                            tofile="Incoming Source",
                            n=2,
                        )
                    )
                    diff_wrap = tk.Frame(dlg, bg=t["card_bg"], relief="solid", borderwidth=1, padx=8, pady=6)
                    diff_wrap.pack(side="bottom", fill="x", padx=14, pady=(4, 4))
                    tk.Label(
                        diff_wrap,
                        text="Inline Text Diff (Target -> Source):",
                        bg=t["card_bg"],
                        fg=t["fg"],
                        font=self.fonts["control_bold"],
                        anchor="w",
                    ).pack(fill="x")
                    diff_txt = tk.Text(
                        diff_wrap,
                        height=6,
                        bg=t["log_bg"],
                        fg=t["log_fg"],
                        font=self.fonts["log"],
                        wrap="none",
                        bd=0,
                    )
                    diff_txt.pack(fill="x", pady=(3, 0))
                    diff_txt.tag_configure("add", foreground=t["success_fg"])
                    diff_txt.tag_configure("del", foreground=t["error_fg"])
                    diff_txt.tag_configure("hdr", foreground=t["prev_batch_fg"])
                    if not diff_lines:
                        diff_txt.insert("end", "Text contents are 100% identical.\n", "add")
                    else:
                        for ln in diff_lines[:250]:
                            tag = "hdr" if ln.startswith(("@@", "---", "+++")) else ("add" if ln.startswith("+") else ("del" if ln.startswith("-") else None))
                            diff_txt.insert("end", ln, tag)
                        if len(diff_lines) > 250:
                            diff_txt.insert("end", f"\n... ({len(diff_lines) - 250} more diff lines truncated) ...\n", "hdr")
                    diff_txt.config(state="disabled")
                except Exception as e:
                    self.append_log(f"[Inspector Diff Error] {e}")

        cols_frame.pack(side="top", fill="both", expand=True, padx=14, pady=4)

    # --- Step 1: Recursive Scan & Preview ---
    def start_scan_thread(self):
        err = self._validate_paths()
        if err:
            messagebox.showerror("Invalid Paths", err, parent=self.root_window)
            return

        dest_root = os.path.expanduser(self.dest_folder.get().strip())
        # Safety check: warn before scanning if 'Contents Only' would drop Level-2 files into
        # Destination root despite matching subfolders in Destination or multiple Source folders.
        if self.var_structure_mode.get() == "nested":
            dir_sources = [
                sp for sp in self.source_folders
                if os.path.isdir(sp)
                and not os.path.islink(sp)
                and not (self.var_protect_packages.get() and is_macos_package(sp))
            ]
            matching_names = []
            if dir_sources and os.path.isdir(dest_root):
                dest_cs = is_path_case_sensitive(dest_root)
                try:
                    dest_subdirs = {
                        (d if dest_cs else d.lower())
                        for d in os.listdir(dest_root)
                        if os.path.isdir(os.path.join(dest_root, d))
                    }
                except OSError:
                    dest_subdirs = set()
                for s in dir_sources:
                    bname = os.path.basename(s.rstrip(os.sep))
                    key = bname if dest_cs else bname.lower()
                    if bname and key in dest_subdirs and bname not in matching_names:
                        matching_names.append(bname)
            if matching_names:
                preview_list = "\n".join(f"  • {n}" for n in matching_names[:8])
                if len(matching_names) > 8:
                    preview_list += f"\n  ... and {len(matching_names) - 8} more"
                ans = messagebox.askyesnocancel(
                    "Matching Subfolder(s) Found in Destination",
                    f"Destination already contains subfolder(s) matching your Source folder name(s):\n\n"
                    f"{preview_list}\n\n"
                    f"'Contents Only' mode would drop files into:\n"
                    f"  {dest_root}  (Level 1)\n"
                    f"instead of merging into:\n"
                    f"  {os.path.join(dest_root, matching_names[0])}  (Level 2).\n\n"
                    f"Switch Folder Structure to 'Match Folders' now?\n"
                    f"  • Yes = Switch to Match Folders (merge into matching subfolders)\n"
                    f"  • No = Keep Contents Only (Level 1)\n"
                    f"  • Cancel = Abort Scan",
                    parent=self.root_window,
                )
                if ans is None:
                    return
                if ans is True:
                    self.var_structure_mode.set("match_folders")
                    self.append_log(
                        f"[Structure] Switched to 'Match Folders' for {', '.join(matching_names[:4])}."
                    )
            elif len(dir_sources) >= 2:
                first_name = os.path.basename(dir_sources[0].rstrip(os.sep))
                ans = messagebox.askyesnocancel(
                    "Multiple Source Folders in 'Contents Only' Mode",
                    f"You have {len(dir_sources)} Source folders queued with 'Contents Only' selected.\n\n"
                    f"'Contents Only' strips each Source folder's own name, placing files directly in:\n"
                    f"  {dest_root}  (Level 1)\n"
                    f"instead of keeping Level-2 folders like:\n"
                    f"  {os.path.join(dest_root, first_name)}\n\n"
                    f"Switch Folder Structure to 'Match Folders'?\n"
                    f"  • Yes = Switch to Match Folders (keep Level-2 folder names)\n"
                    f"  • No = Keep Contents Only (merge contents into Level 1)\n"
                    f"  • Cancel = Abort Scan",
                    parent=self.root_window,
                )
                if ans is None:
                    return
                if ans is True:
                    self.var_structure_mode.set("match_folders")
                    self.append_log("[Structure] Switched to 'Match Folders' for multi-folder merge.")

        if self._multi_picker_active:
            self._close_inline_multi_picker()
        self._set_workspace_view("preview")
        self._save_ui_prefs()
        self._clear_preview_table()
        if self._multi_picker_active:
            self._close_inline_multi_picker()
        self._set_workspace_view("preview")
        self.stop_requested = False
        self._lock_ui(True)
        self.progress_var.set(0)

        raw_patterns = [
            p.strip() for p in self.var_exclude_patterns.get().split(",") if p.strip()
        ]

        # Snapshot Tkinter variables on the main thread before spawning the worker thread
        scan_cfg = {
            "sources": list(self.source_folders),
            "dest_root": dest_root,
            "rename_older": self.var_rename_older.get(),
            "check_identical": self.var_check_identical.get(),
            "global_dedup": self.var_global_dedup.get(),
            "global_dedup_above": self.var_global_dedup_above.get(),
            "global_dedup_levels": self.var_global_dedup_levels.get(),
            "strict_meta_types": self.var_strict_media_meta.get(),
            "use_openrsync": self.var_verify_engine.get() == "dual",
            "use_quick_prehash": self.var_quick_prehash.get(),
            "use_hash_cache": self.var_use_hash_cache.get(),
            "conflict_suffix": self.var_conflict_suffix.get(),
            "op_mode": self.op_mode.get(),
            "structure_mode": self.var_structure_mode.get(),
            "flatten": self.var_structure_mode.get() == "flatten",
            "include_empty_dirs": self.var_include_empty_dirs.get(),
            "protect_packages": self.var_protect_packages.get(),
            "symlink_policy": self.var_symlink_policy.get(),
            "skip_hidden": self.var_skip_hidden.get(),
            "skip_partial_dl": self.var_skip_partial_dl.get(),
            "skip_office_temp": self.var_skip_office_temp.get(),
            "auto_sanitize": self.var_auto_sanitize_names.get(),
            "prev_scan_snapshot": dict(self.prev_scan_snapshot),
            "prev_merged_map": dict(self.prev_merged_map),
            "exclude_patterns": raw_patterns,
            "scan_signature": self._get_scan_signature(),
        }

        self.status_label.config(text="Scanning nested folders...", fg=self.theme["fg"])
        threading.Thread(target=self._scan_worker, args=(scan_cfg,), daemon=True).start()

    def _scan_worker(self, scan_cfg: dict):
        with MacSleepInhibitor():
            try:
                self._scan_worker_impl(scan_cfg)
            except Exception as e:
                self.append_log(f"[Scan Fatal Error] {e}")
                self.root_window.after(
                    0,
                    self._on_scan_complete,
                    [],
                    {
                        "icloud": [],
                        "symlinks": [],
                        "broken_aliases": [],
                        "excluded": [],
                        "partial": [],
                        "office_temp": [],
                        "locked": [],
                        "compat": [],
                    },
                    {},
                    0.0,
                )

    def _scan_worker_impl(self, scan_cfg: dict):
        sources_snapshot = scan_cfg["sources"]
        dest_root = scan_cfg["dest_root"]
        rename_older = scan_cfg["rename_older"]
        check_identical = scan_cfg["check_identical"]
        global_dedup = scan_cfg["global_dedup"] and check_identical
        global_dedup_above = bool(scan_cfg.get("global_dedup_above")) and global_dedup
        try:
            global_levels_above = max(1, int(scan_cfg.get("global_dedup_levels", 1) or 1))
        except (TypeError, ValueError):
            global_levels_above = 1
        strict_meta_types = scan_cfg["strict_meta_types"]
        use_openrsync = scan_cfg["use_openrsync"]
        use_quick_prehash = scan_cfg["use_quick_prehash"]
        use_hash_cache = scan_cfg["use_hash_cache"]
        conflict_suffix = scan_cfg["conflict_suffix"]
        op_mode = scan_cfg["op_mode"]
        structure_mode = scan_cfg.get(
            "structure_mode",
            "flatten" if scan_cfg.get("flatten") else "nested",
        )
        flatten = structure_mode == "flatten"
        match_folders = structure_mode == "match_folders"
        include_empty_dirs = scan_cfg["include_empty_dirs"] and not flatten
        protect_packages = scan_cfg["protect_packages"]
        symlink_policy = scan_cfg["symlink_policy"]
        follow_symlinks = symlink_policy == "follow"
        skip_hidden = scan_cfg["skip_hidden"]
        skip_partial_dl = scan_cfg["skip_partial_dl"]
        skip_office_temp = scan_cfg["skip_office_temp"]
        auto_sanitize = scan_cfg["auto_sanitize"]
        prev_snap = scan_cfg["prev_scan_snapshot"]
        prev_merged = scan_cfg["prev_merged_map"]
        exclude_patterns = scan_cfg["exclude_patterns"]

        self.hash_cache.load_into_memory(enabled=use_hash_cache)
        dest_real = os.path.realpath(dest_root)
        dest_case_sensitive = is_path_case_sensitive(dest_root)
        dest_fs_type = get_volume_fs_type(dest_root)
        src_fs_types = {s: get_volume_fs_type(s) for s in sources_snapshot}
        any_coarse_fs = dest_fs_type in COARSE_MTIME_FS or any(
            fs in COARSE_MTIME_FS for fs in src_fs_types.values()
        )
        scan_start_t = time.monotonic()
        scan_stop_check = lambda: self.stop_requested

        # Time-throttled UI dispatcher prevents flooding Tkinter's event loop on huge trees
        last_ui_prog_t = [0.0]

        def emit_progress_throttled(msg: str, pct: float, force: bool = False):
            now_t = time.monotonic()
            if force or (now_t - last_ui_prog_t[0] >= 0.08):
                last_ui_prog_t[0] = now_t
                self.root_window.after(0, self._update_progress, msg, pct)

        def _stat_for_cache(path: str) -> os.stat_result:
            if follow_symlinks:
                try:
                    return os.stat(path)
                except OSError:
                    pass
            return os.lstat(path)

        skipped_details: dict[str, list[str]] = {
            "icloud": [],
            "symlinks": [],
            "broken_aliases": [],
            "excluded": [],
            "partial": [],
            "office_temp": [],
            "locked": [],
            "compat": [],
        }

        def matches_exclude(entry_name: str) -> str | None:
            if skip_hidden and entry_name.startswith("."):
                return "hidden dotfile/folder"
            low = entry_name.lower()
            for pat in exclude_patterns:
                if fnmatch.fnmatchcase(entry_name, pat) or fnmatch.fnmatchcase(low, pat.lower()):
                    return f"excluded pattern '{pat}'"
            return None

        emit_progress_throttled("Discovering source files & packages...", 1.0, force=True)

        # Instant top-level scandir count gives smooth 1% -> 10% discovery feedback with zero extra traversal
        top_dir_total = 0
        for s_r in sources_snapshot:
            if os.path.isdir(s_r) and not os.path.islink(s_r):
                try:
                    top_dir_total += sum(1 for _ in os.scandir(s_r))
                except OSError:
                    pass
            else:
                top_dir_total += 1
        top_dir_seen: set[str] = set()

        # Phase 1: Walk Sources with symlink policy & cycle guard (dev, inode) when follow_symlinks=True
        discovered = []  # (src_root, full_src, rel_path, dst_rel_path, is_pkg, is_symlink, is_empty_dir, size_bytes)
        visited_real_dirs: set[tuple[int, int]] = set()

        for src_root in sources_snapshot:
            if self.stop_requested:
                break
            # Handle individually queued symlinks, atomic macOS packages, and regular files directly.
            if os.path.islink(src_root):
                fname = os.path.basename(src_root.rstrip(os.sep)) or src_root
                if symlink_policy == "skip":
                    skipped_details["symlinks"].append(src_root)
                    self.append_log(f"Skipped symlink (safety): {src_root}")
                    continue
                if symlink_policy == "preserve":
                    sz = get_path_size_bytes(src_root, is_symlink=True)
                    discovered.append((src_root, src_root, fname, fname, False, True, False, sz))
                    continue
                if not os.path.exists(src_root):
                    skipped_details["symlinks"].append(f"{src_root} (broken)")
                    self.append_log(f"Skipped broken symlink: {src_root}")
                    continue
                if os.path.isdir(src_root):
                    if op_mode == "move" or (protect_packages and is_macos_package(src_root)):
                        sz = get_path_size_bytes(src_root, is_package=True, follow_symlinks=True)
                        discovered.append((src_root, src_root, fname, fname, True, False, False, sz))
                        continue
                else:
                    sz = get_path_size_bytes(src_root, follow_symlinks=True)
                    discovered.append((src_root, src_root, fname, fname, False, False, False, sz))
                    continue
            elif protect_packages and os.path.isdir(src_root) and is_macos_package(src_root):
                fname = os.path.basename(src_root.rstrip(os.sep)) or src_root
                sz = get_path_size_bytes(src_root, is_package=True, follow_symlinks=follow_symlinks)
                discovered.append((src_root, src_root, fname, fname, True, False, False, sz))
                continue
            elif not os.path.isdir(src_root):
                fname = os.path.basename(src_root)
                if is_ignored_junk_file(fname):
                    continue
                if is_icloud_placeholder(fname):
                    skipped_details["icloud"].append(src_root)
                    self.append_log(f"Skipped undownloaded iCloud placeholder: {src_root}")
                    continue
                if skip_partial_dl and is_partial_download_file(fname):
                    skipped_details["partial"].append(src_root)
                    self.append_log(f"Skipped partial download file: {src_root}")
                    continue
                if skip_office_temp and is_office_temp_file(fname):
                    skipped_details["office_temp"].append(src_root)
                    self.append_log(f"Skipped Office/LibreOffice temp lock file: {src_root}")
                    continue
                excl_reason = matches_exclude(fname)
                if excl_reason:
                    skipped_details["excluded"].append(src_root)
                    continue
                if os.path.isfile(src_root):
                    sz = get_path_size_bytes(src_root, is_symlink=False, follow_symlinks=follow_symlinks)
                    discovered.append((src_root, src_root, fname, fname, False, False, False, sz))
                continue

            # Preserve the selected Source root folder's own name as the first destination level
            # in 'match_folders' mode so Src/Photos/* lands inside Dest/Photos/* (Level 2).
            src_folder_name = os.path.basename(src_root.rstrip(os.sep)) if match_folders else ""

            def _make_dst_rel(raw_rel: str, _sfn: str = src_folder_name) -> str:
                if flatten:
                    return os.path.basename(raw_rel.rstrip(os.sep)) or raw_rel
                if match_folders and _sfn:
                    return os.path.join(_sfn, raw_rel)
                return raw_rel

            def _on_src_walk_error(os_err: OSError, _root=src_root):
                bad_p = getattr(os_err, "filename", None) or _root
                err_msg = f"{bad_p} ({os_err.strerror or os_err})"
                skipped_details["locked"].append(err_msg)
                self.append_log(f"[Scan Read Error] Unreadable folder skipped: {err_msg}")

            for dirpath, dirnames, filenames in os.walk(
                src_root, topdown=True, onerror=_on_src_walk_error, followlinks=follow_symlinks
            ):
                if self.stop_requested:
                    break
                rel_dp = os.path.relpath(dirpath, src_root)
                if rel_dp != ".":
                    top_seg = f"{src_root}::{rel_dp.split(os.sep, 1)[0]}"
                    if top_seg not in top_dir_seen:
                        top_dir_seen.add(top_seg)
                disc_pct = 1.0 + (min(len(top_dir_seen), max(top_dir_total, 1)) / max(top_dir_total, 1)) * 9.0
                emit_progress_throttled(
                    f"Discovering ({len(discovered):,} items found)... {os.path.basename(dirpath)}",
                    min(disc_pct, 9.5),
                )

                if follow_symlinks:
                    try:
                        dst_st = os.stat(dirpath)
                        dir_id = (dst_st.st_dev, dst_st.st_ino)
                        if dir_id in visited_real_dirs:
                            dirnames[:] = []
                            continue
                        visited_real_dirs.add(dir_id)
                    except OSError:
                        dirnames[:] = []
                        continue

                kept_dirnames = []
                for dname in sorted(dirnames):
                    full_dir = os.path.join(dirpath, dname)
                    is_dlink = os.path.islink(full_dir)
                    if is_dlink:
                        if symlink_policy == "skip":
                            skipped_details["symlinks"].append(full_dir)
                            self.append_log(f"Skipped symlink directory (safety): {full_dir}")
                            continue
                        if symlink_policy == "preserve":
                            rel_link = os.path.relpath(full_dir, src_root)
                            dst_rel_link = _make_dst_rel(rel_link)
                            sz = get_path_size_bytes(full_dir, is_symlink=True)
                            discovered.append((src_root, full_dir, rel_link, dst_rel_link, False, True, False, sz))
                            continue
                        # follow_symlinks == True: handle broken symlink cleanly before descending
                        if not os.path.exists(full_dir):
                            skipped_details["symlinks"].append(f"{full_dir} (broken)")
                            self.append_log(f"Skipped broken directory symlink: {full_dir}")
                            continue
                        # In Move mode, treat a followed directory symlink as an atomic unit so Move
                        # copies its target into Destination and unlinks ONLY the symlink (never
                        # deleting files inside the external target directory).
                        if op_mode == "move":
                            rel_dir_lnk = os.path.relpath(full_dir, src_root)
                            dst_rel_dir_lnk = _make_dst_rel(rel_dir_lnk)
                            sz = get_path_size_bytes(full_dir, is_package=True, follow_symlinks=True)
                            discovered.append((src_root, full_dir, rel_dir_lnk, dst_rel_dir_lnk, True, False, False, sz))
                            continue

                    excl_reason = matches_exclude(dname)
                    if excl_reason:
                        skipped_details["excluded"].append(full_dir)
                        continue
                    if protect_packages and is_macos_package(full_dir):
                        rel_pkg = os.path.relpath(full_dir, src_root)
                        dst_rel_pkg = _make_dst_rel(rel_pkg)
                        sz = get_path_size_bytes(full_dir, is_package=True, follow_symlinks=follow_symlinks)
                        discovered.append((src_root, full_dir, rel_pkg, dst_rel_pkg, True, False, False, sz))
                        continue
                    kept_dirnames.append(dname)
                dirnames[:] = kept_dirnames

                real_files_here = []
                for fname in sorted(filenames):
                    if is_ignored_junk_file(fname):
                        continue
                    full_src = os.path.join(dirpath, fname)
                    if is_icloud_placeholder(fname):
                        skipped_details["icloud"].append(full_src)
                        self.append_log(f"Skipped undownloaded iCloud placeholder: {full_src}")
                        continue
                    if skip_partial_dl and is_partial_download_file(fname):
                        skipped_details["partial"].append(full_src)
                        self.append_log(f"Skipped partial download file: {full_src}")
                        continue
                    if skip_office_temp and is_office_temp_file(fname):
                        skipped_details["office_temp"].append(full_src)
                        self.append_log(f"Skipped Office/LibreOffice temp lock file: {full_src}")
                        continue

                    is_flink = os.path.islink(full_src)
                    if is_flink:
                        if symlink_policy == "skip":
                            skipped_details["symlinks"].append(full_src)
                            self.append_log(f"Skipped symlink (safety): {full_src}")
                            continue
                        if symlink_policy == "follow" and not os.path.exists(full_src):
                            skipped_details["symlinks"].append(f"{full_src} (broken)")
                            self.append_log(f"Skipped broken symlink: {full_src}")
                            continue

                    excl_reason = matches_exclude(fname)
                    if excl_reason:
                        skipped_details["excluded"].append(full_src)
                        continue

                    if (is_flink and symlink_policy == "preserve") or os.path.isfile(full_src):
                        real_files_here.append((full_src, fname, is_flink and symlink_policy == "preserve"))

                for full_src, fname, preserved_link in real_files_here:
                    rel_path = os.path.relpath(full_src, src_root)
                    dst_rel_path = _make_dst_rel(rel_path)
                    sz = get_path_size_bytes(full_src, is_symlink=preserved_link, follow_symlinks=follow_symlinks)
                    discovered.append((src_root, full_src, rel_path, dst_rel_path, False, preserved_link, False, sz))

                if include_empty_dirs and not real_files_here and not dirnames:
                    # Verify on disk via os.scandir that zero non-junk items exist inside `dirpath`,
                    # preventing folders that hold macOS packages, .icloud placeholders, or excluded
                    # globs from being falsely treated as empty directories.
                    dir_truly_empty = True
                    try:
                        with os.scandir(dirpath) as chk_it:
                            for chk_entry in chk_it:
                                if not is_ignored_junk_file(chk_entry.name):
                                    dir_truly_empty = False
                                    break
                    except OSError:
                        dir_truly_empty = False
                    if dir_truly_empty:
                        if os.path.realpath(dirpath) != os.path.realpath(src_root):
                            rel_dir = os.path.relpath(dirpath, src_root)
                            discovered.append((src_root, dirpath, rel_dir, _make_dst_rel(rel_dir), False, False, True, 0))
                        elif match_folders and src_folder_name:
                            discovered.append((src_root, dirpath, src_folder_name, src_folder_name, False, False, True, 0))

            if self.stop_requested:
                break

        # Optional Global Destination Index (size-bucketed for fast path-independent duplicate detection)
        global_search_root = dest_root
        if global_dedup_above:
            global_search_root, g_climbed, g_clamp_note = resolve_global_dedup_root(
                dest_root, global_levels_above
            )
            self.append_log(
                f"[Global Dedup] Parent-level scope: {g_climbed} level(s) above Dest -> '{global_search_root}'"
                + (f" ({g_clamp_note})" if g_clamp_note else "")
            )

        global_cs = is_path_case_sensitive(global_search_root)
        dest_size_map: dict[int, list[tuple[str, bool, bool]]] = {}
        if global_dedup and os.path.isdir(global_search_root) and not self.stop_requested:
            emit_progress_throttled("Indexing Destination scope for Global Dedup...", 8.0, force=True)
            dest_visited_dirs: set[tuple[int, int]] = set()
            # Never index inside queued Source folders, Undo Cache/App Data, Trash, macOS ~/Library, or volume system metadata
            extra_excluded_dirs = list(sources_snapshot) + [APP_DATA_DIR] + list(LEGACY_APP_DATA_DIRS)
            if platform.system() == "Darwin":
                home_lib = os.path.realpath(os.path.expanduser("~/Library"))
                dest_norm_chk = os.path.normcase(dest_real)
                lib_norm_chk = os.path.normcase(home_lib)
                if os.path.isdir(home_lib) and not (
                    dest_norm_chk == lib_norm_chk
                    or dest_norm_chk.startswith(lib_norm_chk + os.sep)
                ):
                    extra_excluded_dirs.append(home_lib)
            excluded_global_reals = [
                normalize_collision_key(os.path.realpath(p), global_cs)
                for p in extra_excluded_dirs
                if p
            ]
            excluded_global_prefixes = [
                p if p.endswith(os.sep) else p + os.sep for p in excluded_global_reals
            ]
            # Exclude individually queued source files so sibling queued files inside a shared
            # parent folder never match each other when Parent Levels Above Dest is enabled.
            excluded_global_file_reals = {
                normalize_collision_key(os.path.abspath(s) if os.path.islink(s) else os.path.realpath(s), global_cs)
                for s in sources_snapshot
                if os.path.islink(s) or not os.path.isdir(s)
            }
            skip_system_dirnames = {
                ".Trash",
                ".Trashes",
                "$RECYCLE.BIN",
                ".Spotlight-V100",
                ".fseventsd",
                ".TemporaryItems",
            }
            try:
                global_root_dev = os.stat(global_search_root).st_dev
            except OSError:
                global_root_dev = None

            def _is_excluded_global_dir(cand_dir: str, dir_name: str) -> bool:
                if dir_name in skip_system_dirnames:
                    return True
                try:
                    c_real = normalize_collision_key(os.path.realpath(cand_dir), global_cs)
                except OSError:
                    return True
                for ex_r, ex_pref in zip(excluded_global_reals, excluded_global_prefixes):
                    if c_real == ex_r or c_real.startswith(ex_pref):
                        return True
                if global_root_dev is not None:
                    try:
                        if os.stat(cand_dir).st_dev != global_root_dev:
                            return True
                    except OSError:
                        return True
                return False

            def _on_dst_walk_error(os_err: OSError):
                bad_p = getattr(os_err, "filename", None) or global_search_root
                err_msg = f"{bad_p} ({os_err.strerror or os_err})"
                skipped_details["locked"].append(err_msg)
                self.append_log(f"[Global Index Read Error] Unreadable folder: {err_msg}")

            for dp, dnames, fns in os.walk(
                global_search_root, topdown=True, onerror=_on_dst_walk_error, followlinks=follow_symlinks
            ):
                if self.stop_requested:
                    break
                emit_progress_throttled(
                    f"Indexing Global Dedup ({len(dest_size_map):,} size buckets)... {os.path.basename(dp)}",
                    8.5,
                )
                if follow_symlinks:
                    try:
                        st_d = os.stat(dp)
                        d_id = (st_d.st_dev, st_d.st_ino)
                        if d_id in dest_visited_dirs:
                            dnames[:] = []
                            continue
                        dest_visited_dirs.add(d_id)
                    except OSError:
                        dnames[:] = []
                        continue

                kept_d = []
                for dn in dnames:
                    fd = os.path.join(dp, dn)
                    if os.path.islink(fd) and not follow_symlinks:
                        continue
                    if _is_excluded_global_dir(fd, dn):
                        continue
                    if protect_packages and is_macos_package(fd):
                        sz_p = get_path_size_bytes(fd, is_package=True, follow_symlinks=follow_symlinks)
                        if sz_p > 0:
                            dest_size_map.setdefault(sz_p, []).append((fd, True, False))
                        continue
                    kept_d.append(dn)
                dnames[:] = kept_d

                for fn in fns:
                    if is_ignored_junk_file(fn) or is_icloud_placeholder(fn):
                        continue
                    fp = os.path.join(dp, fn)
                    fp_norm = normalize_collision_key(os.path.abspath(fp) if os.path.islink(fp) else os.path.realpath(fp), global_cs)
                    if fp_norm in excluded_global_file_reals:
                        continue
                    is_l = os.path.islink(fp)
                    if is_l and symlink_policy == "skip":
                        continue
                    if is_l and symlink_policy == "follow" and not os.path.exists(fp):
                        continue
                    if (is_l and symlink_policy == "preserve") or os.path.isfile(fp):
                        sz_f = get_path_size_bytes(
                            fp, is_symlink=(is_l and symlink_policy == "preserve"), follow_symlinks=follow_symlinks
                        )
                        if sz_f > 0:
                            dest_size_map.setdefault(sz_f, []).append(
                                (fp, False, is_l and symlink_policy == "preserve")
                            )

        sanitized_map: dict[int, tuple[str, bool]] = {}
        for idx_s, (_, _, _, raw_dst_rel, _, _, _, _) in enumerate(discovered):
            if auto_sanitize:
                sanitized_map[idx_s] = sanitize_rel_path_for_fs(raw_dst_rel, dest_fs_type)
            else:
                sanitized_map[idx_s] = (raw_dst_rel, False)

        # Phase 2: Parallel pre-hashing of colliding & size-matched candidate files on M1 cores
        # Only files that collide with a matching size/type OR share a non-zero size with another
        # Destination/Source file need SHA-256 computation.
        total_bytes = sum(max(item[7], 1) for item in discovered)
        files_to_prehash: dict[str, tuple[bool, bool, int]] = {}  # path -> (is_pkg, is_link, sz)

        if check_identical and not self.stop_requested:
            probe_seen_targets: dict[str, tuple[str, bool, bool, int]] = {}
            src_size_counts: dict[int, int] = {}
            for idx_h, (_, full_src, _, _, is_pkg, is_link, is_empty_dir, sz) in enumerate(discovered):
                if is_empty_dir:
                    continue
                if sz > 0:
                    src_size_counts[sz] = src_size_counts.get(sz, 0) + 1
                eff_dst_rel = sanitized_map[idx_h][0]
                t_dst = os.path.join(dest_root, eff_dst_rel)
                n_key = normalize_collision_key(t_dst, dest_case_sensitive)
                if n_key in probe_seen_targets:
                    prev_p, prev_pkg, prev_lnk, prev_sz = probe_seen_targets[n_key]
                    if prev_sz == sz and prev_pkg == is_pkg and prev_lnk == is_link:
                        files_to_prehash[prev_p] = (prev_pkg, prev_lnk, prev_sz)
                        files_to_prehash[full_src] = (is_pkg, is_link, sz)
                elif os.path.lexists(t_dst):
                    d_lnk = os.path.islink(t_dst) and not follow_symlinks
                    d_pkg = os.path.isdir(t_dst) and not d_lnk
                    if d_pkg == is_pkg and d_lnk == is_link:
                        dst_sz = get_path_size_bytes(
                            t_dst, is_package=d_pkg, is_symlink=d_lnk, follow_symlinks=follow_symlinks
                        )
                        if dst_sz == sz:
                            files_to_prehash[t_dst] = (d_pkg, d_lnk, dst_sz)
                            files_to_prehash[full_src] = (is_pkg, is_link, sz)
                    probe_seen_targets[n_key] = (full_src, is_pkg, is_link, sz)
                else:
                    probe_seen_targets[n_key] = (full_src, is_pkg, is_link, sz)

            if global_dedup:
                for _, full_src, _, _, is_pkg, is_link, is_empty_dir, sz in discovered:
                    if is_empty_dir or sz <= 0:
                        continue
                    if sz in dest_size_map or src_size_counts.get(sz, 0) > 1:
                        files_to_prehash[full_src] = (is_pkg, is_link, sz)
                        for d_p, d_pkg, d_lnk in dest_size_map.get(sz, []):
                            files_to_prehash[d_p] = (d_pkg, d_lnk, sz)

        prehashed_digests: dict[str, str] = {}
        if use_quick_prehash and files_to_prehash and not self.stop_requested:
            # Prune uncached regular files > 128 KB whose (size, 64KB head+tail) signature is unique
            # so multi-GB same-size mismatches skip full SHA-256 reads during Phase 2.
            size_groups: dict[int, list[tuple[str, bool, bool]]] = {}
            for p_cand, (pkg_f, lnk_f, sz_f) in files_to_prehash.items():
                size_groups.setdefault(sz_f, []).append((p_cand, pkg_f, lnk_f))

            pruned_paths: set[str] = set()
            for sz_f, entries in size_groups.items():
                if self.stop_requested:
                    break
                if sz_f <= QUICK_PREHASH_BYTES * 2 or len(entries) < 2:
                    continue
                if any(pkg_f or lnk_f for _, pkg_f, lnk_f in entries):
                    continue
                # Skip pruning for a size bucket if any entry already has a cached full SHA-256
                # so cached entries are never re-read from disk for head/tail comparison.
                if any(self.hash_cache.get_if_valid(p_cand) is not None for p_cand, _, _ in entries):
                    continue
                sig_buckets: dict[str, list[str]] = {}
                bucket_ok = True
                for p_cand, _, _ in entries:
                    if self.stop_requested:
                        bucket_ok = False
                        break
                    try:
                        ht_sig = compute_head_tail_signature(p_cand)
                    except OSError:
                        bucket_ok = False
                        break
                    sig_buckets.setdefault(ht_sig, []).append(p_cand)
                if bucket_ok:
                    for p_list in sig_buckets.values():
                        if len(p_list) == 1:
                            pruned_paths.add(p_list[0])
            for p_drop in pruned_paths:
                files_to_prehash.pop(p_drop, None)

        if files_to_prehash and not self.stop_requested:
            hash_items = list(files_to_prehash.items())
            hash_total_bytes = sum(max(v[2], 1) for _, v in hash_items)
            hash_done_bytes = 0
            hash_lock = threading.Lock()

            def _prehash_task(path_item: tuple[str, tuple[bool, bool, int]]):
                if self.stop_requested:
                    return path_item[0], None
                p, (pkg_f, lnk_f, sz_f) = path_item
                try:
                    d = compute_item_digest(
                        p,
                        is_package=pkg_f,
                        is_symlink=lnk_f,
                        follow_symlinks=follow_symlinks,
                        hash_cache=self.hash_cache,
                        stop_check=scan_stop_check,
                    )
                    return p, d
                except MergeCancelledError:
                    return p, None
                except Exception:
                    return p, None

            workers = min(4, max(2, os.cpu_count() or 2))
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
                futures = {pool.submit(_prehash_task, hi): hi for hi in hash_items}
                for fut in concurrent.futures.as_completed(futures):
                    if self.stop_requested:
                        for pending in futures:
                            pending.cancel()
                        break
                    hi = futures[fut]
                    sz_item = max(hi[1][2], 1)
                    try:
                        p_res, dig = fut.result()
                        if dig:
                            prehashed_digests[p_res] = dig
                    except Exception:
                        pass
                    with hash_lock:
                        hash_done_bytes += sz_item
                        elapsed = max(time.monotonic() - scan_start_t, 0.001)
                        spd = hash_done_bytes / elapsed
                        eta = (hash_total_bytes - hash_done_bytes) / spd if spd > 0 else 0
                        pct = 10.0 + (hash_done_bytes / hash_total_bytes * 45.0 if hash_total_bytes else 45.0)
                        msg = (
                            f"Hashing [{format_bytes(hash_done_bytes)} / {format_bytes(hash_total_bytes)}]  "
                            f"{spd / (1024 * 1024):.1f} MB/s  ETA: {format_eta(eta)}"
                        )
                    emit_progress_throttled(msg, pct)

        # Build global lookup structures (digest -> list of (path, is_pkg, is_link, dest_target_if_src))
        global_digest_index: dict[str, list[tuple[str, bool, bool, str | None]]] = {}
        if global_dedup and not self.stop_requested:
            for sz_val, cand_list in dest_size_map.items():
                for d_p, d_pkg, d_lnk in cand_list:
                    dig = prehashed_digests.get(d_p)
                    if dig:
                        global_digest_index.setdefault(dig, []).append((d_p, d_pkg, d_lnk, None))

        # Phase 3a: Parallel pre-verification (openrsync + libc xattr + SHA-256) across M1 cores
        # so the sequential collision state machine below resolves identical checks in O(1).
        local_verify_cache: dict[tuple, tuple[bool, str, str]] = {}

        if check_identical and not self.stop_requested:
            probe_owner: dict[str, tuple[str, bool, bool]] = {}
            verify_jobs: list[tuple[str, str, bool, bool, bool, float]] = []
            seen_job_pairs: set[tuple[str, str]] = set()

            for idx_p, (src_root, full_src, _, _, is_pkg, is_link, is_empty_dir, item_size) in enumerate(discovered):
                if is_empty_dir:
                    continue
                eff_rel = sanitized_map[idx_p][0]
                t_dst = os.path.join(dest_root, eff_rel)
                n_key = normalize_collision_key(t_dst, dest_case_sensitive)
                tol = 2.0 if (dest_fs_type in COARSE_MTIME_FS or src_fs_types.get(src_root) in COARSE_MTIME_FS) else 1.0

                if n_key in probe_owner:
                    prev_p, prev_pkg, prev_lnk = probe_owner[n_key]
                    pair_k = (full_src, prev_p)
                    if pair_k not in seen_job_pairs:
                        seen_job_pairs.add(pair_k)
                        verify_jobs.append((full_src, prev_p, is_pkg or prev_pkg, is_link, prev_lnk, tol))
                else:
                    probe_owner[n_key] = (full_src, is_pkg, is_link)
                    if os.path.lexists(t_dst):
                        d_lnk = os.path.islink(t_dst) and not follow_symlinks
                        d_pkg = os.path.isdir(t_dst) and not d_lnk
                        pair_k = (full_src, t_dst)
                        if pair_k not in seen_job_pairs:
                            seen_job_pairs.add(pair_k)
                            verify_jobs.append((full_src, t_dst, is_pkg or d_pkg, is_link, d_lnk, tol))

                if global_dedup and item_size > 0:
                    s_dig = prehashed_digests.get(full_src)
                    if s_dig and s_dig in global_digest_index:
                        for cand_p, cand_pkg, cand_lnk, _ in global_digest_index[s_dig]:
                            if not _is_same_dir_entry(cand_p, full_src, global_cs):
                                pair_k = (full_src, cand_p)
                                if pair_k not in seen_job_pairs:
                                    seen_job_pairs.add(pair_k)
                                    verify_jobs.append((full_src, cand_p, is_pkg or cand_pkg, is_link, cand_lnk, tol))

            if verify_jobs:
                verify_lock = threading.Lock()
                v_total = len(verify_jobs)
                v_done = [0]

                def _preverify_task(job: tuple[str, str, bool, bool, bool, float]):
                    if self.stop_requested:
                        return
                    s_p, d_p, pkg_b, sl_b, dl_b, tol_v = job
                    try:
                        res_tuple = verify_files_100_percent_same(
                            s_p,
                            d_p,
                            strict_meta_for_types=strict_meta_types,
                            use_openrsync=use_openrsync,
                            use_quick_prehash=use_quick_prehash,
                            is_package=pkg_b,
                            src_is_symlink=sl_b,
                            dst_is_symlink=dl_b,
                            follow_symlinks=follow_symlinks,
                            hash_cache=self.hash_cache,
                            mtime_tolerance=tol_v,
                            stop_check=scan_stop_check,
                        )
                    except MergeCancelledError:
                        return
                    try:
                        s_st = _stat_for_cache(s_p)
                        c_st = _stat_for_cache(d_p)
                        ckey = (
                            os.path.realpath(s_p),
                            os.path.realpath(d_p),
                            s_st.st_size,
                            s_st.st_mtime_ns,
                            c_st.st_size,
                            c_st.st_mtime_ns,
                            strict_meta_types,
                            use_openrsync,
                            bool(pkg_b),
                            bool(sl_b or dl_b),
                            bool(follow_symlinks),
                            tol_v,
                        )
                        with verify_lock:
                            local_verify_cache[ckey] = res_tuple
                    except OSError:
                        pass

                workers_v = min(4, max(2, os.cpu_count() or 2))
                with concurrent.futures.ThreadPoolExecutor(max_workers=workers_v) as v_pool:
                    v_futs = [v_pool.submit(_preverify_task, j) for j in verify_jobs]
                    for vf in concurrent.futures.as_completed(v_futs):
                        if self.stop_requested:
                            for pending in v_futs:
                                pending.cancel()
                            break
                        try:
                            vf.result()
                        except Exception:
                            pass
                        v_done[0] += 1
                        emit_progress_throttled(
                            f"Verifying collisions [{v_done[0]}/{v_total}]...",
                            55.0 + (v_done[0] / v_total) * 20.0,
                        )

        # Phase 3b: Deterministic collision & pre-flight validation state machine
        virtual_dst_owner: dict[str, tuple[str, bool, bool]] = {}
        reserved_paths: set[str] = set()
        planned_items: list[dict] = []
        alias_meta: dict[int, tuple[bool, str]] = {}
        dest_anc_writable_cache: dict[str, bool] = {}
        logged_ro_dirs: set[str] = set()

        done_bytes = 0
        total = len(discovered)

        for idx, (src_root, full_src, rel_path, raw_dst_rel, is_pkg, is_link, is_empty_dir, item_size) in enumerate(discovered):
            if self.stop_requested:
                break

            dst_rel_path, was_sanitized = sanitized_map[idx]
            done_bytes += max(item_size, 1)
            elapsed = max(time.monotonic() - scan_start_t, 0.001)
            spd_bps = done_bytes / elapsed
            eta_s = (total_bytes - done_bytes) / spd_bps if spd_bps > 0 else 0.0
            base_pct = 75.0 if check_identical else (55.0 if files_to_prehash else 10.0)
            pct = base_pct + ((done_bytes / total_bytes) * (100.0 - base_pct) if total_bytes else 0.0)
            emit_progress_throttled(
                f"Planning [{idx + 1}/{total}] ({format_bytes(done_bytes)}/{format_bytes(total_bytes)}) "
                f"ETA: {format_eta(eta_s)} — {rel_path}",
                min(pct, 99.5),
            )

            # Pre-flight lock / permission / broken shortcut / destination-FS compatibility guard
            preflight_err = None
            is_alias = False
            alias_note = ""
            if is_link:
                l_target, _, l_broken = resolve_shortcut_target(full_src, is_symlink=True)
                if l_broken:
                    preflight_err = f"Broken Symlink (target missing: {l_target})"
                    skipped_details["symlinks"].append(f"{full_src} -> {l_target}")
                    self.append_log(f"[Pre-Flight Symlink] {full_src}: {preflight_err}")
            elif not is_empty_dir and not is_pkg:
                is_alias = is_macos_alias(full_src)
                if is_alias:
                    a_target, _, a_broken = resolve_shortcut_target(full_src, is_alias=True)
                    if a_broken:
                        preflight_err = f"Broken Finder Alias (target missing: {a_target})"
                        skipped_details["broken_aliases"].append(f"{full_src} -> {a_target}")
                        self.append_log(f"[Pre-Flight Alias] {full_src}: {preflight_err}")
                    else:
                        alias_note = f" [Alias -> {os.path.basename(a_target)}]"
                alias_meta[idx] = (is_alias, alias_note)

            if preflight_err is None:
                src_parent_dir = os.path.dirname(full_src)
                dst_parent_dir = os.path.dirname(os.path.join(dest_root, dst_rel_path))
                # Cache Destination ancestor writability per parent dir to avoid repeated upward stat walks
                is_dst_writable = dest_anc_writable_cache.get(dst_parent_dir)
                if is_dst_writable is None:
                    dst_anc = get_existing_ancestor(dst_parent_dir)
                    is_dst_writable = bool(dst_anc and os.access(dst_anc, os.W_OK | os.X_OK))
                    dest_anc_writable_cache[dst_parent_dir] = is_dst_writable

                if is_item_finder_locked(full_src):
                    preflight_err = "Finder-Locked (UF_IMMUTABLE)"
                    skipped_details["locked"].append(full_src)
                    self.append_log(f"[Pre-Flight Lock] {full_src}: Locked in Finder (Cmd+I)")
                # Preserved symlinks are read via readlink(); regular files, packages, and followed links require read access
                elif not is_link and (
                    not os.access(full_src, os.R_OK)
                    or ((is_pkg or is_empty_dir) and not os.access(full_src, os.X_OK))
                ):
                    preflight_err = "Source item unreadable (no read permission)"
                    skipped_details["locked"].append(full_src)
                    self.append_log(f"[Pre-Flight Permission] {full_src}: No read permission")
                elif op_mode == "move" and not os.access(src_parent_dir, os.W_OK | os.X_OK):
                    preflight_err = "Source parent folder read-only for Move"
                    skipped_details["locked"].append(full_src)
                    if src_parent_dir not in logged_ro_dirs:
                        logged_ro_dirs.add(src_parent_dir)
                        self.append_log(f"[Pre-Flight Permission] Read-only Source folder for Move: {src_parent_dir}")
                elif not is_dst_writable:
                    preflight_err = "Destination folder is read-only (no write permission)"
                    skipped_details["locked"].append(full_src)
                    dst_anc_log = get_existing_ancestor(dst_parent_dir) or dst_parent_dir
                    if dst_anc_log not in logged_ro_dirs:
                        logged_ro_dirs.add(dst_anc_log)
                        self.append_log(f"[Pre-Flight Permission] Read-only Destination folder: {dst_anc_log}")
                else:
                    fs_err = check_dest_fs_compatibility(dst_rel_path, item_size, is_link, dest_fs_type)
                    if fs_err:
                        preflight_err = fs_err
                        skipped_details["compat"].append(full_src)
                        self.append_log(f"[Pre-Flight FS Compat] {full_src}: {fs_err}")

            if is_empty_dir:
                target_dst = os.path.join(dest_root, dst_rel_path)
                planned_items.append({
                    "uid": idx,
                    "src_root": src_root,
                    "src_file": full_src,
                    "rel_path": rel_path,
                    "dst_rel_path": dst_rel_path,
                    "dst_numbered_rel": None,
                    "default_dst_display": dst_rel_path,
                    "planned_dst_display": dst_rel_path,
                    "dst_file": target_dst,
                    "compare_path": target_dst if os.path.lexists(target_dst) else None,
                    "global_compare_dest_path": None,
                    "has_collision": False,
                    "is_package": False,
                    "is_symlink": False,
                    "is_empty_dir": True,
                    "size_bytes": 0,
                    "plan_kind": "unique",
                    "default_plan_label": "Move Empty Dir" if op_mode == "move" else "Copy Empty Dir",
                    "plan_label": "Move Empty Dir" if op_mode == "move" else "Copy Empty Dir",
                    "reason": preflight_err or (
                        "Empty subfolder moved in Move mode"
                        if op_mode == "move"
                        else "Empty subfolder preserved in Copy mode"
                    ),
                    "preflight_error": preflight_err,
                    "override_action": None,
                    "selectable": True,
                    "checked": preflight_err is None,
                    "merged": False,
                    "failed": False,
                    "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                    "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
                })
                continue

            target_dst = os.path.join(dest_root, dst_rel_path)
            norm_target = normalize_collision_key(target_dst, dest_case_sensitive)

            existing_compare_path = None
            existing_is_pkg = False
            existing_is_link = False
            if norm_target in virtual_dst_owner:
                existing_compare_path, existing_is_pkg, existing_is_link = virtual_dst_owner[norm_target]
            elif os.path.lexists(target_dst):
                existing_compare_path = target_dst
                existing_is_link = os.path.islink(target_dst) and not follow_symlinks
                existing_is_pkg = os.path.isdir(target_dst) and not existing_is_link

            if existing_compare_path is None:
                # Check Global (Path-Independent) Duplicate Index before claiming Unique
                if global_dedup and item_size > 0:
                    src_dig = prehashed_digests.get(full_src)
                    if src_dig and src_dig in global_digest_index:
                        matched_entry = None
                        matched_reason = ""
                        for cand_p, cand_pkg, cand_lnk, cand_dest_target in global_digest_index[src_dig]:
                            if _is_same_dir_entry(cand_p, full_src, global_cs):
                                continue
                            g_tol = 2.0 if any_coarse_fs else 1.0
                            ok_g, r_g = False, ""
                            try:
                                gs_st = _stat_for_cache(full_src)
                                gc_st = _stat_for_cache(cand_p)
                                g_ckey = (
                                    os.path.realpath(full_src),
                                    os.path.realpath(cand_p),
                                    gs_st.st_size,
                                    gs_st.st_mtime_ns,
                                    gc_st.st_size,
                                    gc_st.st_mtime_ns,
                                    strict_meta_types,
                                    use_openrsync,
                                    bool(is_pkg or cand_pkg),
                                    bool(is_link or cand_lnk),
                                    bool(follow_symlinks),
                                    g_tol,
                                )
                            except OSError:
                                g_ckey = None
                            if g_ckey is not None and g_ckey in local_verify_cache:
                                ok_g, _, r_g = local_verify_cache[g_ckey]
                            else:
                                try:
                                    ok_g, _, r_g = verify_files_100_percent_same(
                                        full_src,
                                        cand_p,
                                        strict_meta_for_types=strict_meta_types,
                                        use_openrsync=use_openrsync,
                                        use_quick_prehash=use_quick_prehash,
                                        is_package=(is_pkg or cand_pkg),
                                        src_is_symlink=is_link,
                                        dst_is_symlink=cand_lnk,
                                        follow_symlinks=follow_symlinks,
                                        hash_cache=self.hash_cache,
                                        mtime_tolerance=g_tol,
                                        stop_check=scan_stop_check,
                                    )
                                except MergeCancelledError:
                                    break
                                except OSError:
                                    continue
                            if ok_g:
                                matched_entry = (cand_p, cand_dest_target)
                                matched_reason = r_g
                                break

                        if self.stop_requested:
                            break
                        if matched_entry is not None:
                            cand_p, cand_dest_target = matched_entry
                            if cand_dest_target is not None:
                                rel_match = f"[Earlier Source] {os.path.relpath(cand_dest_target, dest_root)}"
                            else:
                                cand_real = normalize_collision_key(os.path.realpath(cand_p), global_cs)
                                dest_norm = normalize_collision_key(dest_real, global_cs)
                                dest_pref = dest_norm if dest_norm.endswith(os.sep) else dest_norm + os.sep
                                if cand_real == dest_norm or cand_real.startswith(dest_pref):
                                    rel_match = os.path.relpath(cand_p, dest_root)
                                else:
                                    rel_match = f"[Above Dest] {os.path.relpath(cand_p, global_search_root)}"
                            g_lbl = (
                                "Global Dup -> Cache & Del Src"
                                if op_mode == "move"
                                else "Global Dup -> Skip"
                            )
                            g_disp = "(Deduped - Exists Elsewhere)"
                            planned_items.append({
                                "uid": idx,
                                "src_root": src_root,
                                "src_file": full_src,
                                "rel_path": rel_path,
                                "dst_rel_path": dst_rel_path,
                                "dst_numbered_rel": None,
                                "default_dst_display": g_disp,
                                "planned_dst_display": g_disp,
                                "dst_file": target_dst,
                                "compare_path": cand_p,
                                "global_compare_dest_path": cand_dest_target or cand_p,
                                "has_collision": True,
                                "is_package": is_pkg,
                                "is_symlink": is_link,
                                "is_empty_dir": False,
                                "size_bytes": item_size,
                                "plan_kind": "global_dup",
                                "default_plan_label": g_lbl,
                                "plan_label": g_lbl,
                                "reason": f"Matches '{rel_match}' ({matched_reason})",
                                "preflight_error": preflight_err,
                                "override_action": None,
                                "selectable": True,
                                "checked": preflight_err is None,
                                "merged": False,
                                "failed": False,
                                "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                                "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
                            })
                            self.append_log(f"[Global Dup] {rel_path} matches existing '{rel_match}'")
                            continue

                virtual_dst_owner[norm_target] = (full_src, is_pkg, is_link)
                reserved_paths.add(norm_target)
                if global_dedup and item_size > 0:
                    src_dig = prehashed_digests.get(full_src)
                    if src_dig:
                        global_digest_index.setdefault(src_dig, []).append((full_src, is_pkg, is_link, target_dst))

                kind_tag = "Link " if is_link else ("Pkg " if is_pkg else "")
                flat_tag = " [Flat]" if flatten else ""
                p_lbl = f"{'Move' if op_mode == 'move' else 'Copy'} {kind_tag}(Unique){flat_tag}"
                planned_items.append({
                    "uid": idx,
                    "src_root": src_root,
                    "src_file": full_src,
                    "rel_path": rel_path,
                    "dst_rel_path": dst_rel_path,
                    "dst_numbered_rel": None,
                    "default_dst_display": dst_rel_path,
                    "planned_dst_display": dst_rel_path,
                    "dst_file": target_dst,
                    "compare_path": None,
                    "global_compare_dest_path": None,
                    "has_collision": False,
                    "is_package": is_pkg,
                    "is_symlink": is_link,
                    "is_empty_dir": False,
                    "size_bytes": item_size,
                    "plan_kind": "unique",
                    "default_plan_label": p_lbl,
                    "plan_label": p_lbl,
                    "reason": preflight_err or "No conflicting item in Destination",
                    "preflight_error": preflight_err,
                    "override_action": None,
                    "selectable": True,
                    "checked": preflight_err is None,
                    "merged": False,
                    "failed": False,
                    "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                    "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
                })
                continue

            # Same-path collision detected
            if existing_compare_path == target_dst and is_item_finder_locked(target_dst):
                preflight_err = preflight_err or "Existing Destination file is Finder-Locked"
                skipped_details["locked"].append(target_dst)
                self.append_log(f"[Pre-Flight Lock] Target locked in Finder: {target_dst}")

            item_mtime_tol = (
                2.0
                if (dest_fs_type in COARSE_MTIME_FS or src_fs_types.get(src_root) in COARSE_MTIME_FS)
                else 1.0
            )
            if check_identical:
                cache_key = None
                try:
                    s_st = _stat_for_cache(full_src)
                    c_st = _stat_for_cache(existing_compare_path)
                    cache_key = (
                        os.path.realpath(full_src),
                        os.path.realpath(existing_compare_path),
                        s_st.st_size,
                        s_st.st_mtime_ns,
                        c_st.st_size,
                        c_st.st_mtime_ns,
                        strict_meta_types,
                        use_openrsync,
                        bool(is_pkg or existing_is_pkg),
                        bool(is_link or existing_is_link),
                        bool(follow_symlinks),
                        item_mtime_tol,
                    )
                except OSError:
                    pass

                if cache_key is not None and cache_key in local_verify_cache:
                    is_same, category, reason = local_verify_cache[cache_key]
                else:
                    try:
                        is_same, category, reason = verify_files_100_percent_same(
                            full_src,
                            existing_compare_path,
                            strict_meta_for_types=strict_meta_types,
                            use_openrsync=use_openrsync,
                            use_quick_prehash=use_quick_prehash,
                            is_package=(is_pkg or existing_is_pkg),
                            src_is_symlink=is_link,
                            dst_is_symlink=existing_is_link,
                            follow_symlinks=follow_symlinks,
                            hash_cache=self.hash_cache,
                            mtime_tolerance=item_mtime_tol,
                            stop_check=scan_stop_check,
                        )
                    except MergeCancelledError:
                        break
                    except OSError as e:
                        is_same = False
                        category = "os_error"
                        reason = f"Verification skipped ({e.strerror or e})"
                        if preflight_err is None:
                            preflight_err = f"Unreadable comparison item ({e.strerror or e})"
                            skipped_details["locked"].append(full_src)
                    else:
                        if cache_key is not None:
                            local_verify_cache[cache_key] = (is_same, category, reason)

                self.append_log(f"[Verify] {rel_path}: {reason}")
                if is_same:
                    lbl_txt = (
                        "100% Same -> Cache & Delete Src"
                        if op_mode == "move"
                        else "100% Same -> Skip"
                    )
                    d_disp = "(Deduped - 100% Same)"
                    planned_items.append({
                        "uid": idx,
                        "src_root": src_root,
                        "src_file": full_src,
                        "rel_path": rel_path,
                        "dst_rel_path": dst_rel_path,
                        "dst_numbered_rel": None,
                        "default_dst_display": d_disp,
                        "planned_dst_display": d_disp,
                        "dst_file": target_dst,
                        "compare_path": existing_compare_path,
                        "global_compare_dest_path": None,
                        "has_collision": True,
                        "is_package": is_pkg,
                        "is_symlink": is_link,
                        "is_empty_dir": False,
                        "size_bytes": item_size,
                        "plan_kind": "identical",
                        "default_plan_label": lbl_txt,
                        "plan_label": lbl_txt,
                        "reason": preflight_err or reason,
                        "preflight_error": preflight_err,
                        "override_action": None,
                        "selectable": True,
                        "checked": preflight_err is None,
                        "merged": False,
                        "failed": False,
                        "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                        "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
                    })
                    continue
            else:
                reason = "100%-same check OFF -> applying conflict suffix rule"
                self.append_log(f"[Conflict] {rel_path}: {reason}")

            try:
                src_ts = get_file_timestamp_tuple(full_src, follow_symlinks=follow_symlinks)
                dst_ts = get_file_timestamp_tuple(existing_compare_path, follow_symlinks=follow_symlinks)
            except OSError as e:
                src_ts = (0.0, 0.0)
                dst_ts = (0.0, 0.0)
                if preflight_err is None:
                    preflight_err = f"Could not read file timestamps ({e.strerror or e})"
                    skipped_details["locked"].append(full_src)
            dst_dir = os.path.dirname(target_dst)
            fname = os.path.basename(target_dst)
            existing_is_regular_dir = (
                (not is_pkg)
                and existing_is_pkg
                and not (protect_packages and is_macos_package(existing_compare_path))
            )
            src_wins_clean = (src_ts > dst_ts) and not existing_is_regular_dir
            src_tag_dir = os.path.dirname(src_root) if src_root == full_src else src_root
            s_tag = (
                os.path.basename(dest_root.rstrip(os.sep)) or "Dest"
                if src_wins_clean
                else (os.path.basename(src_tag_dir.rstrip(os.sep)) or "Source")
            )
            cand_path, cand_name = get_next_numbered_path(
                dst_dir,
                fname,
                start_index=2,
                reserved_paths=reserved_paths,
                case_sensitive=dest_case_sensitive,
                suffix_style=conflict_suffix,
                source_tag=s_tag,
            )
            cand_rel = os.path.relpath(cand_path, dest_root)

            # When suffix renaming ("Rename older file with suffix") is OFF, skip differing
            # collisions safely without reserving a suffix slot or mutating virtual_dst_owner.
            if not rename_older:
                skip_disp = "(Skipped - Conflict Rename OFF)"
                skip_lbl = "Conflict -> Skip (Rename OFF)"
                planned_items.append({
                    "uid": idx,
                    "src_root": src_root,
                    "src_file": full_src,
                    "rel_path": rel_path,
                    "dst_rel_path": dst_rel_path,
                    "dst_numbered_rel": cand_rel,
                    "default_dst_display": skip_disp,
                    "planned_dst_display": skip_disp,
                    "dst_file": target_dst,
                    "compare_path": existing_compare_path,
                    "global_compare_dest_path": None,
                    "has_collision": True,
                    "is_package": is_pkg,
                    "is_symlink": is_link,
                    "is_empty_dir": False,
                    "size_bytes": item_size,
                    "plan_kind": "conflict_skip",
                    "default_plan_label": skip_lbl,
                    "plan_label": skip_lbl,
                    "reason": preflight_err or f"{reason} (Conflict rename OFF -> skip safely)",
                    "preflight_error": preflight_err,
                    "override_action": None,
                    "selectable": True,
                    "checked": preflight_err is None,
                    "merged": False,
                    "failed": False,
                    "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                    "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
                })
                continue

            reserved_paths.add(normalize_collision_key(cand_path, dest_case_sensitive))

            if src_wins_clean:
                virtual_dst_owner[normalize_collision_key(cand_path, dest_case_sensitive)] = (
                    existing_compare_path,
                    existing_is_pkg,
                    existing_is_link,
                )
                virtual_dst_owner[norm_target] = (full_src, is_pkg, is_link)
                plan_label = f"Dst Older -> {cand_name}; Src -> Clean"
                default_dst_disp = dst_rel_path
            else:
                virtual_dst_owner[normalize_collision_key(cand_path, dest_case_sensitive)] = (
                    full_src,
                    is_pkg,
                    is_link,
                )
                plan_label = f"Src Older -> {cand_name}"
                default_dst_disp = cand_rel

            if global_dedup and item_size > 0:
                src_dig = prehashed_digests.get(full_src)
                if src_dig:
                    global_digest_index.setdefault(src_dig, []).append(
                        (full_src, is_pkg, is_link, target_dst if src_wins_clean else cand_path)
                    )

            planned_items.append({
                "uid": idx,
                "src_root": src_root,
                "src_file": full_src,
                "rel_path": rel_path,
                "dst_rel_path": dst_rel_path,
                "dst_numbered_rel": cand_rel,
                "default_dst_display": default_dst_disp,
                "planned_dst_display": default_dst_disp,
                "dst_file": target_dst,
                "compare_path": existing_compare_path,
                "global_compare_dest_path": None,
                "has_collision": True,
                "is_package": is_pkg,
                "is_symlink": is_link,
                "is_empty_dir": False,
                "size_bytes": item_size,
                "plan_kind": "conflict_rename",
                "default_plan_label": plan_label,
                "plan_label": plan_label,
                "reason": preflight_err or reason,
                "preflight_error": preflight_err,
                "override_action": None,
                "selectable": True,
                "checked": preflight_err is None,
                "merged": False,
                "failed": False,
                "status_text": "✖ Pre-Flight Lock" if preflight_err else "Ready",
                "status_color": self.theme["error_fg"] if preflight_err else self.theme["fg_muted"],
            })

        # Differential re-scan snapshot tracking + Finder Alias / Sanitized annotations
        new_snapshot: dict[str, tuple[int, int, str]] = {}
        delta_counts = {"new": 0, "modified": 0, "removed": 0, "had_prev": bool(prev_snap)}

        for item in planned_items:
            sf = item["src_file"]
            try:
                real_sf = os.path.realpath(sf)
                st_sf = _stat_for_cache(sf)
                new_snapshot[real_sf] = (item["size_bytes"], st_sf.st_mtime_ns, item["plan_kind"])
            except OSError:
                real_sf = sf
                st_sf = None

            # Only tag [Auto-Sanitized] when sanitize_rel_path_for_fs actually altered the path, not when Flatten stripped parent folders
            if sanitized_map.get(item["uid"], ("", False))[1]:
                item["reason"] = f"{item['reason']} [Auto-Sanitized -> {item['dst_rel_path']}]"

            a_flag, a_note = alias_meta.get(item["uid"], (False, ""))
            if a_flag:
                item["is_alias"] = True
                if a_note:
                    item["reason"] = f"{item['reason']}{a_note}"

            merged_key = (dest_real, real_sf)
            if not item.get("preflight_error"):
                if prev_snap:
                    if real_sf not in prev_snap:
                        delta_counts["new"] += 1
                        item["status_text"] = "🆕 New"
                        item["status_color"] = self.theme["success_fg"]
                        item["reason"] = f"[New since prev scan] {item['reason']}"
                    elif st_sf is not None and (item["size_bytes"], st_sf.st_mtime_ns) != prev_snap[real_sf][:2]:
                        delta_counts["modified"] += 1
                        item["status_text"] = "✏ Modified"
                        item["status_color"] = self.theme["warn_fg"]
                        item["reason"] = f"[Modified since prev scan] {item['reason']}"
                    elif merged_key in prev_merged:
                        item["status_text"] = f"✔ {prev_merged[merged_key]} (Prev Batch)"
                        item["status_color"] = self.theme["prev_batch_fg"]
                elif merged_key in prev_merged:
                    item["status_text"] = f"✔ {prev_merged[merged_key]} (Prev Batch)"
                    item["status_color"] = self.theme["prev_batch_fg"]

        if prev_snap:
            delta_counts["removed"] = sum(1 for k in prev_snap if k not in new_snapshot)

        self.hash_cache.flush_to_disk()
        self.root_window.after(
            0,
            self._on_scan_complete,
            planned_items,
            skipped_details,
            local_verify_cache,
            time.monotonic() - scan_start_t,
            new_snapshot,
            delta_counts,
            scan_cfg.get("scan_signature"),
        )

    def _on_scan_complete(
        self,
        planned_items: list[dict],
        skipped_details: dict[str, list[str]],
        local_verify_cache: dict,
        elapsed_sec: float,
        new_snapshot: dict | None = None,
        delta_counts: dict | None = None,
        scan_signature: tuple | None = None,
    ):
        if self.progress_popup:
            self.progress_popup.close()
            self.progress_popup = None

        self.rows = planned_items
        if self.sort_col is not None and self.rows:
            self._sort_rows_in_place()
        self.scan_verify_cache = local_verify_cache
        self.last_scan_skipped_details = skipped_details
        self.last_scan_signature = scan_signature
        self.scan_stale = False
        if hasattr(self, "stale_banner"):
            self.stale_banner.pack_forget()
        if not self.stop_requested and new_snapshot is not None:
            self.prev_scan_snapshot = new_snapshot
        self.current_page = 0

        self._set_workspace_view("preview")
        self._lock_ui(False)
        self.progress_var.set(100)
        self._refresh_skipped_badge()
        self.refresh_hash_cache_display()
        self._recalculate_summary_counts()
        self._apply_table_filter()
        self._refresh_action_states()

        t = self.theme
        unique_cnt = sum(1 for r in self.rows if r["plan_kind"] == "unique")
        conflict_cnt = sum(
            1 for r in self.rows if r["plan_kind"] in ("conflict_rename", "conflict_skip")
        )
        same_cnt = sum(1 for r in self.rows if r["plan_kind"] == "identical")
        gdup_cnt = sum(1 for r in self.rows if r["plan_kind"] == "global_dup")
        lock_cnt = len(skipped_details.get("locked", [])) + len(skipped_details.get("broken_aliases", []))

        delta_str = ""
        if delta_counts and delta_counts.get("had_prev"):
            delta_str = (
                f" | Delta: +{delta_counts['new']} new, "
                f"~{delta_counts['modified']} modified, -{delta_counts['removed']} gone"
            )

        status_msg = (
            "Scan cancelled."
            if self.stop_requested
            else (
                f"Scan complete in {elapsed_sec:.1f}s: {len(self.rows)} item(s) "
                f"({unique_cnt} unique, {conflict_cnt} conflicts, {same_cnt} same"
                + (f", {gdup_cnt} global dups" if gdup_cnt else "")
                + (f", ⚠ {lock_cnt} locked/broken" if lock_cnt else "")
                + f"){delta_str}."
            )
        )
        extra_req_b, dest_free_b, low_space = getattr(self, "_last_space_info", (0, None, False))
        skips = [f"{len(v)} {k}" for k, v in skipped_details.items() if v]
        extra = f" (Skipped/Locked: {', '.join(skips)})" if skips else ""
        self.append_log(status_msg + extra)

        if not self.stop_requested and low_space and dest_free_b is not None:
            short_b = extra_req_b - dest_free_b
            low_msg = (
                f"⚠ Not enough space at Destination! Needs {format_bytes(extra_req_b)}, "
                f"only {format_bytes(dest_free_b)} free (short by {format_bytes(short_b)})."
            )
            self.status_label.config(text=low_msg, fg=t["error_fg"])
            self.append_log(f"[Low Space Warning] {low_msg}")
            send_macos_notification(
                f"Not enough space at Destination (short by {format_bytes(short_b)})",
                title="DirUnify — Low Space",
            )
        else:
            self.status_label.config(text=status_msg, fg=t["warn_fg"] if lock_cnt else t["fg"])
            if not self.stop_requested and elapsed_sec >= 5.0:
                send_macos_notification(f"Scan finished ({len(self.rows):,} items in {elapsed_sec:.1f}s)")
        if self._close_after_stop:
            self._close_after_stop = False
            self._save_ui_prefs()
            self.root_window.destroy()

    # --- Step 2: Pre-Merge Summary Card & Execution ---
    def _show_pre_merge_summary_modal(
        self,
        targets: list[dict],
        merge_cfg: dict,
        extra_needed: int,
        free_b: int | None,
    ) -> bool:
        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.title("Pre-Merge Summary & Safety Check")
        dlg.geometry("560x410")
        dlg.configure(bg=t["bg"])
        dlg.transient(self.root_window)
        dlg.grab_set()

        result = {"confirmed": False}

        op = merge_cfg["op_mode"]
        c_unique = 0
        c_conflict = 0
        c_conflict_skip = 0
        c_same = 0
        c_gdup = 0
        c_ovr_write = 0
        c_ovr_skip = 0
        c_locked = 0
        cache_bytes_needed = 0

        for r in targets:
            if r.get("preflight_error"):
                c_locked += 1
            ov = r.get("override_action")
            sz = r.get("size_bytes", 0)
            if ov == "force_skip":
                c_ovr_skip += 1
                continue
            if ov == "force_overwrite":
                c_ovr_write += 1
                cache_bytes_needed += sz
                continue
            if r["plan_kind"] == "conflict_skip" and ov not in ("force_src_clean", "force_dst_clean"):
                c_conflict_skip += 1
                continue
            if r["plan_kind"] in ("identical", "global_dup") and ov not in (
                "force_keep_global",
                "force_src_clean",
                "force_dst_clean",
            ):
                if r["plan_kind"] == "global_dup":
                    c_gdup += 1
                else:
                    c_same += 1
                if op == "move":
                    cache_bytes_needed += sz
                continue
            if r["plan_kind"] in ("conflict_rename", "conflict_skip") or ov in (
                "force_src_clean",
                "force_dst_clean",
            ):
                c_conflict += 1
                cache_bytes_needed += sz  # Conservative estimate if Destination older item is cached
            else:
                c_unique += 1

        tk.Label(
            dlg,
            text=f"Confirm {op.upper()} Merge ({len(targets):,} items)",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["dialog_title"],
            anchor="w",
        ).pack(fill="x", padx=16, pady=(14, 4))

        tk.Label(
            dlg,
            text=f"Destination: {merge_cfg['dest_root']}",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["control"],
            anchor="w",
            wraplength=520,
        ).pack(fill="x", padx=16, pady=(0, 10))

        card = tk.Frame(dlg, bg=t["card_bg"], relief="solid", borderwidth=1, padx=14, pady=10)
        card.pack(fill="x", padx=16, pady=4)

        lines = [
            f"• Unique transfers ({'Move' if op == 'move' else 'Copy'}):   {c_unique:,}",
            f"• Conflict suffix renames:            {c_conflict:,}",
            f"• 100% Same ({'Cache & Del Src' if op == 'move' else 'Skip'}): {c_same:,}",
            f"• Global cross-folder dups:           {c_gdup:,}",
            f"• Skipped conflicts (Rename OFF):     {c_conflict_skip:,}",
            f"• Manual overwrites (cached):         {c_ovr_write:,}",
            f"• Manual skips:                       {c_ovr_skip:,}",
            f"• Estimated extra Dest space needed:  {format_bytes(extra_needed)}",
            f"• Available Dest free space:          {format_bytes(free_b) if free_b is not None else '--'}",
        ]
        tk.Label(
            card,
            text="\n".join(lines),
            bg=t["card_bg"],
            fg=t["fg"],
            font=self.fonts["mono"],
            justify="left",
            anchor="w",
        ).pack(fill="x")

        is_low_space = free_b is not None and extra_needed > free_b
        warnings = []
        if is_low_space:
            short_b = extra_needed - free_b
            warnings.append(
                f"⚠ NOT ENOUGH DISK SPACE TO {op.upper()}: Required ({format_bytes(extra_needed)}) "
                f"exceeds Destination free ({format_bytes(free_b)}) — short by {format_bytes(short_b)}. "
                f"Free up space or deselect large items first."
            )
        if merge_cfg["cache_enabled"] and cache_bytes_needed > merge_cfg["max_cache_bytes"]:
            warnings.append(
                f"⚠ CACHE EVICTION WARNING: Cached duplicates/displaced items (~{format_bytes(cache_bytes_needed)}) "
                f"exceed your Undo Cache limit ({format_bytes(merge_cfg['max_cache_bytes'])}). Older backups will be FIFO-evicted!"
            )
        if c_locked > 0:
            warnings.append(
                f"⚠ PRE-FLIGHT LOCKS: {c_locked} selected item(s) flagged as Finder-Locked/read-only and may error."
            )

        # Pack bottom button bar before warning boxes and fit height so stacked warnings never clip buttons
        btm = tk.Frame(dlg, bg=t["bg"], pady=12)
        btm.pack(fill="x", padx=16, side="bottom", before=card)

        if warnings:
            warn_box = tk.Frame(dlg, bg=t["entry_bg"], relief="solid", borderwidth=1, padx=10, pady=8)
            warn_box.pack(fill="x", padx=16, pady=(8, 4))
            tk.Label(
                warn_box,
                text="\n".join(warnings),
                bg=t["entry_bg"],
                fg=t["error_fg"],
                font=self.fonts["control_bold"],
                justify="left",
                anchor="w",
                wraplength=505,
            ).pack(fill="x")

        def on_confirm():
            if is_low_space:
                short_b = extra_needed - free_b
                if not messagebox.askyesno(
                    "Not Enough Space at Destination",
                    f"Destination lacks enough space (short by {format_bytes(short_b)}).\n\n"
                    f"Proceed anyway? DirUnify will stop automatically if the drive fills up "
                    f"without deleting any untransferred Source files.",
                    parent=dlg,
                ):
                    return
            result["confirmed"] = True
            dlg.destroy()

        btn_pm_go = CustomButton(
            btm,
            text="⚠ Merge Anyway (Low Space)" if is_low_space else "🚀 Confirm & Start Merge",
            command=on_confirm,
            bg=t["stop_bg"] if is_low_space else t["grp_source_bg"],
            fg="#FFFFFF",
            hover_bg=t["stop_hover"] if is_low_space else t["grp_source_hover"],
            border_color=t["stop_bg"] if is_low_space else t["grp_source_bg"],
            font=self.fonts["cta"],
            padx=14,
            pady=6,
        )
        btn_pm_go.pack(side="right", padx=(8, 0))
        ToolTip(btn_pm_go, "Start executing this merge plan", t)

        btn_pm_cancel = CustomButton(
            btm,
            text="Cancel",
            command=dlg.destroy,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=12,
            pady=6,
        )
        btn_pm_cancel.pack(side="right")
        ToolTip(btn_pm_cancel, "Abort and return to Preview without modifying any files", t)

        dlg.update_idletasks()
        scr_h = self.root_window.winfo_screenheight()
        dlg.geometry(f"560x{min(max(410, dlg.winfo_reqheight() + 12), max(410, scr_h - 80))}")
        dlg.wait_window()
        return result["confirmed"]

    def start_merge_thread(self, scope: str):
        err = self._validate_paths()
        if err:
            messagebox.showerror("Invalid Paths", err, parent=self.root_window)
            return

        if not self.rows:
            messagebox.showinfo(
                "Scan First",
                "Please click 'Scan & Preview' first to inspect nested files before merging.",
                parent=self.root_window,
            )
            return

        if self.last_scan_signature is not None and self._get_scan_signature() != self.last_scan_signature:
            if messagebox.askyesno(
                "Scan Preview Out of Date",
                "Scan or conflict rules changed after the last 'Scan & Preview'.\n\n"
                "Re-scan now so your preview and destination paths match the updated settings?",
                parent=self.root_window,
            ):
                self.start_scan_thread()
            return

        if scope == "failed":
            targets = [r for r in self.rows if r.get("failed") and not r.get("merged")]
        elif scope == "all":
            targets = [r for r in self.rows if not r.get("merged")]
        else:
            targets = [r for r in self.rows if not r.get("merged") and r.get("checked")]

        for r_existing in self.rows:
            if r_existing.get("merged") and "(This Run)" in r_existing.get("status_text", ""):
                prev_txt = r_existing["status_text"].replace("(This Run)", "(Prev Batch)")
                self._set_row_status(r_existing, prev_txt, self.theme["prev_batch_fg"])

        # Restore deterministic scan order so table sorting never runs Global Dups or multi-source
        # collisions ahead of the earlier items they depend on.
        targets.sort(key=lambda r: r["uid"])
        self._save_ui_prefs()

        if not targets:
            messagebox.showwarning(
                "Nothing Selected",
                "No pending items match that merge scope. Click 'Scan & Preview' to scan again.",
                parent=self.root_window,
            )
            return

        # Track unchecked empty-dir rows (and their ancestor chain inside Source) so
        # Move cleanup in 'Merge Selected' never deletes an empty folder the user unchecked.
        target_uids = {r["uid"] for r in targets}
        preserved_empty_dirs: set[str] = set()
        for r in self.rows:
            if r.get("is_empty_dir") and not r.get("merged") and (r["uid"] not in target_uids):
                try:
                    cur = os.path.realpath(r["src_file"])
                    root_real = os.path.realpath(r["src_root"])
                    preserved_empty_dirs.add(cur)
                    while cur and cur != root_real:
                        parent = os.path.dirname(cur)
                        if not parent or parent == cur:
                            break
                        preserved_empty_dirs.add(parent)
                        cur = parent
                    preserved_empty_dirs.add(root_real)
                except OSError:
                    pass

        merge_cfg = {
            "sources": list(self.source_folders),
            "dest_root": os.path.expanduser(self.dest_folder.get().strip()),
            "op_mode": self.op_mode.get(),
            "keep_empty_src_root": self.var_keep_empty_src_root.get(),
            "preserved_empty_dirs": preserved_empty_dirs,
            "protect_packages": self.var_protect_packages.get(),
            "apfs_clone": self.var_apfs_clone.get(),
            "hardlink_mode": self.var_hardlink_mode.get(),
            "verify_cross_vol": self.var_verify_cross_vol.get(),
            "symlink_policy": self.var_symlink_policy.get(),
            "rename_older": self.var_rename_older.get(),
            "conflict_suffix": self.var_conflict_suffix.get(),
            "check_identical": self.var_check_identical.get(),
            "strict_meta_types": self.var_strict_media_meta.get(),
            "use_openrsync": self.var_verify_engine.get() == "dual",
            "use_quick_prehash": self.var_quick_prehash.get(),
            "cache_enabled": self.var_cache_enabled.get(),
            "trash_uncached": self.var_trash_uncached.get(),
            "max_cache_bytes": self.get_cache_limit_bytes(),
        }

        dest_root = merge_cfg["dest_root"]
        extra_needed = 0
        for r in targets:
            ov_r = r.get("override_action")
            if ov_r == "force_skip":
                continue
            if r["plan_kind"] == "conflict_skip" and ov_r not in ("force_src_clean", "force_dst_clean", "force_overwrite"):
                continue
            if r["plan_kind"] in ("identical", "global_dup") and ov_r not in (
                "force_keep_global",
                "force_src_clean",
                "force_dst_clean",
                "force_overwrite",
            ):
                continue
            same_vol = are_on_same_volume(r["src_root"], dest_root)
            if merge_cfg["op_mode"] == "move" and same_vol:
                continue
            if (
                merge_cfg["op_mode"] == "copy"
                and merge_cfg["hardlink_mode"]
                and same_vol
                and not r.get("is_package")
                and not r.get("is_symlink")
                and not r.get("is_empty_dir")
            ):
                continue
            if merge_cfg["op_mode"] == "copy" and merge_cfg["apfs_clone"] and platform.system() == "Darwin" and same_vol and not r.get("is_symlink"):
                continue
            extra_needed += r.get("size_bytes", 0)

        free_b = None
        try:
            anc = get_existing_ancestor(dest_root)
            if anc:
                free_b = shutil.disk_usage(anc).free
        except OSError:
            pass

        if free_b is not None and extra_needed > free_b:
            short_b = extra_needed - free_b
            low_msg = (
                f"⚠ Not enough space to {merge_cfg['op_mode']}: needs {format_bytes(extra_needed)}, "
                f"only {format_bytes(free_b)} free (short by {format_bytes(short_b)})."
            )
            self.status_label.config(text=low_msg, fg=self.theme["error_fg"])
            self.append_log(f"[Low Space Warning] {low_msg}")
            send_macos_notification(
                f"Not enough space at Destination (short by {format_bytes(short_b)})",
                title="DirUnify — Low Space",
            )

        if not self._show_pre_merge_summary_modal(targets, merge_cfg, extra_needed, free_b):
            return

        self.stop_requested = False
        self._lock_ui(True)
        self.progress_var.set(0)

        self.status_label.config(text="Starting merge...", fg=self.theme["fg"])
        threading.Thread(target=self._merge_worker, args=(targets, merge_cfg), daemon=True).start()

    def _merge_worker(self, selected_rows: list[dict], merge_cfg: dict):
        with MacSleepInhibitor():
            try:
                self._merge_worker_impl(selected_rows, merge_cfg)
            except Exception as e:
                self.append_log(f"[Merge Fatal Error] {e}")
                self.root_window.after(
                    0,
                    self._on_merge_complete,
                    {
                        "moved": 0,
                        "copied": 0,
                        "renamed_2": 0,
                        "deduped": 0,
                        "overwritten": 0,
                        "skipped": 0,
                        "errors": 1,
                        "cleaned_dirs": 0,
                    },
                    merge_cfg.get("dest_root", ""),
                    0.0,
                    selected_rows,
                    [f"[FATAL] {e}"],
                    [merge_cfg.get("dest_root", "")],
                )

    def _merge_worker_impl(self, selected_rows: list[dict], merge_cfg: dict):
        sources_snapshot = merge_cfg["sources"]
        dest_root = merge_cfg["dest_root"]
        op_mode = merge_cfg["op_mode"]
        keep_empty_src_root = merge_cfg["keep_empty_src_root"]
        protect_packages = merge_cfg.get("protect_packages", True)
        apfs_clone = merge_cfg["apfs_clone"]
        hardlink_mode = merge_cfg.get("hardlink_mode", False)
        verify_cross_vol = merge_cfg["verify_cross_vol"]
        symlink_policy = merge_cfg["symlink_policy"]
        follow_symlinks = symlink_policy == "follow"
        rename_older = merge_cfg["rename_older"]
        conflict_suffix = merge_cfg["conflict_suffix"]
        check_identical = merge_cfg["check_identical"]
        strict_meta_types = merge_cfg["strict_meta_types"]
        use_openrsync = merge_cfg["use_openrsync"]
        use_quick_prehash = merge_cfg["use_quick_prehash"]
        cache_enabled = merge_cfg["cache_enabled"]
        trash_uncached = merge_cfg["trash_uncached"]
        max_cache_bytes = merge_cfg["max_cache_bytes"]

        os.makedirs(dest_root, exist_ok=True)
        dest_case_sensitive = is_path_case_sensitive(dest_root)
        dest_fs_type = get_volume_fs_type(dest_root)
        src_fs_types = {s: get_volume_fs_type(s) for s in sources_snapshot}
        any_coarse_fs = dest_fs_type in COARSE_MTIME_FS or any(
            fs in COARSE_MTIME_FS for fs in src_fs_types.values()
        )

        batch_id = f"batch_{datetime.now().strftime('%Y%m%d_%H%M%S')}_{uuid.uuid4().hex[:6]}"
        batch_actions: list[dict] = []
        created_dirs: list[str] = []
        created_dir_set: set[str] = set()
        removed_dirs: list[str] = []
        preserved_empty_dirs: set[str] = set(merge_cfg.get("preserved_empty_dirs", ()))
        sources_with_merged_items: set[str] = set()

        def _mark_dir_preserved(dir_p: str, root_p: str):
            try:
                cur = os.path.realpath(dir_p)
                root_r = os.path.realpath(root_p)
                preserved_empty_dirs.add(cur)
                while cur and cur != root_r:
                    par = os.path.dirname(cur)
                    if not par or par == cur:
                        break
                    preserved_empty_dirs.add(par)
                    cur = par
                preserved_empty_dirs.add(root_r)
            except OSError:
                pass

        def _mark_src_active(root_p: str):
            try:
                sources_with_merged_items.add(os.path.realpath(root_p))
            except OSError:
                pass

        total = len(selected_rows)
        total_bytes = sum(max(r.get("size_bytes", 0), 1) for r in selected_rows)
        done_bytes = 0
        merge_start_t = time.monotonic()
        last_merge_prog_t = [0.0]

        def emit_merge_progress(cur_done_bytes: int, prefix_lbl: str, rel_lbl: str, force: bool = False):
            now_m = time.monotonic()
            if not force and (now_m - last_merge_prog_t[0] < 0.08):
                return
            last_merge_prog_t[0] = now_m
            elapsed = max(now_m - merge_start_t, 0.001)
            spd_bps = cur_done_bytes / elapsed
            eta_s = (
                (total_bytes - cur_done_bytes) / spd_bps
                if spd_bps > 0 and cur_done_bytes > 0
                else -1.0
            )
            pct = (cur_done_bytes / total_bytes * 100.0) if total_bytes else 0.0
            self.root_window.after(
                0,
                self._update_progress,
                f"{prefix_lbl} ({format_bytes(cur_done_bytes)}/{format_bytes(total_bytes)}) "
                f"{spd_bps / (1024 * 1024):.1f} MB/s  ETA: {format_eta(eta_s)} — {rel_lbl}",
                min(pct, 99.5),
            )

        live_stop_check = lambda: self.stop_requested
        report_lines: list[str] = []
        affected_dirs: list[str] = [dest_root]
        newly_merged_map: dict[str, str] = {}

        stats = {
            "moved": 0,
            "copied": 0,
            "renamed_2": 0,
            "deduped": 0,
            "overwritten": 0,
            "skipped": 0,
            "errors": 0,
            "cleaned_dirs": 0,
            "disk_full": False,
        }

        batch_record = {
            "batch_id": batch_id,
            "created_at": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "op_mode": op_mode,
            "sources": list(sources_snapshot),
            "dest": dest_root,
            "stats": stats,
            "created_dirs": created_dirs,
            "removed_dirs": removed_dirs,
            "actions": batch_actions,
            "in_progress": True,
        }
        last_ckpt_len = 0

        # Periodically flush completed actions to history.json (every 50 items) so a
        # mid-merge power loss or force-quit never loses Undo records for already-moved files.
        def _checkpoint_batch(force: bool = False, in_progress: bool = True):
            nonlocal last_ckpt_len
            if not batch_actions and not removed_dirs:
                return
            if not force and (len(batch_actions) - last_ckpt_len) < 50:
                return
            batch_record["in_progress"] = in_progress
            self.cache_mgr.upsert_batch_record(batch_record)
            last_ckpt_len = len(batch_actions)

        def ensure_dir_tracked(target_dir: str):
            to_create = []
            cur = os.path.abspath(target_dir)
            while cur and not os.path.exists(cur):
                to_create.append(cur)
                parent = os.path.dirname(cur)
                if parent == cur:
                    break
                cur = parent
            for d in reversed(to_create):
                os.makedirs(d, exist_ok=True)
                norm_d = os.path.normcase(d)
                if norm_d not in created_dir_set:
                    created_dir_set.add(norm_d)
                    created_dirs.append(d)

        for idx, row in enumerate(selected_rows):
            _checkpoint_batch()
            if self.stop_requested:
                self.append_log("Merge stopped by user.")
                break

            src_file = row["src_file"]
            src_root = row["src_root"]
            rel_path = row["rel_path"]
            dst_rel_path = row.get("dst_rel_path", rel_path)
            is_pkg = row.get("is_package", False)
            is_link = row.get("is_symlink", False)
            is_empty_dir = row.get("is_empty_dir", False)
            override = row.get("override_action")
            target_dst = os.path.join(dest_root, dst_rel_path)
            target_dir = os.path.dirname(target_dst)

            item_base_bytes = done_bytes
            item_size = max(row.get("size_bytes", 0), 1)
            item_live_bytes = [0]
            item_cancelled = False

            # Clamp intra-file byte delta to item_size so progress never overshoots 100% before completion
            def _item_progress_cb(
                delta: int,
                _base=item_base_bytes,
                _sz=item_size,
                _live=item_live_bytes,
                _rel=rel_path,
                _idx=idx,
            ):
                _live[0] += delta
                cur_b = _base + min(_live[0], _sz)
                emit_merge_progress(cur_b, f"Merging [{_idx + 1}/{total}]", _rel)

            def _item_status_cb(
                phase_msg: str,
                _base=item_base_bytes,
                _sz=item_size,
                _rel=rel_path,
                _idx=idx,
            ):
                emit_merge_progress(_base + _sz, f"{phase_msg} [{_idx + 1}/{total}]", _rel, force=True)

            emit_merge_progress(item_base_bytes, f"Merging [{idx + 1}/{total}]", rel_path, force=(idx == 0))

            try:
                if override == "force_skip":
                    if is_empty_dir:
                        _mark_dir_preserved(src_file, src_root)
                    stats["skipped"] += 1
                    row["failed"] = False
                    row["merged"] = True
                    self.root_window.after(0, self._set_row_status, row, "⏭ Skipped (Ovr)", self.theme["fg_muted"])
                    self.append_log(f"[Skipped Override] {rel_path}")
                    continue

                if not os.path.lexists(src_file):
                    stats["errors"] += 1
                    row["failed"] = True
                    self.root_window.after(0, self._set_row_status, row, "✖ Missing", self.theme["error_fg"])
                    self.append_log(f"[Merge Error] Source missing: {src_file}")
                    continue

                # Guard Finder-Locked / permission issues cleanly instead of partial move errors
                if is_item_finder_locked(src_file):
                    if is_empty_dir:
                        _mark_dir_preserved(src_file, src_root)
                    stats["errors"] += 1
                    row["failed"] = True
                    self.root_window.after(0, self._set_row_status, row, "✖ Locked", self.theme["error_fg"])
                    self.append_log(f"[Merge Error] Source is Finder-locked (Cmd+I -> uncheck Locked): {src_file}")
                    continue

                if op_mode == "move" and not os.access(os.path.dirname(src_file), os.W_OK | os.X_OK):
                    if is_empty_dir:
                        _mark_dir_preserved(src_file, src_root)
                    stats["errors"] += 1
                    row["failed"] = True
                    self.root_window.after(0, self._set_row_status, row, "✖ Read-Only Src", self.theme["error_fg"])
                    self.append_log(f"[Merge Error] Source parent folder is read-only for Move: {src_file}")
                    continue

                # Re-check broken symlinks/Finder Aliases live so Merge All does not silently transfer
                # shortcuts flagged by Pre-Flight, while still allowing fix-target + Retry Failed.
                if str(row.get("preflight_error") or "").startswith("Broken "):
                    if is_link:
                        l_target, _, l_broken = resolve_shortcut_target(src_file, is_symlink=True)
                        if l_broken:
                            stats["errors"] += 1
                            row["failed"] = True
                            self.root_window.after(0, self._set_row_status, row, "✖ Broken Link", self.theme["error_fg"])
                            self.append_log(f"[Merge Error] Broken symlink target missing ({l_target}): {src_file}")
                            continue
                    elif row.get("is_alias"):
                        a_target, _, a_broken = resolve_shortcut_target(src_file, is_alias=True)
                        if a_broken:
                            stats["errors"] += 1
                            row["failed"] = True
                            self.root_window.after(0, self._set_row_status, row, "✖ Broken Alias", self.theme["error_fg"])
                            self.append_log(f"[Merge Error] Broken Finder Alias target missing ({a_target}): {src_file}")
                            continue

                src_was_followed_symlink = follow_symlinks and os.path.islink(src_file)
                followed_symlink_target = os.readlink(src_file) if src_was_followed_symlink else None

                # Pre-transfer disk space guard for items requiring real new blocks on Destination
                raw_bytes = row.get("size_bytes", 0)
                if (
                    not is_empty_dir
                    and raw_bytes > 0
                    and override != "force_skip"
                    and not (
                        row["plan_kind"] in ("identical", "global_dup")
                        and override not in ("force_keep_global", "force_src_clean", "force_dst_clean", "force_overwrite")
                    )
                    and not (
                        row["plan_kind"] == "conflict_skip"
                        and override not in ("force_src_clean", "force_dst_clean", "force_overwrite")
                    )
                ):
                    same_vol_item = are_on_same_volume(src_file, target_dir)
                    zero_block_same_vol = (op_mode == "move" and same_vol_item) or (
                        op_mode == "copy"
                        and same_vol_item
                        and (
                            (apfs_clone and platform.system() == "Darwin" and not is_link)
                            or (hardlink_mode and not is_pkg and not is_link)
                        )
                    )
                    if not zero_block_same_vol:
                        anc_dst = get_existing_ancestor(target_dir)
                        if anc_dst:
                            try:
                                avail_free = shutil.disk_usage(anc_dst).free
                                reclaimed_b = 0
                                if override == "force_overwrite" and os.path.lexists(target_dst):
                                    reclaimed_b = get_path_size_bytes(
                                        target_dst,
                                        is_package=os.path.isdir(target_dst) and not os.path.islink(target_dst),
                                        is_symlink=os.path.islink(target_dst),
                                    )
                                if avail_free + reclaimed_b < raw_bytes:
                                    raise OSError(
                                        errno.ENOSPC,
                                        f"Not enough space at Destination (need {format_bytes(raw_bytes)}, only {format_bytes(avail_free)} free)",
                                    )
                            except OSError as disk_err:
                                if disk_err.errno == errno.ENOSPC:
                                    raise

                if is_empty_dir:
                    if not os.path.lexists(target_dst):
                        ensure_dir_tracked(target_dst)
                        batch_actions.append({
                            "id": uuid.uuid4().hex[:8],
                            "type": "create_empty_dir",
                            "op": op_mode,
                            "created_in_dest": True,
                            "rel_path": rel_path,
                            "src_path": src_file,
                            "dst_path": target_dst,
                            "is_package": False,
                            "is_symlink": False,
                            "cache_path": None,
                            "undone": False,
                            "timestamp": datetime.now().isoformat(),
                        })
                        done_lbl = "✔ Moved Dir" if op_mode == "move" else "✔ Created Dir"
                        log_verb = "Moved Empty Dir" if op_mode == "move" else "Created Empty Dir"
                        self.root_window.after(0, self._set_row_status, row, done_lbl, self.theme["success_fg"])
                        self.append_log(f"[{log_verb}] {rel_path}")
                    else:
                        if op_mode == "move":
                            # Record Undo metadata when Move removes an empty Source folder whose target dir already existed
                            batch_actions.append({
                                "id": uuid.uuid4().hex[:8],
                                "type": "create_empty_dir",
                                "op": "move",
                                "created_in_dest": False,
                                "rel_path": rel_path,
                                "src_path": src_file,
                                "dst_path": target_dst,
                                "is_package": False,
                                "is_symlink": False,
                                "cache_path": None,
                                "undone": False,
                                "timestamp": datetime.now().isoformat(),
                            })
                        self.root_window.after(0, self._set_row_status, row, "✔ Dir Exists", self.theme["prev_batch_fg"])
                    _mark_src_active(src_root)
                    row["failed"] = False
                    row["merged"] = True
                    continue

                # Handle Global (Path-Independent) Duplicate rows safely
                if row["plan_kind"] == "global_dup" and override != "force_keep_global":
                    # Only treat as a live duplicate if the matching copy actually exists inside Destination
                    # (never fall back to an unchecked/untransferred earlier Source file).
                    cmp_disk = row.get("global_compare_dest_path")
                    live_match = cmp_disk if (cmp_disk and os.path.lexists(cmp_disk)) else None
                    if live_match and not _is_same_dir_entry(live_match, src_file, dest_case_sensitive):
                        # Re-verify equality before deleting/skipping
                        ok_g, _, r_g = verify_files_100_percent_same(
                            src_file,
                            live_match,
                            strict_meta_for_types=strict_meta_types,
                            use_openrsync=use_openrsync,
                            use_quick_prehash=use_quick_prehash,
                            is_package=(is_pkg or (os.path.isdir(live_match) and not os.path.islink(live_match))),
                            src_is_symlink=is_link,
                            dst_is_symlink=(os.path.islink(live_match) and not follow_symlinks),
                            follow_symlinks=follow_symlinks,
                            hash_cache=self.hash_cache,
                            mtime_tolerance=2.0 if any_coarse_fs else 1.0,
                        )
                        if ok_g:
                            if op_mode == "move":
                                cache_path = None
                                trashed_fallback = False
                                if cache_enabled:
                                    cache_path, c_notes = self.cache_mgr.store_file_in_cache(
                                        src_file, batch_id, max_cache_bytes, move_to_cache=True, is_package=is_pkg
                                    )
                                    for n in c_notes:
                                        self.append_log(f"[Cache] {n}")
                                if os.path.lexists(src_file):
                                    if trash_uncached:
                                        trashed_ok, trash_msg = move_to_os_trash(src_file)
                                        if not trashed_ok:
                                            raise IOError(
                                                f"Could not move uncached global duplicate to OS Trash ({trash_msg}); source preserved safely."
                                            )
                                        trashed_fallback = True
                                        self.append_log(f"[Trash Fallback] {rel_path}: {trash_msg}")
                                    elif os.path.islink(src_file):
                                        os.unlink(src_file)
                                    elif is_pkg or os.path.isdir(src_file):
                                        shutil.rmtree(src_file)
                                    else:
                                        os.remove(src_file)
                                stats["deduped"] += 1
                                batch_actions.append({
                                    "id": uuid.uuid4().hex[:8],
                                    "type": "dedupe_removed",
                                    "rel_path": rel_path,
                                    "src_path": src_file,
                                    "dst_path": live_match,
                                    "is_package": is_pkg,
                                    "is_symlink": is_link,
                                    "cache_path": cache_path,
                                    "trashed_fallback": trashed_fallback,
                                    "undone": False,
                                    "timestamp": datetime.now().isoformat(),
                                })
                                self.root_window.after(
                                    0, self._set_row_status, row, "✔ Global Dup (Del)", self.theme["prev_batch_fg"]
                                )
                                self.append_log(f"[Global Dup - Deleted Src] {rel_path} (matched '{live_match}')")
                            else:
                                stats["deduped"] += 1
                                self.root_window.after(
                                    0, self._set_row_status, row, "✔ Global Dup (Skip)", self.theme["prev_batch_fg"]
                                )
                                self.append_log(f"[Global Dup - Skipped Copy] {rel_path} (matched '{live_match}')")
                            row["failed"] = False
                            row["merged"] = True
                            continue
                    self.append_log(
                        f"[Global Dup Fallback] Matching file no longer verified at '{cmp_disk}'; transferring '{rel_path}' normally."
                    )

                ensure_dir_tracked(target_dir)

                # Unique destination slot on disk
                if not os.path.lexists(target_dst):
                    if op_mode == "move":
                        method = perform_move_item(
                            src_file,
                            target_dst,
                            is_package=is_pkg,
                            verify_cross_vol=verify_cross_vol,
                            symlink_policy=symlink_policy,
                            progress_cb=_item_progress_cb,
                            stop_check=live_stop_check,
                            status_cb=_item_status_cb,
                        )
                        stats["moved"] += 1
                        batch_actions.append({
                            "id": uuid.uuid4().hex[:8],
                            "type": "move_new",
                            "rel_path": rel_path,
                            "src_path": src_file,
                            "dst_path": target_dst,
                            "is_package": is_pkg,
                            "is_symlink": is_link,
                            "symlink_follow": src_was_followed_symlink,
                            "followed_symlink_target": followed_symlink_target,
                            "cache_path": None,
                            "undone": False,
                            "timestamp": datetime.now().isoformat(),
                        })
                        badge = "✔ Moved (Verified)" if method in ("verified_cross_vol_move", "deref_move") else "✔ Moved"
                        self.root_window.after(0, self._set_row_status, row, badge, self.theme["success_fg"])
                        self.append_log(f"[Moved - {method}] {rel_path}")
                    else:
                        method = perform_copy_item(
                            src_file,
                            target_dst,
                            is_package=is_pkg,
                            use_apfs_clone=apfs_clone,
                            symlink_policy=symlink_policy,
                            use_hardlink=hardlink_mode,
                            progress_cb=_item_progress_cb,
                            stop_check=live_stop_check,
                        )
                        stats["copied"] += 1
                        batch_actions.append({
                            "id": uuid.uuid4().hex[:8],
                            "type": "copy_new",
                            "rel_path": rel_path,
                            "src_path": src_file,
                            "dst_path": target_dst,
                            "is_package": is_pkg,
                            "is_symlink": is_link,
                            "cache_path": None,
                            "undone": False,
                            "timestamp": datetime.now().isoformat(),
                        })
                        badge = (
                            "✔ Hardlinked"
                            if method == "hardlink"
                            else ("✔ Cloned (APFS)" if method == "apfs_clone" else "✔ Copied")
                        )
                        self.root_window.after(0, self._set_row_status, row, badge, self.theme["success_fg"])
                        self.append_log(f"[Copied - {method}] {rel_path}")
                    row["failed"] = False
                    row["merged"] = True
                    continue

                # Handle manual overwrite override cleanly with Undo Cache / OS Trash backup
                if override == "force_overwrite":
                    dst_is_link = os.path.islink(target_dst)
                    dst_is_pkg = os.path.isdir(target_dst) and not dst_is_link
                    if not is_pkg and dst_is_pkg and not is_macos_package(target_dst):
                        raise IOError(f"Refusing to overwrite non-package folder '{target_dst}' with a file.")
                    if is_item_finder_locked(target_dst):
                        raise IOError(f"Destination item is Finder-locked: {target_dst}")
                    cache_path = None
                    trashed_fallback = False
                    if cache_enabled:
                        cache_path, c_notes = self.cache_mgr.store_file_in_cache(
                            target_dst, batch_id, max_cache_bytes, move_to_cache=True, is_package=dst_is_pkg
                        )
                        for n in c_notes:
                            self.append_log(f"[Cache] {n}")
                    if os.path.lexists(target_dst):
                        if trash_uncached:
                            trashed_ok, trash_msg = move_to_os_trash(target_dst)
                            if not trashed_ok:
                                raise IOError(
                                    f"Could not move uncached target to OS Trash ({trash_msg}); target preserved safely."
                                )
                            trashed_fallback = True
                            self.append_log(f"[Trash Fallback] Overwritten target {rel_path}: {trash_msg}")
                        elif os.path.islink(target_dst):
                            os.unlink(target_dst)
                        elif os.path.isdir(target_dst):
                            shutil.rmtree(target_dst)
                        else:
                            os.remove(target_dst)
                    try:
                        if op_mode == "move":
                            perform_move_item(
                                src_file,
                                target_dst,
                                is_package=is_pkg,
                                verify_cross_vol=verify_cross_vol,
                                symlink_policy=symlink_policy,
                                progress_cb=_item_progress_cb,
                                stop_check=live_stop_check,
                                status_cb=_item_status_cb,
                            )
                            stats["moved"] += 1
                        else:
                            perform_copy_item(
                                src_file,
                                target_dst,
                                is_package=is_pkg,
                                use_apfs_clone=apfs_clone,
                                symlink_policy=symlink_policy,
                                use_hardlink=hardlink_mode,
                                progress_cb=_item_progress_cb,
                                stop_check=live_stop_check,
                            )
                            stats["copied"] += 1
                    except Exception:
                        # Roll back displaced cache backup if incoming transfer fails
                        if cache_path and os.path.lexists(cache_path) and not os.path.lexists(target_dst):
                            try:
                                if os.path.islink(cache_path):
                                    os.symlink(os.readlink(cache_path), target_dst)
                                    os.unlink(cache_path)
                                else:
                                    shutil.move(cache_path, target_dst)
                            except OSError:
                                pass
                        raise
                    stats["overwritten"] += 1
                    batch_actions.append({
                        "id": uuid.uuid4().hex[:8],
                        "type": "overwrite_replaced",
                        "rel_path": rel_path,
                        "op": op_mode,
                        "src_path": src_file,
                        "dst_path": target_dst,
                        "is_package": is_pkg,
                        "is_symlink": is_link,
                        "symlink_follow": src_was_followed_symlink and op_mode == "move",
                        "followed_symlink_target": followed_symlink_target if op_mode == "move" else None,
                        "dst_is_package": dst_is_pkg,
                        "dst_is_symlink": dst_is_link,
                        "cache_path": cache_path,
                        "trashed_fallback": trashed_fallback,
                        "undone": False,
                        "timestamp": datetime.now().isoformat(),
                    })
                    row["failed"] = False
                    row["merged"] = True
                    self.root_window.after(
                        0, self._set_row_status, row, "✔ Overwritten (Ovr)", self.theme["override_fg"]
                    )
                    self.append_log(f"[Override Overwrite] '{rel_path}' replaced Destination (cached={bool(cache_path)})")
                    continue

                item_mtime_tol = (
                    2.0
                    if (dest_fs_type in COARSE_MTIME_FS or src_fs_types.get(src_root) in COARSE_MTIME_FS)
                    else 1.0
                )

                # Same-path collision: run 100%-same dual verification when enabled
                if check_identical and override not in ("force_src_clean", "force_dst_clean", "force_keep_global"):
                    dst_is_link = os.path.islink(target_dst) and not follow_symlinks
                    dst_is_pkg = os.path.isdir(target_dst) and not dst_is_link
                    cached_verdict = None
                    try:
                        s_st = os.lstat(src_file)
                        d_st = os.lstat(target_dst)
                        ckey = (
                            os.path.realpath(src_file),
                            os.path.realpath(target_dst),
                            s_st.st_size,
                            s_st.st_mtime_ns,
                            d_st.st_size,
                            d_st.st_mtime_ns,
                            strict_meta_types,
                            use_openrsync,
                            bool(is_pkg or dst_is_pkg),
                            bool(is_link or dst_is_link),
                            bool(follow_symlinks),
                            item_mtime_tol,
                        )
                        cached_verdict = self.scan_verify_cache.get(ckey)
                    except OSError:
                        pass

                    if cached_verdict is not None:
                        is_same, _, reason = cached_verdict
                        reason = f"{reason} [Scan-Cached]"
                    else:
                        is_same, _, reason = verify_files_100_percent_same(
                            src_file,
                            target_dst,
                            strict_meta_for_types=strict_meta_types,
                            use_openrsync=use_openrsync,
                            use_quick_prehash=use_quick_prehash,
                            is_package=(is_pkg or dst_is_pkg),
                            src_is_symlink=is_link,
                            dst_is_symlink=dst_is_link,
                            follow_symlinks=follow_symlinks,
                            hash_cache=self.hash_cache,
                            mtime_tolerance=item_mtime_tol,
                        )

                    if is_same:
                        if op_mode == "move":
                            if _is_same_dir_entry(src_file, target_dst, dest_case_sensitive):
                                raise IOError(
                                    f"Refusing to deduplicate '{rel_path}' against the same directory entry."
                                )
                            cache_path = None
                            trashed_fallback = False
                            if cache_enabled:
                                cache_path, c_notes = self.cache_mgr.store_file_in_cache(
                                    src_file, batch_id, max_cache_bytes, move_to_cache=True, is_package=is_pkg
                                )
                                for n in c_notes:
                                    self.append_log(f"[Cache] {n}")
                            if os.path.lexists(src_file):
                                if trash_uncached:
                                    trashed_ok, trash_msg = move_to_os_trash(src_file)
                                    if not trashed_ok:
                                        raise IOError(
                                            f"Could not move uncached duplicate to OS Trash ({trash_msg}); source preserved safely."
                                        )
                                    trashed_fallback = True
                                    self.append_log(f"[Trash Fallback] {rel_path}: {trash_msg}")
                                elif os.path.islink(src_file):
                                    os.unlink(src_file)
                                elif is_pkg or os.path.isdir(src_file):
                                    shutil.rmtree(src_file)
                                else:
                                    os.remove(src_file)
                            stats["deduped"] += 1
                            batch_actions.append({
                                "id": uuid.uuid4().hex[:8],
                                "type": "dedupe_removed",
                                "rel_path": rel_path,
                                "src_path": src_file,
                                "dst_path": target_dst,
                                "is_package": is_pkg,
                                "is_symlink": is_link,
                                "cache_path": cache_path,
                                "trashed_fallback": trashed_fallback,
                                "undone": False,
                                "timestamp": datetime.now().isoformat(),
                            })
                            self.root_window.after(
                                0, self._set_row_status, row, "✔ Same (Cached/Del)", self.theme["prev_batch_fg"]
                            )
                            self.append_log(f"[100% Same - Deleted Src] {rel_path} ({reason})")
                        else:
                            stats["deduped"] += 1
                            self.root_window.after(
                                0, self._set_row_status, row, "✔ Same (Skipped)", self.theme["prev_batch_fg"]
                            )
                            self.append_log(f"[100% Same - Skipped Copy] {rel_path} ({reason})")
                        row["failed"] = False
                        row["merged"] = True
                        continue
                    else:
                        self.append_log(f"[Different -> Conflict] {rel_path}: {reason}")

                # Enforce conflict suffix rename rule unless overridden per row
                if not rename_older and override not in ("force_src_clean", "force_dst_clean", "force_overwrite"):
                    stats["skipped"] += 1
                    row["failed"] = False
                    row["merged"] = True
                    self.root_window.after(
                        0, self._set_row_status, row, "⏭ Conflict (Skipped)", self.theme["warn_fg"]
                    )
                    self.append_log(
                        f"[Conflict Skipped - Rename OFF] '{rel_path}' differs from Destination; kept existing intact."
                    )
                    continue

                # Different versions (or 100%-same check OFF or manual keep-both override)
                src_ts = get_file_timestamp_tuple(src_file, follow_symlinks=follow_symlinks)
                dst_ts = get_file_timestamp_tuple(target_dst, follow_symlinks=follow_symlinks)
                dst_is_regular_dir = (
                    (not is_pkg)
                    and os.path.isdir(target_dst)
                    and not os.path.islink(target_dst)
                    and not is_macos_package(target_dst)
                )
                if dst_is_regular_dir:
                    src_wins_clean = False
                elif override == "force_src_clean":
                    src_wins_clean = True
                elif override == "force_dst_clean":
                    src_wins_clean = False
                else:
                    src_wins_clean = src_ts > dst_ts

                fname = os.path.basename(target_dst)
                src_tag_dir = os.path.dirname(src_file) if src_root == src_file else src_root
                s_tag = (
                    os.path.basename(dest_root.rstrip(os.sep)) or "Dest"
                    if src_wins_clean
                    else (os.path.basename(src_tag_dir.rstrip(os.sep)) or "Source")
                )
                older_dst_path, older_dst_name = get_next_numbered_path(
                    target_dir,
                    fname,
                    start_index=2,
                    case_sensitive=dest_case_sensitive,
                    suffix_style=conflict_suffix,
                    source_tag=s_tag,
                )

                if src_wins_clean:
                    if is_item_finder_locked(target_dst):
                        raise IOError(f"Destination item is Finder-locked and cannot be renamed: {target_dst}")
                    dst_is_link = os.path.islink(target_dst)
                    dst_is_pkg = os.path.isdir(target_dst) and not dst_is_link
                    cache_path = None
                    if cache_enabled:
                        cache_path, c_notes = self.cache_mgr.store_file_in_cache(
                            target_dst, batch_id, max_cache_bytes, move_to_cache=False, is_package=dst_is_pkg
                        )
                        for n in c_notes:
                            self.append_log(f"[Cache] {n}")

                    shutil.move(target_dst, older_dst_path)
                    try:
                        if op_mode == "move":
                            perform_move_item(
                                src_file,
                                target_dst,
                                is_package=is_pkg,
                                verify_cross_vol=verify_cross_vol,
                                symlink_policy=symlink_policy,
                                progress_cb=_item_progress_cb,
                                stop_check=live_stop_check,
                                status_cb=_item_status_cb,
                            )
                            stats["moved"] += 1
                        else:
                            perform_copy_item(
                                src_file,
                                target_dst,
                                is_package=is_pkg,
                                use_apfs_clone=apfs_clone,
                                symlink_policy=symlink_policy,
                                use_hardlink=hardlink_mode,
                                progress_cb=_item_progress_cb,
                                stop_check=live_stop_check,
                            )
                            stats["copied"] += 1
                    except Exception:
                        # Roll back older destination rename (and discard redundant cache copy) if
                        # moving/copying the incoming file fails, preventing half-swapped state.
                        if os.path.lexists(older_dst_path) and not os.path.lexists(target_dst):
                            try:
                                shutil.move(older_dst_path, target_dst)
                            except OSError:
                                pass
                        if cache_path and os.path.lexists(cache_path):
                            try:
                                if os.path.islink(cache_path):
                                    os.unlink(cache_path)
                                elif os.path.isdir(cache_path):
                                    shutil.rmtree(cache_path, ignore_errors=True)
                                else:
                                    os.remove(cache_path)
                            except OSError:
                                pass
                        raise
                    stats["renamed_2"] += 1

                    batch_actions.append({
                        "id": uuid.uuid4().hex[:8],
                        "type": "displaced_older_to_2",
                        "rel_path": rel_path,
                        "op": op_mode,
                        "src_path": src_file,
                        "dst_path": target_dst,
                        "displaced_to": older_dst_path,
                        "is_package": is_pkg,
                        "is_symlink": is_link,
                        "symlink_follow": src_was_followed_symlink and op_mode == "move",
                        "followed_symlink_target": followed_symlink_target if op_mode == "move" else None,
                        "dst_is_package": dst_is_pkg,
                        "dst_is_symlink": dst_is_link,
                        "cache_path": cache_path,
                        "undone": False,
                        "timestamp": datetime.now().isoformat(),
                    })
                    self.root_window.after(
                        0, self._set_row_status, row, f"✔ Dst->{older_dst_name}", self.theme["warn_fg"]
                    )
                    self.append_log(
                        f"[Newer Kept] '{rel_path}' kept Source; older Dest renamed -> '{older_dst_name}'"
                    )
                else:
                    if op_mode == "move":
                        perform_move_item(
                            src_file,
                            older_dst_path,
                            is_package=is_pkg,
                            verify_cross_vol=verify_cross_vol,
                            symlink_policy=symlink_policy,
                            progress_cb=_item_progress_cb,
                            stop_check=live_stop_check,
                            status_cb=_item_status_cb,
                        )
                        stats["moved"] += 1
                    else:
                        perform_copy_item(
                            src_file,
                            older_dst_path,
                            is_package=is_pkg,
                            use_apfs_clone=apfs_clone,
                            symlink_policy=symlink_policy,
                            use_hardlink=hardlink_mode,
                            progress_cb=_item_progress_cb,
                            stop_check=live_stop_check,
                        )
                        stats["copied"] += 1
                    stats["renamed_2"] += 1

                    batch_actions.append({
                        "id": uuid.uuid4().hex[:8],
                        "type": f"{op_mode}_older_as_2",
                        "rel_path": rel_path,
                        "src_path": src_file,
                        "dst_path": older_dst_path,
                        "is_package": is_pkg,
                        "is_symlink": is_link,
                        "symlink_follow": src_was_followed_symlink and op_mode == "move",
                        "followed_symlink_target": followed_symlink_target if op_mode == "move" else None,
                        "cache_path": None,
                        "undone": False,
                        "timestamp": datetime.now().isoformat(),
                    })
                    self.root_window.after(
                        0, self._set_row_status, row, f"✔ Src->{older_dst_name}", self.theme["warn_fg"]
                    )
                    self.append_log(
                        f"[Older Renamed] '{rel_path}' Source saved -> '{older_dst_name}' (Dest kept clean)"
                    )

                row["failed"] = False
                row["merged"] = True

            except MergeCancelledError:
                item_cancelled = True
                self.append_log(f"[Cancelled Mid-File] Partial transfer cleaned; '{rel_path}' left intact.")
                report_lines.append(f"[CANCEL] {rel_path} | Cancelled mid-transfer (source intact)")
                break

            except OSError as e:
                if is_empty_dir:
                    _mark_dir_preserved(src_file, src_root)
                stats["errors"] += 1
                row["failed"] = True
                if e.errno == errno.ENOSPC:
                    stats["disk_full"] = True
                    self.root_window.after(0, self._set_row_status, row, "✖ No Space", self.theme["error_fg"])
                    self.append_log(
                        f"[Disk Full / ENOSPC] Not enough space at Destination for '{rel_path}': {e}. "
                        f"Stopping remaining transfers safely (source files left intact)."
                    )
                    report_lines.append(f"[NO SPACE] {rel_path} -> {e}")
                    break
                self.root_window.after(0, self._set_row_status, row, "✖ Error", self.theme["error_fg"])
                self.append_log(f"[Merge Error] Failed processing '{rel_path}': {e}")
                report_lines.append(f"[FAIL]  {rel_path} -> {e}")
                try:
                    if hasattr(self, "disk_logger"):
                        self.disk_logger.debug(traceback.format_exc())
                except Exception:
                    pass

            except Exception as e:
                if is_empty_dir:
                    _mark_dir_preserved(src_file, src_root)
                stats["errors"] += 1
                row["failed"] = True
                self.root_window.after(0, self._set_row_status, row, "✖ Error", self.theme["error_fg"])
                self.append_log(f"[Merge Error] Failed processing '{rel_path}': {e}")
                report_lines.append(f"[FAIL]  {rel_path} -> {e}")
                try:
                    if hasattr(self, "disk_logger"):
                        self.disk_logger.debug(traceback.format_exc())
                except Exception:
                    pass
            finally:
                if row.get("merged") and not row.get("failed") and override != "force_skip" and not (
                    row["plan_kind"] == "conflict_skip"
                    and override not in ("force_src_clean", "force_dst_clean", "force_overwrite")
                ):
                    _mark_src_active(src_root)
                if not item_cancelled:
                    done_bytes = item_base_bytes + item_size

        # In Move mode, clean up empty leftover nested folders & optionally empty source roots bottom-up
        if op_mode == "move" and not self.stop_requested:
            for src_root in sources_snapshot:
                if not os.path.exists(src_root) or not os.path.isdir(src_root) or os.path.islink(src_root):
                    continue
                if protect_packages and is_macos_package(src_root):
                    continue
                src_root_real = os.path.realpath(src_root)
                # Walk topdown=True first so atomic macOS bundles (.app, .xcodeproj, etc.) are pruned
                # before descending, then iterate reversed bottom-up to clean empty non-package folders.
                cleanup_dirs: list[str] = []
                for dirpath, dirnames, _ in os.walk(src_root, topdown=True, followlinks=False):
                    if protect_packages:
                        dirnames[:] = [
                            d for d in dirnames
                            if not is_macos_package(os.path.join(dirpath, d))
                        ]
                    cleanup_dirs.append(dirpath)
                for dirpath in reversed(cleanup_dirs):
                    dp_real = os.path.realpath(dirpath)
                    if dp_real in preserved_empty_dirs:
                        continue
                    if dp_real == src_root_real:
                        if keep_empty_src_root:
                            continue
                        # Leave untouched already-empty Source folders alone (e.g., empty root in Contents Only mode)
                        if src_root_real not in sources_with_merged_items:
                            continue
                        if is_protected_source_root(src_root):
                            self.append_log(
                                f"[Protected Root Preserved] Kept standard/mount folder: {src_root}"
                            )
                            continue
                    try:
                        entries = os.listdir(dirpath)
                        real_entries = [e for e in entries if not is_ignored_junk_file(e)]
                        if not real_entries:
                            for junk in entries:
                                junk_p = os.path.join(dirpath, junk)
                                try:
                                    if os.path.isfile(junk_p) or os.path.islink(junk_p):
                                        os.remove(junk_p)
                                except OSError:
                                    pass
                            os.rmdir(dirpath)
                            removed_dirs.append(dirpath)
                            stats["cleaned_dirs"] += 1
                            self.append_log(f"[Cleaned Empty Dir] {dirpath}")
                    except OSError as e:
                        self.append_log(f"[Cleanup Warning] Could not remove folder '{dirpath}': {e}")

        # Flush final persistent batch history record & clear in_progress flag
        _checkpoint_batch(force=True, in_progress=False)

        self.root_window.after(
            0,
            self._on_merge_complete,
            stats,
            dest_root,
            time.monotonic() - merge_start_t,
            selected_rows,
            report_lines,
            affected_dirs,
        )

    def _on_merge_complete(
        self,
        stats: dict,
        dest_root: str,
        elapsed_sec: float,
        selected_rows: list[dict] | None = None,
        report_lines: list[str] | None = None,
        affected_dirs: list[str] | None = None,
    ):
        if self.progress_popup:
            self.progress_popup.close()
            self.progress_popup = None

        # Evaluate row outcomes on the main thread after all queued _set_row_status callbacks finish
        final_report_lines = list(report_lines or [])
        final_affected_dirs = list(affected_dirs or [dest_root])
        for row in (selected_rows or []):
            if row.get("merged"):
                if not row.get("failed"):
                    row["preflight_error"] = None
                st_lbl = row.get("status_text", "Done")
                clean_lbl = st_lbl.replace(" (This Run)", "").replace(" (Prev Batch)", "")
                if "(This Run)" not in st_lbl and "(Prev Batch)" not in st_lbl:
                    self._set_row_status(
                        row,
                        f"{clean_lbl} (This Run)",
                        row.get("status_color", self.theme["success_fg"]),
                    )
                if not clean_lbl.startswith("⏭"):
                    try:
                        self.prev_merged_map[
                            (os.path.realpath(dest_root), os.path.realpath(row["src_file"]))
                        ] = clean_lbl.removeprefix("✔ ")
                    except OSError:
                        pass
                dst_parent = os.path.dirname(row.get("dst_file", dest_root))
                if dst_parent and dst_parent not in final_affected_dirs and os.path.isdir(dst_parent):
                    final_affected_dirs.append(dst_parent)
                final_report_lines.append(f"[OK]    {row['rel_path']} | {clean_lbl}")
            elif not row.get("failed") and self.stop_requested:
                final_report_lines.append(f"[SKIP]  {row['rel_path']} | Cancelled before processing")

        report_lines = final_report_lines
        affected_dirs = final_affected_dirs

        self._lock_ui(False)
        self.progress_var.set(100)
        self.refresh_cache_display()
        self._recalculate_summary_counts()
        self._refresh_retry_button_state()
        self._refresh_dest_info()
        self._refresh_action_states()

        disk_full = bool(stats.get("disk_full"))
        summary = (
            f"Merge complete in {elapsed_sec:.1f}s — Moved: {stats['moved']}, Copied: {stats['copied']}, "
            f"Suffix Renamed: {stats['renamed_2']}, 100% Same: {stats['deduped']}, "
            f"Overwritten: {stats['overwritten']}, Skipped: {stats['skipped']}, "
            f"Cleaned Empty Folders: {stats['cleaned_dirs']}, Errors: {stats['errors']}."
        )
        if disk_full:
            summary = f"✖ Stopped — Destination ran out of disk space! {summary}"
        self.status_label.config(
            text=summary,
            fg=self.theme["success_fg"] if stats["errors"] == 0 else self.theme["error_fg"],
        )
        self.append_log(summary)
        if self._close_after_stop:
            self._close_after_stop = False
            self._save_ui_prefs()
            self.root_window.destroy()
            return

        if disk_full:
            send_macos_notification(
                "Destination ran out of disk space! Remaining source files kept safely.",
                title="DirUnify — Not Enough Space",
            )
        else:
            send_macos_notification(
                f"Moved {stats['moved']}, Copied {stats['copied']}, Deduped {stats['deduped']}, Errors {stats['errors']}"
            )

        card_summary = (
            f"• Operation Duration   : {elapsed_sec:.1f}s\n"
            f"• Moved / Copied       : {stats['moved']:,} / {stats['copied']:,}\n"
            f"• Conflict (2) Renames : {stats['renamed_2']:,}\n"
            f"• 100% Same Deduped    : {stats['deduped']:,}\n"
            f"• Overwritten / Skipped: {stats['overwritten']:,} / {stats['skipped']:,}\n"
            f"• Empty Folders Cleaned: {stats['cleaned_dirs']:,}\n"
            f"• Errors Encountered   : {stats['errors']:,}\n"
            f"• Destination Root     : {dest_root}"
        )
        hdr_txt = (
            "⚠ Stopped — Not Enough Disk Space"
            if disk_full
            else (
                "🛑 Merge Stopped by User"
                if self.stop_requested
                else ("⚠ Merge Completed with Errors" if stats["errors"] > 0 else "✓ Merge Completed Successfully")
            )
        )
        CompletionReportWindow(
            self.root_window,
            title="DirUnify — Completion Report",
            header_text=hdr_txt,
            summary_text=card_summary,
            log_lines=report_lines or ["No items processed."],
            reveal_paths=(affected_dirs or [dest_root])[:6],
            has_errors=(stats["errors"] > 0),
            on_download_log=self.download_log_txt,
            theme=self.theme,
        )

    def _update_progress(self, msg: str, pct: float):
        self.progress_var.set(pct)
        self.status_label.config(text=msg, fg=self.theme["fg"])
        if self.progress_popup:
            self.progress_popup.update_progress(msg, pct)

    def _set_row_status(self, row: dict, text: str, color: str):
        row["status_text"] = text
        row["status_color"] = color
        lbl = row.get("lbl_status")
        if lbl and lbl.winfo_exists():
            lbl.config(text=text, fg=color, font=self.fonts["control_bold"])
        # Mirror live merge/undo status updates into the Treeview leaf & its ancestor folders
        iid = self.tree_row_to_iid.get(row["uid"])
        if iid and hasattr(self, "tree_view") and self.tree_view.exists(iid):
            vals = list(self.tree_view.item(iid, "values"))
            if len(vals) >= 6:
                vals[5] = text
                self.tree_view.item(iid, values=vals, tags=(self._get_tree_item_tag(row),))
            self._update_ancestor_folder_nodes(iid)

    def _sync_undone_actions_to_table(self, undone_actions: list[dict], batch_dest: str | None = None):
        """
        Keeps the main preview table and prev_merged_map in sync when Undo executes,
        clearing session '(Prev Batch)' state and resetting merged flags so undone
        items do not display stale badges upon re-scan.
        """
        if not undone_actions:
            return
        dest_real = os.path.realpath(batch_dest) if batch_dest else None
        for a in undone_actions:
            sp = a.get("src_path")
            if sp:
                try:
                    real_sp = os.path.realpath(sp)
                except OSError:
                    real_sp = sp
                if dest_real:
                    self.prev_merged_map.pop((dest_real, real_sp), None)
                    self.prev_merged_map.pop((dest_real, sp), None)
                else:
                    for k in [k for k in self.prev_merged_map if k[1] in (sp, real_sp)]:
                        self.prev_merged_map.pop(k, None)
        if not self.rows:
            return
        undone_src_paths = {os.path.normcase(os.path.abspath(a["src_path"])) for a in undone_actions if a.get("src_path")}
        for row in self.rows:
            norm_src = os.path.normcase(os.path.abspath(row["src_file"]))
            if norm_src in undone_src_paths and (
                row.get("merged") or "(Prev Batch)" in row.get("status_text", "")
            ):
                row["merged"] = False
                row["failed"] = False
                self._set_row_status(row, "↩ Undone", self.theme["prev_batch_fg"])
        self._recalculate_summary_counts()

    # --- Step 3: Persistent Selective / Full Undo Dialog (With Search & Action Filter) ---
    def open_undo_dialog(self):
        batches = list(reversed(self.cache_mgr.history))
        if not batches:
            messagebox.showinfo("No History", "No merge history recorded yet.", parent=self.root_window)
            return

        t = self.theme
        dlg = tk.Toplevel(self.root_window)
        dlg.title("Undo / Restore History (Persistent)")
        scr_w = self.root_window.winfo_screenwidth()
        scr_h = self.root_window.winfo_screenheight()
        dlg_w = min(1020, max(780, scr_w - 60))
        dlg_h = min(680, max(500, scr_h - 90))
        dlg.geometry(f"{dlg_w}x{dlg_h}")
        dlg.minsize(760, 480)
        dlg.configure(bg=t["bg"])
        dlg.transient(self.root_window)
        dlg.grab_set()

        tk.Label(
            dlg,
            text="Select a Merge Batch below, then undo the entire batch OR search/filter specific file(s) to restore:",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["heading"],
            anchor="w",
        ).pack(fill="x", padx=14, pady=(12, 6))

        # Top pane: Batch List
        batch_frame = tk.Frame(dlg, bg=t["card_bg"], relief="solid", borderwidth=1)
        batch_frame.pack(fill="x", padx=14, pady=(0, 6))

        batch_listbox = tk.Listbox(
            batch_frame,
            height=6,
            exportselection=False,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            selectbackground=t["btn_accent_bg"],
            selectforeground="#FFFFFF",
            font=self.fonts["mono"],
            bd=0,
            highlightthickness=0,
        )
        batch_listbox.pack(side="left", fill="x", expand=True)
        b_sb = ttk.Scrollbar(batch_frame, orient="vertical", command=batch_listbox.yview)
        b_sb.pack(side="right", fill="y")
        batch_listbox.configure(yscrollcommand=b_sb.set)

        def format_batch_line(b: dict) -> str:
            st = b.get("stats", {})
            b_status = self.cache_mgr.get_batch_status(b)
            srcs = [os.path.basename(s.rstrip(os.sep)) or s for s in b.get("sources", [])]
            src_str = ", ".join(srcs[:2]) + (f" +{len(srcs) - 2}" if len(srcs) > 2 else "")
            return (
                f"[{b.get('created_at', '?')}] ({b.get('op_mode', '?').upper()}) "
                f"{b_status} | Src:[{src_str}] -> {b.get('dest', '')} | "
                f"M:{st.get('moved', 0)} C:{st.get('copied', 0)} "
                f"(2):{st.get('renamed_2', 0)} Dedup:{st.get('deduped', 0)} Ovr:{st.get('overwritten', 0)}"
            )

        def reload_batch_listbox(select_index: int = 0):
            batches[:] = list(reversed(self.cache_mgr.history))
            batch_listbox.delete(0, "end")
            for b in batches:
                batch_listbox.insert("end", format_batch_line(b))
            if batches:
                idx = min(select_index, len(batches) - 1)
                batch_listbox.selection_set(idx)

        # Batch utility bar
        batch_util = tk.Frame(dlg, bg=t["bg"])
        batch_util.pack(fill="x", padx=14, pady=(0, 6))

        current_batch_holder = {"batch": None}

        def open_selected_batch_dest():
            b = current_batch_holder["batch"]
            if b and b.get("dest"):
                open_in_system_file_manager(b["dest"])

        def delete_selected_record():
            b = current_batch_holder["batch"]
            if not b:
                return
            status = self.cache_mgr.get_batch_status(b)
            warn_extra = (
                "\n\nWARNING: This batch is still Active/Partial. Deleting its record will "
                "permanently remove its undo metadata and any cached backups on disk!"
                if status not in ("Undone", "Empty")
                else ""
            )
            if not messagebox.askyesno(
                "Delete History Record",
                f"Remove batch record [{b.get('created_at')}] from history?{warn_extra}",
                parent=dlg,
            ):
                return
            freed = self.cache_mgr.delete_batch_record(b["batch_id"])
            self.refresh_cache_display()
            self._refresh_action_states()
            if freed:
                self.append_log(f"Deleted batch '{b['batch_id']}' history & freed {format_bytes(freed)} cache.")
            else:
                self.append_log(f"Deleted batch '{b['batch_id']}' history record.")
            reload_batch_listbox(0)
            populate_batch_files()

        def clear_undone_records():
            count = self.cache_mgr.delete_undone_batches()
            if count == 0:
                messagebox.showinfo("No Undone Records", "No fully Undone/Empty batch records to remove.", parent=dlg)
                return
            self.refresh_cache_display()
            self._refresh_action_states()
            self.append_log(f"Cleaned {count} completed/undone batch record(s) from history.")
            reload_batch_listbox(0)
            populate_batch_files()

        btn_undo_open_dest = CustomButton(
            batch_util,
            text="📂 Open Batch Dest",
            command=open_selected_batch_dest,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        btn_undo_open_dest.pack(side="left", padx=(0, 6))
        ToolTip(btn_undo_open_dest, "Open this batch's Destination folder in Finder", t)

        btn_undo_del_rec = CustomButton(
            batch_util,
            text="🗑 Delete Batch Record",
            command=delete_selected_record,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        btn_undo_del_rec.pack(side="left", padx=(0, 6))
        ToolTip(btn_undo_del_rec, "Delete the selected batch record from history (and free its cached backups)", t)

        btn_undo_purge_rec = CustomButton(
            batch_util,
            text="🧹 Purge Undone Records",
            command=clear_undone_records,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=3,
        )
        btn_undo_purge_rec.pack(side="left")
        ToolTip(btn_undo_purge_rec, "Remove all fully Undone or Empty batch records from history", t)

        # Middle pane: Search + Action Filter + Individual File Actions
        file_ctrl = tk.Frame(dlg, bg=t["bg"])
        file_ctrl.pack(fill="x", padx=14, pady=(2, 4))

        tk.Label(
            file_ctrl,
            text="Files:",
            bg=t["bg"],
            fg=t["fg"],
            font=self.fonts["control_bold"],
        ).pack(side="left", padx=(0, 6))

        undo_search_var = tk.StringVar(value="")
        ent_undo_search = tk.Entry(
            file_ctrl,
            textvariable=undo_search_var,
            width=22,
            bg=t["entry_bg"],
            fg=t["entry_fg"],
            insertbackground=t["insert_bg"],
            relief="solid",
            borderwidth=1,
            font=self.fonts["control"],
        )
        ent_undo_search.pack(side="left", ipady=3, padx=(0, 6))
        ToolTip(ent_undo_search, "Filter actions in the selected batch by filename, path, or action type", t)

        undo_filter_var = tk.StringVar(value="All Actions")
        filter_choices = [
            "All Actions",
            "Active Only",
            "Moved",
            "Copied",
            "Suffix Renames",
            "Deduped",
            "Overwritten",
            "Cache Evicted",
        ]
        undo_filter_menu = FlatDropdown(
            file_ctrl,
            variable=undo_filter_var,
            options=[(c, c) for c in filter_choices],
            theme=t,
            font=self.fonts["control"],
            padx=8,
            pady=3,
            width=15,
        )
        undo_filter_menu.pack(side="left", padx=(0, 8))
        ToolTip(undo_filter_menu, "Filter displayed actions by status or operation type", t)

        file_checks: list[tuple[dict, tk.BooleanVar]] = []

        def sel_all_files():
            for act, v in file_checks:
                if not act.get("undone"):
                    v.set(True)

        def desel_all_files():
            for _, v in file_checks:
                v.set(False)

        btn_undo_desel_all = CustomButton(
            file_ctrl,
            text="Deselect Visible",
            command=desel_all_files,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=2,
        )
        btn_undo_desel_all.pack(side="right", padx=2)
        ToolTip(btn_undo_desel_all, "Uncheck all visible actions", t)

        btn_undo_sel_all = CustomButton(
            file_ctrl,
            text="Select Visible Active",
            command=sel_all_files,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=8,
            pady=2,
        )
        btn_undo_sel_all.pack(side="right", padx=2)
        ToolTip(btn_undo_sel_all, "Check all visible non-undone actions", t)

        btm = tk.Frame(dlg, bg=t["bg"], pady=8)
        btm.pack(side="bottom", fill="x", padx=14)

        undo_prog_frame = tk.Frame(dlg, bg=t["bg"])
        undo_prog_frame.pack(side="bottom", fill="x", padx=14, pady=(0, 4))

        undo_prog_row = tk.Frame(undo_prog_frame, bg=t["bg"])
        undo_prog_row.pack(fill="x")

        undo_prog_var = tk.DoubleVar(value=0.0)
        undo_prog_bar = ttk.Progressbar(
            undo_prog_row, variable=undo_prog_var, maximum=100
        )
        undo_prog_bar.pack(side="left", fill="x", expand=True, padx=(0, 8))

        undo_state = {"running": False, "stop": False}

        def request_stop_undo():
            if undo_state["running"] and not undo_state["stop"]:
                undo_state["stop"] = True
                undo_status_lbl.config(text="Stopping restore after current item...", fg=t["error_fg"])
                self.status_label.config(text="Stopping restore after current item...", fg=t["error_fg"])

        btn_undo_cancel = CustomButton(
            undo_prog_row,
            text="■ Stop Restore",
            command=request_stop_undo,
            bg=t["stop_bg"],
            fg=t["stop_fg"],
            hover_bg=t["stop_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["stop_bg"],
            font=self.fonts["control_bold"],
            padx=10,
            pady=3,
        )
        btn_undo_cancel.set_state("disabled")
        btn_undo_cancel.pack(side="right")
        ToolTip(btn_undo_cancel, "Stop restoring safely after the current file completes", t)

        undo_status_lbl = tk.Label(
            undo_prog_frame,
            text="Ready to restore.",
            anchor="w",
            bg=t["bg"],
            fg=t["fg_muted"],
            font=self.fonts["control"],
        )
        undo_status_lbl.pack(fill="x", pady=(2, 0))

        files_box = tk.Frame(dlg, bg=t["row_bg"], relief="solid", borderwidth=1)
        files_box.pack(fill="both", expand=True, padx=14, pady=(0, 6))

        f_canvas = tk.Canvas(files_box, bg=t["row_bg"], highlightthickness=0, yscrollincrement=18)
        f_canvas.pack(side="left", fill="both", expand=True)
        self._modal_scroll_canvases.append(f_canvas)
        f_sb = ttk.Scrollbar(files_box, orient="vertical", command=f_canvas.yview)
        f_sb.pack(side="right", fill="y")
        f_canvas.configure(yscrollcommand=f_sb.set)

        f_inner = tk.Frame(f_canvas, bg=t["row_bg"], padx=6, pady=6)
        f_canvas.create_window((0, 0), window=f_inner, anchor="nw")
        f_inner.bind("<Configure>", lambda e: f_canvas.configure(scrollregion=f_canvas.bbox("all")))

        def act_matches_undo_filter(act: dict) -> bool:
            q = undo_search_var.get().strip().lower()
            if q:
                hay = f"{act.get('rel_path', '')} {act.get('type', '')} {act.get('dst_path', '')}".lower()
                if q not in hay:
                    return False
            flt = undo_filter_var.get()
            atype = act.get("type", "")
            is_undone = bool(act.get("undone"))
            if flt == "Active Only":
                return not is_undone
            if flt == "Moved":
                return atype in ("move_new", "move_older_as_2")
            if flt == "Copied":
                return atype in ("copy_new", "copy_older_as_2", "create_empty_dir")
            if flt == "Suffix Renames":
                return atype in ("displaced_older_to_2", "move_older_as_2", "copy_older_as_2")
            if flt == "Deduped":
                return atype == "dedupe_removed"
            if flt == "Overwritten":
                return atype == "overwrite_replaced"
            if flt == "Cache Evicted":
                return atype in ("dedupe_removed", "overwrite_replaced") and not act.get("cache_path") and not is_undone
            return True

        def populate_batch_files(event=None):
            for child in f_inner.winfo_children():
                child.destroy()
            file_checks.clear()

            sel = batch_listbox.curselection()
            if not sel or not batches:
                current_batch_holder["batch"] = None
                return
            batch = batches[sel[0]]
            current_batch_holder["batch"] = batch

            shown = 0
            for act in batch.get("actions", []):
                if not act_matches_undo_filter(act):
                    continue
                is_undone = act.get("undone", False)
                var = tk.BooleanVar(value=False)

                row_f = tk.Frame(f_inner, bg=t["row_bg"])
                row_f.pack(fill="x", pady=1)

                cb = tk.Checkbutton(
                    row_f,
                    variable=var,
                    state="disabled" if is_undone else "normal",
                    bg=t["row_bg"],
                    activebackground=t["row_bg"],
                    selectcolor=t["entry_bg"],
                )
                cb.pack(side="left")

                act_type = act.get("type", "?")
                rel = act.get("rel_path", "")
                if is_undone:
                    badge = "[UNDONE]"
                    fg_col = t["fg_muted"]
                elif act_type in ("dedupe_removed", "overwrite_replaced") and not act.get("cache_path"):
                    if act.get("trashed_fallback"):
                        badge = "[IN OS TRASH]"
                        fg_col = t["warn_fg"]
                    else:
                        badge = "[CACHE EVICTED/CLEARED]"
                        fg_col = t["error_fg"]
                else:
                    badge = "[RESTORABLE]"
                    fg_col = t["success_fg"]

                desc = f"{badge}  ({act_type})  {rel}"
                if act.get("displaced_to"):
                    desc += f"  |  Older at: {os.path.basename(act['displaced_to'])}"
                elif act.get("dst_path") and act_type.endswith("_as_2"):
                    desc += f"  |  Saved as: {os.path.basename(act['dst_path'])}"

                tk.Label(
                    row_f,
                    text=desc,
                    bg=t["row_bg"],
                    fg=fg_col,
                    font=self.fonts["mono"],
                    anchor="w",
                ).pack(side="left", fill="x")

                file_checks.append((act, var))
                shown += 1
                if shown >= 500:
                    tk.Label(
                        f_inner,
                        text="Showing first 500 matching items. Refine Search/Filter above to view specific files.",
                        bg=t["row_bg"],
                        fg=t["warn_fg"],
                        font=self.fonts["caption_italic"],
                    ).pack(fill="x", pady=4)
                    break

        undo_search_var.trace_add("write", lambda *_: populate_batch_files())
        undo_filter_var.trace_add("write", lambda *_: populate_batch_files())
        batch_listbox.bind("<<ListboxSelect>>", populate_batch_files)
        reload_batch_listbox(0)
        populate_batch_files()

        # Bottom Undo Buttons
        def collect_selective_undo_dependencies(batch: dict, chosen_actions: list[dict]) -> list[dict]:
            """
            Computes the transitive closure of later active actions in the same batch that
            wrote to or displaced the same destination path as any selected action, ensuring
            selective Undo cannot restore a later source's file into an earlier source's folder.
            """
            all_acts = batch.get("actions", [])
            selected_ids = {a.get("id") for a in chosen_actions}
            extra: list[dict] = []
            # Use the destination volume's NFC case-sensitivity semantics so case-only collisions
            # on APFS/exFAT/Windows (e.g., Photo.jpg vs photo.jpg) remain linked during selective Undo.
            batch_dest = batch.get("dest") or ""
            batch_cs = (
                is_path_case_sensitive(batch_dest)
                if batch_dest
                else (platform.system() not in ("Darwin", "Windows"))
            )

            def _dest_keys(a: dict) -> set[str]:
                if a.get("type") == "dedupe_removed":
                    return set()
                keys = set()
                for k in ("dst_path", "displaced_to"):
                    p = a.get(k)
                    if p:
                        keys.add(normalize_collision_key(p, batch_cs))
                return keys

            changed = True
            while changed:
                changed = False
                for i, act in enumerate(all_acts):
                    if act.get("id") not in selected_ids:
                        continue
                    act_keys = _dest_keys(act)
                    if not act_keys:
                        continue
                    for j in range(i + 1, len(all_acts)):
                        later = all_acts[j]
                        if later.get("undone") or later.get("id") in selected_ids:
                            continue
                        if _dest_keys(later) & act_keys:
                            selected_ids.add(later.get("id"))
                            extra.append(later)
                            changed = True
            return extra

        def on_undo_dlg_close():
            if undo_state["running"]:
                if not undo_state["stop"] and messagebox.askyesno(
                    "Restore in Progress",
                    "A restore operation is currently running.\n\nStop safely after the current item?",
                    parent=dlg,
                ):
                    undo_state["stop"] = True
                    undo_status_lbl.config(text="Stopping restore safely...", fg=t["error_fg"])
                return
            dlg.destroy()

        dlg.protocol("WM_DELETE_WINDOW", on_undo_dlg_close)

        btn_undo_all = CustomButton(
            btm,
            text="↩ Undo Entire Batch (All)",
            command=lambda: run_undo(all_in_batch=True),
            bg=t["btn_accent_bg"],
            fg="#FFFFFF",
            hover_bg=t["btn_accent_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["btn_accent_bg"],
            font=self.fonts["cta"],
            padx=12,
            pady=6,
        )
        btn_undo_all.pack(side="left", padx=(0, 8))
        ToolTip(btn_undo_all, "Restore every remaining active file/folder in the selected batch", t)

        btn_undo_sel = CustomButton(
            btm,
            text="↩ Undo Selected File(s) Only",
            command=lambda: run_undo(all_in_batch=False),
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control_bold"],
            padx=12,
            pady=6,
        )
        btn_undo_sel.pack(side="left")
        ToolTip(btn_undo_sel, "Restore only the checked file action(s) above (including any dependent collisions)", t)

        btn_undo_close = CustomButton(
            btm,
            text="Close",
            command=on_undo_dlg_close,
            bg=t["btn_bg"],
            fg=t["btn_fg"],
            hover_bg=t["btn_hover"],
            disabled_bg=t["btn_disabled_bg"],
            disabled_fg=t["btn_disabled_fg"],
            border_color=t["border"],
            font=self.fonts["control"],
            padx=14,
            pady=6,
        )
        btn_undo_close.pack(side="right")
        ToolTip(btn_undo_close, "Close Undo / Restore History", t)

        undo_action_btns = [
            btn_undo_all,
            btn_undo_sel,
            btn_undo_close,
            btn_undo_open_dest,
            btn_undo_del_rec,
            btn_undo_purge_rec,
            btn_undo_sel_all,
            btn_undo_desel_all,
        ]

        def run_undo(all_in_batch: bool):
            if undo_state["running"]:
                return
            batch = current_batch_holder["batch"]
            if not batch:
                return
            if all_in_batch:
                targets = [a for a in batch.get("actions", []) if not a.get("undone")]
            else:
                targets = [a for a, v in file_checks if v.get() and not a.get("undone")]

            if not targets:
                messagebox.showinfo("Nothing to Undo", "No active file actions selected.", parent=dlg)
                return

            if not all_in_batch:
                deps = collect_selective_undo_dependencies(batch, targets)
                if deps:
                    dep_names = "\n".join(f"• {d.get('rel_path')} ({d.get('type')})" for d in deps[:8])
                    if len(deps) > 8:
                        dep_names += f"\n... and {len(deps) - 8} more"
                    include_deps = messagebox.askyesno(
                        "Dependent Collisions Detected",
                        f"{len(deps)} later action(s) in this batch modified the same destination path(s):\n\n"
                        f"{dep_names}\n\n"
                        "Undoing the earlier file(s) without also undoing these later colliding action(s) "
                        "would restore the wrong file.\n\n"
                        "Include the dependent action(s) so everything restores cleanly?",
                        parent=dlg,
                    )
                    if not include_deps:
                        return
                    dep_ids = {d.get("id") for d in deps}
                    # Preserve original batch chronological order so _execute_undo_actions reverses cleanly
                    targets = [
                        a for a in batch.get("actions", [])
                        if not a.get("undone") and (a in targets or a.get("id") in dep_ids)
                    ]

            prompt_msg = (
                f"Undo ALL {len(targets)} remaining action(s) in batch {batch['created_at']}?"
                if all_in_batch
                else f"Undo the {len(targets)} selected file action(s)?"
            )
            if not messagebox.askyesno("Confirm Undo", prompt_msg, parent=dlg):
                return

            undo_state["running"] = True
            undo_state["stop"] = False
            self.stop_requested = False
            self.is_busy = True
            for b in undo_action_btns:
                b.set_state("disabled")
            batch_listbox.config(state="disabled")
            undo_filter_menu.set_state("disabled")
            ent_undo_search.config(state="disabled")
            btn_undo_cancel.set_state("normal")
            undo_prog_var.set(0)
            self.progress_var.set(0)
            start_msg = f"Restoring {len(targets)} item(s)..."
            undo_status_lbl.config(text=start_msg, fg=t["fg"])
            self.status_label.config(text=start_msg, fg=t["fg"])

            def _emit_prog(msg: str, pct: float):
                def _ui():
                    self.progress_var.set(pct)
                    self.status_label.config(text=msg, fg=t["fg"])
                    if dlg.winfo_exists():
                        undo_prog_var.set(pct)
                        undo_status_lbl.config(text=msg, fg=t["fg"])

                self.root_window.after(0, _ui)

            def _on_done(restored: int, failed: int, notes: list[str], undone_list: list[dict]):
                undo_state["running"] = False
                self.is_busy = False
                self._sync_undone_actions_to_table(undone_list, batch_dest=batch.get("dest"))
                self.refresh_cache_display()
                self._refresh_action_states()
                for n in notes:
                    prefix = (
                        "[Undo Error]"
                        if n.startswith(("Missing", "Skipped", "Cannot", "Could not", "Error", "Cache backup"))
                        else "[Undo]"
                    )
                    self.append_log(f"{prefix} {n}")

                was_stopped = undo_state["stop"] or self.stop_requested
                done_msg = (
                    f"Restore stopped: {restored} restored, {failed} skipped/failed."
                    if was_stopped
                    else f"Restore complete: {restored} restored, {failed} skipped/failed."
                )
                done_fg = t["warn_fg"] if (failed or was_stopped) else t["success_fg"]
                self.progress_var.set(100)
                self.status_label.config(text=done_msg, fg=done_fg)

                if dlg.winfo_exists():
                    undo_prog_var.set(100)
                    undo_status_lbl.config(text=done_msg, fg=done_fg)
                    btn_undo_cancel.set_state("disabled")
                    for b in undo_action_btns:
                        b.set_state("normal")
                    batch_listbox.config(state="normal")
                    undo_filter_menu.set_state("normal")
                    ent_undo_search.config(state="normal")
                    idx_sel = batch_listbox.curselection()
                    cur_i = idx_sel[0] if idx_sel else 0
                    reload_batch_listbox(cur_i)
                    populate_batch_files()
                    messagebox.showinfo(
                        "Undo Result",
                        f"Restored: {restored}\nSkipped / Failed: {failed}\n\n" + "\n".join(notes[:10]),
                        parent=dlg,
                    )

                if self._close_after_stop:
                    self._close_after_stop = False
                    self._save_ui_prefs()
                    self.root_window.destroy()

            def _worker():
                try:
                    with MacSleepInhibitor():
                        res = self._execute_undo_actions(
                            batch,
                            targets,
                            undo_dirs=all_in_batch,
                            progress_cb=_emit_prog,
                            stop_check=lambda: undo_state["stop"] or self.stop_requested,
                        )
                except Exception as exc:
                    res = (0, len(targets), [f"Error restoring batch: {exc}"], [])
                self.root_window.after(0, lambda r=res: _on_done(*r))

            threading.Thread(target=_worker, daemon=True).start()

    def _execute_undo_actions(
        self,
        batch: dict,
        target_actions: list[dict],
        undo_dirs: bool,
        progress_cb=None,
        stop_check=None,
    ) -> tuple[int, int, list[str], list[dict]]:
        """
        Reverses selected file, symlink, or package actions in reverse chronological order
        so stacked conflict chains unwind cleanly back to their exact original paths,
        emitting throttled byte-weighted progress updates for both the Undo dialog and
        main-window progress bar.
        """
        restored = 0
        failed = 0
        notes = []
        undone_actions: list[dict] = []

        if undo_dirs:
            for d in batch.get("removed_dirs", []):
                try:
                    os.makedirs(d, exist_ok=True)
                except OSError as e:
                    notes.append(f"Error recreating folder '{d}': {e}")

        # Precompute byte weights so single huge cross-volume restores advance smoothly mid-file
        action_weights: list[int] = []
        for act in reversed(target_actions):
            w = 1
            for key in ("dst_path", "cache_path", "displaced_to"):
                p = act.get(key)
                if p and os.path.lexists(p):
                    is_l = os.path.islink(p)
                    is_d = os.path.isdir(p) and not is_l
                    w = max(w, get_path_size_bytes(p, is_package=is_d, is_symlink=is_l))
                    break
            action_weights.append(w)

        total_act = len(target_actions)
        total_bytes = max(sum(action_weights), 1)
        done_bytes = 0
        start_t = time.monotonic()
        last_prog_t = [0.0]

        def emit_prog(cur_b: int, rel_lbl: str, idx: int, force: bool = False):
            if not progress_cb:
                return
            now_t = time.monotonic()
            if not force and (now_t - last_prog_t[0] < 0.08):
                return
            last_prog_t[0] = now_t
            elapsed = max(now_t - start_t, 0.001)
            spd_bps = cur_b / elapsed
            eta_s = (total_bytes - cur_b) / spd_bps if spd_bps > 0 and cur_b > 0 else -1.0
            pct = (cur_b / total_bytes * 100.0) if total_bytes else 100.0
            msg = (
                f"Restoring [{idx + 1}/{total_act}] ({format_bytes(cur_b)}/{format_bytes(total_bytes)}) "
                f"{spd_bps / (1024 * 1024):.1f} MB/s  ETA: {format_eta(eta_s)} — {rel_lbl}"
            )
            progress_cb(msg, min(pct, 99.5))

        def _move_for_undo(src_p: str, dst_p: str, is_pkg_hint: bool, item_cb):
            if os.path.islink(src_p):
                os.symlink(os.readlink(src_p), dst_p)
                os.unlink(src_p)
                return
            if are_on_same_volume(src_p, os.path.dirname(dst_p)):
                shutil.move(src_p, dst_p)
                return
            perform_move_item(
                src_p,
                dst_p,
                is_package=(is_pkg_hint or os.path.isdir(src_p)),
                verify_cross_vol=True,
                symlink_policy="preserve",
                progress_cb=item_cb,
                stop_check=stop_check,
            )

        for idx, (act, item_weight) in enumerate(zip(reversed(target_actions), action_weights)):
            if stop_check and stop_check():
                notes.append("Restore stopped by user.")
                break

            atype = act.get("type")
            src_path = act.get("src_path")
            dst_path = act.get("dst_path")
            cache_path = act.get("cache_path")
            is_pkg = act.get("is_package", False)
            rel_lbl = act.get("rel_path") or os.path.basename(src_path or dst_path or "")

            item_base = done_bytes
            item_live = [0]
            item_cancelled = False

            def _item_cb(delta: int, _base=item_base, _w=item_weight, _live=item_live, _rel=rel_lbl, _i=idx):
                _live[0] += delta
                emit_prog(_base + min(_live[0], _w), _rel, _i)

            emit_prog(item_base, rel_lbl, idx, force=(idx == 0))

            try:
                if atype in ("move_new", "move_older_as_2"):
                    if act.get("symlink_follow"):
                        sym_target = act.get("followed_symlink_target")
                        if not sym_target:
                            failed += 1
                            notes.append(
                                f"Skipped '{act.get('rel_path')}': followed-symlink move removed source symlink while keeping target intact"
                            )
                            continue
                        if os.path.lexists(src_path):
                            failed += 1
                            notes.append(f"Skipped (original source path already occupied): {src_path}")
                            continue
                        if os.path.lexists(dst_path):
                            if os.path.islink(dst_path):
                                os.unlink(dst_path)
                            elif is_pkg or os.path.isdir(dst_path):
                                shutil.rmtree(dst_path)
                            else:
                                os.remove(dst_path)
                        os.makedirs(os.path.dirname(src_path), exist_ok=True)
                        os.symlink(sym_target, src_path)
                        act["undone"] = True
                        undone_actions.append(act)
                        restored += 1
                        notes.append(f"Removed copied target & recreated symlink -> {src_path}")
                        continue
                    if not os.path.lexists(dst_path):
                        failed += 1
                        notes.append(f"Missing destination item to move back: {dst_path}")
                        continue
                    os.makedirs(os.path.dirname(src_path), exist_ok=True)
                    if os.path.lexists(src_path):
                        failed += 1
                        notes.append(f"Skipped (original source path already occupied): {src_path}")
                        continue
                    _move_for_undo(dst_path, src_path, is_pkg, _item_cb)
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(f"Restored moved item -> {src_path}")

                elif atype in ("copy_new", "copy_older_as_2"):
                    if os.path.lexists(dst_path):
                        if os.path.islink(dst_path):
                            os.unlink(dst_path)
                        elif is_pkg or os.path.isdir(dst_path):
                            shutil.rmtree(dst_path)
                        else:
                            os.remove(dst_path)
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(f"Removed copied item -> {dst_path}")

                elif atype == "create_empty_dir":
                    if (
                        act.get("created_in_dest", True)
                        and os.path.isdir(dst_path)
                        and not os.path.islink(dst_path)
                        and not os.listdir(dst_path)
                    ):
                        os.rmdir(dst_path)
                    if act.get("op") == "move" and src_path and not os.path.lexists(src_path):
                        os.makedirs(src_path, exist_ok=True)
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(
                        f"Restored moved empty folder -> {src_path}"
                        if act.get("op") == "move"
                        else f"Removed copied empty folder -> {dst_path}"
                    )

                elif atype == "dedupe_removed":
                    if not cache_path or not os.path.lexists(cache_path):
                        failed += 1
                        if act.get("trashed_fallback"):
                            notes.append(
                                f"Skipped '{act.get('rel_path')}': moved to OS Trash (restore manually from Trash)"
                            )
                        else:
                            notes.append(f"Cache backup unavailable for {act.get('rel_path')}")
                        continue
                    os.makedirs(os.path.dirname(src_path), exist_ok=True)
                    if os.path.lexists(src_path):
                        failed += 1
                        notes.append(f"Skipped (source path already occupied): {src_path}")
                        continue
                    _move_for_undo(cache_path, src_path, is_pkg, _item_cb)
                    act["cache_path"] = None
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(f"Restored deduped item from cache -> {src_path}")

                elif atype == "overwrite_replaced":
                    op = act.get("op", "move")
                    dst_is_pkg = act.get("dst_is_package", is_pkg)
                    if not cache_path or not os.path.lexists(cache_path):
                        failed += 1
                        if act.get("trashed_fallback"):
                            notes.append(
                                f"Cannot auto-undo overwrite for '{act.get('rel_path')}': previous target is in OS Trash (restore from Trash)"
                            )
                        else:
                            notes.append(
                                f"Cannot undo overwrite for '{act.get('rel_path')}': original backup not in cache"
                            )
                        continue
                    if op == "move" and act.get("symlink_follow"):
                        sym_target = act.get("followed_symlink_target")
                        if not sym_target or os.path.lexists(src_path):
                            failed += 1
                            notes.append(f"Cannot restore followed symlink source for '{act.get('rel_path')}'")
                            continue
                        if os.path.lexists(dst_path):
                            if os.path.islink(dst_path):
                                os.unlink(dst_path)
                            elif is_pkg or os.path.isdir(dst_path):
                                shutil.rmtree(dst_path)
                            else:
                                os.remove(dst_path)
                        os.makedirs(os.path.dirname(src_path), exist_ok=True)
                        os.symlink(sym_target, src_path)
                    elif op == "move":
                        if not os.path.lexists(dst_path):
                            failed += 1
                            notes.append(f"Missing moved file at destination: {dst_path}")
                            continue
                        if os.path.lexists(src_path):
                            failed += 1
                            notes.append(f"Original source occupied, cannot return: {src_path}")
                            continue
                        os.makedirs(os.path.dirname(src_path), exist_ok=True)
                        _move_for_undo(dst_path, src_path, is_pkg, _item_cb)
                    else:
                        if os.path.lexists(dst_path):
                            if os.path.islink(dst_path):
                                os.unlink(dst_path)
                            elif is_pkg or os.path.isdir(dst_path):
                                shutil.rmtree(dst_path)
                            else:
                                os.remove(dst_path)
                    _move_for_undo(cache_path, dst_path, dst_is_pkg, _item_cb)
                    act["cache_path"] = None
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(f"Restored overwritten destination & source for {act.get('rel_path')}")

                elif atype == "displaced_older_to_2":
                    displaced_to = act.get("displaced_to")
                    op = act.get("op", "move")
                    dst_is_pkg = act.get("dst_is_package", is_pkg)

                    has_displaced = bool(displaced_to and os.path.lexists(displaced_to))
                    has_cache = bool(cache_path and os.path.lexists(cache_path))
                    if not has_displaced and not has_cache:
                        failed += 1
                        notes.append(
                            f"Cannot undo '{act.get('rel_path')}': older suffix item and cache backup are both missing"
                        )
                        continue

                    if op == "move" and act.get("symlink_follow"):
                        sym_target = act.get("followed_symlink_target")
                        if not sym_target or os.path.lexists(src_path):
                            failed += 1
                            notes.append(f"Cannot restore followed symlink source for '{act.get('rel_path')}'")
                            continue
                        if os.path.lexists(dst_path):
                            if os.path.islink(dst_path):
                                os.unlink(dst_path)
                            elif is_pkg or os.path.isdir(dst_path):
                                shutil.rmtree(dst_path)
                            else:
                                os.remove(dst_path)
                        os.makedirs(os.path.dirname(src_path), exist_ok=True)
                        os.symlink(sym_target, src_path)
                    elif op == "move":
                        if not os.path.lexists(dst_path):
                            failed += 1
                            notes.append(f"Missing moved item at destination: {dst_path}")
                            continue
                        if os.path.lexists(src_path):
                            failed += 1
                            notes.append(f"Original source occupied, cannot return: {src_path}")
                            continue
                        os.makedirs(os.path.dirname(src_path), exist_ok=True)
                        _move_for_undo(dst_path, src_path, is_pkg, _item_cb)
                    else:
                        if os.path.lexists(dst_path):
                            if os.path.islink(dst_path):
                                os.unlink(dst_path)
                            elif is_pkg or os.path.isdir(dst_path):
                                shutil.rmtree(dst_path)
                            else:
                                os.remove(dst_path)

                    if has_displaced and not os.path.lexists(dst_path):
                        _move_for_undo(displaced_to, dst_path, dst_is_pkg, _item_cb)
                        if has_cache:
                            try:
                                if os.path.islink(cache_path):
                                    os.unlink(cache_path)
                                elif os.path.isdir(cache_path):
                                    shutil.rmtree(cache_path)
                                else:
                                    os.remove(cache_path)
                            except OSError:
                                pass
                    elif has_cache and not os.path.lexists(dst_path):
                        _move_for_undo(cache_path, dst_path, dst_is_pkg, _item_cb)
                    else:
                        failed += 1
                        notes.append(f"Could not restore older item to {dst_path}")
                        continue

                    act["cache_path"] = None
                    act["undone"] = True
                    undone_actions.append(act)
                    restored += 1
                    notes.append(f"Restored both newer & older versions for {act.get('rel_path')}")

            except MergeCancelledError:
                item_cancelled = True
                notes.append(f"Restore cancelled mid-transfer for '{rel_lbl}' (item left intact).")
                break

            except Exception as e:
                failed += 1
                notes.append(f"Error undoing {act.get('rel_path')}: {e}")

            finally:
                if not item_cancelled:
                    done_bytes = item_base + item_weight

        if undo_dirs and all(a.get("undone") for a in batch.get("actions", [])):
            for d in reversed(batch.get("created_dirs", [])):
                try:
                    if os.path.isdir(d) and not os.path.islink(d) and not os.listdir(d):
                        os.rmdir(d)
                except OSError:
                    pass

        self.cache_mgr.save_history()
        if progress_cb:
            progress_cb(
                f"Restore finished: {restored} restored, {failed} skipped/failed.",
                100.0,
            )
        return restored, failed, notes, undone_actions

class _HeadlessDispatcher:
    """Executes scheduled worker callbacks synchronously when running without a Tk GUI."""

    def after(self, _delay_ms, fn, *args):
        fn(*args)


class HeadlessMergeRunner:
    """
    Executes DirUnify scan and merge pipelines headlessly (without initializing Tk or
    requiring a display server) using saved Presets and/or CLI path overrides. Reuses
    DirUnifyFrame._scan_worker_impl and _merge_worker_impl directly so safety rules,
    dual verification, pre-flight checks, and Undo history stay 100% identical to the GUI.
    """

    def __init__(self):
        self.root_window = _HeadlessDispatcher()
        self.theme = get_theme_palette(False)
        self.disk_logger = logging.getLogger("DirUnify")
        self.disk_logger.setLevel(logging.INFO)
        if not self.disk_logger.handlers:
            try:
                os.makedirs(APP_DATA_DIR, exist_ok=True)
                fh = RotatingFileHandler(LOG_FILE, maxBytes=2 * 1024 * 1024, backupCount=3, encoding="utf-8")
                fh.setFormatter(logging.Formatter("%(asctime)s [%(levelname)s] %(message)s", "%Y-%m-%d %H:%M:%S"))
                self.disk_logger.addHandler(fh)
            except Exception:
                pass
        self.cache_mgr = CacheAndHistoryManager(log_fn=self.append_log)
        self.hash_cache = PersistentHashCache(log_fn=self.append_log)
        self.scan_verify_cache: dict = {}
        self.rows: list[dict] = []
        self.last_scan_skipped_details: dict[str, list[str]] = {}
        self.stop_requested = False
        self.scan_elapsed = 0.0
        self.merge_stats: dict | None = None
        self._last_scan_cfg: dict | None = None
        self._last_merge_cfg: dict | None = None
        self._last_preset_name: str = ""
        self._last_log_lines: list[str] = []
        self._last_pct_printed = -10

    def append_log(self, message: str):
        ts = datetime.now().strftime("%H:%M:%S")
        line = f"[{ts}] {message}"
        self._last_log_lines.append(line)
        print(line, flush=True)
        try:
            if "Error" in message or "✖" in message:
                self.disk_logger.error(message)
            else:
                self.disk_logger.info(message)
        except Exception:
            pass

    def _update_progress(self, msg: str, pct: float):
        pct_int = int(pct)
        if pct_int - self._last_pct_printed >= 10 or pct_int == 100:
            self._last_pct_printed = pct_int
            print(f"[Progress {pct_int}%] {msg}", flush=True)

    def _set_row_status(self, row: dict, text: str, color: str):
        row["status_text"] = text
        row["status_color"] = color

    def _on_scan_complete(
        self,
        planned_items: list[dict],
        skipped_details: dict[str, list[str]],
        local_verify_cache: dict,
        elapsed_sec: float,
        new_snapshot=None,
        delta_counts=None,
        scan_signature=None,
    ):
        self.rows = planned_items
        self.scan_verify_cache = local_verify_cache
        self.last_scan_skipped_details = skipped_details
        self.scan_elapsed = elapsed_sec

    def _on_merge_complete(
        self,
        stats: dict,
        dest_root: str,
        elapsed_sec: float,
        selected_rows=None,
        report_lines=None,
        affected_dirs=None,
    ):
        for row in (selected_rows or []):
            if row.get("merged"):
                st_lbl = row.get("status_text", "Done")
                if "(This Run)" not in st_lbl and "(Prev Batch)" not in st_lbl:
                    row["status_text"] = f"{st_lbl} (This Run)"
        self.merge_stats = stats
        summary = (
            f"Headless merge complete in {elapsed_sec:.1f}s — Moved: {stats['moved']}, "
            f"Copied: {stats['copied']}, Suffix Renamed: {stats['renamed_2']}, "
            f"100% Same: {stats['deduped']}, Overwritten: {stats['overwritten']}, "
            f"Skipped: {stats['skipped']}, Cleaned Empty Folders: {stats['cleaned_dirs']}, "
            f"Errors: {stats['errors']}."
        )
        self.append_log(summary)
        send_macos_notification(
            f"Headless: Moved {stats['moved']}, Copied {stats['copied']}, Deduped {stats['deduped']}, Errors {stats['errors']}"
        )

    def _validate_paths(self, sources: list[str], dest: str) -> str | None:
        if not sources:
            return "No Source folders specified (use --preset or --source)."
        if not dest:
            return "No Destination folder specified (use --preset or --dest)."
        if os.path.lexists(dest) and not os.path.isdir(dest):
            return f"Destination exists and is a file/symlink, not a folder: {dest}"
        dest_anc = get_existing_ancestor(dest)
        if not dest_anc or not os.path.isdir(dest_anc):
            return f"Destination parent path is not a valid folder: {dest}"
        seen_real: list[tuple[str, bool, bool]] = []
        dest_real_raw = os.path.realpath(dest)
        dest_cs = is_path_case_sensitive(dest_real_raw)
        for src in sources:
            if not os.path.lexists(src):
                return f"Source item does not exist: {src}"
            is_link_s = os.path.islink(src)
            is_pkg_s = (not is_link_s) and os.path.isdir(src) and is_macos_package(src)
            src_is_dir = os.path.isdir(src) and (not is_link_s) and (not is_pkg_s)
            src_real_raw = os.path.abspath(src) if is_link_s else os.path.realpath(src)
            src_cs = is_path_case_sensitive(src_real_raw)
            for prev_raw, prev_is_dir, prev_cs in seen_real:
                pair_cs = src_cs and prev_cs
                src_cmp = normalize_collision_key(src_real_raw, pair_cs)
                src_cmp_pref = src_cmp if src_cmp.endswith(os.sep) else src_cmp + os.sep
                prev_cmp = normalize_collision_key(prev_raw, pair_cs)
                prev_cmp_pref = prev_cmp if prev_cmp.endswith(os.sep) else prev_cmp + os.sep
                if (
                    src_cmp == prev_cmp
                    or (prev_is_dir and src_cmp.startswith(prev_cmp_pref))
                    or (src_is_dir and prev_cmp.startswith(src_cmp_pref))
                ):
                    return f"Overlapping/nested source paths are not allowed: {src}"
            seen_real.append((src_real_raw, src_is_dir, src_cs))
            dst_pair_cs = dest_cs and src_cs
            dest_real = normalize_collision_key(dest_real_raw, dst_pair_cs)
            dest_pref = dest_real if dest_real.endswith(os.sep) else dest_real + os.sep
            src_real = normalize_collision_key(src_real_raw, dst_pair_cs)
            src_pref = src_real if src_real.endswith(os.sep) else src_real + os.sep
            if src_real == dest_real:
                return f"Source and Destination cannot be the same folder: {src}"
            if (os.path.isdir(src) and not is_link_s) and dest_real.startswith(src_pref):
                return f"Destination cannot be inside a Source folder: {dest}"
            if src_real.startswith(dest_pref):
                return f"Source cannot be inside the Destination folder: {src}"
        return None

    def build_configs(
        self,
        preset_name: str | None,
        cli_sources: list[str] | None,
        cli_dest: str | None,
        cli_mode: str | None,
    ) -> tuple[dict | None, dict | None, str | None]:
        opts = dict(self.cache_mgr.get_ui_prefs())
        prefs_ver_cli = int(opts.get("prefs_version", 1) or 1)
        if prefs_ver_cli < 3:
            if prefs_ver_cli < 2:
                if opts.get("symlink_policy") == "skip":
                    opts["symlink_policy"] = "preserve"
                opts["auto_sanitize_names"] = True
            opts["include_empty_dirs"] = True
            opts["keep_empty_src_root"] = False
        if preset_name:
            presets = self.cache_mgr.get_presets()
            if preset_name not in presets:
                avail = ", ".join(sorted(presets.keys())) or "(none)"
                return None, None, f"Preset '{preset_name}' not found. Available presets: {avail}"
            opts.update(presets[preset_name])

        raw_sources = cli_sources if cli_sources else opts.get("sources", [])
        sources = [os.path.expanduser(str(s).strip().strip('"').strip("'")) for s in raw_sources if str(s).strip()]
        dest_raw = cli_dest if cli_dest is not None else opts.get("dest", "")
        dest_root = os.path.expanduser(str(dest_raw).strip().strip('"').strip("'"))

        err = self._validate_paths(sources, dest_root)
        if err:
            return None, None, err

        op_mode = cli_mode if cli_mode in ("move", "copy") else opts.get("op_mode", "move")
        if op_mode not in ("move", "copy"):
            op_mode = "move"
        rename_older = bool(opts.get("rename_older", True))
        check_identical = bool(opts.get("check_identical", True))
        # Enforce mutually protected rule so silent overwrites can never occur headlessly.
        if not rename_older and not check_identical:
            rename_older = True

        structure_mode = opts.get("structure_mode", "nested")
        if structure_mode not in ("match_folders", "nested", "flatten"):
            structure_mode = "nested"

        exclude_raw = str(opts.get("exclude_patterns", ""))
        exclude_patterns = [p.strip() for p in exclude_raw.split(",") if p.strip()]
        try:
            limit_gb = max(float(self.cache_mgr.config.get("cache_limit_gb", DEFAULT_CACHE_LIMIT_GB)), 0.0)
        except (TypeError, ValueError):
            limit_gb = DEFAULT_CACHE_LIMIT_GB

        self._last_preset_name = preset_name or ""
        scan_cfg = {
            "exec_context": "Headless CLI",
            "sources": sources,
            "dest_root": dest_root,
            "rename_older": rename_older,
            "check_identical": check_identical,
            "global_dedup": bool(opts.get("global_dedup", False)),
            "global_dedup_above": bool(opts.get("global_dedup_above", False)),
            "global_dedup_levels": str(opts.get("global_dedup_levels", "1")),
            "strict_meta_types": bool(opts.get("strict_media_meta", True)),
            "use_openrsync": opts.get("verify_engine", "dual") == "dual",
            "use_quick_prehash": bool(opts.get("quick_prehash", True)),
            "use_hash_cache": bool(opts.get("use_hash_cache", True)),
            "conflict_suffix": opts.get("conflict_suffix", "numbered"),
            "op_mode": op_mode,
            "structure_mode": structure_mode,
            "flatten": structure_mode == "flatten",
            "include_empty_dirs": bool(opts.get("include_empty_dirs", True)),
            "protect_packages": bool(opts.get("protect_packages", True)),
            "symlink_policy": opts.get("symlink_policy", "preserve"),
            "skip_hidden": bool(opts.get("skip_hidden", False)),
            "skip_partial_dl": bool(opts.get("skip_partial_dl", True)),
            "skip_office_temp": bool(opts.get("skip_office_temp", True)),
            "auto_sanitize": bool(opts.get("auto_sanitize_names", True)),
            "verify_cross_vol": bool(opts.get("verify_cross_vol", True)),
            "keep_empty_src_root": bool(opts.get("keep_empty_src_root", False)),
            "apfs_clone": bool(opts.get("apfs_clone", True)),
            "hardlink_mode": bool(opts.get("hardlink_mode", False)),
            "cache_enabled": bool(opts.get("cache_enabled", True)),
            "trash_uncached": bool(opts.get("trash_uncached", True)),
            "exclude_patterns_raw": exclude_raw,
            "prev_scan_snapshot": {},
            "prev_merged_map": {},
            "exclude_patterns": exclude_patterns,
            "scan_signature": None,
        }
        merge_cfg = {
            "sources": sources,
            "dest_root": dest_root,
            "op_mode": op_mode,
            "keep_empty_src_root": bool(opts.get("keep_empty_src_root", False)),
            "protect_packages": bool(opts.get("protect_packages", True)),
            "apfs_clone": bool(opts.get("apfs_clone", True)),
            "hardlink_mode": bool(opts.get("hardlink_mode", False)),
            "verify_cross_vol": bool(opts.get("verify_cross_vol", True)),
            "symlink_policy": opts.get("symlink_policy", "preserve"),
            "rename_older": rename_older,
            "conflict_suffix": opts.get("conflict_suffix", "numbered"),
            "check_identical": check_identical,
            "strict_meta_types": bool(opts.get("strict_media_meta", True)),
            "use_openrsync": opts.get("verify_engine", "dual") == "dual",
            "use_quick_prehash": bool(opts.get("quick_prehash", True)),
            "cache_enabled": bool(opts.get("cache_enabled", True)),
            "trash_uncached": bool(opts.get("trash_uncached", True)),
            "max_cache_bytes": int(limit_gb * 1024 * 1024 * 1024),
        }
        return scan_cfg, merge_cfg, None

    def export_csv(self, out_path: str):
        out_dir = os.path.dirname(os.path.abspath(out_path))
        if out_dir:
            os.makedirs(out_dir, exist_ok=True)
        cfg_for_export = dict(self._last_scan_cfg or {})
        cache_lim_gb = None
        if self._last_merge_cfg and "max_cache_bytes" in self._last_merge_cfg:
            cache_lim_gb = self._last_merge_cfg["max_cache_bytes"] / (1024 * 1024 * 1024)
        settings_rows, skipped_rows, log_rows = _build_settings_summary_export_data(
            cfg=cfg_for_export,
            rows=self.rows,
            skipped_details=self.last_scan_skipped_details,
            preset_name=self._last_preset_name,
            cache_limit_gb=cache_lim_gb,
            log_lines=self._last_log_lines,
            merge_stats=self.merge_stats,
        )
        with open(out_path, "w", newline="", encoding="utf-8") as f:
            writer = csv.writer(f)
            writer.writerow([
                "Selected",
                "Source Root",
                "Source Item",
                "Relative Path",
                "Resulting Dest Path",
                "Size (Bytes)",
                "Type",
                "Planned Action",
                "Manual Override",
                "Verification / Details",
                "Pre-Flight Guard",
                "Status",
            ])
            for r in self.rows:
                item_type = (
                    "Symlink"
                    if r.get("is_symlink")
                    else ("macOS Package" if r.get("is_package") else ("Empty Dir" if r.get("is_empty_dir") else "File"))
                )
                writer.writerow([
                    "Yes" if r.get("checked") else "No",
                    r["src_root"],
                    r["src_file"],
                    r["rel_path"],
                    r.get("planned_dst_display", r.get("dst_rel_path", "")),
                    r.get("size_bytes", 0),
                    item_type,
                    r["plan_label"],
                    r.get("override_action") or "Auto",
                    r["reason"],
                    r.get("preflight_error") or "OK",
                    r.get("status_text", "Ready"),
                ])
            writer.writerow([])
            writer.writerow(["[APPLIED SETTINGS & SUMMARY]"])
            writer.writerow(["Section", "Setting / Output Metric", "Selected Value / Output"])
            writer.writerows(settings_rows)
            writer.writerow([])
            writer.writerow(["[SKIPPED & GUARDED ITEMS]"])
            writer.writerow(["Category", "Path / Detail"])
            writer.writerows(skipped_rows)
            writer.writerow([])
            writer.writerow(["[ACTIVITY & VERIFICATION LOG]"])
            writer.writerow(["Line #", "Log Entry"])
            writer.writerows(log_rows)
        self.append_log(f"Exported headless scan plan + settings & outputs CSV to: {out_path}")

    def run(
        self,
        preset_name: str | None = None,
        cli_sources: list[str] | None = None,
        cli_dest: str | None = None,
        cli_mode: str | None = None,
        dry_run: bool = False,
        export_csv_path: str | None = None,
    ) -> int:
        scan_cfg, merge_cfg, err = self.build_configs(preset_name, cli_sources, cli_dest, cli_mode)
        if err:
            print(f"[CLI Error] {err}", file=sys.stderr)
            return 1
        self._last_scan_cfg = scan_cfg
        self._last_merge_cfg = merge_cfg

        # Graceful Ctrl+C / SIGTERM so an interrupted headless merge cleans up temp files
        # and flushes history.json before exiting.
        def _graceful_stop(sig, _frame):
            if not self.stop_requested:
                self.stop_requested = True
                self.append_log(f"Signal {sig} received; stopping safely after current file...")
            else:
                cleanup_lock()
                sys.exit(130)

        signal.signal(signal.SIGINT, _graceful_stop)
        signal.signal(signal.SIGTERM, _graceful_stop)

        self.append_log(
            f"Headless Scan starting (mode={scan_cfg['op_mode'].upper()}, "
            f"sources={len(scan_cfg['sources'])}, dest='{scan_cfg['dest_root']}')"
        )
        with MacSleepInhibitor():
            DirUnifyFrame._scan_worker_impl(self, scan_cfg)

        if export_csv_path and dry_run:
            try:
                self.export_csv(export_csv_path)
            except Exception as e:
                print(f"[CLI Error] Failed to export CSV '{export_csv_path}': {e}", file=sys.stderr)
                return 1

        if self.stop_requested:
            self.append_log("Headless operation cancelled during scan.")
            return 130

        unique_cnt = sum(1 for r in self.rows if r["plan_kind"] == "unique")
        conflict_cnt = sum(1 for r in self.rows if r["plan_kind"] in ("conflict_rename", "conflict_skip"))
        same_cnt = sum(1 for r in self.rows if r["plan_kind"] == "identical")
        gdup_cnt = sum(1 for r in self.rows if r["plan_kind"] == "global_dup")
        blocked_rows = [r for r in self.rows if r.get("preflight_error")]
        targets = [r for r in self.rows if not r.get("preflight_error")]

        self.append_log(
            f"Scan complete in {self.scan_elapsed:.1f}s: {len(self.rows)} item(s) "
            f"({unique_cnt} unique, {conflict_cnt} conflicts, {same_cnt} same, "
            f"{gdup_cnt} global dups, {len(blocked_rows)} pre-flight blocked)."
        )
        if blocked_rows:
            for br in blocked_rows[:20]:
                self.append_log(f"[Pre-Flight Blocked] {br['rel_path']}: {br['preflight_error']}")

        if dry_run:
            self.append_log("[Dry-Run] Scan preview complete; no files were modified.")
            return 0

        if not targets:
            if export_csv_path and not dry_run:
                try:
                    self.export_csv(export_csv_path)
                except Exception as e:
                    print(f"[CLI Error] Failed to export CSV '{export_csv_path}': {e}", file=sys.stderr)
            self.append_log("No eligible items to merge.")
            return 1 if blocked_rows else 0

        dest_root = merge_cfg["dest_root"]
        extra_needed = 0
        for r in targets:
            if r["plan_kind"] in ("conflict_skip", "identical", "global_dup"):
                continue
            same_vol = are_on_same_volume(r["src_root"], dest_root)
            if merge_cfg["op_mode"] == "move" and same_vol:
                continue
            if (
                merge_cfg["op_mode"] == "copy"
                and merge_cfg["hardlink_mode"]
                and same_vol
                and not r.get("is_package")
                and not r.get("is_symlink")
                and not r.get("is_empty_dir")
            ):
                continue
            if (
                merge_cfg["op_mode"] == "copy"
                and merge_cfg["apfs_clone"]
                and platform.system() == "Darwin"
                and same_vol
                and not r.get("is_symlink")
            ):
                continue
            extra_needed += r.get("size_bytes", 0)

        try:
            anc = get_existing_ancestor(dest_root)
            if anc:
                free_b = shutil.disk_usage(anc).free
                if extra_needed > free_b:
                    short_b = extra_needed - free_b
                    err_msg = (
                        f"[CLI Error] Insufficient disk space at '{dest_root}': "
                        f"required {format_bytes(extra_needed)}, available {format_bytes(free_b)} "
                        f"(short by {format_bytes(short_b)})."
                    )
                    self.append_log(err_msg)
                    print(err_msg, file=sys.stderr)
                    send_macos_notification(
                        f"Headless merge blocked: short by {format_bytes(short_b)}",
                        title="DirUnify — Low Space",
                    )
                    return 1
        except OSError:
            pass

        with MacSleepInhibitor():
            DirUnifyFrame._merge_worker_impl(self, targets, merge_cfg)

        if export_csv_path and not dry_run:
            try:
                self.export_csv(export_csv_path)
            except Exception as e:
                print(f"[CLI Error] Failed to export CSV '{export_csv_path}': {e}", file=sys.stderr)
                return 1

        if self.stop_requested:
            return 130
        if self.merge_stats and self.merge_stats.get("errors", 0) > 0:
            return 1
        return 0


def parse_cli_args(argv: list[str] | None = None) -> argparse.Namespace:
    raw = list(sys.argv[1:] if argv is None else argv)
    # Strip macOS LaunchServices process serial numbers (-psn_0_...) passed on .app launches
    cleaned = [a for a in raw if not a.startswith("-psn_")]
    parser = argparse.ArgumentParser(
        prog="directory_merger.py",
        description="DirUnify — Safe Multi-Folder Merger & Cache Undo (GUI & Headless CLI)",
    )
    parser.add_argument(
        "--list-presets",
        action="store_true",
        help="List saved merge presets from ~/.dirunify/config.json and exit.",
    )
    parser.add_argument(
        "--preset",
        metavar="NAME",
        help="Load a saved preset by name (opens pre-loaded in GUI unless --run or --dry-run is passed).",
    )
    parser.add_argument(
        "--source",
        action="append",
        metavar="DIR",
        help="Source directory (repeatable; overrides preset sources).",
    )
    parser.add_argument(
        "--dest",
        metavar="DIR",
        help="Destination directory (overrides preset destination).",
    )
    parser.add_argument(
        "--mode",
        choices=["move", "copy"],
        help="Transfer mode override ('move' or 'copy').",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Run headless Scan & Preview without modifying any files.",
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="Execute the scan and merge headlessly without launching the GUI.",
    )
    parser.add_argument(
        "--export-csv",
        metavar="PATH",
        help="Export scan plan CSV to PATH during headless execution.",
    )
    return parser.parse_args(cleaned)

def main():
    """Launches DirUnify (Headless CLI Preset Mode or Standalone Tkinter GUI)."""
    global HAS_TKINTERDND2
    args = parse_cli_args()

    if args.list_presets:
        mgr = CacheAndHistoryManager()
        presets = mgr.get_presets()
        if not presets:
            print("No saved presets found in", CONFIG_FILE)
        else:
            print(f"Saved DirUnify Presets ({len(presets)}):")
            for name in sorted(presets.keys()):
                p = presets[name]
                mode = str(p.get("op_mode", "move")).upper()
                srcs = p.get("sources", [])
                dst = p.get("dest", "(none)")
                print(f"  • {name}  [{mode}]  {len(srcs)} source(s) -> {dst}")
        sys.exit(0)

    acquire_process_lock()

    if args.dry_run or args.run or args.export_csv:
        runner = HeadlessMergeRunner()
        exit_code = runner.run(
            preset_name=args.preset,
            cli_sources=args.source,
            cli_dest=args.dest,
            cli_mode=args.mode,
            dry_run=(args.dry_run or not args.run),
            export_csv_path=args.export_csv,
        )
        sys.exit(exit_code)

    if HAS_TKINTERDND2:
        # Create one single Tk() root before attempting tkdnd _require(); destroying a failed
        # TkinterDnD.Tk() root and calling tk.Tk() a second time corrupts macOS Aqua Cocoa state.
        if hasattr(TkinterDnD, "DnDWrapper") and hasattr(TkinterDnD, "_require"):
            class _SafeDnDTk(tk.Tk, TkinterDnD.DnDWrapper):
                def __init__(self, *tk_args, **tk_kwargs):
                    tk.Tk.__init__(self, *tk_args, **tk_kwargs)

            root = _SafeDnDTk()
            try:
                root.TkdndVersion = TkinterDnD._require(root)
            except Exception as dnd_err:
                print(
                    f"[Drag & Drop Disabled] Could not initialize tkdnd ({dnd_err}); continuing with standard Tk.",
                    file=sys.stderr,
                )
                HAS_TKINTERDND2 = False
        else:
            try:
                root = TkinterDnD.Tk()
            except Exception as dnd_err:
                print(
                    f"[Drag & Drop Disabled] Could not initialize tkdnd ({dnd_err}); falling back to standard Tk.",
                    file=sys.stderr,
                )
                HAS_TKINTERDND2 = False
                root = tk.Tk()
    else:
        root = tk.Tk()

    if platform.system() == "Darwin":
        try:
            if float(root.tk.call("tk", "scaling")) > 1.05:
                root.tk.call("tk", "scaling", 1.0)
        except Exception:
            pass

    is_dark = is_macos_dark_mode()
    theme = get_theme_palette(is_dark)

    root.title("DirUnify — Safe Multi-Folder Merger & Cache Undo")
    root.geometry("1420x860")
    root.minsize(1160, 700)
    root.configure(bg=theme["bg"])

    app = DirUnifyFrame(root, root_window=root, theme=theme)
    app.pack(fill="both", expand=True)

    # Apply any CLI preset/path pre-loads when opening GUI with flags
    if args.preset:
        if args.preset in app.cache_mgr.get_presets():
            app.load_preset_by_name(args.preset)
        else:
            app.append_log(f"[CLI Warning] Preset '{args.preset}' not found.")
            messagebox.showwarning(
                "Preset Not Found",
                f"Preset '{args.preset}' was not found in saved presets.",
                parent=root,
            )
    if args.source:
        app.clear_sources()
        for src_p in args.source:
            app._add_source_path(src_p)
    if args.dest:
        app.dest_folder.set(os.path.expanduser(args.dest))
    if args.mode:
        app.op_mode.set(args.mode)
        app._sync_mode_suboptions()

    root.protocol("WM_DELETE_WINDOW", app.on_close_requested)
    if platform.system() == "Darwin":
        try:
            root.createcommand("tk::mac::Quit", app.on_close_requested)
        except Exception:
            pass
        try:
            root.createcommand("tk::mac::OnHide", ToolTip.hide_active)
        except Exception:
            pass
        root.after(100, make_app_frontmost)

    root.lift()
    root.mainloop()


if __name__ == "__main__":
    print("=" * 8)
    print("DirUnify")
    print("=" * 8)
    main()