# DirUnify

A cross-platform (macOS-first) GUI and headless CLI utility built to consolidate one or multiple source directories and files into a single destination directory. Handles non-destructive conflict resolution, dual-engine SHA-256 and `openrsync` verification, path-independent global deduplication, atomic macOS bundle protection, and persistent selective Undo rollback 🧩✨🌳

![-----------------------------------------------------](https://raw.githubusercontent.com/andreasbm/readme/master/assets/lines/rainbow.png)

<p align="center"> <img src="assets/directory_merger_banner.jpg" alt="DirUnify Banner" width="1200"/> </p>

<p align="center">
  <a href="https://starosta.app/#project-dirunify">
    <img src="https://img.shields.io/badge/Interactive_Showcase-starosta.app-blue?style=for-the-badge&logo=googlechrome&logoColor=white" alt="Project Website"/>
  </a>
</p>

**➡️ Read more about the project, its features, and development in my [Medium story](https://medium.com/@starosta/dirunify-merge-folders-mac-python-6b02a8489f2e) or visit the [Interactive Showcase](https://starosta.app/#project-dirunify).**

---

## Table of Contents

- [Overview](#overview)
  - [Problem It Solves](#problem-it-solves)
  - [Core Safety Guarantees](#core-safety-guarantees)
  - [Typical Workflow](#typical-workflow)
- [Key Features](#key-features)
- [Real-World Use Cases & Workflow Recipes](#real-world-use-cases--workflow-recipes)
- [System Architecture & Technical Mechanics](#system-architecture--technical-mechanics)
  - [Multi-Core Scan Pipeline, 4-Stage Verification & Media Metadata](#multi-core-scan-pipeline-4-stage-verification--media-metadata)
  - [Mutually Protected Conflict Rules & Visual Examples](#mutually-protected-conflict-rules--visual-examples)
  - [Global Dedup (Cross-Folder & Parent-Level Deduplication)](#global-dedup-cross-folder--parent-level-deduplication)
  - [Folder Structure Guide, Queue Priority & Renamed Duplicates](#folder-structure-guide-queue-priority--renamed-duplicates)
  - [Atomic macOS Packages & Colliding `.app` Bundles](#atomic-macos-packages--colliding-app-bundles)
  - [Symbolic Links & Finder Aliases](#symbolic-links--finder-aliases)
  - [External Drives, Case-Sensitivity & Auto-Sanitization](#external-drives-case-sensitivity--auto-sanitization)
  - [Disk Space Telemetry, APFS Clones vs. Hardlinks & Atomic Staging](#disk-space-telemetry-apfs-clones-vs-hardlinks--atomic-staging)
  - [Side-by-Side Inspector, Thumbnails, Spotlight Metadata & Text Diff](#side-by-side-inspector-thumbnails-spotlight-metadata--text-diff)
  - [Persistent Undo Cache, Trash Fallback, Checkpointing & Dependency Guard](#persistent-undo-cache-trash-fallback-checkpointing--dependency-guard)
  - [Export Workbooks & Audit Logs (`.xlsx` & `.csv`)](#export-workbooks--audit-logs-xlsx--csv)
  - [Persistent Hash DB (`hash_cache.db`) & App Data Files](#persistent-hash-db-hash_cachedb--app-data-files)
- [Installation](#installation)
- [Usage](#usage)
  - [Left Sidebar Reference](#left-sidebar-reference)
  - [Main Window (Right Workspace) Reference](#main-window-right-workspace-reference)
  - [Keyboard & Mouse Shortcuts](#keyboard--mouse-shortcuts)
  - [Headless CLI & Automation Mode](#headless-cli--automation-mode)
- [Project Structure](#project-structure)
- [Development](#development)
- [Known Issues](#known-issues)
- [Contributing](#contributing)
- [License](#license)
- [Contact](#contact)

---

## Overview

Merging directories with macOS Finder or Windows Explorer leaves very little room for error recovery: collision prompts are binary ("Keep Both" or "Replace"), duplicate detection by path alone misses renamed files in other subfolders, macOS copies reset `Date Created` to today, and there is no audit trail or selective rollback once files move.

**DirUnify** replaces manual folder consolidation with a read-only preview phase, deterministic collision planning, byte-level dual verification, and persistent undo history. Runs strictly on Python 3.11+ standard library modules with zero required third-party packages, and shares the exact same core scan and transfer engine across both its desktop GUI and headless CLI.

### Problem It Solves

- **Silent Overwrite Risks:** Prevents accidental replacement of differing files by locking at least one protection rule (suffix renaming or 100%-content verification) active at all times.
- **Multi-Source & Renamed Duplicates:** Resolves collisions across multiple queued Source folders and catches identical copies sitting in different Destination subfolders (or parent folders above Destination) via a size-bucketed SHA-256 index.
- **Copy Timestamp Quirks & SD Card Rounding:** Uses `Date Modified` (`st_mtime`) before `Date Created` (`st_birthtime`) when deciding which file keeps its clean name, and widens mtime tolerance to `2.0s` automatically when touching `FAT32`, `exFAT`, `MS-DOS`, or `SMB` volumes.
- **macOS Bundle & Metadata Corruption:** Keeps `.app`, `.rtfd`, `.xcodeproj`, `.fcpbundle`, and other macOS packages intact as atomic units while stripping ephemeral quarantine/last-opened extended attributes from strict comparisons.
- **Mid-Transfer Interruption & Rollback:** Stages large files (`> 16 MB`) atomically via `.fm_tmp_*`, checks cross-volume SHA-256 before removing moved sources, checkpoints Undo batches every 50 items, and backs up displaced or removed items in a capped FIFO Undo Cache.

### Core Safety Guarantees

- **No Silent Overwrites:** At least one of *Rename older file with suffix* or *Verify 100% same content & metadata* stays checked at all times. Only an explicit manual **Overwrite** override can replace a differing destination file, and that displaced file is backed up to the Undo Cache (or OS Trash fallback) first.
- **Read-Only Preview First:** **Scan & Preview** writes nothing to Source or Destination. Every planned destination path, suffix increment, duplicate match, and Pre-Flight issue is shown before anything moves.
- **Pre-Flight Drive, Space & Permission Checks:** Detects Finder-locked files (`UF_IMMUTABLE` / `SF_IMMUTABLE`), unreadable items, read-only parents, broken symlinks and Finder Aliases, FAT32 `4 GiB` file ceilings, illegal Windows/SMB characters (`: ? * < > |`), and insufficient Destination space (plus runtime `ENOSPC` auto-stop).
- **Atomic Staging & Mid-File Stop:** Regular files over `16 MB` (and fallback copies when `/bin/cp -p` rejects cross-filesystem flags) stream in `2 MB` chunks into `.fm_tmp_*` inside the destination directory and rename atomically via `os.replace`. Stopping mid-transfer cleans up the staging file and leaves the Source file intact.
- **Half-Swap & Cross-Volume Rollback:** When a newer incoming Source item displaces an older Destination target to `(2)` and the incoming transfer fails, DirUnify rolls the displaced `(2)` item back to its original path. Cross-volume moves verify Source vs. Destination SHA-256 digests before removing the Source.
- **Sleep Inhibition & Single-Instance Lock:** Holds `/usr/bin/caffeinate -i -m -w <pid>` during scans, merges, and restores on macOS so long external-drive transfers do not stall on sleep, and acquires `~/.dirunify.lock` (`fcntl.flock`) so concurrent instances cannot corrupt shared SQLite/JSON state.

<p align="center">
  <img src="assets/finder_demo_structure_after_move.png" alt="Shows macOS Finder showing DirUnify Demo folder after move with Destination B, Parent Archive, and Source A1 containing locked and guarded files" width="600"/>
  <br/>
  <sub><em><b>Figure 1:</b> Demonstration directory structure in macOS Finder following a completed Move merge: all safe items moved into <code>Destination B</code>, while Finder-locked file <code>SourceA1_Finder_Locked.txt</code>, Office lock <code>~$SourceA1_Draft.md</code>, and partial download <code>SourceA1_Partial_Clip.mp4.crdownload</code> were spared and preserved in <code>Source A1</code>.</em></sub>
</p>

### Typical Workflow

1. **Queue Sources (A):** Add one or multiple Source folders, packages, or individual files via **`+ Folders`**, **`+ Files`**, **`Browse Tree`**, **`Paste`**, **`Recent ▾`**, **`Drives ▾`**, or drag-and-drop. Higher rows (`#1`, `#2`, …) win tie-breakers.
2. **Choose Destination (B):** Pick, paste, drop, or select a mounted volume for the target directory (or append a dated folder with **`+ Dated`**).
3. **Configure Mode & Rules:** Select **Move** or **Copy**, verify **Folder Structure** (*Match Folders*, *Contents Only*, or *Flatten*), and tune **Rules**, **Filters & Speed**, and **Cache & Safety**.
4. **Scan & Preview:** Click **Scan & Preview**. Filter by **All**, **Unique**, **(2) Conflicts**, **100% Same**, **Global**, **Overrides**, or **Issues**, and double-click or right-click rows to inspect diffs or apply overrides.
5. **Execute Merge:** Run **Merge Selected**, **⚡ Merge All**, or **↻ Retry Failed**, and confirm the **Pre-Merge Summary & Safety Check**.
6. **Audit or Roll Back:** Review the **Completion Report**, export the full audit workbook (`.xlsx` or `.csv`), or press **`Cmd+Z` / `Ctrl+Z`** anytime to restore a full batch or selected items.

---

## Key Features

- **Zero Required Dependencies:** Runs out of the box on Python 3.11+ standard library (`tkinter`, `sqlite3`, `hashlib`, `zipfile`, `ctypes`, `difflib`, `plistlib`), including built-in multi-sheet OpenXML `.xlsx` export.
- **Multi-Source Priority Queue & Inline Tree Browser:** Add multiple directories, macOS packages, or individual files; reorder priority; browse and check nested subdirectories inline with background async folder sizing.
- **Dual-Engine Verification & Persistent Hash DB:** Combines size checks, `64 KB` head/tail pre-hashing, multi-threaded SHA-256 backed by `~/.dirunify/hash_cache.db`, selective metadata/xattr comparison, and optional macOS `openrsync` cross-checks.
- **Path-Independent Global Dedup:** Indexes all Destination subfolders—plus optionally `1` to `5` parent levels above Destination—using a size-bucketed SHA-256 index while guarding against self-matching, Trash, `~/Library`, and mount boundaries.
- **Smart Structure & Clean Suffixes:** Supports *Match Folders* (Level-2 alignment), *Contents Only*, and *Flatten*, with auto-switching on multi-folder queues and clean incrementing suffixes (`(2) → (3)`, `_2 → _3`, or `(from Source)`).
- **Atomic Bundle, Symlink & External Volume Handling:** Protects 25+ macOS bundle types, handles symlinks (`Skip`, `Preserve`, `Follow & Copy Target`), resolves Finder Aliases without mounting remote shares, checks NFC case-sensitivity, and auto-sanitizes filenames on FAT/exFAT/NTFS/SMB targets.
- **APFS CoW Clones, Hardlinks & Byte-Accurate Telemetry:** Supports zero-space APFS clones (`cp -c`) and hardlinks (`os.link`) in Copy mode, calculating **Extra Req** separately from **Payload** bytes.
- **Side-by-Side Inspector:** Displays color-coded Size/Modified/xattr/Duration/SHA-256 delta badges, `sips` image thumbnails with click-to-zoom, Spotlight capture metadata (`mdls`), unified text diffs, and Quick Look.
- **Global UI Font Zoom & Dark/Light Mode:** Scales the full interface from `75%` to `150%` (`Cmd+`/`Cmd-`/`Cmd+0`) and matches OS Dark/Light appearance automatically.
- **Persistent FIFO Undo Cache & Headless CLI:** Backs up displaced/removed files in `~/.dirunify/cache/` (with OS Trash fallback) for selective or batch-wide rollback, and supports `--preset`, `--dry-run`, `--run`, and `--export-csv` in headless automation.

---

## Real-World Use Cases & Workflow Recipes

### 1. Consolidating SD Cards, Phone Exports & Camera Folders into a Master Archive
* **Goal:** Merge `DCIM_Trip1`, `iPhone_Export`, and `Backup_Card` into `/Volumes/Archive/Photos` without losing burst edits or duplicating identical shots.
* **Setup:** Set Mode to **`Copy`** (safe ingestion) or **`Move`**; Structure to **`Match Folders`** or **`Contents Only`**; keep **Rename older** (`name (2).ext → (3)`) and **Verify 100% same** ON, enable **Global Dedup**, and keep **Strict dates/tags for media & macOS files only** ON.
* **Why it works cleanly:** `st_mtime` takes precedence over `st_birthtime` so copied backups never outrank original capture dates, `2.0s` FAT32/exFAT timestamp tolerance prevents false diffs from SD cards, and size-bucketed pre-hashing + `hash_cache.db` makes repeat scans across 50,000+ photos fast.

<p align="center">
  <img src="assets/finder_sources_before_merge.png" alt="Shows Finder showing Source A1 and Source A2 before merge with tags, locks, and media files" width="48%"/>
  &nbsp;&nbsp;
  <img src="assets/finder_dest_before_merge.png" alt="Shows Finder showing Destination B and Parent Archive before merge with existing files" width="48%"/>
  <br/>
  <sub><em><b>Figure 2:</b> Pre-merge file trees in macOS Finder: <b>(Left)</b> Sources <code>Source A1</code> and <code>Source A2</code> holding camera bursts, Finder color tags (Green, Blue), locks, and Office temp files. <b>(Right)</b> Pre-existing <code>Destination B</code> and <code>Parent Archive (Above B)</code> containing older target versions and existing archive files.</em></sub>
</p>

### 2. Cleaning Up Messy `Downloads` / `Desktop` Dumps Against Existing Organized Folders
* **Goal:** Remove clutter from `~/Desktop/Old_Backup` and `~/Downloads/Dump` where most files already live somewhere inside `~/Documents/Projects`, sometimes under different names (`Report final.pdf`, `Report copy.pdf`).
* **Setup:** Set Mode to **`Move`**, Destination to `~/Documents/Projects/Unsorted_Intake` (or click **`+ Dated`**), enable **Global Dedup**, and check **Check parent folder levels above Dest** (`1 level up` → indexes all of `~/Documents/Projects` read-only). Keep **Undo Cache** (`4.0 GB`) and **OS Trash fallback** ON.
* **Why it works cleanly:** Existing organized folders under `~/Documents/Projects` stay untouched (`[Above Dest] ...`), identical files in Source are cached/trashed and cleaned out, and unique files land cleanly in your intake folder.

### 3. Migrating Mac Workspaces onto External `FAT32` / `exFAT` / `NTFS` Drives or SMB Shares
* **Goal:** Move or copy mixed Mac project folders onto a cross-platform USB SSD or NAS share without hitting mid-transfer filename crashes or case-collision overwrites.
* **Setup:** Pick the drive via **`Drives ▾`**, keep **Auto-sanitize FAT/exFAT/NTFS/SMB names** ON, and keep **Verify SHA-256 before deleting cross-volume Moves** ON.
* **Why it works cleanly:** Case-insensitivity (`Photo.jpg` vs `photo.jpg`) is checked in Unicode NFC before moving a byte, Pre-Flight flags `≥ 4 GiB` files on FAT32 and symlinks on FAT/exFAT, illegal characters (`< > : " \ | ? *`) translate automatically only on Windows-family/SMB targets, and any post-sanitization collisions (e.g., `notes:1.txt` + `notes?1.txt` both mapping to `notes_1.txt`) are caught during Scan & Preview.

### 4. Merging `.app` Bundles, Xcode Projects, `.rtfd` Docs & Tagged Creative Files
* **Goal:** Consolidate developer or design folders holding `.app`, `.xcodeproj`, `.xcworkspace`, `.fcpbundle`, `.pages`, or Finder-tagged `.psd`/`.sketch`/`.heic` files.
* **Setup:** Keep **Protect macOS bundles (.app, .rtfd, etc.) as atomic** ON, **Strict dates/tags for media & macOS files only** ON, and **Symlinks** set to **Preserve Symlink As-Is**.
* **Why it works cleanly:** Colliding packages rename atomically (`MyApp.app` → `MyApp (2).app`) rather than splitting internal `Contents/` files, Finder color labels (`com.apple.metadata:_kMDItemUserTags`) are read in-process via Darwin `libc`, and volatile OS provenance xattrs (`com.apple.lastuseddate#PS`, `com.apple.quarantine`, `com.apple.macl`, `com.apple.provenance`) are excluded from equality checks.

<p align="center">
  <img src="assets/finder_dest_merged_result.png" alt="Shows Finder showing final merged Destination B with atomic packages, conflict suffix renames, and preserved tags" width="580"/>
  <br/>
  <sub><em><b>Figure 3:</b> Resulting consolidated <code>Destination B</code> in macOS Finder: atomic packages (<code>DemoTool.app</code> and <code>DemoTool (2).app</code>) preserved intact, newer file kept clean (<code>Hero_Banner.jpg</code> with Green tag from 10 Dec 2026), and older colliding versions cleanly suffixed to <code>(2)</code> and <code>(3)</code>.</em></sub>
</p>

### 5. Auditing Code, Config & Document Collisions Before Committing
* **Goal:** Combine two snapshots of scripts, Markdown notes, CSVs, or configs where matching filenames contain edits.
* **Setup:** Run **Scan & Preview**, filter by **`(2) Conflicts`**, double-click rows to inspect the inline **Unified Text Diff** and delta badges, apply bulk overrides via **`Overrides ▾`** (e.g., *Larger File Clean* or *Source Clean*), and export a full `.xlsx` audit workbook.

### 6. Zero-Space APFS Staging Clones & Automated Nightly Syncs
* **Goal:** Stage duplicate working trees on the same APFS volume without doubling SSD usage, or automate recurring sync jobs.
* **Setup:** Use **`Copy`** mode + **Use APFS instant clones (`cp -c`)** for independent copy-on-write forks (or **Hardlinks** when edits should mirror between copies). Save your settings as a **Preset**, verify with `--dry-run --export-csv`, and schedule `--preset "<Name>" --run --export-csv`.

---

## System Architecture & Technical Mechanics

```
┌────────────────────────────────────────────────────────────────────────────────────────┐
│                                 DirUnify Architecture                                  │
└────────────────────────────────────────────────────────────────────────────────────────┘

    SOURCES (A) — Multi-Queue                          DESTINATION (B) & GLOBAL SCOPE
  ┌─────────────────────────────────────┐            ┌───────────────────────────────────┐
  │  Folders, Packages (.app), Files    │            │  Target Folder + FS/Case Probe    │
  │  • Inline Lazy Tree & Async Sizes   │            │  • NFC Case-Sensitivity Keying    │
  │  • Priority Queue (#1, #2, ...)     │            │  • Size-Bucketed Global Index     │
  └──────────────────┬──────────────────┘            └─────────────────┬─────────────────┘
                     │                                                 │
                     ▼                                                 ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────┐
  │                    Multi-Core Scan, Pre-Flight & 4-Stage Verification                │
  │  • Guards: Finder Locks, Broken Symlinks/Aliases, FAT32 4GB, .icloud, .part, ~$*     │
  │  • Workers: 64KB Head/Tail Pre-Hash -> SHA-256 (hash_cache.db) -> openrsync -acni    │
  │  • Deterministic State Machine: virtual_dst_owner + reserved_paths (Clean (2)/(3))   │
  └──────────────────────────────────────────┬───────────────────────────────────────────┘
                                             │
                                             ▼
  ┌──────────────────────────────────────────────────────────────────────────────────────┐
  │                   Workspace Preview, Execution & Persistent Undo                     │
  ├───────────────────────────────────┬──────────────────────────────────────────────────┤
  │ Preview & Side-by-Side Inspector  │ Safe Transfer & Rollback Engine                  │
  │ • Paginated Flat / Tri-State Tree │ • APFS cp -c / Hardlink / 2MB .fm_tmp_* Staging  │
  │ • sips Thumbs, mdls, difflib Diff │ • Cross-Vol SHA-256 Check & Bottom-Up Cleanup    │
  │ • Per-Row / Bulk Overrides & XLSX │ • Capped FIFO Cache + Trash + 50-Item Checkpoints│
  └───────────────────────────────────┴──────────────────────────────────────────────────┘
```

### Multi-Core Scan Pipeline, 4-Stage Verification & Media Metadata

DirUnify avoids hashing files unnecessarily during **Scan & Preview**:
1. **Discovery Pass:** Walks queued Sources (honoring symlink policy, `(st_dev, st_ino)` cycle protection, atomic bundles, and exclusion patterns) while running Pre-Flight permission, lock, and filesystem checks.
2. **Targeted Multi-Threaded Pre-Hashing:** Only files involved in a same-path collision or sharing a non-zero byte size in Global Dedup enter a 4-worker thread pool (`hash_cache.db` checked first by canonical path + `(size, mtime_ns)`).
3. **Parallel Collision Pre-Verification & Sequential State Machine:** Runs 4-worker verification (`openrsync` + Darwin `libc` `listxattr`/`getxattr` + SHA-256), then runs sequential collision resolution (`virtual_dst_owner` + `reserved_paths`) so multi-Source chains (`Src1` vs `Src2` vs `Dest`) preview exact `(2)`/`(3)` results. Before merge execution, selected targets always sort back into `uid` scan order regardless of visual table sorting.

When **Verify 100% same content & metadata** is active, colliding files pass 4 stages:
1. **Byte Size Check:** Differing byte counts diverge immediately (`O(1)`).
2. **64 KB Head/Tail Pre-Hash:** For uncached files `> 128 KB`, hashes the first 64 KB and last 64 KB to reject mismatches without streaming multi-GB bodies.
3. **Full SHA-256 (+ Persistent Hash DB):** Verifies exact bytes (`hashlib.file_digest` when no mid-file stop check is active, or chunked reads).
4. **macOS `openrsync` Cross-Check:** Runs `/usr/bin/rsync -acni` in Dual mode (`--delete --exclude=.DS_Store --exclude=._*` for packages, `--modify-window=2` on coarse-timestamp volumes; skipped when *Fast (SHA-256 only)* is selected).

<p align="center">
  <img src="assets/skipped_items_dialog.png" alt="Shows Skipped and Guarded Items modal dialog listing locked files, partial downloads, and office locks" width="750"/>
  <br/>
  <sub><em><b>Figure 4:</b> Skipped &amp; Guarded Items modal dialog cataloging paths protected during discovery: <code>[LOCKED / READ-ONLY]</code> for Finder-locked text, <code>[PARTIAL DOWNLOAD]</code> for incomplete <code>.crdownload</code> files, and <code>[OFFICE TEMP LOCK]</code> for Word/Excel temporary files (<code>~$*</code>).</em></sub>
</p>

When **Strict dates/tags for media & macOS files only** is ON:
* **Metadata-sensitive extensions** (require matching `st_mtime` and non-ephemeral xattrs/Finder tags): `.jpg`, `.jpeg`, `.png`, `.heic`, `.heif`, `.tif`, `.tiff`, `.raw`, `.cr2`, `.cr3`, `.nef`, `.arw`, `.dng`, `.orf`, `.raf`, `.mov`, `.mp4`, `.m4v`, `.avi`, `.mkv`, `.mts`, `.wav`, `.aiff`, `.aif`, `.flac`, `.m4a`, `.mp3`, `.psd`, `.ai`, `.sketch`, `.fig`, `.pages`, `.numbers`, `.key`, `.rtfd`, `.webloc`, `.scpt`.
* **Standard extensions** (`.pdf`, `.docx`, `.txt`, `.csv`, `.zip`, code, etc.) ignore download/copy timestamp drift and match on byte content.
* **Ephemeral OS xattrs ignored:** `com.apple.lastuseddate#PS`, `com.apple.macl`, `com.apple.provenance`, `com.apple.quarantine`.
* **Coarse-timestamp filesystems** (`msdos`, `vfat`, `fat32`, `fat16`, `fat12`, `exfat`, `smbfs`, `cifs`) apply a `2.0s` mtime window automatically.

### Mutually Protected Conflict Rules & Visual Examples

At least one protection rule must remain active (`Rename older file with suffix` or `Verify 100% same content & metadata`):

| Scenario (Source A vs. Dest B) | Rename Older (`(2)`) | Verify 100% Same | Result in Destination (B) |
| :--- | :---: | :---: | :--- |
| Identical bytes (same path) | ON or OFF | ON | **Move:** Cached & deleted from A. **Copy:** Skipped. |
| Newer Source (`pic.jpg`) vs. older Dest (`pic.jpg`) | ON | ON or OFF | `pic.jpg` (Src) + `pic (2).jpg` (Dst, also cached if enabled). |
| Older Source (`pic.jpg`) vs. newer Dest (`pic.jpg`) | ON | ON or OFF | `pic.jpg` (Dst untouched) + `pic (2).jpg` (Src). |
| Differing files (`pic.jpg`) | OFF | ON | Safely **skipped** (`Conflict -> Skip (Rename OFF)`). |
| Colliding suffix already exists (`pic (2).jpg`) | ON | ON or OFF | Increments cleanly to `pic (3).jpg` (never `pic (2) (2).jpg`). |

<p align="center">
  <img src="assets/filter_tree_conflicts.png" alt="Shows Merge Preview tree view filtered by (2) Conflicts pill displaying clean suffix increments" width="1100"/>
  <br/>
  <sub><em><b>Figure 5:</b> Filtered <code>(2) (5)</code> conflicts tree view displaying clean non-destructive resolution: newer Source file retains clean name while older Target moves to <code>DemoTool (2).app</code> and <code>Hero_Banner (2).jpg</code>; older Source files receive <code>config (2).json</code>, <code>Release_Notes (2).md</code>, and multi-source collision increments cleanly to <code>Hero_Banner (3).jpg</code>.</em></sub>
</p>

#### Visual Rule Examples (Folder A -> Folder B)

| Scenario | Source (A) | Dest (B) | Result in Dest (B) |
| :--- | :--- | :--- | :--- |
| Identical Bytes | `doc.pdf` (1/1) | `doc.pdf` (2/5) | Skipped / Move Deletes A (Cached) |
| Newer Src Conflict | `pic.jpg` (Today) | `pic.jpg` (2024) | `pic.jpg` (Src) + `pic (2).jpg` (Dst) |
| FAT32 / exFAT Char | `report:1?.txt` | (Empty) | Auto-Sanitized -> `report_1_.txt` |

### Global Dedup (Cross-Folder & Parent-Level Deduplication)

- Indexes every non-zero-byte file and atomic package across **all** Destination subfolders plus earlier queued Sources via a size-bucketed SHA-256 map (`0-byte` files are excluded so empty markers never false-match).
- When **Check parent folder levels above Dest** is checked (`1`–`5` levels), climbs up from Destination (even if the target subfolder does not exist yet, e.g. `+ Dated`) with strict boundaries:
  - Stops before crossing filesystem/volume mount points (`st_dev`) or protected roots (`/`, `/Volumes`, `/Users`, `/System`, `/Library`, `/Applications`, `/private`, Linux `/mnt`/`/media`/`/home`, Windows system drive / `Users` / `Windows`).
  - Excludes all queued Source folders and individual Source files, `~/.dirunify`, legacy `~/.foldermerge` / `~/.folderforge_merge`, `.Trash` / `.Trashes` / `$RECYCLE.BIN`, `.Spotlight-V100` / `.fseventsd` / `.TemporaryItems`, and macOS `~/Library` (unless Destination itself resides inside `~/Library`).
  - Matches above Destination appear as `[Above Dest] ...`; those reference folders remain completely read-only.
- **Missing-Target Fallback:** If a Global Dup matched an earlier Source item that you later unchecked, skipped, or that failed to transfer, execution detects that the target is not in Destination and transfers the remaining Source copy normally instead of deleting your only copy.

<p align="center">
  <img src="assets/filter_tree_global_dup.png" alt="Shows Merge Preview tree view filtered by Global (2) pill displaying cross-folder and parent-level duplicate matches" width="1100"/>
  <br/>
  <sub><em><b>Figure 6:</b> Filtered <code>Global (2)</code> tree view: catches <code>SourceA1_Sunset_Renamed_Copy.png</code> matching <code>Marketing/Assets/DestB_Sunset_Original.png</code> inside Destination, and catches <code>SourceA2_Sibling_Archive_Match.pdf</code> matching <code>[Above Dest] Parent Archive (Above B)/Parent_Annual_Archive_2025.pdf</code> one parent level above Destination.</em></sub>
</p>

### Folder Structure Guide, Queue Priority & Renamed Duplicates

- **`Match Folders`:** Keeps each queued Source folder's own name as a Level-2 subfolder inside Destination (`Source_Folder/...` → `Destination/Source_Folder/...`). *(Individually queued files land in Destination root.)*
- **`Contents Only`:** Strips the Source folder wrapper and merges its contents directly into Destination (`Wrapper/Sub/...` → `Destination/Sub/...`).
- **`Flatten`:** Strips all directory structure and places every file directly in Destination root.

| What You Queued as Source(s) | What Destination Already Has | Recommended Structure |
| :--- | :--- | :--- |
| Subfolders themselves (e.g., `age`, `chrome`, `issues`) or named folders to keep under `Dest/` | `Dest/age`, `Dest/chrome`, `Dest/issues` (or collecting named archives) | **`Match Folders`** |
| A wrapper folder (e.g., `untitled folder 2`) whose inner subfolders match `Dest/` | `Dest/age`, `Dest/chrome`, `Dest/issues` at Level 1 | **`Contents Only`** |
| Mixed tree to collapse into a single flat directory | `Dest/` root only | **`Flatten`** |

<p align="center">
  <img src="assets/match_folders_prompt.png" alt="Shows Smart Structure auto-switch prompt dialog warning about matching subfolders" width="500"/>
  <br/>
  <sub><em><b>Figure 7:</b> Smart Structure auto-switch prompt: triggered upon scanning when Destination already contains subfolders matching queued Source names (<code>Apps</code>, <code>Code</code>, <code>Docs</code>, <code>Photos</code>), warning against accidental flattening into Level 1 and enabling 1-click Level-2 alignment.</em></sub>
</p>

**How Queue Priority & Renamed Copies Work:**
- Destination **always wins** over Source for existing files in Destination.
- Across multiple queued Sources (`#1` vs `#2`), **Queue Order** decides which copy of an **identical duplicate** transfers (`#1` moves/copies, `#2` dedupes); for **differing files** colliding at the same path, **Date Modified (`st_mtime`)** decides which keeps the clean filename (row `#1` wins ties).
- Renamed copies (like `Screenshot copy.png`) appear as `Unique` unless **Global Dedup** is ON. If macOS updated the duplicate's `Modified Date` on an image/media file while **Strict dates/tags for media & macOS files only** is ON, uncheck that sub-toggle to match purely on byte content.

### Atomic macOS Packages & Colliding `.app` Bundles

Protected bundle extensions (25 total): `.app`, `.rtfd`, `.bundle`, `.framework`, `.plugin`, `.kext`, `.xpc`, `.xcodeproj`, `.xcworkspace`, `.playground`, `.fcpbundle`, `.logicx`, `.band`, `.photoslibrary`, `.photolibrary`, `.aplibrary`, `.vmwarevm`, `.sparsebundle`, `.sparseimage`, `.pages`, `.numbers`, `.key`, `.scptd`, `.pkg`, `.mpkg`.
- Colliding bundles compare all internal non-junk subpaths and contents; identical packages dedupe (`Move` caches/removes Source; `Copy` skips), and differing packages rename atomically before the extension (`MyApp (2).app`).
- Regular files can never overwrite a regular non-package directory at Destination, and Move empty-folder cleanup never enters or alters skipped bundles.

### Symbolic Links & Finder Aliases

- **Preserve Symlink As-Is (Default):** Compares symlinks by `os.readlink` target and transfers the link itself. Pre-Flight flags broken symlinks and FAT/exFAT targets.
- **Skip (Safe):** Skips all symlinks and logs them under Skipped items.
- **Follow & Copy Target:** Resolves targets with `(st_dev, st_ino)` cycle protection. In **Move** mode, copies and verifies the target into Destination and unlinks **only the Source symlink** so the external target stays untouched.
- **macOS Finder Aliases:** Detected via PyObjC `NSURLIsAliasFileKey` or `com.apple.FinderInfo` (`kIsAlias` bit `0x8000`) via Darwin `libc` `getxattr`, resolved with `NSURLBookmarkResolutionWithoutUI | WithoutMounting` (`768`) to avoid triggering network mount prompts; broken aliases fail Pre-Flight, and valid aliases annotate `[Alias -> Target]`.

### External Drives, Case-Sensitivity & Auto-Sanitization

- Checks filesystem case-sensitivity via `os.pathconf(..., "PC_CASE_SENSITIVE")` and normalizes collision keys in Unicode NFC so `Photo.jpg` vs `photo.jpg` collisions on case-insensitive APFS/exFAT are caught during Scan & Preview.
- Reads mount tables (`/sbin/mount` on macOS, `/proc/mounts` on Linux, `GetVolumeInformationW` on Windows).
- **Auto-Sanitize** (`< > : " \ | ? *` and control chars → `_`, trailing spaces/dots trimmed on FAT/exFAT/NTFS) activates **only** when Destination is `FAT32`/`FAT`/`exFAT`/`NTFS`/`SMB`/`CIFS`, leaving APFS/HFS+ names unchanged.
- **Cross-Volume BSD Flag Tolerance:** When moving or copying from APFS onto `exFAT`/`FAT32`/`NTFS`/`SMB` (or handling internal APFS flags like `UF_COMPRESSED` / `UF_TRACKED`), fallback transfers preserve timestamps, permissions, and compatible extended attributes while safely ignoring unsupported `chflags()` `EINVAL` errors instead of aborting.

### Disk Space Telemetry, APFS Clones vs. Hardlinks & Atomic Staging

- **Extra Req vs. Payload:** Same-volume **Move** (`rename`), same-volume **APFS Clone** (`cp -cp`/`-Rcp`), and same-volume **Hardlink** (`os.link`) require `0` extra blocks (`Extra Req`), separated clearly from total **Payload** bytes in the KPI ribbon.
- **APFS Clones vs. Hardlinks:** APFS clones create independent copy-on-write forks (editing one copy leaves the other intact). Hardlinks share the same inode (regular files only; edits modify both) and take priority over APFS clones when both are enabled on the same volume.
- **Chunked Atomic Staging:** Regular files `> 16 MB` (plus cross-filesystem / BSD-flag fallback copies) stream in `2 MB` chunks into `.fm_tmp_*`, copy extended attributes *before* `shutil.copystat` (so read-only `0444` files still receive xattrs while unsupported `chflags` `OSError`s are safely ignored), and replace atomically on completion.

### Side-by-Side Inspector, Thumbnails, Spotlight Metadata & Text Diff

Double-clicking or right-clicking any preview row opens the **Side-by-Side Inspector**:
- Color-coded comparison badges: **Size**, **Modified** delta, **Finder Tags/xattrs**, **Duration**, and **SHA-256** (auto-computed up to `50 MB`; on-demand button for larger files).
- macOS Spotlight metadata via `/usr/bin/mdls` (`kMDItemContentCreationDate`, pixel dimensions, media duration, Finder Kind) and Apple Finder color tag badges (`⚪️`, `🟢`, `🟣`, `🔵`, `🟡`, `🔴`, `🟠`, `🏷️`).
- Image thumbnails via `/usr/bin/sips` (`170px`) with click-to-zoom (`860px`).
- Inline unified text diff (`difflib`) for code, text, and config files `<= 1 MB` (up to 250 lines).
- **👁 Quick Look** (`qlmanage -p`), **📂 Reveal**, full **SHA-256** calculation, and **Per-Row Resolution Override**.

<p align="center">
  <img src="assets/row_inspector_preview.png" alt="Shows Side-by-Side Inspector for Hero_Banner.jpg with comparison badges, thumbnails, and metadata" width="1000"/>
  <br/>
  <sub><em><b>Figure 8:</b> Side-by-Side Inspector for <code>Photos/Hero_Banner.jpg</code>: evaluates <code>Size: Differ (0.2 MB vs 0.2 MB)</code>, <code>Modified: Src +483.3d newer</code>, <code>Finder Tags/xattrs: Differ (1 vs 1)</code>, <code>SHA-256: Mismatch</code>, displaying <code>sips</code> generated image previews, 1280x720 dimensions, and Finder tag badges (Green vs Orange).</em></sub>
</p>

<p align="center">
  <img src="assets/row_inspector_text_diff.png" alt="Shows Side-by-Side Inspector for Release_Notes.md with inline unified text diff and metadata" width="950"/>
  <br/>
  <sub><em><b>Figure 9:</b> Side-by-Side Inspector for <code>Docs/Release_Notes.md</code>: provides an inline unified text diff (Target vs Incoming Source) showing exact line edits (Target final 2026-12-12 replaced by older Source draft 2026-11-01), alongside delta badges and per-row resolution overrides.</em></sub>
</p>

### Persistent Undo Cache, Trash Fallback, Checkpointing & Dependency Guard

- Displaced older items, overwritten targets, and deleted Move duplicates are backed up inside `~/.dirunify/cache/` up to `Max Cache Size (GB)` (`4.0 GB` default), evicting oldest backups **FIFO** when full.
- **OS Trash Fallback:** When Cache is paused, `0 GB`, or an item exceeds the cap, enabled Trash fallback moves removed items to OS Trash/Recycle Bin (via PyObjC `NSFileManager`, `send2trash`, or JXA on macOS; `SHFileOperationW` on Windows; `gio`/`trash-put` on Linux).
- **Selective Undo Dependency Guard:** When selectively undoing specific files in a batch where later actions in the same batch touched or displaced the same destination path, DirUnify computes the transitive closure of dependent actions and prompts to include them so restoration stays consistent.
- **Crash-Safe Checkpointing:** Every 50 completed merge actions flush atomically to `~/.dirunify/history.json` (`history.json.tmp` + `fsync` + `os.replace`).

<p align="center">
  <img src="assets/undo_cache_meter_active.png" alt="Shows active Undo Rollback Cache meter showing 4.1 MB of 4.00 GB used" width="400"/>
  <br/>
  <sub><em><b>Figure 10:</b> Active Undo Rollback Cache (FIFO) card showing live storage usage (<code>4.1 MB / 4.00 GB (0.1%)</code>) and toggle controls for automated OS Trash fallback.</em></sub>
</p>

<p align="center">
  <img src="assets/undo_history_dialog.png" alt="Shows persistent Undo and Restore History dialog with batch listbox and restorable checkboxes" width="850"/>
  <br/>
  <sub><em><b>Figure 11:</b> Persistent Undo / Restore History dialog: lists recorded merge batches with operation statistics, search/filter controls, and selectable item checkboxes with <code>[RESTORABLE]</code> badges.</em></sub>
</p>

<p align="center">
  <img src="assets/undo_complete_result.png" alt="Shows Undo completion modal dialog reporting 16 restored items and zero failures" width="800"/>
  <br/>
  <sub><em><b>Figure 12:</b> Undo execution report confirming 16 restored items (0 skipped/failed): moves returned to original paths, deduped files retrieved from FIFO cache, conflict renames cleanly unwound, and empty folders recreated.</em></sub>
</p>

### Export Workbooks & Audit Logs (`.xlsx` & `.csv`)

Both `.xlsx` and `.csv` exports capture the full session configuration and outputs:
- **Excel Workbook (`.xlsx`):** Multi-sheet OpenXML workbook (frozen header row + auto-filter, zero external dependencies):
  1. **`Merge Plan & Outputs`** — 12 columns (`Selected`, `Source Root`, `Source Item`, `Relative Path`, `Resulting Dest Path`, `Size (Bytes)`, `Type`, `Planned Action`, `Manual Override`, `Verification / Details`, `Pre-Flight Guard`, `Status`).
  2. **`Applied Settings & Summary`** — Active preset, transfer mode, paths, Destination filesystem & case-sensitivity, all rule/filter/cache toggles, zoom/view/filter state, scan category counts, telemetry, and merge outcomes.
  3. **`Skipped & Guarded Items`** — Exact paths grouped by guard (`LOCKED / READ-ONLY`, `FS COMPATIBILITY`, `BROKEN FINDER ALIAS`, `iCLOUD PLACEHOLDER`, `PARTIAL DOWNLOAD`, `OFFICE TEMP LOCK`, `SYMLINK`, `EXCLUDED`).
  4. **`Activity & Verification Log`** — Complete numbered session log lines.
- **CSV (`.csv`):** Starts on Row 1 with the 12-column plan table, followed by `[APPLIED SETTINGS & SUMMARY]`, `[SKIPPED & GUARDED ITEMS]`, and `[ACTIVITY & VERIFICATION LOG]` sections.

<p align="center">
  <img src="assets/excel_export_plan.png" alt="Shows Excel Sheet 1 Merge Plan and Outputs with 12 structured audit columns" width="1100"/>
  <br/>
  <sub><em><b>Figure 13:</b> Exported Excel workbook (<code>.xlsx</code>) Sheet 1: <code>Merge Plan &amp; Outputs</code> displaying 12 columns of exact planned actions, byte sizes, resulting destination paths, and verification verdicts.</em></sub>
</p>

<p align="center">
  <img src="assets/excel_export_settings.png" alt="Shows Excel Sheet 2 Applied Settings and Summary auditing 47 session parameters" width="850"/>
  <br/>
  <sub><em><b>Figure 14:</b> Exported Excel workbook (<code>.xlsx</code>) Sheet 2: <code>Applied Settings &amp; Summary</code> recording 46 operational parameters and summary metrics across 47 rows, including volume attributes, conflict toggles, and merge execution outcomes.</em></sub>
</p>

<p align="center">
  <img src="assets/excel_export_skipped_sheet.png" alt="Shows Excel Sheet 3 Skipped and Guarded Items cataloging exact skipped paths" width="560"/>
  <br/><br/>
  <img src="assets/excel_export_log_sheet.png" alt="Shows Excel Sheet 4 Activity and Verification Log preserving complete session lines" width="900"/>
  <br/>
  <sub><em><b>Figure 15:</b> Exported Excel workbook (<code>.xlsx</code>) audit sheets: Sheet 3 <code>Skipped &amp; Guarded Items</code> listing locked files, partial downloads, and temp locks. Sheet 4 <code>Activity &amp; Verification Log</code> preserving complete numbered session activity lines.</em></sub>
</p>

### Persistent Hash DB (`hash_cache.db`) & App Data Files

All state is stored inside `~/.dirunify/` (automatically migrating legacy `~/.foldermerge` or `~/.folderforge_merge` if present):
- `config.json` — Presets, recent Source/Destination paths (max 10 each), `cache_limit_gb`, and `ui_prefs` (including `ui_zoom_pct` and Global Dedup settings).
- `history.json` — Persistent merge batch and per-action Undo records (no time expiration).
- `cache/` — FIFO backup store for Undo restoration.
- `hash_cache.db` — SQLite SHA-256 index (`path_key`, `size`, `mtime_ns`, `sha256`, `updated_at`).
- `dirunify.log` — Rotating disk log (`2 MB` max × 3 backups).

---

## Installation

### Prerequisites

- **Python 3.11+** (macOS, Windows, or Linux).
- A graphical desktop environment for GUI mode (`tkinter` bundled with Python; headless CLI runs without a display server).
- **macOS Permissions:** Grant **Full Disk Access** to your terminal application (Terminal, iTerm2) or Python binary via `System Settings → Privacy & Security → Full Disk Access` so protected user folders (`~/Documents`, `~/Desktop`, `~/Downloads`) and external storage volumes can be scanned and merged without permission errors.

> **Linux Note:** If `tkinter` is missing from your distro's Python package, install it via your system package manager:
> ```bash
> sudo apt install python3-tk       # Debian / Ubuntu
> sudo dnf install python3-tkinter  # Fedora / RHEL
> ```

### Clone the Repository

```bash
git clone https://github.com/sztaroszta/DirUnify.git
cd DirUnify
```

### Run Directly & Optional Dependencies

DirUnify runs immediately using only the Python standard library:

```bash
python3 directory_merger.py
```

Optional packages unlock extra native integrations:

```bash
pip install -r requirements.txt
```

*Or install manually:*

```bash
pip install tkinterdnd2 send2trash pyobjc-framework-Cocoa
```

- **`tkinterdnd2`**: Finder/Explorer drag-and-drop onto the Source queue, Sidebar Source card, and Destination entry.
- **`send2trash`**: Cross-platform OS Trash fallback.
- **`pyobjc-framework-Cocoa`** *(macOS only)*: Silent in-process Trash (`NSFileManager`), fast Finder Alias bookmark resolution without `osascript` subprocesses, and in-process window activation.

---

## Usage

### Quick Start Workflow

**1. Launch the Application:**

```bash
python3 directory_merger.py
```

### Left Sidebar Reference

<p align="center">
  <img src="assets/main_window_dark_sources.png" alt="Shows the DirUnify main workspace in dark mode with left sidebar, queued Sources, Destination, and ready checklist" width="1100"/>
  <br/>
  <sub><em><b>Figure 16:</b> Main DirUnify workspace (Dark Mode) at 120% UI zoom showing queued Source folders (<code>Source A1</code> and <code>Source A2</code>), Destination B target on an APFS case-insensitive volume (<code>APFS · Case-Insensitive · 16.94 GB free</code>), Move mode, and the live 3-step 'Ready to Preview Your Merge' guide.</em></sub>
</p>

* **Header & Global UI Zoom (`−` / `100% ▾` / `+`):** Scales fonts across the entire GUI from `75%` to `150%` (`75%`, `80%`, `90%`, `95%`, `100%`, `105%`, `110%`, `120%`, `130%`, `140%`, `150%`), adapting Treeview row heights, header height, sidebar width (`340–500 px`), and wraplengths immediately.
* **Presets Bar (`Preset:`, `Save`, `Del`):** Save and reload Source(s), Destination, Mode, and all rule/filter/cache settings in `config.json`. **`Del`** removes only the active preset entry without touching your current workspace paths.
* **SOURCES — FOLDERS & FILES (A) Card:**
  * **`+ Folders`:** Multi-select directory picker (`Cmd+Click` / `Shift+Click` on macOS). When macOS returns a single directory containing subfolders, DirUnify prompts whether to add **All Items Inside (Folders + Loose Files)**, **Subfolders Only**, the **Whole Folder**, or open it in **Browse Tree**. Auto-switches *Contents Only* to *Match Folders* when multiple directory Sources are queued or matching Level-2 folders already exist in Destination.
  * **`+ Files`:** Multi-select file and macOS package picker.
  * **`Browse Tree` / `✕ Close Tree`:** Toggles the expandable Folder Tree inside the right workspace.
  * **`Clear`:** Empties the Source queue and resets preview state.

<p align="center">
  <img src="assets/inline_browse_tree.png" alt="Shows the inline expandable Folder Tree browser with async sizing and checkmarks" width="1100"/>
  <br/>
  <sub><em><b>Figure 17:</b> Inline Folder Tree browser displaying the expanded hierarchy of <code>~/DirUnify_Demo/Source A1</code> (<code>Apps</code>, <code>Code</code>, <code>Docs</code>, <code>Notes</code>, <code>Photos</code>, <code>Shortcuts</code>, <code>Temp</code>), showing recursive byte sizes, file/folder item counts, modified dates, and nested check absorption (<code>↳</code>).</em></sub>
</p>

* **Swap (`Swap Source ↔ Dest (A ↔ B)`):** Strictly enabled only when **1 real directory Source** (not a file, symlink, or protected macOS package bundle) and a non-empty Destination are set.
* **DESTINATION FOLDER (B) Card:** Path input (type, paste, drop) with `Browse...`, `Paste`, `Recent ▾`, `Drives ▾` (`/Volumes` external drives on macOS), and `+ Dated` (`Merged_YYYY-MM-DD`, defaulting to `~/Downloads/Merged_YYYY-MM-DD` if empty), plus a live filesystem/case-sensitivity/free-space line.
* **Transfer Mode (`Move` vs. `Copy`):** Reactive warm-amber (`Move`) / cool-teal (`Copy`) switch that dynamically enables mode-relevant sub-options.
* **Sidebar Tab Strip:**

<p align="center">
  <img src="assets/sidebar_rules_global_dedup.png" alt="Shows Left Sidebar Tab 1 Rules with Folder Structure, Conflict Protection, and Global Dedup active" width="31%"/>
  &nbsp;
  <img src="assets/sidebar_filters_speed_dark.png" alt="Shows Left Sidebar Tab 2 Filters and Speed in Dark Mode" width="31%"/>
  &nbsp;
  <img src="assets/sidebar_cache_safety_copy_dark.png" alt="Shows Left Sidebar Tab 3 Cache and Safety in Dark Mode" width="31%"/>
  <br/>
  <sub><em><b>Figures 18–20:</b> Left Sidebar Tab Strip: <b>(Fig. 18, Left)</b> Tab 1 <code>Rules</code> configured with 'Contents Only' structure, suffix style <code>name (2).ext → (3)</code>, and Global Dedup active with 1 parent level above Dest climbing to <code>~/DirUnify_Demo</code>. <b>(Fig. 19, Center)</b> Tab 2 <code>Filters &amp; Speed</code> in Dark Mode, showing the Partial-Download Guard, Office Lock Guard, FAT/exFAT Auto-Sanitization, and Dual-Engine verification. <b>(Fig. 20, Right)</b> Tab 3 <code>Cache &amp; Safety</code> in Copy mode, enabling APFS instant copy-on-write clones (<code>cp -c</code>), empty subfolder retention, FIFO Undo cache (<code>4.0 GB</code>), and OS Trash fallback.</em></sub>
</p>

  * **Tab 1 — `Rules`:**
    * **Folder Structure:** `Match Folders`, `Contents Only`, `Flatten`.
    * **Conflict & Duplicate Protection (`≥ 1`):** `Rename older file with suffix` + `Suffix:` (`name (2).ext → (3)`, `name_2.ext → _3`, `name (from Src).ext`), `Verify 100% same content & metadata`, `Global Dedup (check ALL Dest subfolders)`, `Check parent folder levels above Dest` (`1–5 levels up` + live `Scope` preview), and `Strict dates/tags for media & macOS files only`.
    * **Packages & Symlinks:** `Protect macOS bundles (.app, .rtfd, etc.) as atomic` and `Symlinks:` (`Skip (Safe)`, `Preserve Symlink As-Is`, `Follow & Copy Target`).
  * **Tab 2 — `Filters & Speed`** *(displays `•N` badge when non-default options are active)*:
    * **Scan Exclusions & Guards:** `Skip hidden dotfiles & dotfolders (.*)`, `Skip partial downloads (.crdownload, .part, .tmp)`, `Skip Office/LibreOffice locks (~$*, .~lock.*)`, `Auto-sanitize FAT/exFAT/NTFS/SMB names (: ? * → _)`, and live comma-separated `Exclude globs:` (`*.log, node_modules, .git`).
    * **Verification Engine & Hash DB:** `Dual (SHA-256 + rsync)` / `Fast (SHA-256 only)`, `Fast 64KB head/tail pre-hash`, `Persist SHA-256 index across scans`, and `Clear Hash DB`.
  * **Tab 3 — `Cache & Safety`** *(displays `•` or `⚠` badge for non-default or disabled safety settings)*:
    * **Transfer Safety & Cloning:** `Verify SHA-256 before deleting cross-volume Moves`, `Keep empty Source root folder(s) after Move`, `Include empty subfolders (Move & Copy)`, `Use APFS instant clones (cp -c) in Copy mode`, and `Use hardlinks (os.link) on same volume in Copy mode`.
    * **Undo Rollback Cache (FIFO):** `Keep replaced & deduped files in Undo cache`, `Move uncached deleted duplicates to OS Trash`, `Max Cache Size (GB):` (prompts to FIFO-prune immediately if lowered below current usage), live progress bar, and `Clear Undo Cache`.
* **Pinned Bottom Footer:** Live `Cache:` usage label anchored below the scroll area; clicking it jumps to `Cache & Safety`.

### Main Window (Right Workspace) Reference

* **Top Action Strip:** `Sidebar` toggle (`Cmd+B`/`Ctrl+B`), `Sources (N)` / `Merge Preview` view switch, `Scan & Preview` (`↻ Re-Scan` / `↻ Re-Scan Needed`), coral/rose `Clear` reset button, `Export` + `.xlsx`/`.csv` selector, `Open Dest`, and `Flat` / `Tree` view toggle.
* **`Sources (N)` View:**
  * **Inline Browse Tree (`Browse Tree`):** Includes `⬆ Up`, `Change Root...`, `✕ Close Tree`, `✓ Add Checked (N)` / `✓ Add Highlighted (N)`, live `Filter:`, `Show files inside`, `Hidden (.*)`, `Collapse All`, `Select All`, `Uncheck All`, lazy child loading, background size calculation (`0 B` items highlighted red), nested-check absorption (`↳`), and right-click context actions.
  * **Queued Sources Table & Ready Card:** Columns `#`, `Item / Folder Name`, `Full Path`, `Total Size`, `Contents`; toolbar with `+ Add Folder`, `+ Add Files`, `📁 Browse Tree`, `Paste`, `Recent ▾`, `Drives ▾`, `▲` / `▼` priority reorder, `Remove`, `Clear`; plus the **Ready to Preview Your Merge** 3-step checklist.

<p align="center">
  <img src="assets/merge_preview_table.png" alt="Shows the Merge Preview table with filter pills, telemetry ribbon, and conflict status badges" width="1100"/>
  <br/>
  <sub><em><b>Figure 21:</b> Merge Preview (Flat table view) with KPI telemetry ribbon (<code>Payload: 18.0 MB</code>, <code>Extra Req: 0.0 MB</code>, <code>Dedup Saved: 1.9 MB</code>), live filter pill counts, search filtering, and planned actions.</em></sub>
</p>

<p align="center">
  <img src="assets/merge_preview_tree.png" alt="Shows the hierarchical Folder Tree view with tri-state folder checkboxes and subtree rollups" width="1100"/>
  <br/>
  <sub><em><b>Figure 22:</b> Merge Preview (Tree View, Contents Only) displaying tri-state checkboxes (<code>☑</code>/<code>⊟</code>/<code>☐</code>), folder subtree summaries (<code>4 (2)</code>, <code>1 same</code>), differential badges (<code>✏ Modified</code>, <code>✖ Pre-Flight Lock</code>), and planned destination paths.</em></sub>
</p>

<p align="center">
  <img src="assets/merge_preview_tree_match_folders.png" alt="Shows the hierarchical Folder Tree view with Match Folders structure" width="1100"/>
  <br/>
  <sub><em><b>Figure 23:</b> Merge Preview (Tree View, Match Folders structure) aligning items under Level-2 subfolder targets (<code>Source A1/Apps</code>, <code>Source A1/Code</code>, <code>Source A1/Docs</code>, etc.).</em></sub>
</p>

* **`Merge Preview` View:**
  * **Tools Bar:** `Select Visible`, `Deselect Visible`, `Overrides ▾` (bulk reset, skip, larger file wins, source clean, dest clean, overwrite, keep both global), and `Skipped: N` (`⚠ Skipped: N` opens exact paths with Finder reveal).
  * **Stale-Scan Banner:** Appears with `↻ Refresh Scan Now` if paths or rules change after a scan.
  * **KPI Telemetry Ribbon:** Item counts (`Files`, `Unique`, `(2)`, `Same`, `Global Dup`, `Checked`), Folder/Expanded counts in Tree view, and disk usage (`Payload`, `Extra Req`, `Dedup Saved`, `Dest Free`, plus low-space warning).
  * **Filter Pills & Search Bar:** Live-counted pills (`All`, `Unique`, `(2) Conflicts`, `100% Same`, `Global`, `Overrides`, `Issues`; zero-count pills tint softly red) and instant search across paths, actions, and reasons.
  * **Flat & Tree Displays:** Paginated Flat table (`200` rows/page, sortable headers, `Shift-Click` range selection, differential `🆕 New` / `✏ Modified` / `✔ ... (Prev Batch)` badges) or Folder Tree (`Expand All` / `Collapse All`, hover tooltips, subtree right-click menus).

<p align="center">
  <img src="assets/row_context_menu.png" alt="Shows the right-click context menu on a preview row" width="530"/> <br/>
  <sub><em><b>Figure 24:</b> Right-click context menu on a preview row providing 1-click access to the Side-by-Side Inspector, Quick Look, Finder reveal, path copying, and manual per-row resolution overrides.</em></sub>
</p>

<p align="center">
  <img src="assets/bulk_overrides_menu_dark.png" alt="Shows the bulk Overrides dropdown menu in dark mode" width="530"/>
  <br/>
  <sub><em><b>Figure 25:</b> Bulk <code>Overrides ▾</code> dropdown menu in Dark Mode applying instant resolution rules (Reset, Force Skip, Larger File Clean, Source Clean, Target Clean, Overwrite, or Keep Both Global) across all checked visible rows.</em></sub>
</p>

<p align="center">
  <img src="assets/pre_merge_summary.png" alt="Shows the Pre-Merge Summary and Safety Check confirmation dialog" width="530"/>
  <br/>
  <sub><em><b>Figure 26:</b> Pre-Merge Summary &amp; Safety Check modal dialog confirming operation counts (8 Unique, 5 Conflict suffix, 2 100% Same, 2 Global Dup), zero extra space requirement on same volume (<code>0.0 MB</code>), and flagging the Finder-locked item.</em></sub>
</p>

<p align="center">
  <img src="assets/post_merge_tree_results.png" alt="Shows the post-merge tree view with live status badges" width="1100"/>
  <br/>
  <sub><em><b>Figure 27:</b> Post-merge workspace displaying live completion tags (<code>✔ All Done</code>, <code>✔ Moved (This Run)</code>, <code>✔ Moved Dir (This Run)</code>, <code>✔ Global Dup (Del)</code>) and flagging the blocked Finder-locked item (<code>⚠ 1 failed</code> / <code>✖ Locked</code>).</em></sub>
</p>

<p align="center">
  <img src="assets/completion_report.png" alt="Shows the DirUnify Completion Report modal with multi-tab Finder reveal and log export" width="580"/>
  <br/>
  <sub><em><b>Figure 28:</b> Completion Report dialog summarizing 11 moved, 5 suffix renamed, 4 deduped, 9 empty folders cleaned, and 1 error encountered, with copyable outcomes log and multi-tabbed Finder reveal.</em></sub>
</p>

* **Menu Bar, Activity Log Drawer & Execution Bar:** Native `File` / `Edit` / `View` / `Help` menus with live `postcommand` state syncing; collapsible, height-adjustable (draggable sash) color-coded `Activity & Verification Log` (`Clear`, `Save Log (.txt)`); and bottom execution buttons (`Merge Selected`, `⚡ Merge All`, `↻ Retry Failed`, `↩ Undo`, `■ Stop`).

### Keyboard & Mouse Shortcuts

| Shortcut / Gesture | Action |
| :--- | :--- |
| **`Cmd+O` / `Ctrl+O`** | Add Source Folder(s) |
| **`Cmd+Shift+O` / `Ctrl+Shift+O`** | Choose Destination Folder |
| **`Cmd+R` / `Ctrl+R`** | Run Scan & Preview |
| **`Cmd+E` / `Ctrl+E`** | Export Scan Plan (active `.xlsx` or `.csv` format; File menu offers both) |
| **`Cmd+Z` / `Ctrl+Z`** | Open Persistent Undo / Restore Dialog *(when not editing an Entry/Text field)* |
| **`Cmd+F` / `Ctrl+F`** | Focus Preview Search Box |
| **`Cmd+B` / `Ctrl+B`** | Toggle Left Sidebar |
| **`Cmd+L` / `Ctrl+L`** | Toggle Activity & Verification Log Drawer |
| **`Cmd+=` / `Cmd++`** *(or **`Ctrl+=` / `Ctrl++`**)* | Zoom In (Increase Global UI Font Size) |
| **`Cmd+-` / `Ctrl+-`** | Zoom Out (Decrease Global UI Font Size) |
| **`Cmd+0` / `Ctrl+0`** | Reset Global UI Zoom to `100%` |
| **`Cmd+A` / `Ctrl+A`** | Select all queued Sources (in Source queue) or all visible Preview rows |
| **`Cmd+V` / `Ctrl+V`** | Paste clipboard path(s) into Queued Sources table |
| **`Cmd+W` / `Ctrl+W`** | Close Window safely (prompts to finish/stop cleanly if busy) |
| **`Space`** | Toggle checkbox on selected Preview row, Tree folder subtree, or Browse Tree item |
| **`Esc`** | Clear Browse Tree filter / close Browse Tree, or clear selection + search filter in Preview |
| **`Backspace` / `Delete`** | Remove selected Source item(s) from the Source queue |
| **`Shift-Click` checkbox** | Check/uncheck a contiguous range of visible rows |
| **`Double-Click` row** | Open Inspector (Preview), Browse Tree (queued folder), or Quick Look (queued/Browse Tree file) |
| **`Right-Click` row / folder** | Context menu (Inspect, Quick Look, Reveal, Copy Path, Per-Row Override, Subtree Check) |
| **Click table headers** | Sort Preview visually *(merge still executes in deterministic `uid` scan order)* |

### Headless CLI & Automation Mode

Run DirUnify without a GUI using saved Presets and/or path overrides—sharing the exact same scan, verification, pre-flight, and Undo history engine:

```bash
# List all saved presets in ~/.dirunify/config.json
python3 directory_merger.py --list-presets

# Open the GUI pre-loaded with a saved preset
python3 directory_merger.py --preset "SD Card -> Archive"

# Headless dry-run scan + export CSV audit report (modifies zero files)
python3 directory_merger.py --preset "SD Card -> Archive" --dry-run --export-csv ~/Downloads/plan.csv

# Headless merge with explicit Sources, Destination, Mode, and post-merge audit CSV
python3 directory_merger.py --source ~/Desktop/FolderA1 --source ~/Desktop/FolderA2 --dest ~/Downloads/Merged --mode copy --run --export-csv ~/Downloads/merge_report.csv
```

- **`--list-presets`**: Prints saved presets from `~/.dirunify/config.json` and exits.
- **`--preset NAME`**: Loads saved rule/path settings (opens pre-loaded in GUI unless `--run`, `--dry-run`, or `--export-csv` is passed).
- **`--source DIR`** *(repeatable)*: Overrides preset Source directories.
- **`--dest DIR`**: Overrides preset Destination directory.
- **`--mode {move,copy}`**: Overrides transfer mode.
- **`--dry-run`**: Scans and logs summary without modifying files.
- **`--run`**: Executes the scan and merge headlessly (checks free space before starting; handles `SIGINT`/`SIGTERM` cleanly after finishing the current item and flushing `history.json`).
- **`--export-csv PATH`**: Writes the scan/merge plan CSV (including applied settings, outputs, skipped items, and log lines) during headless runs.
- *(Automatically strips macOS LaunchServices `-psn_0_...` arguments when launched from `.app` bundles.)*

---

## Project Structure

```
DirUnify/
├── assets/                 # UI banners, workspace previews, and export screenshots
├── tests/
│   └── test_dirunify.py    # Stdlib unit & integration tests (headless core, exports, Undo)
├── directory_merger.py     # Main Python script (GUI, Headless CLI, scan/merge/undo engines)
├── .gitignore              # Git ignore rules for macOS & Python artifacts
├── LICENSE                 # GNU General Public License v3 (GPLv3)
├── README.md               # Project documentation
└── requirements.txt        # Optional enhancements (tkinterdnd2, send2trash, pyobjc)
```

- **`directory_merger.py`**: Complete single-file application containing single-instance locking, theme & font scaling, custom widgets, multi-threaded SHA-256 / `openrsync` verification, collision state machine, APFS/chunked transfer engine, SQLite `PersistentHashCache`, FIFO `CacheAndHistoryManager`, OpenXML `.xlsx` exporter, and headless CLI runner.
- **`assets/`**: Documentation banners, UI workspace views, inspector/modal dialogs, and Excel output previews.
- **`.gitignore`**: Git ignore rules preventing tracking of macOS filesystem artifacts (`.DS_Store`), Python cache directories (`__pycache__`), and local runtime state.
- **`LICENSE`**: GNU General Public License v3 (GPLv3) legal documentation.
- **`README.md`**: Project documentation, architecture breakdown, telemetry guide, and CLI manual.
- **`tests/test_dirunify.py`**: Automated test suite covering pure helpers, verification, safety boundaries, persistence, `.xlsx`/`.csv` exports, headless CLI runs, and Undo rollback.
- **`requirements.txt`**: List of optional dependencies (`tkinterdnd2`, `send2trash`, `pyobjc-framework-Cocoa`) unlocking drag-and-drop, OS Trash, and native Cocoa integrations.

---

## Development

**Guidelines for contributors:**

- **Zero Required Dependencies:** Core GUI, CLI, verification, SQLite caching, and `.xlsx` export functionality must remain pure Python 3.11+ standard library. Third-party libraries (`tkinterdnd2`, `send2trash`, `pyobjc-framework-Cocoa`) must remain optional with graceful fallbacks.
- **Thread Safety:** Background scan, hash, merge, and restore workers must never mutate Tkinter widgets directly; dispatch UI updates through `root_window.after(0, ...)` and snapshot Tkinter variables before spawning worker threads.
- **Filesystem Safety:** Normalize collision keys in Unicode NFC respecting `PC_CASE_SENSITIVE`, never follow symlink cycles without `(st_dev, st_ino)` tracking, and preserve atomic macOS package boundaries during walks and empty-folder cleanup.
- **Code Style:** Follow PEP 8 with type annotations and clear docstrings.
- **Testing:** Run the automated test suite with `python3 -m unittest discover -s tests -v`, `python3 tests/test_dirunify.py`, or `pytest -v` (set `DIRUNIFY_MODULE=/path/to/script.py` to target a specific copy). Also test GUI and filesystem changes locally across APFS, external FAT32/exFAT drives, and SMB shares before submitting, including collision chains, symlink policies, atomic staging interrupts, and FIFO Undo restoration.
- **Issues/Pull Requests:** Please open an issue to discuss major behavioral modifications or submit a pull request with clear commit messages.

---

## Known Issues

- **Test Environment:** This utility has been extensively verified on macOS Sequoia (Apple Silicon M1/M2/M3) and tested across APFS, exFAT, FAT32, and SMB shares. Users running on Windows or Linux may encounter different UI rendering styles and file manager reveal behavior.
- **GUI Display Requirement:** Launching without `--run`, `--dry-run`, `--export-csv`, or `--list-presets` requires a graphical desktop session (`tkinter`). Use headless CLI flags for SSH or automated cron/`launchd` jobs.
- **macOS Full Disk Access (TCC):** Scanning or moving files inside protected user directories (`~/Desktop`, `~/Documents`, `~/Downloads`, or external volumes) may require granting **Full Disk Access** to Terminal or your Python binary under `System Settings → Privacy & Security → Full Disk Access`.
- **Spotlight Capture Dates & `sips` Thumbnails:** Reading media capture dates (`mdls`), pixel dimensions, duration, `sips` thumbnails, `openrsync` checks, and `qlmanage` Quick Look previews are macOS-specific features; Windows and Linux use standard filesystem timestamps, SHA-256 verification, and native file managers cleanly.
- **Drag-and-Drop on macOS:** Finder drag-and-drop requires `tkinterdnd2` compiled for your active Tcl/Tk architecture; if `tkdnd` fails to load at startup, DirUnify disables drag-and-drop cleanly and runs normally with dialogs, Paste, Browse Tree, Recent, and Drives menus.

---

## Contributing

Contributions are welcome:

1. Fork the repository.
2. Create a feature branch (`git checkout -b feature/improvement`).
3. Commit your changes with clear messages.
4. Push to your fork and open a Pull Request.

For major behavioral changes, please open an issue first to discuss the proposal.

---

## License

Distributed under the **GNU General Public License v3 (GPLv3)**.
See [LICENSE](LICENSE) for full details.

---

## Contact

[![Digital Lab](https://img.shields.io/badge/Digital_Lab-starosta.app-E24A35.svg?style=for-the-badge&logo=googlechrome&logoColor=white)](https://starosta.app)

---

For questions, feedback, or support, please open an issue on the [GitHub repository](https://github.com/sztaroszta/DirUnify/issues) or contact me directly:

[![LinkedIn](https://img.shields.io/badge/LinkedIn-0077B5?style=for-the-badge&logo=linkedin)](https://www.linkedin.com/in/vitalii-starosta)
[![Medium](https://img.shields.io/badge/Medium-12100E?style=for-the-badge&logo=medium&logoColor=white)](https://medium.com/@starosta)
[![GitHub](https://img.shields.io/badge/GitHub-181717?style=for-the-badge&logo=github)](https://github.com/sztaroszta)
[![GitLab](https://img.shields.io/badge/GitLab-FCA121?style=for-the-badge&logo=gitlab)](https://gitlab.com/sztaroszta)
[![Bitbucket](https://img.shields.io/badge/Bitbucket-0052CC?style=for-the-badge&logo=bitbucket)](https://bitbucket.org/sztaroszta/workspace/overview)
[![Gitea](https://img.shields.io/badge/Gitea-609926?style=for-the-badge&logo=gitea)](https://gitea.com/starosta)

Project Showcase: [starosta.app](https://starosta.app)

```
Bring scattered folders into one verified home! 🧩✨🌳
```

**Version:** 5

**Release Date:** 2027-01-01

**Concept Date:** 2026-12-03

<p align="center"><img src="assets/directory_merger_banner_2.png" alt="DirUnify Banner 2" width="800"/> </p>