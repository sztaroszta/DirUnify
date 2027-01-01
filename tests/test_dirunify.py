"""
Unit and integration tests for DirUnify's CLI/headless merge, verification,
exports, and Undo (stdlib only).

Run any of:
    python3 tests/test_dirunify.py
    python3 -m unittest discover -s tests -v
    pytest -v

Set DIRUNIFY_MODULE=/path/to/script.py to override parent-folder auto-discovery
when multiple dated copies sit in the repository root.
"""

from __future__ import annotations

import csv
import hashlib
import importlib.util
import logging
import os
import signal
import sys
import tempfile
import time
import unicodedata
import unittest
import zipfile
from pathlib import Path
from xml.etree import ElementTree as ET


def _load_dirunify_module():
    env_override = os.environ.get("DIRUNIFY_MODULE", "").strip()
    if env_override:
        target = Path(env_override).expanduser().resolve()
        if not target.is_file():
            raise FileNotFoundError(f"DIRUNIFY_MODULE does not exist: {target}")
    else:
        repo_root = Path(__file__).resolve().parent.parent
        canonical = repo_root / "directory_merger.py"
        if canonical.is_file():
            target = canonical
        else:
            candidates = sorted(
                p for p in repo_root.glob("directory_merger*.py") if p.is_file()
            )
            if not candidates:
                raise FileNotFoundError(
                    f"No directory_merger.py or directory_merger*.py found in {repo_root}"
                )
            # Pick the latest sorted version when dated filenames are used locally.
            target = candidates[-1]

    mod_name = "_dirunify_under_test"
    spec = importlib.util.spec_from_file_location(mod_name, target)
    if spec is None or spec.loader is None:
        raise ImportError(f"Could not create module spec for {target}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = module
    spec.loader.exec_module(module)
    return module


dm = _load_dirunify_module()


def _write_file(path: Path, data: bytes, mtime: float | None = None) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    if mtime is not None:
        os.utime(path, (mtime, mtime))
    return path


def _close_dirunify_logger():
    logger = logging.getLogger("DirUnify")
    for handler in list(logger.handlers):
        try:
            handler.flush()
            handler.close()
        except Exception:
            pass
        logger.removeHandler(handler)


class IsolatedDirUnifyTestCase(unittest.TestCase):
    """Redirects all ~/.dirunify storage paths and PersistentHashCache defaults to a temp dir."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory(prefix="dirunify_test_")
        self.root = Path(self._tmp.name)
        self.app_data = self.root / ".dirunify"
        self.cache_dir = self.app_data / "cache"
        self.history_file = self.app_data / "history.json"
        self.config_file = self.app_data / "config.json"
        self.hash_db = self.app_data / "hash_cache.db"
        self.log_file = self.app_data / "dirunify.log"
        self.lock_file = self.root / ".dirunify.lock"

        self._saved_globals = {
            "APP_DATA_DIR": dm.APP_DATA_DIR,
            "CACHE_DIR": dm.CACHE_DIR,
            "HISTORY_FILE": dm.HISTORY_FILE,
            "CONFIG_FILE": dm.CONFIG_FILE,
            "HASH_CACHE_DB": dm.HASH_CACHE_DB,
            "LOG_FILE": dm.LOG_FILE,
            "LOCK_FILE": dm.LOCK_FILE,
            "LEGACY_APP_DATA_DIRS": dm.LEGACY_APP_DATA_DIRS,
        }
        self._saved_hash_defaults = dm.PersistentHashCache.__init__.__defaults__
        self._saved_sigint = signal.getsignal(signal.SIGINT)
        self._saved_sigterm = signal.getsignal(signal.SIGTERM)

        _close_dirunify_logger()
        dm.APP_DATA_DIR = str(self.app_data)
        dm.CACHE_DIR = str(self.cache_dir)
        dm.HISTORY_FILE = str(self.history_file)
        dm.CONFIG_FILE = str(self.config_file)
        dm.HASH_CACHE_DB = str(self.hash_db)
        dm.LOG_FILE = str(self.log_file)
        dm.LOCK_FILE = str(self.lock_file)
        dm.LEGACY_APP_DATA_DIRS = ()
        # PersistentHashCache.__init__ binds HASH_CACHE_DB at definition time, so update defaults too.
        dm.PersistentHashCache.__init__.__defaults__ = (str(self.hash_db), None)

    def tearDown(self):
        signal.signal(signal.SIGINT, self._saved_sigint)
        signal.signal(signal.SIGTERM, self._saved_sigterm)
        _close_dirunify_logger()
        dm.PersistentHashCache.__init__.__defaults__ = self._saved_hash_defaults
        for name, val in self._saved_globals.items():
            setattr(dm, name, val)
        self._tmp.cleanup()

    def _make_runner(self):
        return dm.HeadlessMergeRunner()

    def _save_preset(self, runner, name: str, sources: list[Path], dest: Path, **overrides):
        payload = {
            "sources": [str(s) for s in sources],
            "dest": str(dest),
            "op_mode": "move",
            "structure_mode": "nested",
            "keep_empty_src_root": False,
            "include_empty_dirs": True,
            "protect_packages": True,
            "apfs_clone": False,
            "hardlink_mode": False,
            "verify_cross_vol": True,
            "symlink_policy": "preserve",
            "rename_older": True,
            "conflict_suffix": "numbered",
            "check_identical": True,
            "global_dedup": False,
            "global_dedup_above": False,
            "global_dedup_levels": "1",
            "strict_media_meta": True,
            "verify_engine": "fast",
            "quick_prehash": True,
            "use_hash_cache": True,
            "skip_hidden": False,
            "skip_partial_dl": True,
            "skip_office_temp": True,
            "auto_sanitize_names": True,
            "exclude_patterns": "",
            "cache_enabled": True,
            "trash_uncached": False,
        }
        payload.update(overrides)
        runner.cache_mgr.save_preset(name, payload)


class TestPureHelpersAndSafety(IsolatedDirUnifyTestCase):
    def test_suffix_generation_styles_and_chaining(self):
        dest = self.root / "dest"
        dest.mkdir()

        p2, n2 = dm.get_next_numbered_path(str(dest), "photo.jpg", case_sensitive=False)
        self.assertEqual(n2, "photo (2).jpg")
        _write_file(Path(p2), b"v2")

        _, n3 = dm.get_next_numbered_path(str(dest), "photo (2).jpg", case_sensitive=False)
        self.assertEqual(n3, "photo (3).jpg")

        reserved = {dm.normalize_collision_key(str(dest / "Photo (3).jpg"), False)}
        _, n4 = dm.get_next_numbered_path(
            str(dest), "photo (2).jpg", reserved_paths=reserved, case_sensitive=False
        )
        self.assertEqual(n4, "photo (4).jpg")

        u2, un2 = dm.get_next_numbered_path(
            str(dest), "clip.mp4", case_sensitive=True, suffix_style="underscore"
        )
        self.assertEqual(un2, "clip_2.mp4")
        _write_file(Path(u2), b"c2")
        _, un3 = dm.get_next_numbered_path(
            str(dest), "clip_2.mp4", case_sensitive=True, suffix_style="underscore"
        )
        self.assertEqual(un3, "clip_3.mp4")

        s1, sn1 = dm.get_next_numbered_path(
            str(dest), "report.pdf", case_sensitive=True, suffix_style="source_tag", source_tag="SD:Card/1"
        )
        self.assertEqual(sn1, "report (from SD_Card_1).pdf")
        _write_file(Path(s1), b"r1")
        _, sn2 = dm.get_next_numbered_path(
            str(dest), "report.pdf", case_sensitive=True, suffix_style="source_tag", source_tag="SD:Card/1"
        )
        self.assertEqual(sn2, "report (from SD_Card_1 2).pdf")

    def test_unicode_nfc_and_case_sensitivity_keys(self):
        nfd = unicodedata.normalize("NFD", "café.txt")
        nfc = unicodedata.normalize("NFC", "café.txt")
        self.assertEqual(
            dm.normalize_collision_key(str(self.root / nfd), case_sensitive=True),
            dm.normalize_collision_key(str(self.root / nfc), case_sensitive=True),
        )
        self.assertEqual(
            dm.normalize_collision_key(str(self.root / "Photo.JPG"), case_sensitive=False),
            dm.normalize_collision_key(str(self.root / "photo.jpg"), case_sensitive=False),
        )
        self.assertNotEqual(
            dm.normalize_collision_key(str(self.root / "Photo.JPG"), case_sensitive=True),
            dm.normalize_collision_key(str(self.root / "photo.jpg"), case_sensitive=True),
        )

    def test_fs_sanitization_and_compatibility(self):
        rel = os.path.join("dir:1", "notes?*.txt ")
        clean_apfs, ch_apfs = dm.sanitize_rel_path_for_fs(rel, "apfs")
        self.assertFalse(ch_apfs)
        self.assertEqual(clean_apfs, rel)

        clean_exfat, ch_exfat = dm.sanitize_rel_path_for_fs(rel, "exfat")
        self.assertTrue(ch_exfat)
        self.assertEqual(clean_exfat, os.path.join("dir_1", "notes__.txt"))

        clean_dots, ch_dots = dm.sanitize_rel_path_for_fs("...", "fat32")
        self.assertTrue(ch_dots)
        self.assertEqual(clean_dots, "_")

        self.assertIsNotNone(dm.check_dest_fs_compatibility("big.bin", 4294967295, False, "msdos"))
        self.assertIsNone(dm.check_dest_fs_compatibility("ok.bin", 4294967294, False, "msdos"))
        self.assertIsNotNone(dm.check_dest_fs_compatibility("link", 10, True, "exfat"))
        self.assertIsNone(dm.check_dest_fs_compatibility("link", 10, True, "apfs"))
        self.assertIsNotNone(dm.check_dest_fs_compatibility("bad:name.txt", 10, False, "ntfs"))
        self.assertIsNotNone(dm.check_dest_fs_compatibility("trailing ", 10, False, "fat32"))

    def test_filters_and_package_detection(self):
        self.assertTrue(dm.is_ignored_junk_file(".DS_Store"))
        self.assertTrue(dm.is_ignored_junk_file("._photo.jpg"))
        self.assertTrue(dm.is_ignored_junk_file("Thumbs.db"))
        self.assertFalse(dm.is_ignored_junk_file("notes.txt"))
        self.assertTrue(dm.is_icloud_placeholder(".video.mov.icloud"))
        self.assertTrue(dm.is_partial_download_file("archive.zip.crdownload"))
        self.assertTrue(dm.is_office_temp_file("~$Budget.xlsx"))
        self.assertTrue(dm.is_office_temp_file(".~lock.file.odt#"))
        self.assertTrue(dm.is_macos_package("/tmp/Demo.app"))
        self.assertTrue(dm.is_macos_package("/tmp/Note.rtfd"))
        self.assertFalse(dm.is_macos_package("/tmp/RegularFolder"))

    def test_protected_roots_and_global_dedup_clamp(self):
        self.assertTrue(dm.is_protected_source_root(os.path.expanduser("~")))
        self.assertTrue(dm.is_protected_source_root(os.path.sep))
        normal_src = self.root / "BatchSource"
        normal_src.mkdir()
        self.assertFalse(dm.is_protected_source_root(str(normal_src)))

        deep = self.root / "a" / "b" / "c" / "d"
        deep.mkdir(parents=True)
        resolved, climbed, note = dm.resolve_global_dedup_root(str(deep), 2)
        self.assertEqual(os.path.realpath(resolved), os.path.realpath(self.root / "a" / "b"))
        self.assertEqual(climbed, 2)
        self.assertIsNone(note)

        # Climbing far past root must clamp safely before OS/system folders.
        _, clamped_levels, clamp_note = dm.resolve_global_dedup_root(str(deep), 25)
        self.assertIsNotNone(clamp_note)
        self.assertLess(clamped_levels, 25)

    def test_head_tail_prehash_and_full_verification(self):
        size = dm.QUICK_PREHASH_BYTES * 3
        base = bytearray(b"A" * size)
        mid_diff = bytearray(base)
        mid_diff[len(base) // 2] = ord("B")
        head_diff = bytearray(base)
        head_diff[10] = ord("C")

        f_base = _write_file(self.root / "base.bin", bytes(base), mtime=1700000000)
        f_mid = _write_file(self.root / "mid.bin", bytes(mid_diff), mtime=1700000000)
        f_head = _write_file(self.root / "head.bin", bytes(head_diff), mtime=1700000000)

        self.assertEqual(
            dm.compute_head_tail_signature(str(f_base)),
            dm.compute_head_tail_signature(str(f_mid)),
        )
        self.assertNotEqual(
            dm.compute_head_tail_signature(str(f_base)),
            dm.compute_head_tail_signature(str(f_head)),
        )
        same, cat, _ = dm.verify_files_100_percent_same(
            str(f_base), str(f_mid), strict_meta_for_types=False, use_openrsync=False
        )
        self.assertFalse(same)
        self.assertEqual(cat, "content_diff")

        # Media extension respects mtime_tolerance; standard .txt ignores mtime drift.
        jpg_a = _write_file(self.root / "shot_a.jpg", b"JPEGDATA123", mtime=1700000000.0)
        jpg_b = _write_file(self.root / "shot_b.jpg", b"JPEGDATA123", mtime=1700000001.5)
        ok_strict, cat_strict, _ = dm.verify_files_100_percent_same(
            str(jpg_a), str(jpg_b), strict_meta_for_types=True, use_openrsync=False, mtime_tolerance=1.0
        )
        self.assertFalse(ok_strict)
        self.assertEqual(cat_strict, "meta_diff")

        ok_coarse, cat_coarse, _ = dm.verify_files_100_percent_same(
            str(jpg_a), str(jpg_b), strict_meta_for_types=True, use_openrsync=False, mtime_tolerance=2.0
        )
        self.assertTrue(ok_coarse)
        self.assertEqual(cat_coarse, "identical_strict")

        ok_nostrict, _, _ = dm.verify_files_100_percent_same(
            str(jpg_a), str(jpg_b), strict_meta_for_types=False, use_openrsync=False, mtime_tolerance=1.0
        )
        self.assertTrue(ok_nostrict)

        txt_a = _write_file(self.root / "doc_a.txt", b"hello", mtime=1700000000.0)
        txt_b = _write_file(self.root / "doc_b.txt", b"hello", mtime=1700003600.0)
        ok_txt, _, _ = dm.verify_files_100_percent_same(
            str(txt_a), str(txt_b), strict_meta_for_types=True, use_openrsync=False
        )
        self.assertTrue(ok_txt)

        if dm.get_rsync_binary() is not None:
            ok_rs, _, _ = dm.verify_files_100_percent_same(
                str(txt_a), str(txt_b), strict_meta_for_types=False, use_openrsync=True
            )
            self.assertTrue(ok_rs)

    def test_compute_sha256_cancellation_and_chunked_staging_cleanup(self):
        data = b"Z" * (dm.STREAM_COPY_CHUNK_BYTES + 1024)
        src = _write_file(self.root / "big.bin", data)
        self.assertEqual(dm.compute_sha256(str(src)), hashlib.sha256(data).hexdigest())
        with self.assertRaises(dm.MergeCancelledError):
            dm.compute_sha256(str(src), stop_check=lambda: True)

        dest_dir = self.root / "stage_dest"
        dest_dir.mkdir()
        dst = dest_dir / "big.bin"
        calls = [0]

        def stop_after_first_chunk():
            calls[0] += 1
            return calls[0] >= 2

        with self.assertRaises(dm.MergeCancelledError):
            dm._copy_regular_file_chunked(str(src), str(dst), stop_check=stop_after_first_chunk)
        self.assertFalse(dst.exists())
        self.assertEqual(list(dest_dir.glob(".fm_tmp_*")), [])
        self.assertTrue(src.exists())

    def test_persistent_hash_cache_invalidation_and_clear(self):
        f = _write_file(self.root / "sample.bin", b"abcdef", mtime=1700000000.0)
        hc = dm.PersistentHashCache(db_path=str(self.hash_db))
        hc.load_into_memory(enabled=True)
        d1 = hc.get_or_compute(str(f))
        self.assertEqual(d1, hashlib.sha256(b"abcdef").hexdigest())
        hc.flush_to_disk()

        hc2 = dm.PersistentHashCache(db_path=str(self.hash_db))
        hc2.load_into_memory(enabled=True)
        self.assertEqual(hc2.get_if_valid(str(f)), d1)

        # Updating bytes & mtime must invalidate the cached hash entry.
        _write_file(f, b"ABCDEF", mtime=1700000010.0)
        self.assertIsNone(hc2.get_if_valid(str(f)))
        d2 = hc2.get_or_compute(str(f))
        self.assertNotEqual(d1, d2)
        hc2.flush_to_disk()

        disk_b, cnt = hc2.get_stats()
        self.assertGreater(disk_b, 0)
        self.assertEqual(cnt, 1)
        self.assertGreater(hc2.clear_db(), 0)
        self.assertEqual(hc2.get_stats(), (0, 0))

    def test_cache_manager_fifo_eviction_and_upsert(self):
        mgr = dm.CacheAndHistoryManager()
        f_old = _write_file(self.root / "old.bin", b"1" * 1000, mtime=1700000000.0)
        f_new = _write_file(self.root / "new.bin", b"2" * 1000, mtime=1700000100.0)
        f_huge = _write_file(self.root / "huge.bin", b"3" * 2000)

        c_huge, _ = mgr.store_file_in_cache(str(f_huge), "b1", max_cache_bytes=1500)
        self.assertIsNone(c_huge)

        c_old, _ = mgr.store_file_in_cache(str(f_old), "b1", max_cache_bytes=1500)
        self.assertIsNotNone(c_old)
        os.utime(c_old, (1700000000.0, 1700000000.0))

        batch = {
            "batch_id": "b1",
            "created_at": "2026-12-22 00:00:00",
            "op_mode": "move",
            "sources": [],
            "dest": str(self.root),
            "actions": [
                {"id": "a1", "type": "dedupe_removed", "cache_path": c_old, "undone": False},
                {"id": "a2", "type": "move_new", "cache_path": None, "undone": True},
            ],
        }
        mgr.upsert_batch_record(batch)
        self.assertEqual(mgr.get_batch_status(batch), "Partial (1/2 undone)")
        mgr.upsert_batch_record(batch)
        self.assertEqual(len(mgr.history), 1)

        # Storing f_new exceeds 1500 bytes, forcing FIFO eviction of c_old.
        c_new, _ = mgr.store_file_in_cache(str(f_new), "b2", max_cache_bytes=1500)
        self.assertIsNotNone(c_new)
        self.assertFalse(os.path.exists(c_old))
        self.assertIsNone(mgr.history[0]["actions"][0]["cache_path"])
        self.assertTrue(mgr.history[0]["actions"][0]["cache_evicted"])

        # Mark remaining action undone and confirm purge removes only undone batches.
        mgr.history[0]["actions"][0]["undone"] = True
        mgr.upsert_batch_record(
            {"batch_id": "b_active", "actions": [{"id": "x", "undone": False}]}
        )
        self.assertEqual(mgr.delete_undone_batches(), 1)
        self.assertEqual([b["batch_id"] for b in mgr.history], ["b_active"])

    def test_xlsx_workbook_export_and_xml_escaping(self):
        out = self.root / "report.xlsx"
        long_title = "Very/Long:Sheet*Name?With[Illegal]Chars_123456"
        dm.write_xlsx_workbook(
            str(out),
            sheet_title=long_title,
            headers=["Name", "Bytes", "Note"],
            rows_data=[["a<b&c>\x00\x0b", 4096, "ok"], ["bool", True, "text"]],
            numeric_cols={1},
            extra_sheets=[(long_title, ["K", "V"], [["x", "y"]], set())],
        )
        self.assertTrue(out.is_file())
        with zipfile.ZipFile(out, "r") as zf:
            names = set(zf.namelist())
            self.assertIn("[Content_Types].xml", names)
            self.assertIn("xl/workbook.xml", names)
            self.assertIn("xl/worksheets/sheet1.xml", names)
            self.assertIn("xl/worksheets/sheet2.xml", names)
            wb = ET.fromstring(zf.read("xl/workbook.xml"))
            sheets = list(wb.iter("{http://schemas.openxmlformats.org/spreadsheetml/2006/main}sheet"))
            self.assertEqual(len(sheets), 2)
            self.assertLessEqual(len(sheets[0].attrib["name"]), 31)
            self.assertNotEqual(sheets[0].attrib["name"], sheets[1].attrib["name"])
            s1_xml = zf.read("xl/worksheets/sheet1.xml").decode("utf-8")
            self.assertIn("<v>4096</v>", s1_xml)
            self.assertIn("a&lt;b&amp;c&gt;", s1_xml)
            self.assertNotIn("\x00", s1_xml)


class TestHeadlessMergeAndUndo(IsolatedDirUnifyTestCase):
    def test_move_merge_conflicts_dedupe_cleanup_and_full_undo(self):
        src1 = self.root / "src1"
        src2 = self.root / "src2"
        dest = self.root / "dest"
        src1.mkdir()
        src2.mkdir()
        dest.mkdir()

        _write_file(dest / "doc.txt", b"dest-v1", mtime=1700000100.0)
        _write_file(src1 / "doc.txt", b"src1-newest-v3", mtime=1700000300.0)
        _write_file(src2 / "doc.txt", b"src2-mid-v2", mtime=1700000200.0)
        _write_file(dest / "same.txt", b"identical-content", mtime=1700000000.0)
        _write_file(src1 / "same.txt", b"identical-content", mtime=1700000050.0)
        _write_file(src1 / "unique.txt", b"only-in-src1", mtime=1700000050.0)
        _write_file(src1 / ".DS_Store", b"junk")

        runner = self._make_runner()
        self._save_preset(runner, "move_test", [src1, src2], dest, op_mode="move")
        rc = runner.run(preset_name="move_test")
        self.assertEqual(rc, 0)
        self.assertEqual((dest / "doc.txt").read_bytes(), b"src1-newest-v3")
        self.assertEqual((dest / "doc (2).txt").read_bytes(), b"dest-v1")
        self.assertEqual((dest / "doc (3).txt").read_bytes(), b"src2-mid-v2")
        self.assertEqual((dest / "unique.txt").read_bytes(), b"only-in-src1")
        self.assertEqual((dest / "same.txt").read_bytes(), b"identical-content")
        self.assertFalse(src1.exists())
        self.assertFalse(src2.exists())

        batch = runner.cache_mgr.history[-1]
        active = [a for a in batch["actions"] if not a.get("undone")]
        restored, failed, notes, _ = dm.DirUnifyFrame._execute_undo_actions(
            runner, batch, active, undo_dirs=True
        )
        self.assertEqual(failed, 0, f"Unexpected undo failures: {notes}")
        self.assertEqual(restored, len(active))
        self.assertEqual((dest / "doc.txt").read_bytes(), b"dest-v1")
        self.assertEqual((src1 / "doc.txt").read_bytes(), b"src1-newest-v3")
        self.assertEqual((src2 / "doc.txt").read_bytes(), b"src2-mid-v2")
        self.assertEqual((src1 / "same.txt").read_bytes(), b"identical-content")
        self.assertEqual((src1 / "unique.txt").read_bytes(), b"only-in-src1")
        self.assertFalse((dest / "doc (2).txt").exists())
        self.assertFalse((dest / "doc (3).txt").exists())

    def test_copy_match_folders_and_flatten_modes(self):
        src = self.root / "Photos"
        dest_match = self.root / "DestMatch"
        dest_flat = self.root / "DestFlat"
        _write_file(src / "Trip" / "Day1" / "img.txt", b"img")

        r1 = self._make_runner()
        self._save_preset(r1, "mf", [src], dest_match, op_mode="copy", structure_mode="match_folders")
        self.assertEqual(r1.run(preset_name="mf"), 0)
        self.assertTrue((dest_match / "Photos" / "Trip" / "Day1" / "img.txt").is_file())
        self.assertTrue((src / "Trip" / "Day1" / "img.txt").is_file())

        r2 = self._make_runner()
        self._save_preset(r2, "fl", [src], dest_flat, op_mode="copy", structure_mode="flatten")
        self.assertEqual(r2.run(preset_name="fl"), 0)
        self.assertTrue((dest_flat / "img.txt").is_file())

    def test_atomic_macos_package_collision(self):
        src = self.root / "src_pkg"
        dest = self.root / "dest_pkg"
        _write_file(dest / "Demo.app" / "Contents" / "Info.plist", b"new-plist", mtime=1700000200.0)
        _write_file(src / "Demo.app" / "Contents" / "Info.plist", b"old-plist", mtime=1700000100.0)
        os.utime(dest / "Demo.app", (1700000200.0, 1700000200.0))
        os.utime(src / "Demo.app", (1700000100.0, 1700000100.0))

        runner = self._make_runner()
        self._save_preset(runner, "pkg", [src], dest, op_mode="copy", protect_packages=True)
        self.assertEqual(runner.run(preset_name="pkg"), 0)
        self.assertEqual((dest / "Demo.app" / "Contents" / "Info.plist").read_bytes(), b"new-plist")
        self.assertEqual((dest / "Demo (2).app" / "Contents" / "Info.plist").read_bytes(), b"old-plist")
        self.assertFalse((dest / "Demo.app" / "Contents" / "Info (2).plist").exists())

    def test_symlink_policies_skip_preserve_and_follow_move_safety(self):
        external_file = _write_file(self.root / "external.txt", b"keep-me-safe")
        external_dir = self.root / "external_dir"
        _write_file(external_dir / "nested.txt", b"keep-dir-safe")

        try:
            probe_src = self.root / "sym_skip_src"
            probe_src.mkdir()
            os.symlink(str(external_file), str(probe_src / "link.txt"))
        except (OSError, NotImplementedError) as exc:
            self.skipTest(f"Symlinks unavailable on this platform: {exc}")

        dest_skip = self.root / "sym_skip_dest"
        r_skip = self._make_runner()
        self._save_preset(r_skip, "sym_skip", [probe_src], dest_skip, op_mode="copy", symlink_policy="skip")
        self.assertEqual(r_skip.run(preset_name="sym_skip"), 0)
        self.assertFalse((dest_skip / "link.txt").exists())

        dest_pres = self.root / "sym_pres_dest"
        r_pres = self._make_runner()
        self._save_preset(r_pres, "sym_pres", [probe_src], dest_pres, op_mode="copy", symlink_policy="preserve")
        self.assertEqual(r_pres.run(preset_name="sym_pres"), 0)
        self.assertTrue(os.path.islink(dest_pres / "link.txt"))
        self.assertEqual(os.readlink(dest_pres / "link.txt"), str(external_file))

        # Follow + Move copies target contents into Dest, removes only the source symlinks,
        # and leaves the external targets alone.
        follow_src = self.root / "sym_follow_src"
        follow_src.mkdir()
        os.symlink(str(external_file), str(follow_src / "file_link.txt"))
        os.symlink(str(external_dir), str(follow_src / "dir_link"))
        dest_follow = self.root / "sym_follow_dest"
        r_follow = self._make_runner()
        self._save_preset(
            r_follow, "sym_follow", [follow_src], dest_follow, op_mode="move", symlink_policy="follow"
        )
        self.assertEqual(r_follow.run(preset_name="sym_follow"), 0)
        self.assertFalse(os.path.islink(dest_follow / "file_link.txt"))
        self.assertEqual((dest_follow / "file_link.txt").read_bytes(), b"keep-me-safe")
        self.assertEqual((dest_follow / "dir_link" / "nested.txt").read_bytes(), b"keep-dir-safe")
        self.assertFalse(os.path.lexists(follow_src / "file_link.txt"))
        self.assertFalse(os.path.lexists(follow_src / "dir_link"))
        self.assertEqual(external_file.read_bytes(), b"keep-me-safe")
        self.assertEqual((external_dir / "nested.txt").read_bytes(), b"keep-dir-safe")

    def test_global_dedup_above_dest_zero_byte_exclusion_and_missing_fallback(self):
        parent = self.root / "ArchiveRoot"
        dest = parent / "Intake"
        sibling = parent / "Organized"
        src = self.root / "Dump"
        payload = b"UNIQUE_BYTES_" * 40
        _write_file(sibling / "annual_report.pdf", payload)
        _write_file(dest / "empty_marker.txt", b"")
        _write_file(src / "renamed_copy.pdf", payload)
        _write_file(src / "other_empty.txt", b"")
        _write_file(src / "fresh.txt", b"brand-new")

        runner = self._make_runner()
        self._save_preset(
            runner,
            "gdup",
            [src],
            dest,
            op_mode="move",
            global_dedup=True,
            global_dedup_above=True,
            global_dedup_levels="1",
        )
        self.assertEqual(runner.run(preset_name="gdup"), 0)
        self.assertFalse((dest / "renamed_copy.pdf").exists())
        self.assertTrue((sibling / "annual_report.pdf").is_file())
        self.assertTrue((dest / "other_empty.txt").is_file())
        self.assertTrue((dest / "fresh.txt").is_file())

        # Missing-target fallback: if a global_dup's matched path disappears before merge, transfer normally.
        src_fb = self.root / "DumpFB"
        dest_fb = self.root / "DestFB"
        _write_file(src_fb / "only_copy.bin", b"SAVE_ME")
        r_fb = self._make_runner()
        self._save_preset(r_fb, "gdup_fb", [src_fb], dest_fb, op_mode="move", global_dedup=True)
        scan_cfg, merge_cfg, err = r_fb.build_configs("gdup_fb", None, None, None)
        self.assertIsNone(err)
        dm.DirUnifyFrame._scan_worker_impl(r_fb, scan_cfg)
        row = r_fb.rows[0]
        row["plan_kind"] = "global_dup"
        row["global_compare_dest_path"] = str(dest_fb / "nonexistent_match.bin")
        dm.DirUnifyFrame._merge_worker_impl(r_fb, [row], merge_cfg)
        self.assertEqual((dest_fb / "only_copy.bin").read_bytes(), b"SAVE_ME")
        self.assertFalse((src_fb / "only_copy.bin").exists())

    def test_conflict_skip_rule_and_mutual_protection_guard(self):
        src = self.root / "src_conf"
        dest = self.root / "dest_conf"
        _write_file(src / "note.txt", b"source-diff")
        _write_file(dest / "note.txt", b"dest-diff")

        runner = self._make_runner()
        self._save_preset(
            runner, "skip_conf", [src], dest, op_mode="move", rename_older=False, check_identical=True
        )
        self.assertEqual(runner.run(preset_name="skip_conf"), 0)
        self.assertEqual((dest / "note.txt").read_bytes(), b"dest-diff")
        self.assertEqual((src / "note.txt").read_bytes(), b"source-diff")
        self.assertFalse((dest / "note (2).txt").exists())

        # Corrupted preset with both protection rules OFF must auto-enable rename_older.
        self._save_preset(
            runner, "both_off", [src], dest, op_mode="copy", rename_older=False, check_identical=False
        )
        scan_cfg, merge_cfg, err = runner.build_configs("both_off", None, None, None)
        self.assertIsNone(err)
        self.assertTrue(scan_cfg["rename_older"])
        self.assertTrue(merge_cfg["rename_older"])

    def test_path_validation_and_cli_dry_run_csv(self):
        src = self.root / "S"
        nested = src / "Inner"
        nested.mkdir(parents=True)
        _write_file(src / "a.txt", b"data")
        dest = self.root / "D"
        dest.mkdir()

        runner = self._make_runner()
        self.assertIsNotNone(runner._validate_paths([str(src)], str(src)))
        self.assertIsNotNone(runner._validate_paths([str(src)], str(nested)))
        self.assertIsNotNone(runner._validate_paths([str(nested)], str(src)))
        self.assertIsNotNone(runner._validate_paths([str(src), str(nested)], str(dest)))

        args = dm.parse_cli_args(["-psn_0_12345", "--dry-run", "--mode", "copy"])
        self.assertTrue(args.dry_run)
        self.assertEqual(args.mode, "copy")

        csv_out = self.root / "dry_plan.csv"
        self._save_preset(runner, "dry", [src], dest, op_mode="move")
        rc = runner.run(preset_name="dry", dry_run=True, export_csv_path=str(csv_out))
        self.assertEqual(rc, 0)
        # Dry-run leaves Source untouched and writes the settings/skip/log sections to CSV.
        self.assertTrue((src / "a.txt").is_file())
        self.assertFalse((dest / "a.txt").exists())
        with csv_out.open(encoding="utf-8") as f:
            rows = list(csv.reader(f))
        flat = [cell for row in rows for cell in row]
        self.assertIn("[APPLIED SETTINGS & SUMMARY]", flat)
        self.assertIn("[SKIPPED & GUARDED ITEMS]", flat)
        self.assertIn("[ACTIVITY & VERIFICATION LOG]", flat)


if __name__ == "__main__":
    unittest.main(verbosity=2)