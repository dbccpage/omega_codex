"""MUSE-IR-003 slice B: inventory deletion reconciliation and bounded
rescan stale exposure.

P1 deleted sources: a complete discovery scan reconciles the snapshot
against previously active records; absent paths become missing/stale
without needing explicit ``expected``.
P1 bounded rescan: immediate invalidation is unbounded (every record
whose resume key mismatches the current environment is marked stale in
the stored record at once); ``batch`` bounds only reprocessing.

Discovery semantics pinned here: ``scan`` always walks the whole root
(batch never limits discovery), so every returning scan has a complete
snapshot for that root and may reconcile deletions.  A scan that cannot
complete discovery (missing root, walk/read error) raises and leaves
stored records untouched rather than falsely deleting unscanned paths.
The inventory DB is scoped to one root (``root_id``); absent records
from a different root are out of scope, not deleted.

Run:  python3 -m unittest tests.test_ir003_inventory -v
"""
import hashlib
import json
import os
import sqlite3
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from aleph_ir.infrastructure.inventory_store import Inventory  # noqa: E402

PATHS = ("A.lean", "C.lean", "Sub/B.lean")


class InventoryCase(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = os.path.join(self.tmp.name, "root")
        os.makedirs(os.path.join(self.root, "Sub"))
        for rel, txt in [("A.lean", "import Sub.B\ndef a := 1\n"),
                         ("Sub/B.lean", "def b := 2\n"),
                         ("C.lean", "import A\ndef c := 3\n")]:
            self.write(rel, txt)
        self.db = os.path.join(self.tmp.name, "inv.db")
        self.kw = dict(repo_revision="r1", package="aleph",
                       pinned_toolchain="4.35.0",
                       checked_toolchain="4.35.0")
        self.inv = Inventory(self.db)
        self.addCleanup(self.inv.close)

    def write(self, rel, txt):
        with open(os.path.join(self.root, rel), "w") as fh:
            fh.write(txt)

    def delete(self, rel):
        os.remove(os.path.join(self.root, rel))

    def mark_all_ok(self):
        for rel in PATHS:
            self.inv.mark(rel, compile_status="ok",
                          extraction_status="ok")

    def assert_not_current(self, rel):
        rec = self.inv.get(rel)
        self.assertNotEqual(rec.classification, "ok", rel)
        self.assertTrue(rec.stale, rel)
        self.assertNotEqual(rec.compile_status, "ok", rel)
        self.assertNotEqual(rec.extraction_status, "ok", rel)
        return rec


class TestDeletedSourceReconciliation(InventoryCase):
    def test_deleted_becomes_missing_stale_without_expected(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        before = self.inv.get("C.lean")
        self.delete("C.lean")
        s = self.inv.scan(self.root, **self.kw)  # no expected=
        self.assertTrue(s["discovery_complete"])
        self.assertEqual((s["missing"], s["deleted"]), (1, 1))
        self.assertEqual(s["invalidated"], 1)
        rec = self.assert_not_current("C.lean")
        self.assertEqual(rec.classification, "missing")
        self.assertIn("deleted", rec.stale_reason)
        self.assertEqual(rec.compile_status, "not_attempted")
        self.assertEqual(rec.extraction_status, "not_attempted")
        # Identity of the vanished source is retained for the index layer
        # to invalidate derived evidence by module/digest.
        self.assertEqual((rec.module, rec.sha256),
                         (before.module, before.sha256))
        self.assertEqual(self.inv.counts(), {"ok": 2, "missing": 1})
        # Idempotent: still missing, no new deletion/invalidation.
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (0, 2))
        self.assertEqual((s["missing"], s["deleted"], s["invalidated"]),
                         (1, 0, 0))
        self.assertEqual(self.inv.get("C.lean").classification, "missing")

    def test_deleted_reconciled_at_batch_zero_importers_stale(self):
        # Batch bounds reprocessing only: deletion reconciliation and
        # closure invalidation of importers happen even at batch=0.
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        self.delete("Sub/B.lean")
        s = self.inv.scan(self.root, batch=0, **self.kw)
        self.assertEqual(s["processed"], 0)
        self.assertEqual((s["missing"], s["deleted"]), (1, 1))
        self.assertEqual(s["remaining_estimate"], 2)
        self.assertEqual(self.inv.get("Sub/B.lean").classification,
                         "missing")
        for rel in ("A.lean", "C.lean"):  # closure digest changed
            rec = self.assert_not_current(rel)
            self.assertEqual(rec.classification, "unscanned", rel)
        self.assertEqual(self.inv.counts(),
                         {"missing": 1, "unscanned": 2})
        # Subsequent bounded scans converge; B stays missing.
        s = self.inv.scan(self.root, batch=1, **self.kw)
        self.assertEqual((s["processed"], s["remaining_estimate"]), (1, 1))
        s = self.inv.scan(self.root, batch=1, **self.kw)
        self.assertEqual((s["processed"], s["remaining_estimate"]), (1, 0))
        self.assertEqual(self.inv.counts(), {"missing": 1, "ok": 2})
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (0, 2))

    def test_reappeared_source_stale_until_reprocessed(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        self.delete("C.lean")
        self.inv.scan(self.root, **self.kw)
        self.write("C.lean", "import A\ndef c := 3\n")  # identical bytes
        s = self.inv.scan(self.root, batch=0, **self.kw)
        self.assertEqual(s["processed"], 0)
        rec = self.assert_not_current("C.lean")
        self.assertEqual(rec.classification, "unscanned")  # exists again
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual(s["processed"], 1)
        rec = self.inv.get("C.lean")
        self.assertEqual(rec.classification, "ok")
        self.assertFalse(rec.stale)
        self.assertEqual(rec.compile_status, "not_attempted")

    def test_expected_missing_still_works_not_double_counted(self):
        s = self.inv.scan(self.root, expected=["Nope.lean", "Nope.lean",
                                               "A.lean"], **self.kw)
        self.assertEqual(s["missing"], 1)
        rec = self.assert_not_current("Nope.lean")
        self.assertEqual(rec.classification, "missing")
        s = self.inv.scan(self.root, expected=["Nope.lean"], **self.kw)
        self.assertEqual((s["missing"], s["deleted"]), (1, 0))
        # Retained as missing evidence even when no longer expected.
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual(s["missing"], 1)
        self.assertEqual(self.inv.get("Nope.lean").classification,
                         "missing")

    def test_incomplete_discovery_raises_and_deletes_nothing(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        with self.assertRaises(FileNotFoundError):
            self.inv.scan(os.path.join(self.tmp.name, "no-such-root"),
                          **self.kw)
        with self.assertRaises(NotADirectoryError):
            self.inv.scan(os.path.join(self.root, "A.lean"), **self.kw)
        with mock.patch.object(Inventory, "_walk",
                               side_effect=OSError("walk failed")):
            with self.assertRaises(OSError):
                self.inv.scan(self.root, **self.kw)
        for rel in PATHS:  # untouched: no false deletion/invalidation
            rec = self.inv.get(rel)
            self.assertEqual(rec.classification, "ok", rel)
            self.assertFalse(rec.stale, rel)
            self.assertEqual(rec.compile_status, "ok", rel)

    def test_walk_yields_then_raises_deletes_nothing(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()

        def walk(_self, root):
            yield PATHS[0]
            raise OSError("interrupted after one file")

        with mock.patch.object(Inventory, "_walk", walk):
            with self.assertRaises(OSError):
                self.inv.scan(self.root, **self.kw)
        for rel in PATHS:
            rec = self.inv.get(rel)
            self.assertEqual(rec.classification, "ok", rel)
            self.assertFalse(rec.stale, rel)
            self.assertEqual(rec.compile_status, "ok", rel)

    def test_different_root_absent_records_out_of_scope(self):
        # DB is scoped to one root_id: scanning another root must not
        # reconcile (delete) the first root's absent records.  The
        # index layer distinguishes them by root_id.
        s1 = self.inv.scan(self.root, **self.kw)
        other = os.path.join(self.tmp.name, "other")
        os.makedirs(other)
        with open(os.path.join(other, "A.lean"), "w") as fh:
            fh.write("import Sub.B\ndef a := 1\n")
        s2 = self.inv.scan(other, **self.kw)
        self.assertNotEqual(s1["root_id"], s2["root_id"])
        self.assertEqual((s2["missing"], s2["deleted"]), (0, 0))
        rec_b = self.inv.get("Sub/B.lean")
        self.assertEqual(rec_b.classification, "ok")
        self.assertEqual(rec_b.root_id, s1["root_id"])
        self.assertEqual(self.inv.get("A.lean").root_id, s2["root_id"])


class TestBoundedRescanStaleExposure(InventoryCase):
    def test_toolchain_change_batch1_all_stale_then_converges(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        new_kw = {**self.kw, "pinned_toolchain": "4.36.0",
                  "checked_toolchain": "4.36.0"}
        s = self.inv.scan(self.root, batch=1, **new_kw)
        self.assertEqual(s["processed"], 1)          # exactly <= batch
        self.assertEqual(s["invalidated"], 3)        # all, immediately
        self.assertEqual(s["remaining_estimate"], 2)
        self.assertEqual(s["stale_pending"], 2)
        current = [rel for rel in PATHS
                   if self.inv.get(rel).classification == "ok"]
        self.assertEqual(len(current), 1)
        self.assertFalse(self.inv.get(current[0]).stale)
        # Reprocessed record's derived statuses were reset, not carried.
        self.assertEqual(self.inv.get(current[0]).compile_status,
                         "not_attempted")
        for rel in PATHS:
            if rel not in current:
                rec = self.assert_not_current(rel)
                self.assertEqual(rec.classification, "unscanned", rel)
                self.assertIn("toolchain", rec.stale_reason, rel)
        self.assertEqual(self.inv.counts(), {"ok": 1, "unscanned": 2})
        # Convergence: one reprocessed per scan, no re-invalidation.
        s = self.inv.scan(self.root, batch=1, **new_kw)
        self.assertEqual((s["processed"], s["invalidated"],
                          s["remaining_estimate"]), (1, 0, 1))
        s = self.inv.scan(self.root, batch=1, **new_kw)
        self.assertEqual((s["processed"], s["invalidated"],
                          s["remaining_estimate"]), (1, 0, 0))
        for rel in PATHS:
            rec = self.inv.get(rel)
            self.assertEqual(rec.classification, "ok", rel)
            self.assertFalse(rec.stale, rel)
            self.assertEqual(rec.checked_toolchain, "4.36.0", rel)
        s = self.inv.scan(self.root, **new_kw)
        self.assertEqual((s["processed"], s["skipped"]), (0, 3))

    def test_every_resume_key_component_invalidates_at_batch0(self):
        cases = [
            ("revision", {**self.kw, "repo_revision": "r2"}, None, PATHS),
            ("package", {**self.kw, "package": "other"}, None, PATHS),
            ("pinned mismatch",
             {**self.kw, "pinned_toolchain": "4.33.0"}, None, PATHS),
            ("dependency source", self.kw,
             ("Sub/B.lean", "def b := 2\n-- change\n"), PATHS),
            ("own source", self.kw,
             ("C.lean", "import A\ndef c := 3\n-- change\n"),
             ("C.lean",)),
        ]
        for name, kw, rewrite, affected in cases:
            with self.subTest(case=name):
                self.setUp()
                try:
                    self.inv.scan(self.root, **self.kw)
                    self.mark_all_ok()
                    if rewrite:
                        self.write(*rewrite)
                    s = self.inv.scan(self.root, batch=0, **kw)
                    self.assertEqual(s["processed"], 0)
                    self.assertEqual(s["invalidated"], len(affected))
                    self.assertEqual(s["remaining_estimate"],
                                     len(affected))
                    for rel in PATHS:
                        if rel in affected:
                            rec = self.assert_not_current(rel)
                            self.assertEqual(rec.classification,
                                             "unscanned", rel)
                        else:
                            rec = self.inv.get(rel)
                            self.assertEqual(rec.classification, "ok", rel)
                            self.assertFalse(rec.stale, rel)
                            self.assertEqual(rec.compile_status, "ok", rel)
                finally:
                    self.inv.close()
                    self.tmp.cleanup()

    def test_new_files_beyond_batch_unscanned_stale_placeholders(self):
        s = self.inv.scan(self.root, batch=1, **self.kw)
        self.assertEqual((s["processed"], s["remaining_estimate"]), (1, 2))
        self.assertEqual(self.inv.counts(), {"ok": 1, "unscanned": 2})
        for rel in ("C.lean", "Sub/B.lean"):
            rec = self.assert_not_current(rel)
            self.assertEqual(rec.classification, "unscanned", rel)
            self.assertIn("unprocessed", rec.stale_reason, rel)
        # A pending placeholder whose file vanishes reconciles to
        # missing without consuming batch.
        self.delete("C.lean")
        s = self.inv.scan(self.root, batch=0, **self.kw)
        self.assertEqual(s["processed"], 0)
        self.assertEqual(self.inv.get("C.lean").classification, "missing")
        self.assertEqual(self.inv.get("Sub/B.lean").classification,
                         "unscanned")
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual(s["processed"], 1)
        self.assertEqual(self.inv.counts(), {"missing": 1, "ok": 2})

    def test_environment_revert_does_not_silently_restore_ok(self):
        self.inv.scan(self.root, **self.kw)
        self.mark_all_ok()
        s = self.inv.scan(self.root, batch=0,
                          **{**self.kw, "repo_revision": "r2"})
        self.assertEqual(s["invalidated"], 3)
        # Reverting the environment before reprocessing must not
        # resurrect ok/compile-ok: derived evidence was invalidated.
        s = self.inv.scan(self.root, batch=0, **self.kw)
        self.assertEqual((s["processed"], s["skipped"]), (0, 0))
        for rel in PATHS:
            self.assert_not_current(rel)
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual(s["processed"], 3)
        for rel in PATHS:
            self.assertFalse(self.inv.get(rel).stale, rel)

    def test_mark_ok_refused_for_stale_and_missing(self):
        self.inv.scan(self.root, **self.kw)
        self.delete("C.lean")
        self.inv.scan(self.root, batch=0,
                      **{**self.kw, "repo_revision": "r2"})
        stale_rel = "A.lean"   # unscanned/stale pending reprocess
        with self.assertRaises(ValueError):
            self.inv.mark(stale_rel, compile_status="ok")
        with self.assertRaises(ValueError):
            self.inv.mark("C.lean", extraction_status="ok")  # missing
        self.assertEqual(self.inv.get(stale_rel).compile_status,
                         "not_attempted")
        # Recording a failure remains possible.
        self.inv.mark(stale_rel, compile_status="failed")
        self.assertEqual(self.inv.get(stale_rel).compile_status, "failed")

    def test_negative_batch_rejected(self):
        with self.assertRaises(ValueError):
            self.inv.scan(self.root, batch=-1, **self.kw)
        with self.assertRaises(ValueError):
            self.inv.scan(self.root, batch=1.5, **self.kw)

    def test_periodic_commits_beyond_500_records(self):
        # Exercises the commit-every-500 paths in the invalidation
        # sweep, deletion reconciliation, and reprocessing passes.
        root = os.path.join(self.tmp.name, "big")
        os.makedirs(root)
        names = [f"F{i:04d}.lean" for i in range(600)]
        for name in names:
            with open(os.path.join(root, name), "w") as fh:
                fh.write("def x := 1\n")
        inv = Inventory(os.path.join(self.tmp.name, "big.db"))
        self.addCleanup(inv.close)
        s = inv.scan(root, **self.kw)
        self.assertEqual((s["processed"], s["stale_pending"]), (600, 0))
        s = inv.scan(root, batch=1,
                     **{**self.kw, "checked_toolchain": "4.36.0",
                        "pinned_toolchain": "4.36.0"})
        self.assertEqual((s["processed"], s["invalidated"],
                          s["stale_pending"]), (1, 600, 599))
        self.assertEqual(inv.counts(), {"ok": 1, "unscanned": 599})
        for name in names:
            os.remove(os.path.join(root, name))
        s = inv.scan(root, batch=0,
                     **{**self.kw, "checked_toolchain": "4.36.0",
                        "pinned_toolchain": "4.36.0"})
        self.assertEqual((s["missing"], s["deleted"]), (600, 600))
        self.assertEqual(inv.counts(), {"missing": 600})


class TestLegacyRecords(InventoryCase):
    def test_legacy_schema_and_record_json_reconciled(self):
        # Pre-IR003 DB: 5-column table, record JSON without
        # stale/stale_reason/root_id.  Ghost.lean was ok; it is absent
        # from the complete snapshot and must become missing/stale.
        self.inv.close()
        os.remove(self.db)
        conn = sqlite3.connect(self.db)
        conn.execute("""CREATE TABLE inventory_state(
            path TEXT PRIMARY KEY, sha256 TEXT, classification TEXT,
            record_json TEXT, updated REAL)""")
        ghost = dict(path="Ghost.lean", repo_revision="r1",
                     git_blob="", sha256="ab" * 32, package="aleph",
                     module="Ghost", pinned_toolchain="4.35.0",
                     checked_toolchain="4.35.0", imports=[],
                     import_closure_digest=hashlib.sha256(b"").hexdigest(),
                     compile_status="ok", extraction_status="ok",
                     classification="ok", size=10)
        conn.execute("INSERT INTO inventory_state VALUES(?,?,?,?,?)",
                     ("Ghost.lean", ghost["sha256"], "ok",
                      json.dumps(ghost), 0.0))
        conn.commit()
        conn.close()
        self.inv = Inventory(self.db)
        self.addCleanup(self.inv.close)
        s = self.inv.scan(self.root, **self.kw)
        self.assertEqual((s["missing"], s["deleted"]), (1, 1))
        rec = self.assert_not_current("Ghost.lean")
        self.assertEqual(rec.classification, "missing")
        self.assertEqual(rec.module, "Ghost")
        # Stale is also a queryable column, not only JSON.
        row = self.inv.conn.execute(
            "SELECT classification, stale FROM inventory_state "
            "WHERE path='Ghost.lean'").fetchone()
        self.assertEqual(row, ("missing", 1))


if __name__ == "__main__":
    unittest.main()
