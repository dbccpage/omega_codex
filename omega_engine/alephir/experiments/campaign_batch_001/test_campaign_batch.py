"""Failure classification, dependency closure and candidate accounting.

AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import sys
import tempfile
import time
import unittest
from pathlib import Path

import build_batch
import select_batch


class TestClassification(unittest.TestCase):
    def test_oom_needs_a_kernel_kill(self) -> None:
        error = "error: A/B.lean:1:0: unknown module prefix 'X'"
        self.assertEqual(build_batch.classify(1, error, 0), "COMPILE_ERROR")
        self.assertEqual(build_batch.classify(1, "error: Lean exited with code 137", 0), "UNKNOWN")
        self.assertEqual(build_batch.classify(1, "error: build failed", 1), "OVER_2GB")
        self.assertEqual(build_batch.classify(None, "", 0), "TIMEOUT")
        self.assertEqual(build_batch.classify(0, "", 0), "BUILT")

    def test_dependents_are_blocked_not_built(self) -> None:
        files = [{"module": "B", "imports": ["A", "Init"]}, {"module": "A", "imports": []}]
        tried = []

        def run_one(module):
            tried.append(module)
            return 1, "", 1, 0

        results = build_batch.build_modules(files, run_one)
        self.assertEqual(tried, ["A"])
        self.assertEqual(results["B"]["status"], "BLOCKED_DEPENDENCY")


class TestTimeout(unittest.TestCase):
    def test_timeout_kills_grandchildren(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            marker = Path(td) / "survived"
            child = f"import time, pathlib; time.sleep(3); pathlib.Path({str(marker)!r}).touch()"
            parent = f"import subprocess, sys, time; subprocess.Popen([sys.executable, '-c', {child!r}]); time.sleep(30)"
            code, _ = build_batch.run_group([sys.executable, "-c", parent], 1)
            self.assertIsNone(code)
            time.sleep(3.5)
            self.assertFalse(marker.exists())


class TestClosure(unittest.TestCase):
    def setUp(self) -> None:
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)

    def tearDown(self) -> None:
        self.td.cleanup()

    def record(self, path, imports=(), body=None):
        data = (body or path).encode()
        (self.root / path).write_bytes(data)
        return {"path": path, "collection": "Aleph", "imports": list(imports),
                "sha256": hashlib.sha256(data).hexdigest()}

    def test_seed_with_a_bad_dependency_is_rejected(self) -> None:
        gone = self.record("G.lean")
        (self.root / "G.lean").unlink()
        mods = {"S1": [self.record("S1.lean", ["G"])], "G": [gone],
                "S2": [self.record("S2.lean", ["D"])],
                "D": [self.record("D1.lean", body="x"), self.record("D2.lean", body="y")],
                "S3": [self.record("S3.lean", ["Nope"])],
                "S4": [self.record("S4.lean", ["Init"])]}
        manifest = select_batch.select("t", mods, select_batch.resolver(mods, self.root), set())
        self.assertEqual([f["module"] for f in manifest["files"]], ["S4"])
        reasons = {k: v.split(":")[0] for k, v in manifest["rejected_seeds"].items()}
        self.assertEqual(reasons, {"D": "ambiguous-module", "G": "stale-inventory",
                                   "S1": "stale-inventory", "S2": "ambiguous-module",
                                   "S3": "missing-module"})
        again = select_batch.select("u", mods, select_batch.resolver(mods, self.root), {"S4"})
        self.assertEqual(again["seed_count"], 0)


class TestAccounting(unittest.TestCase):
    def test_every_candidate_gets_an_outcome(self) -> None:
        candidates = [{"request_id": i, "left": "a", "right": "b"} for i in ("1", "2", "3")]
        rows = [{"request_id": "1", "class": "unresolved", "attempts": [{"status": "failed"}]},
                {"request_id": "2", "class": "unresolved", "invalid_candidate": True}]
        result = build_batch.verification(candidates, rows)
        self.assertEqual((result["status"], result["checked"]), ("incomplete", 1))
        self.assertEqual([o["class"] for o in result["outcomes"]], ["unresolved", "unresolved", "no-row"])


class TestFinishReplay(unittest.TestCase):
    def test_only_rows_without_a_generated_check_are_left(self) -> None:
        import finish_replay
        cands = [{"request_id": i} for i in "abcd"]
        rows = [{"request_id": "a", "attempts": [{"status": "proved"}]},
                {"request_id": "b", "attempts": []},
                {"request_id": "c", "attempts": [{"status": "not-generated"}]},
                {"request_id": "d", "invalid_candidate": True, "attempts": [{"status": "failed"}]}]
        self.assertEqual([c["request_id"] for c in finish_replay.unchecked(cands, rows)], ["b", "c", "d"])

    def test_refused_parent_preserves_archived_rows(self):
        import finish_replay
        import json

        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            audit = run / "audit"
            replay = audit / "replay"
            replay.mkdir(parents=True)
            evidence = []
            for path, value in [(audit / "audit.json", {"replay": {"status": "refused"}}),
                                (replay / "candidates.json", []), (replay / "rows.json", [])]:
                path.write_text(json.dumps(value))
                evidence.append({"file": path.name + ".gz", "sha256_uncompressed": build_batch.sha256(path)})
            parent = run / "batch_003_repair_receipt.json"
            parent.write_text(json.dumps({"batch_id": "003", "evidence": evidence}))
            before = parent.read_bytes()
            with self.assertRaises(SystemExit):
                finish_replay.main(["003", str(audit)])
            self.assertEqual(before, parent.read_bytes())
            self.assertEqual(list(replay.glob("finish*")), [])


if __name__ == "__main__":
    unittest.main()
