"""Production refusals, round-trip, and paged recall. AuthorityEffect: None."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from aleph_ir.entrypoints.ball import ProductionInputError, demo_workload, run_ball
from aleph_ir.infrastructure.production_archive import is_demo_record, pack_records, pages_cover_exhaustive, receipt_problem, unpack_records, verify_archive

ROOT = Path(__file__).resolve().parents[1]


def _const(name):
    return ["c", [None, name], []]


def _app(head, arg):
    return ["@", head, arg]


def _row(name, body, module="Aleph.«0.0.0.0.0.Mark»"):
    shared = ["pi", 0, _const("X"), _const("X")]
    return {
        "schema_version": 1,
        "module": module,
        "source_file": "Aleph/0.0.0.0.0.Mark.lean",
        "name": name,
        "kind": "def",
        "level_params": [],
        "type_tree": shared,
        "body_tree": body,
        "type_binders": [],
        "body_binders": [],
        "deps_type": ["X"],
        "deps_body": [],
        "extra": {},
    }


class ProductionTests(unittest.TestCase):
    def test_missing_input_exits_2(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = subprocess.run(
                [sys.executable, "-m", "aleph_ir.entrypoints.ball", "run", "--out", tmp],
                cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        self.assertIn("missing-real-input", proc.stdout)

    def test_demo_and_empty_jsonl_are_refused(self):
        demo = demo_workload()["records"][0]
        self.assertTrue(is_demo_record({
            "source_file": demo["file"], "name": demo["name"], "module": demo["module"],
        }))
        with tempfile.TemporaryDirectory() as tmp:
            empty = Path(tmp) / "empty.jsonl"
            empty.write_text("", encoding="utf-8")
            demo_path = Path(tmp) / "demo.jsonl"
            demo_path.write_text(json.dumps({
                "name": "Aleph.left", "module": "Aleph.F",
                "source_file": "demo/Aleph/F.lean", "kind": "def",
                "type_tree": ["c", [None, "X"], []],
            }) + "\n", encoding="utf-8")
            out = Path(tmp) / "out"
            empty_run = subprocess.run(
                [sys.executable, "-m", "aleph_ir.entrypoints.ball", "run", "--out", str(out),
                 "--jsonl", str(empty)],
                cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(empty_run.returncode, 2, empty_run.stdout)
            self.assertIn("empty-export", empty_run.stdout)
            demo_run = subprocess.run(
                [sys.executable, "-m", "aleph_ir.entrypoints.ball", "run", "--out", str(out),
                 "--jsonl", str(demo_path)],
                cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(demo_run.returncode, 2, demo_run.stdout)
            self.assertIn("demo-receipt", demo_run.stdout)

    def test_digest_only_is_refused(self):
        proc = subprocess.run(
            [sys.executable, "-m", "aleph_ir.entrypoints.ball", "verify", "--digest-only",
             "--archive", "x", "--reference", "y"],
            cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 2)
        self.assertIn("digest-only", proc.stdout)

    def test_round_trip_and_tamper(self):
        rows = [
            _row("Aleph.Mark.token", _const("Unit.unit")),
            _row("Aleph.one", _app(_const("f"), _const("Unit.unit"))),
            _row("Aleph.two", _app(_const("g"), _const("Unit.unit"))),
        ]
        archive, account, _packed = pack_records(rows)
        self.assertEqual(unpack_records(archive), [
            {key: row[key] for key in row} for row in rows])
        self.assertIn(account["encoding"], {"dag", "dag-strings", "literal"})
        self.assertGreater(account["dictionary_bytes"] + account["raw_bytes"], 0)
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / "ball.json"
            reference = Path(tmp) / "reference.jsonl"
            archive_path.write_text(json.dumps(archive), encoding="utf-8")
            reference.write_text("".join(json.dumps(row) + "\n" for row in rows),
                                 encoding="utf-8")
            self.assertTrue(verify_archive(archive_path, reference)["ok"])
            archive["dictionary"] = [{"#": 99}]
            archive_path.write_text(json.dumps(archive), encoding="utf-8")
            refused = verify_archive(archive_path, reference)
            self.assertFalse(refused["ok"])
            self.assertTrue(set(refused["reasons"]) & {
                "corrupt-archive", "missing-dictionary-entry", "record-mismatch",
            })

    def test_pages_match_exhaustive_bucket(self):
        rows = [
            _row(f"Aleph.f{index}", _app(_const("f"), _const(str(index))))
            for index in range(4)
        ]
        report = pages_cover_exhaustive(rows, mode="all")
        self.assertTrue(report["ok"], report)
        self.assertGreaterEqual(report["exhaustive_pairs"], 1)
        self.assertEqual(report["exhaustive_pairs"], report["paged_pairs"])
        self.assertFalse(report["incomplete_recall"])

    def test_wrong_toolchain_receipt_is_refused(self):
        self.assertEqual(receipt_problem({
            "compiler_identity": "4.35.0",
            "truncation": False,
            "process_outcome": "emitted",
            "records_emitted": 1,
        }), "wrong-toolchain")
        self.assertEqual(receipt_problem({
            "compiler_identity": "4.33.0",
            "truncation": True,
            "process_outcome": "emitted",
            "records_emitted": 1,
        }), "truncated-export")

    def test_fixture_runner_still_needs_an_explicit_workload(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ProductionInputError):
                run_ball(tmp)


if __name__ == "__main__":
    unittest.main()
