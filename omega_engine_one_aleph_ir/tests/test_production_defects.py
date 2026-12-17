"""One adversarial regression per production defect. AuthorityEffect: None."""
import argparse
import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

from aleph_ir.index import connect
from aleph_ir.production import (
    ProductionRefusal,
    _finish_sharded,
    _hash_file,
    _ingest,
    _load_state,
    _save_state,
    _verify_manifest,
    budget_exhausted,
    checkpoint_resume_valid,
    classify_shards,
    digest_only_refusal,
    exceeds_pack_budget,
    manifest_inventory_problems,
    module_export_identity,
    package_ownership,
    pack_records,
    resume_reuse_decision,
    run_production,
    verification_report,
    verify_archive,
    verify_command,
)

ROOT = Path(__file__).resolve().parents[1]


def _const(name):
    return ["c", [None, name], []]


def _row(name, body, module="Aleph.«0.0.0.0.0.Mark»"):
    return {
        "schema_version": 1,
        "module": module,
        "source_file": "Aleph/0.0.0.0.0.Mark.lean",
        "name": name,
        "kind": "def",
        "level_params": [],
        "type_tree": ["pi", 0, _const("X"), _const("X")],
        "body_tree": body,
        "type_binders": [],
        "body_binders": [],
        "deps_type": ["X"],
        "deps_body": [],
        "extra": {},
    }


def _binding(**overrides):
    stored = {
        "status": "exported",
        "jsonl": "export/present.jsonl",
        "exporter": "omega_engine_one_aleph_ir/lean/ExportIR.lean",
        "exporter_digest": "exporter",
        "dependency_digest": "dependency",
        "environment_digest": "environment",
        "artifact_digest": "artifact",
    }
    stored.update(overrides)
    return stored


class ProductionDefectTests(unittest.TestCase):
    def test_runtime_budget_replaces_calendar_deadline(self):
        deadline = time.mktime((2026, 12, 15, 6, 0, 0, 0, 0, -1))
        self.assertFalse(budget_exhausted(deadline, deadline))
        self.assertFalse(budget_exhausted(deadline, deadline + 60))
        self.assertTrue(budget_exhausted(deadline, deadline + 1, budget_s=0))
        row = _row("Aleph.Mark.token", _const("Unit.unit"))
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "rows.jsonl"
            source.write_text(json.dumps(row) + "\n", encoding="utf-8")
            stopped = Path(tmp) / "stopped"
            code, payload = run_production(
                stopped, repo=None, roots=[], jsonl_paths=[str(source)],
                module_root=None, only=[], limit=None, resume=False,
                budget_s=0, started_at=deadline, now=deadline + 1)
            self.assertEqual(code, 1)
            self.assertEqual(payload["stopped"], "runtime-budget")
            self.assertNotIn("2026-12-15", json.dumps(payload))
            self.assertFalse((stopped / "archive" / "ball.json").exists())
            packed = Path(tmp) / "packed"
            code, payload = run_production(
                packed, repo=None, roots=[], jsonl_paths=[str(source)],
                module_root=None, only=[], limit=None, resume=False,
                started_at=deadline, now=deadline)
            self.assertEqual(code, 0, payload)
            self.assertIsNone(payload.get("stopped"))
            self.assertNotIn("2026-12-15", json.dumps(payload))
            self.assertFalse(payload["full_verification"])

    def test_resume_rejects_digest_mismatch(self):
        current = dict(exporter_digest="exporter", dependency_digest="dependency",
                       environment_digest="environment", artifact_digest="artifact")
        accepted = resume_reuse_decision(_binding(), **current)
        self.assertTrue(accepted["accept"])
        path_only = {
            "status": "exported",
            "jsonl": "export/present.jsonl",
            "exporter": "omega_engine_one_aleph_ir/lean/ExportIR.lean",
        }
        refused = resume_reuse_decision(path_only, **current)
        self.assertFalse(refused["accept"])
        self.assertTrue(refused["path_only"])
        for label in ("exporter", "dependency", "environment", "artifact"):
            stored = _binding(**{f"{label}_digest": "other"})
            decision = resume_reuse_decision(stored, **current)
            self.assertFalse(decision["accept"], label)
            self.assertIn(f"{label}-digest", decision["reasons"])

    def test_structured_names_keep_distinct_export_filenames(self):
        left = module_export_identity("A.«B.C»")
        right = module_export_identity("A.B.C")
        self.assertEqual(left["flat"], right["flat"])
        self.assertNotEqual(left["components"], right["components"])
        self.assertNotEqual(left["canon"], right["canon"])
        self.assertNotEqual(left["jsonl"], right["jsonl"])
        self.assertNotEqual(left["log"], right["log"])

    def test_digest_only_does_not_claim_full_verification(self):
        report = verification_report(
            byte_integrity=True, record_reconstruction=False, kernel_replay=False,
            mathematical_equivalence=False, independent_process=True,
            independent_implementation=False)
        self.assertTrue(report["digest_only"])
        self.assertFalse(report["record_reconstruction"])
        self.assertFalse(report["kernel_replay"])
        self.assertFalse(report["mathematical_equivalence"])
        self.assertFalse(report["full_verification"])
        code, payload = verify_command(argparse.Namespace(
            digest_only=True, archive="x", reference="y", out=None))
        self.assertEqual(code, 2)
        self.assertEqual(payload["reasons"], ["digest-only"])
        self.assertFalse(payload["ok"])
        self.assertFalse(payload["record_reconstruction"])
        self.assertFalse(payload["kernel_replay"])
        self.assertFalse(payload["mathematical_equivalence"])
        self.assertFalse(payload["full_verification"])
        self.assertEqual(payload, digest_only_refusal())

    def test_archive_metadata_is_validated(self):
        row = _row("Aleph.Mark.token", _const("Unit.unit"))
        archive, _account, _packed = pack_records([row])
        archive["schema"] = "other"
        archive["declaration_count"] = 0
        archive["toolchain"] = ""
        archive["authority_effect"] = "Aleph"
        with tempfile.TemporaryDirectory() as tmp:
            archive_path = Path(tmp) / "ball.json"
            reference = Path(tmp) / "reference.jsonl"
            archive_path.write_text(json.dumps(archive), encoding="utf-8")
            reference.write_text(json.dumps(row) + "\n", encoding="utf-8")
            refused = verify_archive(archive_path, reference)
        self.assertFalse(refused["ok"])
        self.assertTrue({"schema", "declared-count", "toolchain", "authority"}
                        <= set(refused["reasons"]))
        self.assertFalse(refused["full_verification"])
        self.assertFalse(refused["mathematical_equivalence"])

    def test_torn_checkpoint_is_not_resumed(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            path = out / "run_state.json"
            path.write_text('{"schema": "aleph_ir.ball.run/v1", "modules":',
                            encoding="utf-8")
            self.assertFalse(checkpoint_resume_valid(path))
            with self.assertRaises(ProductionRefusal) as caught:
                _load_state(out)
            self.assertEqual(caught.exception.code, "torn-checkpoint")
            _save_state(out, {"modules": {}, "order_exported": []})
            self.assertTrue(checkpoint_resume_valid(path))
            loaded = _load_state(out)
            self.assertEqual(loaded["checkpoint"], "complete")
            self.assertFalse(path.with_name(path.name + ".tmp").exists())

    def test_package_ownership_is_not_hard_coded_aleph(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            package = root / "Math"
            package.mkdir()
            (package / "lakefile.toml").write_text('name = "Mathlib"\n', encoding="utf-8")
            (package / "lean-toolchain").write_text(
                "leanprover/lean4:v4.34.1\n", encoding="utf-8")
            source = package / "A.lean"
            source.write_text("def a := 1\n", encoding="utf-8")
            owned = package_ownership(source, root)
            self.assertEqual(owned["package"], "Mathlib")
            self.assertEqual(owned["pinned_toolchain"], "leanprover/lean4:v4.34.1")
            self.assertNotEqual(owned["package"], "Aleph")
            row = _row("Math.a", _const("Unit.unit"), module="Math.A")
            db = root / "index.sqlite"
            _ingest(db, "Math.A", [row], {"sha256": "abc"}, "fp", "4.34.1",
                    package=owned["package"], pinned_toolchain=owned["pinned_toolchain"])
            conn = connect(str(db))
            stored = conn.execute(
                "SELECT package, pinned_toolchain FROM module_build").fetchone()
            conn.close()
            self.assertEqual(stored[0], "Mathlib")
            self.assertEqual(stored[1], "leanprover/lean4:v4.34.1")

    def test_explicit_jsonl_respects_pack_budget(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "rows.jsonl"
            source.write_bytes(b"not-a-record\n" * 20)
            self.assertTrue(exceeds_pack_budget([source.stat().st_size], 10))
            out = Path(tmp) / "out"
            with self.assertRaises(ProductionRefusal) as caught:
                run_production(
                    out, repo=None, roots=[], jsonl_paths=[str(source)],
                    module_root=None, only=[], limit=None, resume=False,
                    pack_byte_cap=10)
            self.assertEqual(caught.exception.code, "pack-budget")
            self.assertFalse((out / "archive" / "ball.json").exists())
            self.assertFalse((out / "reference.jsonl").exists())
            proc = subprocess.run(
                [sys.executable, "ballc.py", "run", "--out", str(out),
                 "--jsonl", str(source), "--pack-byte-cap", "10"],
                cwd=ROOT, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
            self.assertIn("pack-budget", proc.stdout)
            self.assertFalse((out / "archive" / "ball.json").exists())

    def test_missing_or_stale_shard_is_refused(self):
        problems = manifest_inventory_problems(
            [{"module": "A", "sha256": "old", "bytes": 1}],
            [{"module": "A", "sha256": "new", "bytes": 1},
             {"module": "B", "sha256": "x", "bytes": 2}])
        self.assertFalse(problems["ok"])
        self.assertEqual(problems["stale"], ["A"])
        self.assertEqual(problems["missing"], ["B"])
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            export = out / "export"
            export.mkdir()
            shard = export / "m.jsonl"
            shard.write_text("{}\n", encoding="utf-8")
            state = {
                "modules": {
                    "Gone": {"status": "exported", "jsonl": "export/gone.jsonl",
                             "declarations": 0, "theorem_bodies": 0},
                    "Stale": {"status": "exported", "jsonl": "export/m.jsonl",
                              "artifact_digest": "0" * 64,
                              "declarations": 0, "theorem_bodies": 0},
                },
                "order_exported": ["Gone", "Stale"],
            }
            classified = classify_shards(state, out)
            self.assertIn("Gone", classified["missing"])
            self.assertIn("Stale", classified["stale"])
            self.assertFalse(classified["ok"])
            code, payload = _finish_sharded(out, state, out, out, {}, "", False)
            self.assertEqual(code, 1)
            self.assertIn("manifest-incomplete", payload["reasons"])
            self.assertIn("Gone", payload["missing"])
            self.assertIn("Stale", payload["stale"])
            self.assertFalse((out / "archive" / "manifest.json").exists())

    def test_independent_process_is_not_independent_implementation(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            export = out / "export"
            export.mkdir()
            shard = export / "m.jsonl"
            shard.write_text("{\"name\": \"A\"}\n", encoding="utf-8")
            manifest = {
                "modules": [{
                    "module": "M",
                    "jsonl": "export/m.jsonl",
                    "sha256": _hash_file(shard),
                    "bytes": shard.stat().st_size,
                }],
            }
            path = out / "manifest.json"
            path.write_text(json.dumps(manifest), encoding="utf-8")
            verified = _verify_manifest(path, out)
        self.assertTrue(verified["byte_integrity"])
        self.assertTrue(verified["digest_only"])
        self.assertTrue(verified["independent_process"])
        self.assertFalse(verified["independent_implementation"])
        self.assertFalse(verified["record_reconstruction"])
        self.assertFalse(verified["kernel_replay"])
        self.assertFalse(verified["mathematical_equivalence"])
        self.assertFalse(verified["full_verification"])


if __name__ == "__main__":
    unittest.main()
