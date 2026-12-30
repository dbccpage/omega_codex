"""Regressions for exact replay inputs and resumable construction search."""
from pathlib import Path
import json
from contextlib import closing
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from aleph_ir.infrastructure import converge, engine_client, reconstruction
from aleph_ir.infrastructure import corpus_oleans as _cpo
from aleph_ir.infrastructure import corpus_shards as _cps


class TestReconstructionReview(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.db = self.root / "index.sqlite"
        self.source = self.root / "M.lean"
        self.olean = self.root / "M.olean"
        self.source.write_text("-- replay input\n")
        self.olean.write_bytes(b"fixture artifact")
        self.source_hash = _cpo._sha256_file(self.source)
        self.artifact = _cps._artifact_hash(self.olean)
        self.environment = "a" * 64
        self.policy = "b" * 64
        self.spec = {"source_root": str(self.root), "artifact_root": str(self.root),
                     "modules": ["M"], "package": "fixture"}
        self.build = {"environment_sha256": self.environment,
                      "modules": {"M": {"source_sha256": self.source_hash,
                                        "artifact_sha256": self.artifact}}}
        mock_env = patch.object(reconstruction, "_environment",
                                return_value=(self.environment, {"compiler": "fixture"}))
        mock_env.start()
        self.addCleanup(mock_env.stop)

    def ingest(self, names, *, source=None, policy=None):
        source, policy = source or self.source_hash, policy or self.policy
        data = "".join(json.dumps({
            "module": "M", "name": name, "kind": "theorem",
            "type_tree": ["c", [None, "True"], []], "body_tree": None,
            "deps_type": ["True"], "deps_body": [],
            "build_provenance": {"source_sha256": source, "environment_sha256": self.environment,
                                 "artifact_sha256": self.artifact, "export_policy_sha256": policy},
        }) + "\n" for name in names)
        response = engine_client.ingest(self.db, jsonl_bytes=data.encode(),
                                        compiler="fixture", package=self.spec["package"])
        self.assertEqual(response.outcome, "accepted")
        with closing(sqlite3.connect(self.db)) as db, db:
            _cps._ensure_export_receipts(db)
            db.execute("""INSERT INTO corpus_module_export_receipt VALUES (?,?,?,?,?,?,
                           'INGESTED',?) ON CONFLICT DO UPDATE SET receipt_json=excluded.receipt_json""",
                       (self.environment, self.spec["package"], "M", source, self.artifact, policy,
                        json.dumps({"export": {"accepted_records": len(names)}})))

    def test_replay_requires_exact_source_and_policy_membership(self):
        # Byte-identical artifacts can be catalogued against separate sources.
        self.ingest(["M.old"], source="c" * 64)
        self.ingest(["M.otherPolicy"], policy="d" * 64)
        self.ingest(["M.current"])
        self.ingest(["M.current"], policy="d" * 64)
        self.ingest(["M.otherPolicy", "M.current"], policy="d" * 64)
        result = reconstruction.reconstruct_shard(
            self.db, self.spec, self.build, self.root, policy_sha256=self.policy,
        )
        self.assertTrue(result["complete"])
        self.assertEqual(result["N"], 1)
        other = reconstruction.reconstruct_shard(
            self.db, self.spec, self.build, self.root, policy_sha256="d" * 64,
        )
        self.assertTrue(other["complete"])
        self.assertEqual(other["N"], 2)
        ambiguous = reconstruction.reconstruct_shard(self.db, self.spec, self.build, self.root)
        self.assertFalse(ambiguous["complete"])
        self.assertEqual(ambiguous["rejected_inputs"][0]["reason"], "ambiguous-export-policy")

    def test_missing_and_changed_replay_inputs_exit_nonzero(self):
        self.ingest(["M.current"])
        spec, build, out = (self.root / name for name in ("spec.json", "build.json", "out.json"))
        spec.write_text(json.dumps(self.spec))
        build.write_text(json.dumps(self.build))
        args = ["reconstruct", "--db", str(self.db), "--spec", str(spec),
                "--build", str(build), "--out", str(out)]
        self.olean.write_bytes(b"changed")
        self.assertEqual(converge.main(args), 1)
        result = json.loads(out.read_text())["reconstruction"]
        self.assertEqual(result["rejected_inputs"][0]["reason"], "artifact-digest-mismatch")
        self.source.unlink()
        self.assertEqual(converge.main(args), 1)
        result = json.loads(out.read_text())["reconstruction"]
        self.assertEqual(result["rejected_inputs"][0]["reason"], "source-missing")
        self.assertFalse(result["complete"])

    def test_missing_artifact_root_is_reported_when_it_is_on_lean_path(self):
        root = self.root / "missing-build"
        spec = dict(self.spec, artifact_root=str(root), lean_path=[str(root)],
                    lean_bin=__file__, toolchain="leanprover/lean4:v4.33.0", snapshot="fixture")
        with patch.object(_cps.subprocess, "check_output",
                          side_effect=["Lean (version 4.33.0, fixture)", str(self.root)]):
            environment, info = _cps._environment(spec)
        build = dict(self.build, environment_sha256=environment)
        with patch.object(reconstruction, "_environment", return_value=(environment, info)):
            result = reconstruction.reconstruct_shard(self.db, spec, build, self.root)
        self.assertFalse(result["complete"])
        self.assertEqual(result["rejected_inputs"], [
            {"module": "M", "status": "BLOCKED", "reason": "artifact-missing"},
        ])

    def test_persistent_failures_yield_budget_to_unattempted_declarations(self):
        self.ingest(["M.t1", "M.t2", "M.t3"])
        attempted = []

        def replay(_spec, _pair, jobs, _out):
            attempted.extend(job["original"]["name"] for job in jobs)
            return {}, "search_failure"

        with patch.object(reconstruction, "_candidate", return_value="definitional-equality"), \
                patch.object(reconstruction, "_replay", side_effect=replay):
            for _ in range(4):
                reconstruction.reconstruct_shard(
                    self.db, self.spec, self.build, self.root, limit_per_construction=1,
                )
            self.assertEqual(attempted, ["M.t1", "M.t2", "M.t3"])
            with closing(sqlite3.connect(self.db)) as db, db:
                db.execute("""UPDATE reconstruction_attempt
                    SET evidence_json=json_set(evidence_json,'$.attempt_evidence_sha256','earlier-evidence')
                    WHERE decl_id=(SELECT id FROM declaration WHERE name='M.t1')""")
            reconstruction.reconstruct_shard(
                self.db, self.spec, self.build, self.root, limit_per_construction=1,
            )
            self.assertEqual(attempted, ["M.t1", "M.t2", "M.t3", "M.t1"])
