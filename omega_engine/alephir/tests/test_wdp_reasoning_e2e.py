"""EPIC000 A3 — end-to-end WDP reasoning replay controls.

Fast controls (no Lean/Rust needed):
* follow-up (b): a truncated export-receipt line in mixed stderr must
  fail explicitly in ``parse_export_receipts``; plain noise is skipped;
* follow-up (a): ``corpus.ingest`` enforces the receipt's
  ``proof_body_policy`` against the theorem bodies actually carried;
* the entrypoint's index verification requires every ``REQUIRED_EDGES``
  entry, exactly one declaration per theorem, and the receipt's
  compiler — exercised against a stub engine.

Slow control (skipped when the Lean toolchain or the built Rust binary
is unavailable): the full single-command replay, including the
broken-dependency negative control.
"""
import hashlib
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

from aleph_ir.infrastructure import executables
from aleph_ir.domain import ir
from aleph_ir.domain.export_receipt import SCHEMA, parse_export_receipts
from aleph_ir.entrypoints import wdp_reasoning as wdp
from aleph_ir.infrastructure import corpus
from aleph_ir.infrastructure import index_schema as _ixs
from tests.export_receipt_fixture import full_receipt

RECEIPT = dict(
    schema=SCHEMA, kind="export_receipt", requested_artifact="A.olean",
    artifact_digest=None, artifact_digest_alg="unavailable",
    compiler_identity="4.35.0", module_identity="A",
    module_identity_complete=True, records_emitted=1, records_omitted=0,
    records_omitted_known=True, filtering_policy="skip-internal-and-private",
    truncation=False, proof_body_policy="omitted",
    theorem_body_is_extracted_proof=False,
    omitted_theorem_body_is_extracted_proof=False, process_outcome="emitted")

TREE = ["c", [None, "N"], []]


def theorem(body):
    return ir.DeclRecord("A", "t", "theorem", type_tree=TREE,
                         body_tree=TREE if body else None,
                         source_file="A.olean")


class TestParseReceiptsTruncation(unittest.TestCase):
    """Follow-up (b): truncated receipt lines fail explicitly."""

    def test_noise_and_valid_receipts(self):
        stderr = "some lean warning\n\n" + json.dumps(RECEIPT) + "\n{not json}\n"
        parsed = parse_export_receipts(stderr)
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0]["schema"], SCHEMA)

    def test_truncated_receipt_line_raises(self):
        line = json.dumps(RECEIPT)[:40]
        with self.assertRaises(ValueError):
            parse_export_receipts("noise\n" + line + "\nmore noise")

    def test_truncated_non_receipt_json_line_is_noise(self):
        self.assertEqual(parse_export_receipts('{"kind":"other",'), [])


class TestProofBodyPolicyEnforcement(unittest.TestCase):
    """Follow-up (a): corpus.ingest enforces proof_body_policy."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.conn = _ixs.connect(":memory:")
        self.addCleanup(self.conn.close)
        _ixs.init_db(self.conn)

    def run_ingest(self, record, **over):
        receipt = dict(RECEIPT)
        receipt.update(over)
        shard = self.root / "A.jsonl"
        shard.write_text(json.dumps(record.to_json()))
        shard.with_suffix(".receipt").write_text(json.dumps(receipt))
        return corpus.ingest(self.conn, self.root, "P", "4.35.0")

    def test_omitted_policy_without_theorem_body_accepted(self):
        stats = self.run_ingest(theorem(body=False))
        self.assertEqual(stats["inserted"], 1)

    def test_omitted_policy_with_theorem_body_refused(self):
        with self.assertRaises(ValueError):
            self.run_ingest(theorem(body=True))

    def test_included_policy_with_theorem_body_accepted(self):
        stats = self.run_ingest(
            theorem(body=True), proof_body_policy="included",
            theorem_body_is_extracted_proof=True)
        self.assertEqual(stats["inserted"], 1)

    def test_included_policy_without_theorem_body_refused(self):
        with self.assertRaises(ValueError):
            self.run_ingest(theorem(body=False), proof_body_policy="included",
                            theorem_body_is_extracted_proof=True)

    def test_missing_policy_refused(self):
        receipt = dict(RECEIPT)
        del receipt["proof_body_policy"]
        shard = self.root / "A.jsonl"
        shard.write_text(json.dumps(theorem(body=False).to_json()))
        shard.with_suffix(".receipt").write_text(json.dumps(receipt))
        with self.assertRaises(ValueError):
            corpus.ingest(self.conn, self.root, "P", "4.35.0")

    def test_policy_flag_disagreement_refused(self):
        with self.assertRaises(ValueError):
            self.run_ingest(theorem(body=True), proof_body_policy="included",
                            theorem_body_is_extracted_proof=False)


class TestVerifyIndex(unittest.TestCase):
    def engine(self, _, args):
        name = args[args.index("--name") + 1]
        if args[0] == "query":
            return [{"name": name, "checked_toolchain": "4.35.0",
                     "kind": "theorem", "package": "fm-lean",
                     "module": "AlephIR.WdpReasoning"}]
        nodes = [f"decl:fm-lean@4.35.0::{wdp.OWNERS[n]}::{n}#1"
                 for n in wdp.REQUIRED_EDGES[name]]
        return {"index_coverage_complete": True, "nodes": nodes}

    def test_all_required_edges_present_passes(self):
        with patch.object(wdp, "engine", self.engine):
            result = wdp.verify_index(Path("unused"), Path("unused"), "4.35.0")
        self.assertEqual(result, {k: sorted(v) for k, v in wdp.REQUIRED_EDGES.items()})

    def test_bad_dependency_identities_fail(self):
        name = wdp.ALEPH_CHECK_PROOF
        good = f"decl:fm-lean@4.35.0::{wdp.OWNERS[name]}::{name}#7"
        for nodes in ([], [good, good[:-1] + "8"], [good.replace("4.35", "4.34")],
                      [good.replace(wdp.OWNERS[name], "Wrong")],
                      [good.replace("fm-lean", "other")], [good[:-1]]):
            with self.subTest(nodes=nodes), self.assertRaises(wdp.PipelineError):
                wdp._check_edges(nodes, {name}, "4.35.0")

    def test_receipt_bound_to_bytes_path_and_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "A.olean"
            path.write_bytes(b"hello")
            digest = hashlib.sha256(b"hello").hexdigest()  # independent of the exporter
            receipt = full_receipt(RECEIPT["module_identity"], path, compiler="4.35.0",
                                   **{k: v for k, v in RECEIPT.items()
                                      if k not in ("requested_artifact", "artifact_digest",
                                                   "artifact_digest_alg")})
            self.assertEqual(receipt["artifact_digest"], digest)
            wdp._check_artifact(receipt, path, "4.35.0")
            for change in ({"compiler_identity": "4.34.0"},
                           {"requested_artifact": "old.olean"},
                           {"records_emitted": True},
                           {"artifact_digest_alg": "fnv-1a-64"},
                           {"provenance": None},
                           {"record_schema": None}):
                with self.subTest(change=change), self.assertRaises(wdp.PipelineError):
                    wdp._check_artifact(receipt | change, path, "4.35.0")
            path.write_bytes(b"changed")
            with self.assertRaises(wdp.PipelineError):
                wdp._check_artifact(receipt, path, "4.35.0")


def _e2e_available():
    try:
        bindir = wdp.lean_bindir()
    except wdp.PipelineError:
        return False
    if not executables.tool_path(bindir, "lake").exists():
        return False
    try:
        wdp.aleph_ir_binary(wdp.repo_root())
    except wdp.PipelineError:
        return False
    return True


@unittest.skipUnless(_e2e_available(), "Lean toolchain or aleph-ir binary unavailable")
class TestEntrypointEndToEnd(unittest.TestCase):
    def test_single_command_replay_with_negative_control(self):
        alephir = wdp.repo_root() / "omega_engine" / "alephir"
        proc = subprocess.run(
            [sys.executable, "-m", "aleph_ir.entrypoints.wdp_reasoning",
             "--negative-control"],
            cwd=alephir, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, timeout=3600)
        self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-2000:])
        summary = json.loads(proc.stdout)
        self.assertTrue(summary["ok"])
        self.assertEqual(summary["receipts"], 5)
        self.assertEqual(summary["declarations_indexed"],
                         sum(e["exported"] for e in summary["per_module"].values()))
        for entry in summary["per_module"].values():
            self.assertEqual(entry["exported"], entry["inserted"])
        self.assertTrue(summary["negative_control"]["verification_failed_as_required"])
        self.assertEqual(set(summary["queries"]), set(wdp.REQUIRED_EDGES))


if __name__ == "__main__":
    unittest.main()
