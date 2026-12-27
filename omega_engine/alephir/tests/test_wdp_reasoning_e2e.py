"""EPIC000 A3 — end-to-end WDP reasoning replay controls.

Fast controls (no Lean/Rust needed):
* follow-up (b): a truncated export-receipt line in mixed stderr must
  fail explicitly in ``parse_export_receipts``; plain noise is skipped;
* follow-up (a): ``corpus.ingest`` enforces the receipt's
  ``proof_body_policy`` against the theorem bodies actually carried;
* the entrypoint's index verification requires every ``REQUIRED_EDGES``
  entry, exactly one declaration per theorem, and the receipt's
  compiler — exercised against a stub ``aleph-ir`` executable.

Slow control (skipped when the Lean toolchain or the built Rust binary
is unavailable): the full single-command replay, including the
broken-dependency negative control.
"""
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from aleph_ir.domain import ir
from aleph_ir.domain.export_receipt import SCHEMA, parse_export_receipts
from aleph_ir.entrypoints import wdp_reasoning as wdp
from aleph_ir.infrastructure import corpus
from aleph_ir.infrastructure import index_schema as _ixs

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


STUB = """#!/usr/bin/env python3
import json, sys
args = sys.argv[1:]
name = args[args.index("--name") + 1] if "--name" in args else ""
DROP = "__DROP__"
if args[0] == "query":
    payload = [{"name": name, "checked_toolchain": "4.35.0"}]
else:
    edges = {
      "AlephIR.WdpReasoning.derivable_iff":
        ["WitnessedDifference.WitnessedReasoning.Derivable", "WitnessedReasoning.Derivable"],
      "AlephIR.WdpReasoning.proof_sound":
        ["WitnessedDifference.WitnessedReasoning.Derivable", "WitnessedReasoning.Executable.checkProof",
         "WitnessedDifference.ExecutableReasoning.checkProof_sound"],
      "AlephIR.WdpReasoning.countermodel_sound":
        ["WitnessedDifference.WitnessedReasoning.Derivable", "WitnessedReasoning.Executable.checkCountermodel",
         "WitnessedDifference.ExecutableReasoning.checkCountermodel_sound"],
      "AlephIR.WdpReasoning.proof_agrees":
        ["WitnessedDifference.ExecutableReasoning.checkProof", "WitnessedReasoning.Executable.checkProof"],
      "AlephIR.WdpReasoning.countermodel_agrees":
        ["WitnessedDifference.ExecutableReasoning.checkCountermodel", "WitnessedReasoning.Executable.checkCountermodel"],
    }[name]
    nodes = ["decl:p@4.35.0::M::" + e + "#1" for e in edges if e != DROP]
    payload = {"index_coverage_complete": True, "nodes": nodes}
print(json.dumps({"outcome": "accepted", "payload": payload}))
"""


class TestVerifyIndex(unittest.TestCase):
    """The verification half of the entrypoint, against a stub binary."""

    def make_stub(self, drop=""):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        stub = Path(tmp.name) / "aleph-ir"
        stub.write_text(STUB.replace("__DROP__", drop))
        stub.chmod(0o755)
        return stub

    def test_all_required_edges_present_passes(self):
        retrieved = wdp.verify_index(self.make_stub(), Path("unused.sqlite"),
                                     "4.35.0")
        self.assertEqual(set(retrieved), set(wdp.REQUIRED_EDGES))
        for theorem in ("AlephIR.WdpReasoning.proof_agrees",
                        "AlephIR.WdpReasoning.countermodel_agrees"):
            self.assertEqual(len(retrieved[theorem]), 2)

    def test_missing_edge_fails(self):
        stub = self.make_stub(drop="WitnessedReasoning.Executable.checkProof")
        with self.assertRaises(wdp.PipelineError):
            wdp.verify_index(stub, Path("unused.sqlite"), "4.35.0")

    def test_dep_names_parse_node_strings(self):
        self.assertEqual(
            wdp._dep_names(["decl:p@4.35.0::Mod::Some.Name#7"]),
            {"Some.Name"})


def _e2e_available():
    try:
        bindir = wdp.lean_bindir()
    except wdp.PipelineError:
        return False
    if not (bindir / "lake").exists():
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
