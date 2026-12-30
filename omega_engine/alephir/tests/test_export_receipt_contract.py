"""EPIC000 A2 — export-receipt contract controls.

Lean (fm/lean/AlephIR/ExportIR.lean, compiled as ``aleph-export-ir``) emits
receipts with schema ``aleph_ir.export_receipt/v2`` (ALEPHIR_REFACTOR_002; v1
is refused like any other unknown schema). Python must accept exactly that wire
value, through the single canonical constant
``aleph_ir.domain.export_receipt.SCHEMA``, and every corrupted variant
must fail explicitly at a real consumer — never as a silent zero count.

Controls run through the actual consumers: corpus.ingest,
expr_dag.consume, corpus_export.export_oleans_batched (via a fake
exporter script), and production_archive.receipt_problem.
"""
import io
import json
import os
import sqlite3
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from aleph_ir.domain import ir
from aleph_ir.domain.export_receipt import SCHEMA, build_export_receipt, parse_export_receipts
from aleph_ir.infrastructure import corpus
from aleph_ir.infrastructure import index_schema as _ixs
from aleph_ir.infrastructure import production_discovery
from aleph_ir.infrastructure.corpus_export import export_oleans_batched
from aleph_ir.infrastructure.corpus_oleans import OleanPair
from aleph_ir.infrastructure.expr_dag import Archive, consume, sha
from aleph_ir.infrastructure.production_archive import receipt_problem

WIRE_SCHEMA = "aleph_ir.export_receipt/v2"  # emitted by ExportIR.lean, emitReceipt
V1_SCHEMA = "aleph_ir.export_receipt/v1"  # pre-Phase-02 wire value, now refused
OLD_SCHEMA = "aleph_ir.domain.export_receipt/v1"  # the pre-A2 Python expectation


def lean_receipt(**over):
    """A receipt with exactly the fields ExportIR.lean's emitReceipt writes."""
    receipt = dict(
        schema=WIRE_SCHEMA, kind="export_receipt", requested_artifact="A.olean",
        artifact_digest=None, artifact_digest_alg="sha256", record_schema="export-ir-v2",
        extraction_mode="environment", provenance=None,
        compiler_identity="4.35.0", module_identity="A",
        module_identity_complete=True, records_emitted=1, records_omitted=0,
        records_omitted_known=True, filtering_policy="skip-internal-and-private",
        truncation=False, proof_body_policy="omitted",
        theorem_body_is_extracted_proof=False,
        omitted_theorem_body_is_extracted_proof=False, process_outcome="emitted")
    receipt.update(over)
    return receipt


class TestCanonicalSchema(unittest.TestCase):
    def test_constant_is_the_lean_wire_value(self):
        self.assertEqual(SCHEMA, WIRE_SCHEMA)

    def test_builder_emits_the_wire_value(self):
        receipt = build_export_receipt(
            requested_artifact="A.olean", artifact_bytes=b"x",
            compiler_identity="4.35.0", module_identity="A",
            module_identity_complete=True, records_emitted=1,
            records_omitted=0, filtering_policy="skip-internal-and-private",
            truncation=False, proof_body_policy="omitted",
            process_outcome="emitted")
        self.assertEqual(receipt["schema"], WIRE_SCHEMA)

    def test_lean_shaped_receipt_parses(self):
        parsed = parse_export_receipts(json.dumps(lean_receipt()))
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0]["schema"], WIRE_SCHEMA)


class TestCorpusIngestControls(unittest.TestCase):
    """All seven corruptions must make corpus.ingest raise, not skip."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.conn = _ixs.connect(":memory:")
        self.addCleanup(self.conn.close)
        _ixs.init_db(self.conn)
        record = ir.DeclRecord("A", "x", "def", type_tree=["c", [None, "N"], []],
                               source_file="A.olean")
        self.shard = self.root / "A.jsonl"
        self.shard.write_text(json.dumps(record.to_json()))

    def run_ingest(self, receipt_text):
        self.shard.with_suffix(".receipt").write_text(receipt_text)
        return corpus.ingest(self.conn, self.root, "P", "4.35.0")

    def test_positive_real_lean_receipt_accepted(self):
        stats = self.run_ingest(json.dumps(lean_receipt()))
        self.assertEqual(stats["inserted"], 1)
        self.assertEqual(stats["shards"], 1)

    def test_missing_receipt_fails(self):
        with self.assertRaises(ValueError):
            self.run_ingest("")

    def test_duplicate_receipt_fails(self):
        line = json.dumps(lean_receipt())
        with self.assertRaises(ValueError):
            self.run_ingest(line + "\n" + line)

    def test_malformed_receipt_fails(self):
        # A syntactically truncated JSON line is not a receipt.
        with self.assertRaises(ValueError):
            self.run_ingest('{"kind":"export_receipt","schema":"aleph_ir.export_receipt/v1",')

    def test_truncated_export_fails(self):
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(truncation=True)))

    def test_wrong_module_receipt_fails(self):
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(module_identity="B")))

    def test_wrong_schema_receipt_fails(self):
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(schema=OLD_SCHEMA)))
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(schema="aleph_ir.export_receipt/v99")))
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(schema=V1_SCHEMA)))

    def test_count_mismatched_receipt_fails(self):
        with self.assertRaises(ValueError):
            self.run_ingest(json.dumps(lean_receipt(records_emitted=2)))


class TestExprDagConsumeControls(unittest.TestCase):
    """expr_dag.consume binds each batch group to exactly one valid receipt."""

    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.archive = Archive(self.db)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "M.olean"
        self.path.write_bytes(b"test")
        self.group = [("M", self.path, sha(self.path))]
        self.data = json.dumps(self.record()).encode() + b"\n"

    def record(self):
        return dict(module="M", name="x", type_tree=["sort", ["0"]],
                    body_tree=["lam", 0, ["sort", ["0"]], ["v", 0]],
                    source_file=str(self.path), deps_type=[], deps_body=[])

    def receipt(self, **over):
        receipt = dict(schema=WIRE_SCHEMA, module_identity="M",
                       requested_artifact=str(self.path), compiler_identity="4",
                       records_emitted=1, module_identity_complete=True,
                       process_outcome="emitted", truncation=False,
                       filtering_policy="skip-internal-and-private",
                       proof_body_policy="omitted", artifact_digest=sha(self.path))
        receipt.update(over)
        return receipt

    def test_digest_mismatch_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(artifact_digest="0" * 64)], "4", False)

    def test_positive(self):
        consume(self.archive, self.group, io.BytesIO(self.data), [self.receipt()], "4", False)
        self.assertEqual(self.archive.summary()["declarations"], 1)

    def test_missing_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data), [], "4", False)

    def test_duplicate_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(), self.receipt()], "4", False)

    def test_malformed_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [{"schema": WIRE_SCHEMA}], "4", False)

    def test_truncated_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(truncation=True)], "4", False)

    def test_wrong_module_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(module_identity="Other")], "4", False)

    def test_wrong_schema_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(schema=OLD_SCHEMA)], "4", False)

    def test_count_mismatched_receipt_fails(self):
        with self.assertRaises(ValueError):
            consume(self.archive, self.group, io.BytesIO(self.data),
                    [self.receipt(records_emitted=2)], "4", False)


class TestProductionReceiptProblem(unittest.TestCase):
    """receipt_problem is the production path's receipt validator."""

    def valid(self, **over):
        receipt = dict(schema=WIRE_SCHEMA, compiler_identity="4.33.0",
                       truncation=False, process_outcome="emitted", records_emitted=1)
        receipt.update(over)
        return receipt

    def test_valid_receipt_passes(self):
        self.assertIsNone(receipt_problem(self.valid()))

    def test_wrong_schema_refused(self):
        self.assertEqual(receipt_problem(self.valid(schema=OLD_SCHEMA)), "wrong-schema")
        self.assertEqual(receipt_problem(self.valid(schema=None)), "wrong-schema")

    def test_missing_receipt_refused(self):
        self.assertEqual(receipt_problem(None), "missing-receipt")

    def test_truncated_receipt_refused(self):
        self.assertEqual(receipt_problem(self.valid(truncation=True)), "truncated-export")
        self.assertEqual(receipt_problem(self.valid(truncation=None)), "truncated-export")

    def test_invalid_record_count_refused(self):
        self.assertEqual(receipt_problem(self.valid(records_emitted=0)), "empty-export")
        self.assertEqual(receipt_problem(self.valid(records_emitted=-1)), "empty-export")
        self.assertEqual(receipt_problem(self.valid(records_emitted=False)), "empty-export")


class TestProductionDiscoveryDuplicateReceipt(unittest.TestCase):
    """production_discovery._export must refuse duplicate receipts."""

    def test_duplicate_receipts_refused(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        receipt = json.dumps(lean_receipt(module_identity="M", requested_artifact="M.olean"))
        err = (receipt + "\n" + receipt + "\n").encode("utf-8")
        out = (json.dumps({"module": "M", "name": "x", "type_tree": ["sort", ["0"]]}) + "\n").encode("utf-8")
        with mock.patch.object(production_discovery, "_run", return_value=(0, out, err)):
            text, got_receipt, error = production_discovery._export(
                root, [str(root / "aleph-export-ir")], "M", root / "M.olean",
                root / "out.jsonl", root / "export.log", {}, False)
        self.assertIsNotNone(text)
        self.assertIsNone(got_receipt)
        self.assertEqual(error, "duplicate-export-receipt: 2")


FAKE_EXPORTER = """\
#!/usr/bin/env python3
import hashlib, json, sys
args = sys.argv[sys.argv.index("--pairs") + 1:]
pairs = []
i = 0
while i < len(args):
    if args[i] == "--max":
        i += 2
        continue
    pairs.append((args[i], args[i + 1]))
    i += 2
mode = __MODE__
for module, path in pairs:
    record = {"module": module, "name": "x", "source_file": path, "body_tree": None}
    sys.stdout.write(json.dumps(record) + "\\n")
    if mode == "none":
        continue
    if mode == "malformed":
        sys.stderr.write('{"kind":"export_receipt","schema":"aleph_ir.export_receipt/v2",\\n')
        continue
    receipt = {"schema": __SCHEMA__, "kind": "export_receipt",
               "requested_artifact": path,
               "module_identity": "WrongMod" if mode == "wrong_module" else module,
               "module_identity_complete": True,
               "records_emitted": 2 if mode == "count_mismatch" else 1,
               "process_outcome": "emitted",
               # EPIC000 A3 (a): the proof-body wire fields ExportIR
               # always emits (this fake run requests no proofs).
               "proof_body_policy": "omitted",
               "theorem_body_is_extracted_proof": False,
               "omitted_theorem_body_is_extracted_proof": False,
               "truncation": mode == "truncated",
               "provenance": {"hash_alg": "sha256", "artifacts": [{
                   "module": module, "role": "olean", "path": path, "loaded": True,
                   "hash_status": "hashed",
                   "sha256": "0" * 64 if mode == "bad_digest" else
                             hashlib.sha256(open(path, "rb").read()).hexdigest()}]}}
    line = json.dumps(receipt) + "\\n"
    sys.stderr.write(line * 2 if mode == "duplicate" else line)
"""


class TestCorpusExportBatchControls(unittest.TestCase):
    """corpus_export counts a receipt only when its schema is the wire value."""

    def run_export(self, mode, schema):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        script = root / "fake_lean.py"
        script.write_text(FAKE_EXPORTER.replace("__MODE__", repr(mode))
                          .replace("__SCHEMA__", repr(schema)), encoding="utf-8")
        if os.name == "nt":
            wrapper = root / "fake_lean.cmd"
            wrapper.write_text(f'@echo off\r\n"{sys.executable}" "{script}" %*\r\n', encoding="utf-8")
            lean_bin = str(wrapper)
        else:
            script.chmod(script.stat().st_mode | stat.S_IEXEC)
            lean_bin = str(script)
        olean = root / "M.olean"
        olean.write_bytes(b"test")
        pair = OleanPair(module="M", olean_path=olean, source_path=root / "M.lean")
        return export_oleans_batched([pair], root / "out.jsonl",
                                     toolchain="leanprover/lean4:v4.35.0",
                                     lean_bin=lean_bin)

    def test_wire_schema_receipt_counted_and_complete(self):
        result = self.run_export("one", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["receipts_seen"], 1)
        self.assertEqual(result["records_emitted"], 1)
        self.assertTrue(result["export_complete"])

    def test_wrong_schema_receipt_not_counted(self):
        result = self.run_export("one", OLD_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["receipts_seen"], 0)
        self.assertEqual(result["modules_missing_receipt"], 1)
        self.assertFalse(result["export_complete"])

    def test_missing_receipt_not_complete(self):
        result = self.run_export("none", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["receipts_seen"], 0)
        self.assertFalse(result["export_complete"])

    def test_duplicate_receipt_not_complete(self):
        result = self.run_export("duplicate", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["receipts_seen"], 2)
        self.assertFalse(result["export_complete"])

    def test_wrong_module_receipt_not_complete(self):
        result = self.run_export("wrong_module", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["modules_missing_receipt"], 1)
        self.assertFalse(result["export_complete"])

    def test_count_mismatch_receipt_not_complete(self):
        result = self.run_export("count_mismatch", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertFalse(result["export_complete"])

    def test_truncated_receipt_not_complete(self):
        result = self.run_export("truncated", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["truncated_modules"], 1)
        self.assertFalse(result["export_complete"])

    def test_changed_artifact_digest_not_complete(self):
        result = self.run_export("bad_digest", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertFalse(result["export_complete"])

    def test_v1_schema_receipt_not_counted(self):
        result = self.run_export("one", V1_SCHEMA)
        self.assertEqual(result["receipts_seen"], 0)
        self.assertFalse(result["export_complete"])

    def test_malformed_receipt_not_complete(self):
        result = self.run_export("malformed", WIRE_SCHEMA)
        self.assertEqual(result["failed_batches"], [])
        self.assertEqual(result["receipts_seen"], 0)
        self.assertEqual(result["modules_missing_receipt"], 1)
        self.assertFalse(result["export_complete"])


if __name__ == "__main__":
    unittest.main()
