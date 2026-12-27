import json
from pathlib import Path
import tempfile
import unittest

from aleph_ir.domain import ir
from aleph_ir.domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA
from aleph_ir.infrastructure import corpus
from aleph_ir.infrastructure.inventory_lean import LeanInventory
from aleph_ir.infrastructure import index_builds as _ixb
from aleph_ir.infrastructure import index_schema as _ixs


def constant(name):
    return ["c", [None, name], []]


class CorpusTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.conn = _ixs.connect(":memory:")
        self.addCleanup(self.conn.close)
        _ixs.init_db(self.conn)

    def test_reversible_aliases(self):
        a, b = constant("A"), constant("B")
        repeated = ["@", a, a]
        pattern, names = corpus.factor(repeated)
        self.assertEqual(corpus.restore(pattern, names), repeated)
        self.assertEqual(pattern, corpus.factor(["@", b, b])[0])
        self.assertNotEqual(pattern, corpus.factor(["@", a, b])[0])
        for left, right in [(["v", 0], ["v", 1]), (["nat", 1], ["nat", 2]),
                            (a, ["c", [None, "A"], [["0"]]])]:
            self.assertNotEqual(corpus.factor(left)[0], corpus.factor(right)[0])

    def test_snapshot(self):
        path = self.root / "A.jsonl"
        record = ir.DeclRecord("A", "x", "def", type_tree=constant("N"), source_file="A.olean")
        path.write_text(json.dumps(record.to_json()))
        receipt = dict(kind="export_receipt", schema=EXPORT_RECEIPT_SCHEMA,
                       requested_artifact="A.olean", module_identity="A",
                       module_identity_complete=True, compiler_identity="4.33.0",
                       truncation=False, process_outcome="emitted", records_emitted=2,
                       # EPIC000 A3 (a): the wire fields ExportIR always emits.
                       proof_body_policy="omitted",
                       theorem_body_is_extracted_proof=False,
                       omitted_theorem_body_is_extracted_proof=False)

        def run():
            path.with_suffix(".receipt").write_text(json.dumps(receipt))
            return corpus.ingest(self.conn, self.root, "P", "4.33.0")

        with self.assertRaises(ValueError):
            run()
        for table in ("corpus_shard", "declaration", "expr_node"):
            self.assertEqual(self.conn.execute(f"SELECT count(*) FROM {table}").fetchone()[0], 0)
        receipt["records_emitted"] = 1
        self.assertEqual(run()["inserted"], 1)
        self.assertEqual(run()["skipped"], 1)
        path.write_text(path.read_text() + "\n")
        with self.assertRaises(ValueError):
            run()

    def test_exact_baseline_and_currency(self):
        records = []
        for name in ("one", "two", "two"):
            tree = constant(name * 30)
            records.append(ir.DeclRecord(name, str(len(records)), "def",
                                         type_tree=["@", tree, tree]))
        _ixb.ingest_records(self.conn, records)
        report = corpus.mine(self.conn)
        self.assertEqual(report["distinct_types"], 2)
        self.assertEqual(report["candidates"][0]["types"], 2)
        _ixb.invalidate_module(self.conn, "one")
        self.assertEqual(corpus.mine(self.conn)["candidates"], [])

    def test_lean_only(self):
        (self.root / "A.lean").write_text("def a := 1")
        (self.root / "A.olean").write_bytes(b"binary")
        inventory = LeanInventory(":memory:")
        self.addCleanup(inventory.close)
        self.assertEqual(inventory.scan(str(self.root))["seen"], 1)
