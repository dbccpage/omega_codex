import io
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

from aleph_ir.domain.export_receipt import SCHEMA as EXPORT_RECEIPT_SCHEMA
from aleph_ir.infrastructure.export_provenance import artifact_set_digest
from tests.export_receipt_fixture import full_receipt
from aleph_ir.infrastructure.expr_dag import Archive, batches, consume, ingest, sha
from aleph_ir.infrastructure.expr_dag_codec import pack, unpack
from aleph_ir.infrastructure.expr_dag_build import candidates
from aleph_ir.infrastructure.inventory_lean import LeanInventory


def record(name="x", deps=()):
    return dict(module="M", name=name, type_tree=["sort", ["0"]],
                body_tree=["lam", 0, ["sort", ["0"]], ["v", 0]],
                source_file="x", deps_type=list(deps), deps_body=[])


class ExprDagTests(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.a = Archive(self.db)

    def test_later_demand_invalidates_forget(self):
        x = ["c", [None, "List"], [["0"]]]
        y = ["c", [None, "List"], [["u", 0]]]
        i = self.a.lower(x)
        before = self.a.address(i)
        self.assertEqual(before[0], "forget")
        self.assertEqual(self.a.resolve(before), x)
        j = self.a.lower(y)
        with self.assertRaises(ValueError):
            self.a.resolve(before)
        for nid, tree in [(i, x), (j, y)]:
            address = self.a.address(nid)
            self.assertEqual(address[0], "lift")
            self.assertEqual(self.a.resolve(address), tree)
        self.assertEqual(self.a.summary()["obstructed_reports"], 1)

    def test_child_probe(self):
        t = ["v", 0]
        i, j = [self.a.lower(["@", t, ["pi", k, t, t]]) for k in (0, 1)]
        self.assertEqual(self.a.separate(i, j)["path"], [2])
        self.assertIsNone(self.a.separate(i, i))
        self.assertEqual(self.a.address(i)[1], self.a.address(j)[1])

    def test_escape_and_reject(self):
        t = ["let", True, ["sort", ["u", 1]], ["nat", 5],
             ["proj", [None, "S"], 1, ["str", "abc"]]]
        addr = self.a.address(self.a.lower(t))
        self.assertEqual(addr[0], "escape")
        self.assertEqual(self.a.resolve(addr), t)
        for bad in [["mvar"], ["invalid"], ["@", ["v", 0]]]:
            with self.assertRaises(ValueError):
                self.a.lower(bad)

    def test_cycle_frontier(self):
        self.a.insert(record("a", ["b"]))
        self.a.insert(record("b", ["a", "external"]))
        self.a.insert(record("c"))
        result = self.a.dependencies("M", "a")
        self.assertEqual(result["keep"], [("M", "a"), ("M", "b")])
        self.assertEqual(result["unresolved_or_ambiguous"], ["external"])

    def test_codec(self):
        records = [record("a"), dict(record("b"), body_tree=None)]
        for r in records:
            self.a.insert(r)
        f, out = io.BytesIO(), io.BytesIO()
        receipt = pack(self.a, f)
        data = f.getvalue()
        decoded = unpack(io.BytesIO(data), out)
        self.assertEqual(decoded["expanded_sha256"], receipt["expanded_sha256"])
        self.assertEqual([json.loads(line) for line in out.getvalue().splitlines()], records)
        for bad in [data + b"x", data[:-20], data.replace(b'"lam"', b'"pi"')]:
            with self.assertRaises(ValueError):
                unpack(io.BytesIO(bad), io.BytesIO())

    def test_batch_receipts_and_rollback(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "M.olean"
            f.write_bytes(b"test")
            group = [("M", f, artifact_set_digest(f))]
            r = full_receipt("M", f)
            data = json.dumps(dict(record(), source_file=str(f))).encode() + b"\n"
            for receipt, buf in [(dict(r, truncation=True), data), (r, data*2),
                                 (dict(r, records_emitted=2), data),
                                 (dict(r, artifact_digest="0" * 64), data),
                                 (dict(r, schema=EXPORT_RECEIPT_SCHEMA + "x"), data)]:
                with self.assertRaises(ValueError):
                    consume(self.a, group, io.BytesIO(buf), [receipt], "4", False)
                self.assertEqual(self.a.summary()["nodes"], 0)
            consume(self.a, group, io.BytesIO(data), [r], "4", False)
            self.assertEqual(self.a.summary()["declarations"], 1)
            self.assertEqual(ingest(self.a, root, root, "4", "unused")["skipped"], 1)
            f.write_bytes(b"changed")
            with self.assertRaises(ValueError):
                ingest(self.a, root, root, "4", "unused")
            # F02: a changed private shard alone is also a changed artifact
            f.write_bytes(b"test")
            Path(str(f) + ".private").write_bytes(b"added later")
            with self.assertRaises(ValueError):
                ingest(self.a, root, root, "4", "unused")

    def test_module_names(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "A.B.olean").touch()
            (root / "A.olean.private").touch()
            groups = list(batches(root, root, 2))
            self.assertEqual([m for g in groups for m, _, _ in g], ["«A.B»"])

    def test_inventory_bootstrap(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            src, out = root / "src", root / "out"
            src.mkdir()
            out.mkdir()
            (src / "A.lean").write_text("def a := 1")
            (src / "B.lean").write_text("import A\n")
            inv = LeanInventory(str(root / "inventory.db"))
            try:
                inv.scan(str(src), pinned_toolchain="leanprover/lean4:v4")
                args = inv.conn, src, out, "4", 10
                [(path, obj, digest)] = candidates(*args)
                self.assertEqual(path.name, "A.lean")
                obj.with_suffix(".failed.json").write_text(
                    json.dumps(dict(source=digest, compiler="4")))
                self.assertFalse(list(candidates(*args)))
                self.assertEqual(len(list(candidates(*args, retry_failed=True))), 1)
                with self.assertRaises(ValueError):
                    list(candidates(inv.conn, src, out, "5", 1))
                self.assertEqual(self.a.coverage(root / "inventory.db")["unmatched"], 2)
            finally:
                inv.conn.close()

