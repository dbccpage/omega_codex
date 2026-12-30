"""Differential parity tests: Rust `aleph-ir` vs Python `ir`/`one`/`component_boundary`.

AuthorityEffect: None.
"""
from __future__ import annotations

import json
import sqlite3
import unittest
from pathlib import Path

from aleph_ir.domain import component_boundary, ir
from aleph_ir.infrastructure import engine_client
from aleph_ir.infrastructure import expr_dag as one

FIXTURE = Path(__file__).parent / "fixtures" / "dag_parity_sample.jsonl"


def _python_reference(jsonl_path: Path) -> dict:
    rows = [
        json.loads(line)
        for line in jsonl_path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    interner = ir.Interner()
    for row in rows:
        tid = interner.intern(row["type_tree"])
        assert interner.reconstruct(tid) == row["type_tree"]
        if row.get("body_tree") is not None:
            bid = interner.intern(row["body_tree"])
            assert interner.reconstruct(bid) == row["body_tree"]

    db = sqlite3.connect(":memory:")
    archive = one.Archive(db)
    for row in rows:
        archive.insert(row)
    summary = archive.summary()
    db.close()

    return {
        "declarations": len(rows),
        "with_body": sum(1 for r in rows if r.get("body_tree") is not None),
        "unique_dag_nodes": len(interner),
        "node_keys": [interner.node_key(i) for i in range(len(interner))],
        "residual_only_nodes": summary["residual_only"],
        "report_count": summary["reports"],
        "obstructed_reports": summary["obstructed_reports"],
    }


class TestRustEngineParity(unittest.TestCase):
    def test_component_witness_matches_python(self):
        resp = engine_client.component_witness()
        self.assertEqual(resp.outcome, "accepted")
        self.assertEqual(resp.authority_effect, "None")
        paths = component_boundary.witness_paths()
        self.assertEqual(resp.payload["path_count"], len(paths))
        self.assertEqual(
            resp.payload["display_classes"],
            component_boundary.display_class_count(paths),
        )
        self.assertEqual(
            resp.payload["stable_classes"],
            component_boundary.stable_class_count(paths),
        )

    def test_dag_parity_and_sha256_keys_match_python(self):
        ref = _python_reference(FIXTURE)
        resp = engine_client.dag_stats(FIXTURE, emit_node_keys=True)
        self.assertEqual(resp.outcome, "accepted")
        self.assertEqual(resp.payload["declarations"], ref["declarations"])
        self.assertEqual(resp.payload["with_body"], ref["with_body"])
        self.assertEqual(resp.payload["unique_dag_nodes"], ref["unique_dag_nodes"])
        self.assertEqual(resp.payload["reconstruction_failures"], 0)
        self.assertEqual(
            resp.payload["residual_only_nodes"], ref["residual_only_nodes"]
        )
        self.assertEqual(resp.payload["report_count"], ref["report_count"])
        self.assertEqual(
            resp.payload["obstructed_reports"], ref["obstructed_reports"]
        )
        # Exact cross-language SHA-256 content-key set parity (insertion order may differ).
        self.assertEqual(
            set(resp.payload["node_keys"]),
            set(ref["node_keys"]),
        )
        self.assertEqual(len(resp.payload["node_keys"]), len(ref["node_keys"]))

    def test_view_injective_returns_obstructed_outcome(self):
        resp = engine_client.dag_stats(FIXTURE, check_view_injective=True)
        self.assertEqual(resp.outcome, "obstructed")
        self.assertEqual(resp.exit_code, 10)
        self.assertEqual(resp.payload["kind"], "absorbed-expr-fiber-collision")
        self.assertGreaterEqual(resp.payload["fiber_size"], 2)

    def test_budget_exhaustion_and_refusals_and_engine_error(self):
        budget = engine_client.dag_stats(FIXTURE, max_nodes=3)
        self.assertEqual(budget.outcome, "budget_exhausted")
        self.assertEqual(budget.exit_code, 13)
        self.assertEqual(budget.payload["limit"], 3)

        empty = engine_client.dag_stats(jsonl_bytes=b"  \n")
        self.assertEqual(empty.outcome, "refused")
        self.assertEqual(empty.exit_code, 11)
        self.assertEqual(empty.payload["code"], "empty-corpus")

        dup_line = (
            b'{"module":"M","name":"a","kind":"def","type_tree":["sort",["0"]],"body_tree":null}\n'
            b'{"module":"M","name":"a","kind":"def","type_tree":["sort",["0"]],"body_tree":null}\n'
        )
        dup = engine_client.dag_stats(jsonl_bytes=dup_line)
        self.assertEqual(dup.outcome, "refused")
        self.assertEqual(dup.payload["code"], "duplicate-identity")

        bool_bvar = b'{"module":"M","name":"b","kind":"def","type_tree":["v",true],"body_tree":null}\n'
        refused = engine_client.dag_stats(jsonl_bytes=bool_bvar)
        self.assertEqual(refused.outcome, "refused")
        self.assertEqual(refused.payload["code"], "malformed-expr")

        with self.assertRaises(engine_client.EngineClientError) as ctx:
            engine_client.dag_stats(jsonl_bytes=b"{not-valid-json\n")
        self.assertEqual(ctx.exception.code, "malformed-json")


if __name__ == "__main__":
    unittest.main()

