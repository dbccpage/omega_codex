"""Phase 01 review F02: a universe permutation is never consumed as positional.

AuthorityEffect: None.

End to end: live ``verify_pairs`` -> ``index_evidence.add_checked_edge`` ->
``pg_dag_bridge.export_staging_bundle`` (the one production reader that
projects checked edges onward).

``A.W.{u,v} α β ↔ B.Wswap.{v,u} α β`` is proved and promoted, with
``universe_correspondence = permutation [1, 0]``.  The positional claim
``A.W.{u,v} α β ↔ B.Wswap.{u,v} α β`` does not even elaborate, so it stays
unresolved.  The stored edge keeps the permutation in its substitution (and
so in its evidence key), and the staging projection, which can only say
``src_name -> dst_name``, refuses it instead of emitting a morphism that a
reader would take as positional.  An identity-correspondence edge is
projected as before (control).

Run:  python3 -m unittest tests.test_universe_permutation_transport_phase01 -v
"""
from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.domain.ir import DeclRecord  # noqa: E402
from aleph_ir.infrastructure import index_builds as _ixb  # noqa: E402
from aleph_ir.infrastructure import index_evidence as _ixe  # noqa: E402
from aleph_ir.infrastructure import index_schema as _ixs  # noqa: E402
from aleph_ir.infrastructure import pg_dag_bridge  # noqa: E402
from aleph_ir.infrastructure.verify_common import (  # noqa: E402
    CandidatePair, CheckSpec, LeanEnv)
from aleph_ir.infrastructure.verify_replay import verify_pairs  # noqa: E402

SYNTHETIC = """
namespace A
def W.{u, v} (α : Sort u) (β : Sort v) : Prop := True
def U.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
end A
namespace B
def Wswap.{v, u} (α : Sort u) (β : Sort v) : Prop := True
def V.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
end B
"""

PAIRS = [
    # 0 permutation, fixed by the telescopes: proved and promoted.
    CandidatePair("A.W", "B.Wswap", checks=(CheckSpec(
        kind="iff",
        statement="∀ (α : Sort u) (β : Sort v), "
                  "A.W.{u, v} α β ↔ B.Wswap.{v, u} α β",
        proof_term="fun α β => Iff.rfl"),)),
    # 1 the same pair read positionally: not a well-typed statement.
    CandidatePair("A.W", "B.Wswap", checks=(CheckSpec(
        kind="iff",
        statement="∀ (α : Sort u) (β : Sort v), "
                  "A.W.{u, v} α β ↔ B.Wswap.{u, v} α β",
        proof_term="fun α β => Iff.rfl"),)),
    # 2 identity correspondence (control).
    CandidatePair("A.U", "B.V", checks=(CheckSpec(
        kind="iff", statement="∀ x, @A.U.{u} x ↔ @B.V.{u} x",
        proof_term="fun x => Iff.rfl"),)),
]


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


def _decl(name):
    return DeclRecord(module=name.split(".")[0], name=name, kind="def",
                      type_tree=["c", [None, name], []], body_tree=None)


class TestPositionalRefusalUnit(unittest.TestCase):
    def test_refusal_rule(self):
        perm = {"left_universes": [["u", 0], ["u", 1]],
                "right_universes": [["u", 1], ["u", 0]],
                "universe_correspondence": {"kind": "permutation",
                                            "positions": [1, 0]}}
        ident = {"left_universes": [["u", 0]], "right_universes": [["u", 0]],
                 "universe_correspondence": {"kind": "identity",
                                             "positions": [0]}}
        self.assertIn("permutation",
                      pg_dag_bridge.positional_refusal(json.dumps(perm)))
        self.assertIsNone(pg_dag_bridge.positional_refusal(json.dumps(ident)))
        self.assertIsNone(pg_dag_bridge.positional_refusal(None))
        # No recorded correspondence but differing level arguments: refused.
        legacy = {"left_universes": [["u", 0], ["u", 1]],
                  "right_universes": [["u", 1], ["u", 0]]}
        self.assertIsNotNone(
            pg_dag_bridge.positional_refusal(json.dumps(legacy)))


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestPermutationEndToEnd(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        (root / "Synthetic.lean").write_text(SYNTHETIC, encoding="utf-8")
        proc = subprocess.run([LeanEnv().resolved_lean(), "-o",
                               "Synthetic.olean", "Synthetic.lean"], cwd=root,
                              capture_output=True, text=True, check=False)
        if proc.returncode != 0:
            raise RuntimeError(proc.stdout + proc.stderr)
        env = LeanEnv(imports=("Synthetic",), lean_path=(str(root),),
                      workdir=root / "checks")
        cls.rows = verify_pairs(PAIRS, env=env).rows

        cls.db = root / "idx.db"
        conn = _ixs.connect(str(cls.db))
        _ixs.init_db(conn)
        _ixb.ingest_records(conn, [_decl(n) for n in
                                   ("A.W", "B.Wswap", "A.U", "B.V")])
        ids = {d["name"]: d["id"] for d in _ixb.query_declarations(conn)}
        cls.edge_ids = []
        for r in cls.rows:
            cls.edge_ids.append(_ixe.add_checked_edge(
                conn, ids[r["left"]], ids[r["right"]], r["relation"],
                theorem_name=r["theorem_name"], environment=r["environment"],
                axiom_audit=r["axioms"], owner=r["owner"] or "",
                proposition=r.get("proposition"), contract=r.get("contract"),
                scope=r.get("scope"),
                hypotheses=r.get("elaborated_hypotheses"),
                substitution=r.get("substitution"),
                proof_artifact=r.get("theorem_name"),
                env_manifest=r.get("environment_manifest"),
                environment_kind=r.get("env_fingerprint_kind")))
        cls.edges = [_ixe.get_checked_edge(conn, i) for i in cls.edge_ids]
        conn.close()
        cls.bundle = pg_dag_bridge.export_staging_bundle(cls.db)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_permutation_proved_and_recorded(self):
        row = self.rows[0]
        self.assertEqual(row["class"], "proved-logical-iff", row)
        self.assertTrue(row["edge_promoted"], row)
        corr = row["universe_correspondence"]
        self.assertEqual(corr["kind"], "permutation", row)
        self.assertEqual(corr["positions"], [1, 0], row)
        self.assertEqual(row["substitution"]["universe_correspondence"], corr)

    def test_positional_reading_is_not_authorized(self):
        row = self.rows[1]
        self.assertEqual(row["class"], "unresolved", row)
        self.assertFalse(row["edge_promoted"], row)
        self.assertEqual(row["attempts"][0]["status"], "failed", row)

    def test_index_keeps_the_permutation(self):
        perm, positional, ident = self.edges
        self.assertEqual(perm["substitution"]["universe_correspondence"]
                         ["kind"], "permutation")
        self.assertNotEqual(perm["evidence_key"], ident["evidence_key"])
        self.assertEqual(positional["relation"], "unresolved")
        # No stored proved edge between A.W and B.Wswap is positional.
        for edge in (perm, positional):
            sub = edge["substitution"]
            if edge["relation"] != "unresolved":
                self.assertNotEqual(sub["universe_correspondence"]["kind"],
                                    "identity")

    def test_staging_projection_refuses_permutation(self):
        perm_key = self.edges[0]["evidence_key"]
        projected = {m["evidence_key"] for m in self.bundle["morphisms"]}
        refused = {m["evidence_key"]: m
                   for m in self.bundle["refused_morphisms"]}
        self.assertNotIn(perm_key, projected)
        self.assertIn(perm_key, refused)
        self.assertIn("permutation", refused[perm_key]["reason"])
        # Control: the identity edge is projected as before.
        self.assertIn(self.edges[2]["evidence_key"], projected)
        self.assertEqual(self.rows[2]["universe_correspondence"]["kind"],
                         "identity")
        pg_dag_bridge.assert_zero_nulls(self.bundle)


if __name__ == "__main__":
    unittest.main()
