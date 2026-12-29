"""Phase 01 (TARGET 001, defect D3): universe specialization and vacuity.

AuthorityEffect: None.

Live ``verify_pairs`` runs.  A full-domain equivalence must bind every
universe parameter of both declarations at the declaration arity, by
distinct universe parameters, with a correspondence that is identity or is
fixed by the declaration telescopes.  Anything else is retained as
``specialized-agreement`` with ``restriction = "universe-specialized"`` and
is not promoted.  ``PEmpty`` is vacuous at every universe level, as a
premise or as a domain.  A vacuous statement is not called false; it is
only refused as evidence of an unrestricted relation.

Run:  python3 -m unittest tests.test_verify_universe_vacuity_phase01 -v
"""
from __future__ import annotations

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure.verify_common import (  # noqa: E402
    CandidatePair, CheckSpec, LeanEnv)
from aleph_ir.infrastructure.verify_elaborated import (  # noqa: E402
    _is_vacuous_type)
from aleph_ir.infrastructure.verify_replay import verify_pairs  # noqa: E402

SYNTHETIC = """
namespace A
def U.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
def W.{u, v} (α : Sort u) (β : Sort v) : Prop := True
def W2.{u, v} (n : Nat) : Prop :=
  (PUnit.{u+1} → PUnit.{v+1}) = (PUnit.{u+1} → PUnit.{v+1})
def P : Prop := True
def E (x : PEmpty.{1}) : Prop := True
def S (n : Nat) : Prop := n = 0
def F (x : Fin 0) : Prop := True
end A
namespace B
def V.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
def W.{u, v} (α : Sort u) (β : Sort v) : Prop := True
def Wswap.{v, u} (α : Sort u) (β : Sort v) : Prop := True
def W2.{u, v} (n : Nat) : Prop :=
  (PUnit.{u+1} → PUnit.{v+1}) = (PUnit.{u+1} → PUnit.{v+1})
def Q : Prop := False
def Uf.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1} → False
def E (x : PEmpty.{1}) : Prop := True
def T (n : Nat) : Prop := 0 = n
def F (x : Fin 0) : Prop := True
def Pt : Prop := True
end B
"""


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


def iff(stmt, proof, kind="iff"):
    return CheckSpec(kind=kind, statement=stmt, proof_term=proof)


CASES = [
    # (pair, check, expected class, restriction)
    (("A.U", "B.V"), iff("∀ x, @A.U.{u} x ↔ @B.V.{u} x", "fun x => Iff.rfl"),
     "proved-logical-iff", None),
    (("A.U", "B.V"), iff("∀ x, @A.U.{v} x ↔ @B.V.{v} x", "fun x => Iff.rfl"),
     "proved-logical-iff", None),
    (("A.U", "B.V"), iff("∀ x, @A.U.{0} x ↔ @B.V.{0} x", "fun x => Iff.rfl"),
     "specialized-agreement", "universe-specialized"),
    (("A.W", "B.W"), iff("∀ (α β : Sort u), A.W.{u, u} α β ↔ B.W.{u, u} α β",
                         "fun α β => Iff.rfl"),
     "specialized-agreement", "universe-specialized"),
    (("A.W2", "B.W2"), iff("∀ x, @A.W2.{u, v} x ↔ @B.W2.{v, u} x",
                           "fun x => ⟨fun _ => rfl, fun _ => rfl⟩"),
     "specialized-agreement", "universe-specialized"),
    (("A.W", "B.Wswap"), iff(
        "∀ (α : Sort u) (β : Sort v), A.W.{u, v} α β ↔ B.Wswap.{v, u} α β",
        "fun α β => Iff.rfl"),
     "proved-logical-iff", None),
    (("A.P", "B.Q"), iff("∀ h : PEmpty.{1}, A.P ↔ B.Q",
                         "fun h => PEmpty.elim h"),
     "vacuous-no-promotion", None),
    (("A.P", "B.Q"), iff("∀ h : PEmpty.{u+2}, A.P ↔ B.Q",
                         "fun h => PEmpty.elim h"),
     "vacuous-no-promotion", None),
    (("A.E", "B.E"), iff("∀ x : PEmpty.{1}, A.E x ↔ B.E x",
                         "fun x => Iff.rfl"),
     "vacuous-no-promotion", None),
    (("A.P", "B.Q"), iff("False → (A.P ↔ B.Q)", "fun h => False.elim h"),
     "vacuous-no-promotion", None),
    (("A.S", "B.T"), iff("∀ x, A.S x ↔ B.T x", "fun x => eq_comm"),
     "proved-logical-iff", None),
    # Separating witnesses stay instances, also at a concrete universe.
    (("A.U", "B.Uf"), iff("@A.U.{0} 1 ∧ ¬ @B.Uf.{0} 1",
                          "⟨rfl, fun h => h rfl⟩", kind="separating"),
     "verified-separating-counterexample", None),
]


# Vacuity authority (review F03): (pair, check, class, unconditional, nonvacuity).
NONVAC_CASES = [
    # Empty declaration domain: a valid full-domain equivalence is kept, but
    # nonvacuity is not established.
    (("A.F", "B.F"), iff("∀ x : Fin 0, A.F x ↔ B.F x", "fun x => Iff.rfl"),
     "proved-logical-iff", True, "nonvacuity-not-established"),
    # Uninhabited premise not caught by head matching: conditional only.
    (("A.P", "B.Q"), iff("∀ h : Fin 0, A.P ↔ B.Q", "fun h => h.elim0"),
     "conditional", False, "nonvacuity-not-established"),
    # Contradictory equality premise: conditional only.
    (("A.P", "B.Q"), iff("∀ h : 0 = 1, A.P ↔ B.Q",
                         "fun h => absurd h (by decide)"),
     "conditional", False, "nonvacuity-not-established"),
    # Inhabited domain.
    (("A.S", "B.T"), iff("∀ x, A.S x ↔ B.T x", "fun x => eq_comm"),
     "proved-logical-iff", True, "established-nonvacuous"),
    # No binders at all.
    (("A.P", "B.Pt"), iff("A.P ↔ B.Pt", "Iff.rfl"),
     "proved-logical-iff", True, "established-nonvacuous"),
    # Detected vacuity.
    (("A.P", "B.Q"), iff("∀ h : PEmpty.{1}, A.P ↔ B.Q",
                         "fun h => PEmpty.elim h"),
     "vacuous-no-promotion", False, "detected-vacuous"),
]


class TestVacuityHeads(unittest.TestCase):
    def test_pempty_any_level(self):
        for levels in ([["s", ["0"]]], [["s", ["s", ["0"]]]], [["u", 0]], []):
            tree = ["c", [None, "PEmpty"], levels]
            self.assertTrue(_is_vacuous_type(tree), levels)
        self.assertFalse(_is_vacuous_type(["c", [None, "PUnit"],
                                           [["s", ["0"]]]]))


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestUniverseAndVacuity(unittest.TestCase):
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
        pairs = [CandidatePair(a, b, checks=(spec,))
                 for (a, b), spec, _, _ in CASES]
        pairs += [CandidatePair(a, b, checks=(spec,))
                  for (a, b), spec, _, _, _ in NONVAC_CASES]
        rows = verify_pairs(pairs, env=env).rows
        cls.rows, cls.nonvac_rows = rows[:len(CASES)], rows[len(CASES):]

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_cases(self):
        for idx, (_pair, spec, cls_, restriction) in enumerate(CASES):
            with self.subTest(idx=idx, statement=spec.statement):
                row = self.rows[idx]
                self.assertEqual(row["class"], cls_, row)
                self.assertEqual(row["elaborated_export_status"], "ok", row)
                contract = row["elaborated_contract"]
                self.assertEqual(contract["restriction"], restriction, row)
                promoted = cls_ in ("proved-logical-iff",
                                    "verified-separating-counterexample")
                self.assertEqual(row["edge_promoted"], promoted, row)

    def test_vacuity_authority(self):
        for idx, (_p, spec, cls_, uncond, nonvac) in enumerate(NONVAC_CASES):
            with self.subTest(idx=idx, statement=spec.statement):
                row = self.nonvac_rows[idx]
                self.assertEqual(row["class"], cls_, row)
                self.assertEqual(row["unconditional_edge_promoted"], uncond,
                                 row)
                self.assertEqual(row["nonvacuity"], nonvac, row)
                self.assertEqual(row["elaborated_contract"]["nonvacuity"],
                                 nonvac, row)

    def test_correspondence_kinds_recorded(self):
        self.assertEqual(
            self.rows[0]["elaborated_contract"]["universe_correspondence"]
            ["kind"], "identity")
        perm = self.rows[5]["elaborated_contract"]["universe_correspondence"]
        self.assertEqual(perm["kind"], "permutation")
        self.assertIn("collapses", self.rows[3]["elaborated_contract"]
                      ["detail"])
        self.assertIn("concrete", self.rows[2]["elaborated_contract"]
                      ["detail"])
        self.assertIn("not fixed", self.rows[4]["elaborated_contract"]
                      ["detail"])


if __name__ == "__main__":
    unittest.main()
