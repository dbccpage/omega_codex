"""MUSE-IR-003 slice A: elaborated-proposition contract validation.

AuthorityEffect: None.

Reproduction (before the fix, Lean 4.35.0
``~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean``, surface-shape
gate in ``verify.py``): with ``A.P := True``, ``B.Q := False``,
``B.Qt := True``, ``A.P0 n := n = 0``, ``B.Q0 n := True`` the old
``verify_pairs`` promoted all three false edges --

  (1) ``∀ h : False, A.P ↔ B.Q``   -> class=proved-logical-iff,
      edge_promoted=True, evidence=IFF
  (2) ``∀ h : False, A.P ∧ ¬ B.Qt`` -> class=
      verified-separating-counterexample, edge_promoted=True,
      evidence=SEPARATED
  (3) ``A.P0 0 ↔ B.Q0 0``          -> class=proved-logical-iff,
      edge_promoted=True, evidence=IFF (declaration-wide claim from a
      single specialized instance)

After the fix promotion is decided on the elaborated type tree exported
by ``lean/ExportIR.lean --env-query`` from ``Checked.olean``; the surface
parser is a recorded prefilter only.  (1)/(2) are
``vacuous-no-promotion`` and (3) is ``specialized-agreement``, all with
``edge_promoted=False`` and ``evidence=UNRESOLVED``.

Run:  python3 -m unittest tests.test_ir003_contract -v
Skips only if no Lean binary exists at all (it is present here).
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aleph_ir.infrastructure.verify_common import CandidatePair, CheckSpec, LeanEnv  # noqa: E402
from aleph_ir.infrastructure.verify_elaborated import classify_elaborated_contract
from aleph_ir.infrastructure.verify_statement_shape import classify_statement_contract
from aleph_ir.infrastructure.verify_replay import verify_pairs

SYNTHETIC = """
namespace A
def P : Prop := True
def P0 (n : Nat) : Prop := n = 0
def Pt (n : Nat) : Prop := True
def Pf (n : Nat) : Prop := False
def S (n : Nat) : Prop := n = 0
def Two (x y : Nat) : Prop := x = y
def U.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
def Imp {α : Type} [Inhabited α] (x : α) : Prop := True
end A
namespace B
def Q : Prop := False
def Qt : Prop := True
def Q0 (n : Nat) : Prop := True
def T (n : Nat) : Prop := 0 = n
def Two (x y : Nat) : Prop := x = y
def V.{u} (n : Nat) : Prop := PUnit.{u+1} = PUnit.{u+1}
def Imp {α : Type} [Inhabited α] (x : α) : Prop := True
end B
"""


def lean_available():
    try:
        return Path(LeanEnv().resolved_lean()).exists()
    except RuntimeError:
        return False


def check(kind, statement, proof, **kw):
    return CheckSpec(kind=kind, statement=statement, proof_term=proof, **kw)


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestElaboratedContract(unittest.TestCase):
    """One batched verify_pairs call (one elaborated export) for all rows."""

    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        (root / "Synthetic.lean").write_text(SYNTHETIC)
        proc = subprocess.run(
            [LeanEnv().resolved_lean(), "-o", "Synthetic.olean",
             "Synthetic.lean"], cwd=root, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 0, proc.stdout
        cls.root = root
        cls.env = LeanEnv(imports=("Synthetic",), lean_path=(str(root),),
                          workdir=root / "checks")
        pairs = [
            # 0-2: the three reproduced false promotions.
            CandidatePair("A.P", "B.Q", checks=(check(
                "iff", "∀ h : False, A.P ↔ B.Q", "fun h => False.elim h"),)),
            CandidatePair("A.P", "B.Qt", checks=(check(
                "separating", "∀ h : False, A.P ∧ ¬ B.Qt",
                "fun h => False.elim h"),)),
            CandidatePair("A.P0", "B.Q0", checks=(check(
                "iff", "A.P0 0 ↔ B.Q0 0",
                "⟨fun _ => trivial, fun _ => rfl⟩"),)),
            # 3-5: genuine full-domain / declaration-wide.
            CandidatePair("A.S", "B.T", checks=(check(
                "iff", "∀ x, A.S x ↔ B.T x", "fun x => eq_comm"),)),
            CandidatePair("A.S", "B.T", checks=(check(
                "propositional", "∀ x, A.S x = B.T x",
                "fun x => propext eq_comm"),)),
            CandidatePair("A.Two", "B.Two", same_body=True),
            # 6-7: separating witnesses, concrete and existential.
            CandidatePair("A.Pt", "A.Pf", checks=(check(
                "separating", "A.Pt 1 ∧ ¬ A.Pf 1", "⟨trivial, id⟩"),)),
            CandidatePair("A.Pt", "A.Pf", checks=(check(
                "separating", "∃ x, A.Pt x ∧ ¬ A.Pf x",
                "⟨1, trivial, id⟩"),)),
            # 8-10: conditional (iff kind, conditional kind, vacuous).
            CandidatePair("A.S", "B.T", checks=(check(
                "iff", "∀ h : 0 = 0, ∀ x, A.S x ↔ B.T x",
                "fun _ x => eq_comm"),)),
            CandidatePair("A.Pt", "B.Q0", checks=(check(
                "conditional", "0 = 0 → A.Pt 0 ∧ B.Q0 0",
                "fun _ => ⟨trivial, trivial⟩", hypotheses=("0 = 0",)),)),
            CandidatePair("A.P", "B.Q", checks=(check(
                "conditional", "False → (A.P ↔ B.Q)",
                "fun h => False.elim h", hypotheses=("False",)),)),
            # 11-13: specialized (partial, diagonal, universe).
            CandidatePair("A.Two", "B.Two", checks=(check(
                "iff", "∀ x, A.Two x 0 ↔ B.Two x 0", "fun x => Iff.rfl"),)),
            CandidatePair("A.Two", "B.Two", checks=(check(
                "iff", "∀ x, A.Two x x ↔ B.Two x x", "fun x => Iff.rfl"),)),
            CandidatePair("A.U", "B.V", checks=(check(
                "iff", "∀ x, @A.U.{0} x ↔ @B.V.{1} x",
                "fun x => ⟨fun _ => rfl, fun _ => rfl⟩"),)),
            # 14: same concrete universe on both heads: universe-specialized.
            CandidatePair("A.U", "B.V", checks=(check(
                "iff", "∀ x, @A.U.{0} x ↔ @B.V.{0} x",
                "fun x => Iff.rfl"),)),
            # 15-16: implicit/instance telescope full vs differing instance.
            CandidatePair("A.Imp", "B.Imp", checks=(check(
                "iff",
                "∀ {α : Type} [Inhabited α] (x : α), A.Imp x ↔ B.Imp x",
                "fun {α} _ x => Iff.rfl"),)),
            CandidatePair("A.Imp", "B.Imp", checks=(check(
                "iff",
                "∀ x : Nat, @A.Imp Nat instInhabitedNat x"
                " ↔ @B.Imp Nat ⟨0⟩ x",
                "fun x => ⟨fun _ => trivial, fun _ => trivial⟩"),)),
            # 17: universal separating body records no witness.
            CandidatePair("A.Pt", "A.Pf", checks=(check(
                "separating", "∀ x, A.Pt x ∧ ¬ A.Pf x",
                "fun x => ⟨trivial, id⟩"),)),
            # 18-20: kernel-checked only (exists-iff, differing explicit
            # arguments, conjunction labelled iff).
            CandidatePair("A.P0", "B.Q0", checks=(check(
                "iff", "∃ x, A.P0 x ↔ B.Q0 x",
                "⟨0, ⟨fun _ => trivial, fun _ => rfl⟩⟩"),)),
            CandidatePair("A.Pt", "B.Q0", checks=(check(
                "iff", "∀ x y, A.Pt x ↔ B.Q0 y",
                "fun x y => ⟨fun _ => trivial, fun _ => trivial⟩"),)),
            CandidatePair("A.Pt", "B.Q0", checks=(check(
                "iff", "∀ x, A.Pt x ∧ B.Q0 x",
                "fun x => ⟨trivial, trivial⟩"),)),
            # 21: unused extra binder is a recorded hypothesis.
            CandidatePair("A.S", "B.T", checks=(check(
                "iff", "∀ z : Nat, ∀ x, A.S x ↔ B.T x",
                "fun _ x => eq_comm"),)),
            # 22: specialized Eq.
            CandidatePair("A.P0", "B.Q0", checks=(check(
                "propositional", "A.P0 0 = B.Q0 0",
                "propext ⟨fun _ => trivial, fun _ => rfl⟩"),)),
            # 23: no-argument Prop declarations, full domain.
            CandidatePair("A.P", "B.Qt", checks=(check(
                "iff", "A.P ↔ B.Qt",
                "⟨fun _ => trivial, fun _ => trivial⟩"),)),
            # 24: universe-polymorphic rfl, declaration-wide.
            CandidatePair("A.U", "B.V", universe_count=1, same_body=True),
            # 25: specialized attempt does not block later full-domain.
            CandidatePair("A.S", "B.T", checks=(
                check("iff", "A.S 0 ↔ B.T 0", "Iff.rfl"),
                check("iff", "∀ x, A.S x ↔ B.T x", "fun x => eq_comm"))),
            # 26: vacuous attempt does not block later separating witness.
            CandidatePair("A.Pt", "A.Pf", checks=(
                check("separating", "∀ h : False, A.Pt 1 ∧ ¬ A.Pf 1",
                      "fun h => False.elim h"),
                check("separating", "A.Pt 1 ∧ ¬ A.Pf 1",
                      "⟨trivial, id⟩"))),
            # 27: conditional attempt does not outrank later full-domain.
            CandidatePair("A.S", "B.T", checks=(
                check("conditional", "0 = 0 → ∀ x, A.S x ↔ B.T x",
                      "fun _ x => eq_comm", hypotheses=("0 = 0",)),
                check("iff", "∀ x, A.S x ↔ B.T x", "fun x => eq_comm"))),
            # 28: permuted telescope binders are specialized, not full.
            CandidatePair("A.Two", "B.Two", checks=(check(
                "iff", "∀ x y, A.Two y x ↔ B.Two y x",
                "fun x y => Iff.rfl"),)),
            # 29: Empty hypothesis is vacuous like False.
            CandidatePair("A.P", "B.Q", checks=(check(
                "iff", "∀ h : Empty, A.P ↔ B.Q",
                "fun h => Empty.elim h"),)),
            # 30: Eq between the declarations themselves (funext).
            CandidatePair("A.S", "B.T", checks=(check(
                "propositional", "A.S = B.T",
                "funext (fun x => propext eq_comm)"),)),
            # 31: separating with negation first.
            CandidatePair("A.Pt", "A.Pf", checks=(check(
                "separating", "¬ A.Pf 1 ∧ A.Pt 1", "⟨id, trivial⟩"),)),
            # 32: conditional separating conclusion.
            CandidatePair("A.Pt", "A.Pf", checks=(check(
                "conditional", "0 = 0 → (A.Pt 1 ∧ ¬ A.Pf 1)",
                "fun _ => ⟨trivial, id⟩", hypotheses=("0 = 0",)),)),
            # 33: substituted argument expression is specialized.
            CandidatePair("A.Pt", "B.Q0", checks=(check(
                "iff", "∀ x, A.Pt (x + 1) ↔ B.Q0 (x + 1)",
                "fun x => Iff.rfl"),)),
        ]
        cls.result = verify_pairs(pairs, env=cls.env)
        cls.rows = cls.result.rows
        json.loads(cls.result.to_json())  # rows stay JSON-serialisable

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def assertRow(self, idx, cls, scope, promoted, unconditional, evidence):
        row = self.rows[idx]
        self.assertEqual(row["class"], cls, row)
        self.assertEqual(row["relation"], cls, row)
        self.assertEqual(row["scope"], scope, row)
        self.assertEqual(row["edge_promoted"], promoted, row)
        self.assertEqual(row["unconditional_edge_promoted"], unconditional,
                         row)
        self.assertEqual(row["evidence"], evidence, row)
        self.assertEqual(row["elaborated_export_status"], "ok", row)
        return row

    def test_reproduced_vacuous_iff_not_promoted(self):
        row = self.assertRow(0, "vacuous-no-promotion",
                             "vacuous-no-promotion", False, False,
                             "UNRESOLVED")
        self.assertTrue(row["vacuous_hypothesis"])
        self.assertEqual(len(row["elaborated_hypotheses"]), 1)
        self.assertTrue(row["elaborated_hypotheses"][0]["vacuous"])
        # The surface prefilter still (wrongly, by design) validates it;
        # it is recorded but does not gate promotion.
        self.assertTrue(row["surface_prefilter"]["validated"])
        self.assertFalse(row["attempts"][0]["contract_validated"])

    def test_reproduced_vacuous_separating_not_promoted(self):
        row = self.assertRow(1, "vacuous-no-promotion",
                             "vacuous-no-promotion", False, False,
                             "UNRESOLVED")
        self.assertTrue(row["vacuous_hypothesis"])
        self.assertIsNotNone(row["separating_witness"])

    def test_reproduced_specialized_iff_not_declaration_wide(self):
        row = self.assertRow(2, "specialized-agreement",
                             "specialized-agreement", False, False,
                             "UNRESOLVED")
        self.assertIsNotNone(row["specialized_arguments"])
        self.assertEqual(len(row["specialized_arguments"]), 1)
        self.assertTrue(row["surface_prefilter"]["validated"])

    def test_full_domain_iff_and_eq(self):
        self.assertRow(3, "proved-logical-iff",
                       "full-domain-logical-equivalence", True, True, "IFF")
        self.assertRow(4, "proved-propositional",
                       "full-domain-logical-equivalence", True, True,
                       "UNRESOLVED")

    def test_declaration_wide_rfl(self):
        self.assertRow(5, "exact-structural",
                       "declaration-wide-definitional", True, True, "RFL")
        row = self.assertRow(24, "exact-structural",
                             "declaration-wide-definitional", True, True,
                             "RFL")
        self.assertEqual(row["left_universes"], row["right_universes"])
        self.assertEqual(len(row["left_universes"]), 1)

    def test_separating_witnesses(self):
        row = self.assertRow(6, "verified-separating-counterexample",
                             "separating-witness", True, True, "SEPARATED")
        self.assertTrue(row["separating_witness"]["concrete_instance"])
        self.assertEqual(row["separating_witness"]["positive"], "A.Pt")
        self.assertEqual(row["separating_witness"]["negative"], "A.Pf")
        row = self.assertRow(7, "verified-separating-counterexample",
                             "separating-witness", True, True, "SEPARATED")
        self.assertFalse(row["separating_witness"]["concrete_instance"])
        self.assertEqual(
            len(row["separating_witness"]["existential_binders"]), 1)

    def test_conditional_promoted_only_as_conditional(self):
        row = self.assertRow(8, "conditional", "conditional-equivalence",
                             True, False, "UNRESOLVED")
        self.assertEqual(len(row["elaborated_hypotheses"]), 1)
        self.assertFalse(row["elaborated_hypotheses"][0]["vacuous"])
        row = self.assertRow(9, "conditional", "conditional-equivalence",
                             True, False, "UNRESOLVED")
        self.assertEqual(row["hypotheses"], ["0 = 0"])  # caller record kept
        self.assertEqual(len(row["elaborated_hypotheses"]), 1)

    def test_vacuous_conditional_kind(self):
        row = self.assertRow(10, "vacuous-no-promotion",
                             "vacuous-no-promotion", False, False,
                             "UNRESOLVED")
        self.assertTrue(row["vacuous_hypothesis"])

    def test_specialized_partial_diagonal_universe(self):
        for idx in (11, 12, 13):
            self.assertRow(idx, "specialized-agreement",
                           "specialized-agreement", False, False,
                           "UNRESOLVED")
        row = self.rows[13]
        self.assertNotEqual(row["left_universes"], row["right_universes"])
        self.assertEqual(row["left_universes"], [["0"]])
        self.assertEqual(row["right_universes"], [["s", ["0"]]])

    def test_same_universe_concrete_level_is_universe_specialized(self):
        # Phase 01 D3: the same concrete level on both heads (``.{0}``) is
        # agreement at that universe only, not a full-domain equivalence of
        # the universe-polymorphic declarations.
        row = self.assertRow(14, "specialized-agreement",
                             "specialized-agreement", False, False,
                             "UNRESOLVED")
        self.assertEqual(row["left_universes"], [["0"]])
        self.assertEqual(row["elaborated_contract"]["restriction"],
                         "universe-specialized")

    def test_implicit_telescope_full_vs_differing_instance(self):
        self.assertRow(15, "proved-logical-iff",
                       "full-domain-logical-equivalence", True, True, "IFF")
        row = self.assertRow(16, "specialized-agreement",
                             "specialized-agreement", False, False,
                             "UNRESOLVED")
        self.assertEqual(row["differing_implicit_positions"], [1])

    def test_universal_separating_is_conditional_not_witness(self):
        row = self.assertRow(17, "conditional", "conditional-equivalence",
                             True, False, "UNRESOLVED")
        self.assertEqual(row["elaborated_hypotheses"][0]["role"],
                         "universal")

    def test_kernel_checked_only_shapes(self):
        for idx in (18, 19, 20):
            self.assertRow(idx, "kernel-checked-statement",
                           "kernel-checked-statement", False, False,
                           "UNRESOLVED")

    def test_unused_binder_is_hypothesis(self):
        row = self.assertRow(21, "conditional", "conditional-equivalence",
                             True, False, "UNRESOLVED")
        self.assertEqual(len(row["elaborated_hypotheses"]), 1)

    def test_specialized_eq_and_no_arg_iff(self):
        self.assertRow(22, "specialized-agreement",
                       "specialized-agreement", False, False, "UNRESOLVED")
        self.assertRow(23, "proved-logical-iff",
                       "full-domain-logical-equivalence", True, True, "IFF")

    def test_demoted_attempts_do_not_block_or_outrank(self):
        row = self.assertRow(25, "proved-logical-iff",
                             "full-domain-logical-equivalence", True, True,
                             "IFF")
        self.assertEqual([a["scope"] for a in row["attempts"]],
                         ["specialized-agreement",
                          "full-domain-logical-equivalence"])
        row = self.assertRow(26, "verified-separating-counterexample",
                             "separating-witness", True, True, "SEPARATED")
        self.assertEqual([a["scope"] for a in row["attempts"]],
                         ["vacuous-no-promotion", "separating-witness"])
        row = self.assertRow(27, "proved-logical-iff",
                             "full-domain-logical-equivalence", True, True,
                             "IFF")
        self.assertEqual([a["scope"] for a in row["attempts"]],
                         ["conditional-equivalence",
                          "full-domain-logical-equivalence"])

    def test_permuted_empty_funext_reversed_conditional_substituted(self):
        self.assertRow(28, "specialized-agreement",
                       "specialized-agreement", False, False, "UNRESOLVED")
        row = self.assertRow(29, "vacuous-no-promotion",
                             "vacuous-no-promotion", False, False,
                             "UNRESOLVED")
        self.assertTrue(row["vacuous_hypothesis"])
        self.assertRow(30, "proved-propositional",
                       "full-domain-logical-equivalence", True, True,
                       "UNRESOLVED")
        row = self.assertRow(31, "verified-separating-counterexample",
                             "separating-witness", True, True, "SEPARATED")
        self.assertEqual(row["separating_witness"]["positive"], "A.Pt")
        self.assertEqual(row["separating_witness"]["negative"], "A.Pf")
        row = self.assertRow(32, "conditional", "conditional-equivalence",
                             True, False, "UNRESOLVED")
        self.assertIsNotNone(row["separating_witness"])
        self.assertRow(33, "specialized-agreement",
                       "specialized-agreement", False, False, "UNRESOLVED")

    def test_export_artifacts_written(self):
        workdir = self.root / "checks"
        self.assertTrue((workdir / "Checked.olean").exists())
        lines = (workdir / "elaborated_export.jsonl").read_text().splitlines()
        self.assertTrue(lines)
        for line in lines:
            self.assertIn("requested_name", json.loads(line))


@unittest.skipUnless(lean_available(), "no Lean binary available")
class TestExportUnavailableAndOpenNames(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = Path(cls.tmp.name)
        (root / "Synthetic.lean").write_text(SYNTHETIC)
        proc = subprocess.run(
            [LeanEnv().resolved_lean(), "-o", "Synthetic.olean",
             "Synthetic.lean"], cwd=root, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True)
        assert proc.returncode == 0, proc.stdout
        cls.root = root

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_export_unavailable_no_promotion_even_rfl(self):
        env = LeanEnv(imports=("Synthetic",), lean_path=(str(self.root),),
                      workdir=self.root / "checks-noexport",
                      export_ir_path=self.root / "NoSuchExportIR.lean")
        rows = verify_pairs([
            CandidatePair("A.Two", "B.Two", same_body=True),
            CandidatePair("A.S", "B.T", checks=(check(
                "iff", "∀ x, A.S x ↔ B.T x", "fun x => eq_comm"),)),
        ], env=env).rows
        for row in rows:
            self.assertEqual(row["class"], "kernel-checked-statement")
            self.assertEqual(row["scope"], "kernel-checked-statement")
            self.assertFalse(row["edge_promoted"])
            self.assertFalse(row["unconditional_edge_promoted"])
            self.assertEqual(row["evidence"], "UNRESOLVED")
            self.assertEqual(row["elaborated_export_status"], "unavailable")
            self.assertIn("export unavailable",
                          row["elaborated_contract"]["detail"])

    def test_short_names_under_open_validate_by_elaborated_identity(self):
        env = LeanEnv(imports=("Synthetic",), lean_path=(str(self.root),),
                      workdir=self.root / "checks-open",
                      preamble="open A B")
        row = verify_pairs([CandidatePair("A.S", "B.T", checks=(check(
            "iff", "∀ x, S x ↔ T x", "fun x => eq_comm"),))],
            env=env).rows[0]
        self.assertFalse(row["surface_prefilter"]["validated"])
        self.assertEqual(row["class"], "proved-logical-iff")
        self.assertEqual(row["scope"], "full-domain-logical-equivalence")
        self.assertTrue(row["edge_promoted"])


class TestPrefilterAndMissingRecords(unittest.TestCase):
    """Pure checks: prefilter demotion and missing-record behaviour."""

    def test_surface_prefilter_alone_would_validate_false_promotions(self):
        # Documents why the surface parser cannot gate promotion.
        for kind, statement, left, right in (
                ("iff", "∀ h : False, A.P ↔ B.Q", "A.P", "B.Q"),
                ("separating", "∀ h : False, A.P ∧ ¬ B.Qt", "A.P", "B.Qt"),
                ("iff", "A.P0 0 ↔ B.Q0 0", "A.P0", "B.Q0")):
            verdict = classify_statement_contract(kind, statement, left,
                                                  right)
            self.assertTrue(verdict.validated, statement)

    def test_missing_elaborated_record_never_promotes(self):
        verdict = classify_elaborated_contract(
            "rfl", "A.Two", "B.Two", True, None, None, None,
            export_detail="exporter missing")
        self.assertEqual(verdict.scope, "kernel-checked-statement")
        self.assertFalse(verdict.edge_promoted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
