"""Statement mutations of ScopedAuthorization that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false. Gated like the other real-Lean mutation tests; the module imports
FamilyKnowledge, so plain `lean` with `LEAN_PATH=.lake/build/lib/lean` compiles the mutants.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ScopedAuthorization.lean"

MUTATIONS = {
    "M1_assert_iff_wrong_side": [
        "    respond D Q s = .assert ↔ Knows D Q s := by\n",
        "    respond D Q s = .assert ↔ ¬ Knows D Q s := by\n"
    ],
    "M2_demurral_pair_equal_claim": [
        "    ∃ x y, (x, y) ∈ R ∧ x ∈ D ∧ y ∈ D ∧ SigEq Q x y ∧ s x ≠ s y := by\n",
        "    ∃ x y, (x, y) ∈ R ∧ x ∈ D ∧ y ∈ D ∧ SigEq Q x y ∧ s x = s y := by\n"
    ],
    "M3_demurred_total_wrong_mark": [
        "    (∀ x, x ∈ D → demurred D Q s x ≠ 0) ↔ Knows D Q s := by\n",
        "    (∀ x, x ∈ D → demurred D Q s x ≠ 1) ↔ Knows D Q s := by\n"
    ],
    "M4_demurred_unshifted": [
        "  if Settled D Q s x then s x + 1 else 0\n",
        "  if Settled D Q s x then s x else 0\n"
    ],
    "M5_refuses_residual_true": [
        "    (hr : Residual D Q s x y) : A D Q s = false := by\n",
        "    (hr : Residual D Q s x y) : A D Q s = true := by\n"
    ],
    "M6_scoped_sound_dropped": [
        "theorem scoped_sound_le_knowsB {A : Rule} (h : ScopedSound A) :\n",
        "theorem scoped_sound_le_knowsB {A : Rule} :\n"
    ],
    "M7_auth_not_correctness_empty_allowed": [
        "theorem authorization_not_correctness (D : List Nat) (Q : List (Nat → Nat)) (hD : D ≠ []) :\n",
        "theorem authorization_not_correctness (D : List Nat) (Q : List (Nat → Nat)) :\n"
    ],
    "M8_determination_not_truth_dropped_nonempty": [
        "theorem determination_not_truth (D : List Nat) (Q : List (Nat → Nat)) (hD : D ≠ []) :\n",
        "theorem determination_not_truth (D : List Nat) (Q : List (Nat → Nat)) :\n"
    ],
    "M9_truth_target_not_member": [
        "    (ht : t ∈ Q) (hc : Agrees D q t) : Knows D Q q := by\n",
        "    (hc : Agrees D q t) : Knows D Q q := by\n"
    ],
    "M10_apart_persists_refuted": [
        "    (h : outcome Q (.apart x y) = .supported) : outcome Q' (.apart x y) = .supported := by\n",
        "    (h : outcome Q (.apart x y) = .supported) : outcome Q' (.apart x y) = .refuted := by\n"
    ],
    "M11_same_survives_iff_wrong": [
        "    (∀ Q', Extends Q Q' → SigEq Q' x y) ↔ x = y := by\n",
        "    (∀ Q', Extends Q Q' → SigEq Q' x y) ↔ x ≠ y := by\n"
    ],
    "M12_identity_fixture_flipped": [
        "    sameRel [] 0 1 = true ∧ sameRel [fun z => z] 0 1 = false := by\n",
        "    sameRel [] 0 1 = true ∧ sameRel [fun z => z] 0 1 = true := by\n"
    ],
    "M13_same_refuted_for_equal_data": [
        "theorem same_never_established {x y : Nat} (hxy : x ≠ y) (Q : List (Nat → Nat)) :\n",
        "theorem same_never_established {x y : Nat} (Q : List (Nat → Nat)) :\n"
    ],
    "M14_same_never_supported_wrong_outcome": [
        "    outcome Q (.same x y) ≠ .supported := by\n",
        "    outcome Q (.same x y) ≠ .refuted := by\n"
    ],
    "M15_apart_never_refuted_wrong_outcome": [
        "    outcome Q (.apart x y) ≠ .refuted := by\n",
        "    outcome Q (.apart x y) ≠ .supported := by\n"
    ],
    "M16_same_refuted_persists_unresolved": [
        "    (h : outcome Q (.same x y) = .refuted) : outcome Q' (.same x y) = .refuted := by\n",
        "    (h : outcome Q (.same x y) = .refuted) : outcome Q' (.same x y) = .unresolved := by\n"
    ],
    "M17_agreement_known_without_target": [
        "    (ht : t ∈ Q) (hq : Knows D Q q) : Knows D Q (agreeQ q t) := by\n",
        "    (hq : Knows D Q q) : Knows D Q (agreeQ q t) := by\n"
    ],
    "M18_demurred_else_branch_datum": [
        "  if Settled D Q s x then s x + 1 else 0\n",
        "  if Settled D Q s x then s x + 1 else x\n"
    ],
    "M19_further_question_unnegated": [
        "    Knows [0, 1] [] (fun _ => 0) ∧ ¬ Knows [0, 1] [] (agreeQ (fun _ => 0) (fun x => x)) := by\n",
        "    Knows [0, 1] [] (fun _ => 0) ∧ Knows [0, 1] [] (agreeQ (fun _ => 0) (fun x => x)) := by\n"
    ],
    "M20_knowsB_sound_for_always_true": [
        "theorem knowsB_scoped_sound : ScopedSound knowsB :=\n",
        "theorem knowsB_scoped_sound : ScopedSound (fun _ _ _ => true) :=\n"
    ],
    "M21_respond_demur_iff_wrong_side": [
        "    respond D Q s = .demur (residualsL D Q s) ↔ ¬ Knows D Q s := by\n",
        "    respond D Q s = .demur (residualsL D Q s) ↔ Knows D Q s := by\n"
    ],
    "M22_empty_carrier_gap_unnegated": [
        "    ¬ ∃ q t : Nat → Nat, Knows [] Q q ∧ Knows [] Q t ∧ ¬ Agrees [] q t :=\n",
        "    ∃ q t : Nat → Nat, Knows [] Q q ∧ Knows [] Q t ∧ ¬ Agrees [] q t :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ScopedAuthorizationMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "ScopedAuthorizationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
