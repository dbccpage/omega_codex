"""Statement mutations of CancellationCertificate that must fail to compile.

Each mutation changes one definition, one theorem statement or one fixture so that a stated
fact becomes false. A mutation that still compiles means the module did not carry the content
it claims. Gated like the other real-Lean mutation tests. The module imports nothing, so the
mutants compile with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/CancellationCertificate.lean"

MUTATIONS = {
    "M1_pair_block_not_opposite": [
        "  | x :: xs => x :: (-x) :: pairBlock xs\n",
        "  | x :: xs => x :: x :: pairBlock xs\n"
    ],
    "M2_domination_strict": [
        "def DominatedPos (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt (-v) l ≤ cnt v l\n",
        "def DominatedPos (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt (-v) l < cnt v l\n"
    ],
    "M3_certificate_drops_sign_condition": [
        "Rearr l (pairBlock pairs ++ res) ∧ (NonnegAll res ∨ NonposAll res)\n",
        "Rearr l (pairBlock pairs ++ res) ∧ True\n"
    ],
    "M4_wedge_total_wrong": [
        "theorem wedge_total : total wedge = 1 := by decide\n",
        "theorem wedge_total : total wedge = 2 := by decide\n"
    ],
    "M5_refusal_witness_changed": [
        "def refusal : List Int := [2, -1, -1]\n",
        "def refusal : List Int := [2, -1, -2]\n"
    ],
    "M6_control_certificate_wrong_residual": [
        "    Rearr [1, 2, -1] (pairBlock [1] ++ [2]) ∧ NonnegAll [2] := by\n",
        "    Rearr [1, 2, -1] (pairBlock [1] ++ [3]) ∧ NonnegAll [3] := by\n"
    ],
    "M7_iff_one_orientation_only": [
        "theorem certificate_iff_dominated (l : List Int) : Certificate l ↔ Dominated l :=\n",
        "theorem certificate_iff_dominated (l : List Int) : Certificate l ↔ DominatedPos l :=\n"
    ],
    "M8_perm_relation_off": [
        "theorem rearr_of_perm {l m : List Int} (h : l.Perm m) : Rearr l m := by\n",
        "theorem rearr_of_perm {l m : List Int} (h : l.Perm m) : Rearr l (0 :: m) := by\n"
    ],
    "M9_orientations_swapped": [
        "theorem pos_not_neg : DominatedPos [1] ∧ ¬ DominatedNeg [1] := by\n",
        "theorem pos_not_neg : DominatedNeg [1] ∧ ¬ DominatedPos [1] := by\n"
    ],
    "M10_delete_keeps_the_entry": [
        "  | x :: xs => if x = a then xs else x :: del a xs\n",
        "  | x :: xs => if x = a then x :: xs else x :: del a xs\n"
    ],
    "M11_find_positive_instead_of_negative": [
        "  | y :: ys => if y < 0 then some y else findNeg ys\n",
        "  | y :: ys => if 0 < y then some y else findNeg ys\n"
    ],
    "M12_count_weight_two": [
        "  | x :: xs => (if x = v then 1 else 0) + cnt v xs\n",
        "  | x :: xs => (if x = v then 2 else 0) + cnt v xs\n"
    ],
    "M13_refusal_total_wrong": [
        "theorem refusal_total : total refusal = 0 := by decide\n",
        "theorem refusal_total : total refusal = 1 := by decide\n"
    ],
    "M15_single_sign_needed_for_wrong_list": [
        "    (∃ p r : List Int, Rearr wedge (pairBlock p ++ r)) ∧ ¬ Certificate wedge :=\n",
        "    (∃ p r : List Int, Rearr wedge (pairBlock p ++ r)) ∧ ¬ Certificate [1, 2, -1] :=\n"
    ],
    "M16_nonpos_means_nonneg": [
        "def NonposAll (r : List Int) : Prop := ∀ x ∈ r, x ≤ 0\n",
        "def NonposAll (r : List Int) : Prop := ∀ x ∈ r, 0 ≤ x\n"
    ],
    "M17_dominated_neg_reversed": [
        "def DominatedNeg (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt v l ≤ cnt (-v) l\n",
        "def DominatedNeg (l : List Int) : Prop := ∀ v : Int, 0 < v → cnt (-v) l ≤ cnt v l\n"
    ],
    "M18_total_not_sum": [
        "def total (l : List Int) : Int := l.foldr (· + ·) 0\n",
        "def total (l : List Int) : Int := l.foldr (· - ·) 0\n"
    ],
    "M14_signless_trivial_with_extra_entry": [
        "theorem signless_certificate_trivial (l : List Int) : Rearr l (pairBlock [] ++ l) :=\n",
        "theorem signless_certificate_trivial (l : List Int) : Rearr l (pairBlock [] ++ (0 :: l)) :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CancellationCertificateMutationTests(unittest.TestCase):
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
            path = tmp / "CancellationCertificateMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
