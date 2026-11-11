"""Statement mutations of RelativeHolonomyBridge that must fail to compile.

Each mutation changes a definition, a bound, a constant or a theorem statement so that a
statement of the module becomes false. A mutation that still compiles means the theorem
did not carry the content it claims. The unmutated source is compiled first as a control:
without it a broken build would reject every mutant. Gated like the other real-Lean
mutation tests. The module imports WitnessedDifference.RelativePhaseWitness, so the
library build must exist under .lake/build/lib/lean.

Variants that are deliberately absent because the changed statement is still true:
- relaxing `d1 < N` or `d2 < N` to `≤ N` in gapCostN_attained (the residues 0 and N name
  the same point);
- adding range bounds to gapCostN_lower (the bound holds for all integers d1, d2);
- exchanging the two differences in hIntensity (the intensity is symmetric in the paths);
- a wrong entry in costOfIntensity6 (the statement that uses the table is an existence
  statement and stays true; only its proof would break);
- unreduced differences in the lower bound of min_cost_is_gapCostN (still a lower bound).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RelativeHolonomyBridge.lean"

MUTATIONS = {
    "M1_fixed_lift_A_bound_seven": [
        "    (∀ a : Int, 6 ≤ threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) a) ∧\n",
        "    (∀ a : Int, 7 ≤ threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) a) ∧\n"
    ],
    "M2_fixed_lift_minima_equal": [
        "    (∀ a : Int, 5 ≤ threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) a) ∧\n",
        "    (∀ a : Int, 6 ≤ threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) a) ∧\n"
    ],
    "M3_fixed_lift_B_attains_six": [
        "    threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) 2 = 5 := by\n",
        "    threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) 2 = 6 := by\n"
    ],
    "M4_multiples_never_zero": [
        "theorem mul_trichotomy (N m : Int) (hN : 0 < N) : N * m = 0 ∨ N ≤ N * m ∨ N * m ≤ -N := by\n",
        "theorem mul_trichotomy (N m : Int) (hN : 0 < N) : N ≤ N * m ∨ N * m ≤ -N := by\n"
    ],
    "M5_gap_without_wrap_around": [
        "  max (max (min d1 d2) (max d1 d2 - min d1 d2)) (N - max d1 d2)\n",
        "  max (min d1 d2) (max d1 d2 - min d1 d2)\n"
    ],
    "M6_cost_one_above_the_gap_formula": [
        "def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2\n",
        "def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2 + 1\n"
    ],
    "M7_attained_outside_the_residue_range": [
        "    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) :\n"
        "    ∃ n1 n2 n3 a : Int,\n",
        "    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) :\n"
        "    ∃ n1 n2 n3 a : Int,\n"
    ],
    "M8_attained_with_unreduced_differences": [
        "          gapCostN N ((k2 - k1) % N) ((k3 - k1) % N) := by\n",
        "          gapCostN N (k2 - k1) (k3 - k1) := by\n"
    ],
    "M9_minimum_at_order_zero": [
        "theorem min_cost_is_gapCostN (N k1 k2 k3 : Int) (hN : 0 < N) :\n",
        "theorem min_cost_is_gapCostN (N k1 k2 k3 : Int) :\n"
    ],
    "M10_shift_leaves_the_repair": [
        "        ((k3 - k1) % N + N * (n3 + (k3 - k1) / N)) (a - k1) := by\n",
        "        ((k3 - k1) % N + N * (n3 + (k3 - k1) / N)) a := by\n"
    ],
    "M11_second_difference_to_the_second_phase": [
        "  ((k.2.1 + 6 - k.1 % 6) % 6, (k.2.2 + 6 - k.1 % 6) % 6)\n",
        "  ((k.2.1 + 6 - k.1 % 6) % 6, (k.2.2 + 6 - k.2.1 % 6) % 6)\n"
    ],
    "M12_cycle_holonomy_mod_three": [
        "    ((relHol6 k).1 : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 6 ∧\n",
        "    ((relHol6 k).1 : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 3 ∧\n"
    ],
    "M13_image_misses_a_class": [
        "theorem relHol6_image (h : Nat × Nat) : (∃ k, relHol6 k = h) ↔ (h.1 < 6 ∧ h.2 < 6) := by\n",
        "theorem relHol6_image (h : Nat × Nat) : (∃ k, relHol6 k = h) ↔ (h.1 < 5 ∧ h.2 < 6) := by\n"
    ],
    "M28_fibres_larger_than_the_orbits": [
        "        ((k'.2.2 : Int) - k.2.2 - s) % 6 = 0 := by\n",
        "        ((k'.2.2 : Int) - k.2.2 - s) % 3 = 0 := by\n"
    ],
    "M14_class_cost_of_order_twelve": [
        "def hCost (h : Nat × Nat) : Int := gapCostN 6 h.1 h.2\n",
        "def hCost (h : Nat × Nat) : Int := gapCostN 12 h.1 h.2\n"
    ],
    "M15_class_intensity_drops_a_difference": [
        "def hIntensity (h : Nat × Nat) : Int := intensity3 (0, h.1, h.2)\n",
        "def hIntensity (h : Nat × Nat) : Int := intensity3 (0, 0, h.2)\n"
    ],
    "M16_half_turn_lifts": [
        "        hCost (relHol6 k) ≤\n"
        "          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a) ∧\n",
        "        hCost (relHol6 k) ≤\n"
        "          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 3 * n3) a) ∧\n"
    ],
    "M17_factor_bound_too_strong": [
        "          F (imageReport relHol6 k) ≤\n",
        "          F (imageReport relHol6 k) + 1 ≤\n"
    ],
    "M18_intensity_from_first_difference_alone": [
        "theorem intensity_factors_through_relHol6 : FactorsOnImage relHol6 intensity3 :=\n",
        "theorem intensity_factors_through_relHol6 :\n"
        "    FactorsOnImage (fun k => (relHol6 k).1) intensity3 :=\n"
    ],
    "M19_intensity_decoded_from_cost": [
        "    ¬ FactorsOnImage (fun k => hCost (relHol6 k)) intensity3 :=\n",
        "    FactorsOnImage (fun k => hCost (relHol6 k)) intensity3 :=\n"
    ],
    "M20_class_intensity_decoded_from_class_cost": [
        "theorem hIntensity_does_not_factor_through_hCost : ¬ FactorsOnImage hCost hIntensity :=\n",
        "theorem hIntensity_does_not_factor_through_hCost : FactorsOnImage hCost hIntensity :=\n"
    ],
    "M21_cost_two_fixes_the_intensity": [
        "    (hCost (relHol6 k) = 2 ∧ (intensity3 k = 3 ∨ intensity3 k = 4)) ∨\n",
        "    (hCost (relHol6 k) = 2 ∧ intensity3 k = 4) ∨\n"
    ],
    "M22_table_row_three": [
        "    (hCost (relHol6 k) = 3 ∧ intensity3 k = 1) ∨\n",
        "    (hCost (relHol6 k) = 3 ∧ intensity3 k = 2) ∨\n"
    ],
    "M23_holonomy_decoded_from_intensity": [
        "    FactorsOnImage intensity3 (fun k => hCost (relHol6 k)) := by\n",
        "    FactorsOnImage intensity3 relHol6 := by\n"
    ],
    "M24_decode_a_gauge_dependent_coordinate": [
        "    FactorsOnImage (fun p => (weights p, mix p, quad p)) (fun p => (relCos p, relSin p)) := by\n",
        "    FactorsOnImage (fun p => (weights p, mix p, quad p)) (fun p => (p.1.re, relSin p)) := by\n"
    ],
    "M25_norm_identity_sign": [
        "    relCos p * relCos p + relSin p * relSin p = (weights p).1 * (weights p).2 := by\n",
        "    relCos p * relCos p - relSin p * relSin p = (weights p).1 * (weights p).2 := by\n"
    ],
    "M26_coherence_factor_two": [
        "      4 * ((weights p).1 * (weights p).2) := by\n",
        "      2 * ((weights p).1 * (weights p).2) := by\n"
    ],
    "M27_refuse_a_realised_tuple": [
        "    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 3 := by\n",
        "    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 4 := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RelativeHolonomyBridgeMutationTests(unittest.TestCase):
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
            path = tmp / "RelativeHolonomyBridgeMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
