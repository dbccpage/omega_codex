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

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile;
it does not show why. For the mutants in WITNESSES the test also shows that the mutated
statement elaborates and is false: it appends to the mutant one `example : False` that
applies the mutated theorem itself to a concrete counterexample and closes the goal with
`decide` (or with an existing no-decoder lemma). The mutated theorem enters the
environment even though its proof fails, so the example type-checks only if the mutated
statement elaborates as written and the named instance of it is refuted. The test then
requires every error of the mutant to lie before the appended block. A mutant whose
statement did not elaborate, or whose counterexample is wrong, fails the test instead of
counting as rejected. The other mutants change a definition, a modulus or a bound inside a
longer statement; for them the evidence is the failed compile only.
"""
import re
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
        "   ⟨(k.2.2 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)\n",
        "   ⟨(k.2.2 + 6 - k.2.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)\n"
    ],
    "M12_cycle_holonomy_mod_three": [
        "    ((relHol6 k).1.val : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 6 ∧\n",
        "    ((relHol6 k).1.val : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 3 ∧\n"
    ],
    "M13_image_representative_shifted": [
        "theorem relHol6_image (h : RelativeHolonomy6) : relHol6 (0, h.1.val, h.2.val) = h := by\n",
        "theorem relHol6_image (h : RelativeHolonomy6) : relHol6 (1, h.1.val, h.2.val) = h := by\n"
    ],
    "M28_fibres_larger_than_the_orbits": [
        "        ((k'.2.2 : Int) - k.2.2 - s) % 6 = 0 := by\n",
        "        ((k'.2.2 : Int) - k.2.2 - s) % 3 = 0 := by\n"
    ],
    "M14_class_cost_of_order_twelve": [
        "def hCost (h : RelativeHolonomy6) : Int := gapCostN 6 h.1.val h.2.val\n",
        "def hCost (h : RelativeHolonomy6) : Int := gapCostN 12 h.1.val h.2.val\n"
    ],
    "M15_class_intensity_drops_a_difference": [
        "def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, h.1.val, h.2.val)\n",
        "def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, 0, h.2.val)\n"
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
    "M29_cost_positive_on_every_class": [
        "theorem hCost_nonneg (h : RelativeHolonomy6) : 0 ≤ hCost h := by\n",
        "theorem hCost_nonneg (h : RelativeHolonomy6) : 1 ≤ hCost h := by\n"
    ],
    "M30_nonneg_on_untyped_pairs": [
        "theorem hCost_nonneg (h : RelativeHolonomy6) : 0 ≤ hCost h := by\n"
        "  unfold hCost\n",
        "theorem hCost_nonneg (h : Nat × Nat) : 0 ≤ gapCostN 6 h.1 h.2 := by\n"
        "  show 0 ≤ gapCostN 6 h.1 h.2\n"
    ],
    "M31_gap_nonneg_without_upper_bound": [
        "    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) : 0 ≤ gapCostN N d1 d2 := by\n",
        "    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) : 0 ≤ gapCostN N d1 d2 := by\n"
    ],
    "M37_gap_nonneg_without_lower_bound": [
        "    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) : 0 ≤ gapCostN N d1 d2 := by\n",
        "    (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) : 0 ≤ gapCostN N d1 d2 := by\n"
    ],
    "M32_norm_additive": [
        "theorem eNorm_mul (z w : Eis) : eNorm (eMul z w) = eNorm z * eNorm w := by\n",
        "theorem eNorm_mul (z w : Eis) : eNorm (eMul z w) = eNorm z + eNorm w := by\n"
    ],
    "M33_shift_by_one_more_sixth": [
        "theorem sixthRoot_add (k s : Nat) : sixthRoot (k + s) = eMul (sixthRoot s) (sixthRoot k) := by\n",
        "theorem sixthRoot_add (k s : Nat) : sixthRoot (k + s) = eMul (sixthRoot (s + 1)) (sixthRoot k) := by\n"
    ],
    "M34_sixth_root_norm_two": [
        "theorem sixthRoot_norm (k : Nat) : eNorm (sixthRoot k) = 1 := by\n",
        "theorem sixthRoot_norm (k : Nat) : eNorm (sixthRoot k) = 2 := by\n"
    ],
    "M35_any_factor_keeps_the_norm": [
        "theorem eNorm_unit_mul (u z : Eis) (hu : eNorm u = 1) : eNorm (eMul u z) = eNorm z := by\n",
        "theorem eNorm_unit_mul (u z : Eis) : eNorm (eMul u z) = eNorm z := by\n"
    ],
    "M36_shift_on_two_paths_only": [
        "    intensity3 (k.1 + s, k.2.1 + s, k.2.2 + s) = intensity3 k := by\n",
        "    intensity3 (k.1 + s, k.2.1 + s, k.2.2) = intensity3 k := by\n"
    ],
    "M38_reduction_with_the_wrong_sign": [
        "  ⟨-z.c7, z.c0, z.c1, z.c2, z.c3 + z.c7, z.c4, z.c5, z.c6⟩\n",
        "  ⟨-z.c7, z.c0, z.c1, z.c2, z.c3 - z.c7, z.c4, z.c5, z.c6⟩\n"
    ],
    "M39_root_of_order_twelve": [
        "    root24Pow 24 = cyc24Const 1 ∧\n",
        "    root24Pow 12 = cyc24Const 1 ∧\n"
    ],
    "M40_order6_through_the_wrong_power": [
        "    intensity24 (0, 4 * d1.val, 4 * d2.val) = cyc24Const (hIntensity (d1, d2)) := by\n",
        "    intensity24 (0, 3 * d1.val, 3 * d2.val) = cyc24Const (hIntensity (d1, d2)) := by\n"
    ],
    "M41_pair_intensities_differ": [
        "    intensity24 (0, 0, 8) = cyc24Const 3 ∧ intensity24 (0, 3, 9) = cyc24Const 3 := by\n",
        "    intensity24 (0, 0, 8) = cyc24Const 3 ∧ intensity24 (0, 3, 9) = cyc24Const 4 := by\n"
    ],
    "M42_pair_costs_equal": [
        "theorem minCost24_pair : minCost24 (0, 0, 8) = 8 ∧ minCost24 (0, 3, 9) = 9 := by\n",
        "theorem minCost24_pair : minCost24 (0, 0, 8) = 8 ∧ minCost24 (0, 3, 9) = 8 := by\n"
    ],
    "M44_order24_lifts_by_half_turns":
        "absurd ((minCost24_is_min (0, 0, 12)).1 0 0 (-1) 0) (by decide)",
    "M43_cost_decoded_from_intensity_order24": [
        "    ¬ FactorsOnImage intensity24 minCost24 :=\n",
        "    FactorsOnImage intensity24 minCost24 :=\n"
    ],
    "M44_order24_lifts_by_half_turns": [
        "        minCost24 k ≤ threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 24 * n3) a) ∧\n",
        "        minCost24 k ≤ threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 12 * n3) a) ∧\n"
    ],
    "M27_refuse_a_realised_tuple": [
        "    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 3 := by\n",
        "    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 4 := by\n"
    ]
}


# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    "M1_fixed_lift_A_bound_seven": "absurd (fixed_lift_minima_differ.1 2) (by decide)",
    "M2_fixed_lift_minima_equal": "absurd (fixed_lift_minima_differ.2.2.1 2) (by decide)",
    "M3_fixed_lift_B_attains_six": "absurd fixed_lift_minima_differ.2.2.2 (by decide)",
    "M4_multiples_never_zero": "absurd (mul_trichotomy 1 0 (by decide)) (by decide)",
    "M13_image_representative_shifted": "absurd (relHol6_image (0, 0)) (by decide)",
    "M19_intensity_decoded_from_cost":
        "absurd intensity_does_not_factor_through_min_cost "
        "(equal_report_opposite_decision_no_decoder _ intensity3 (0, 0, 2) (0, 1, 2) "
        "(by decide) (by decide))",
    "M20_class_intensity_decoded_from_class_cost":
        "absurd hIntensity_does_not_factor_through_hCost "
        "(equal_report_opposite_decision_no_decoder hCost hIntensity (0, 2) (1, 2) "
        "(by decide) (by decide))",
    "M21_cost_two_fixes_the_intensity":
        "absurd (cost_intensity_table_order6 (0, 0, 2)) (by decide)",
    "M22_table_row_three": "absurd (cost_intensity_table_order6 (0, 0, 3)) (by decide)",
    "M29_cost_positive_on_every_class": "absurd (hCost_nonneg (0, 0)) (by decide)",
    "M30_nonneg_on_untyped_pairs": "absurd (hCost_nonneg (7, 7)) (by decide)",
    "M31_gap_nonneg_without_upper_bound":
        "absurd (gapCostN_nonneg 6 0 100 (by decide) (by decide) (by decide)) (by decide)",
    "M37_gap_nonneg_without_lower_bound":
        "absurd (gapCostN_nonneg 6 (-10) 0 (by decide) (by decide) (by decide)) (by decide)",
    "M32_norm_additive": "absurd (eNorm_mul (1, 0) (1, 0)) (by decide)",
    "M33_shift_by_one_more_sixth": "absurd (sixthRoot_add 0 0) (by decide)",
    "M34_sixth_root_norm_two": "absurd (sixthRoot_norm 0) (by decide)",
    "M35_any_factor_keeps_the_norm": "absurd (eNorm_unit_mul (2, 0) (1, 0)) (by decide)",
    "M36_shift_on_two_paths_only": "absurd (intensity3_shift (0, 0, 0) 3) (by decide)",
    "M39_root_of_order_twelve": "absurd root24_order.1 (by decide)",
    "M40_order6_through_the_wrong_power": "absurd (intensity24_order6 0 1) (by decide)",
    "M41_pair_intensities_differ": "absurd intensity24_pair.2 (by decide)",
    "M42_pair_costs_equal": "absurd minCost24_pair.2 (by decide)",
    "M44_order24_lifts_by_half_turns":
        "absurd ((minCost24_is_min (0, 0, 12)).1 0 0 (-1) 0) (by decide)",
    "M43_cost_decoded_from_intensity_order24":
        "absurd min_cost_does_not_factor_through_intensity_order24 "
        "(equal_report_opposite_decision_no_decoder intensity24 minCost24 (0, 0, 8) (0, 3, 9) "
        "(by decide) (by decide))",
}

WITNESS_HEADER = (
    "\n-- witness block\n"
    "namespace WitnessedDifference.RelativeHolonomyBridge\n"
    "open WitnessedDifference.ProposalAdmissionBridge\n"
    "open WitnessedDifference.RelativePhaseWitness\n"
)
ERROR_LINE = re.compile(r"RelativeHolonomyBridgeMutant\.lean:(\d+):\d+: error")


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

    def test_witness_labels_name_mutations(self):
        self.assertTrue(set(WITNESSES) <= set(MUTATIONS), set(WITNESSES) - set(MUTATIONS))

    def test_witnessed_mutants_are_false_statements(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                old, new = MUTATIONS[label]
                mutant = self.original.replace(old, new, 1)
                block_start = mutant.count("\n") + 2
                text = (mutant + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.RelativeHolonomyBridge\n")
                result = self._compile(text)
                out = result.stdout + result.stderr
                lines = [int(n) for n in ERROR_LINE.findall(out)]
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                self.assertTrue(lines, label + ": no located error\n" + out)
                self.assertLess(max(lines), block_start,
                                label + ": the witness does not refute the mutated "
                                "statement (inconclusive)\n" + out)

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
