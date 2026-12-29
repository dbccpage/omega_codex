//! Statement mutations of RelativePhaseWitness that must fail to compile.
//!
//! Each mutation changes a definition, a bound, a constant or a theorem statement so that a
//! statement of the module becomes false. A mutation that still compiles means the theorem
//! did not carry the content it claims. The unmutated source is compiled first as a control:
//! without it a broken build would reject every mutant. Gated like the other real-Lean
//! mutation tests. The module imports WitnessedDifference.ProposalAdmissionBridge,
//! WitnessedDifference.PhaseMultiplicity and WitnessedDifference.CycleL1Minimum, so the
//! library build must exist under .lake/build/lib/lean.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/RelativePhaseWitness.lean", "RelativePhaseWitnessMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_weights_decode_mix",
        "theorem weights_do_not_determine_mix : ¬ FactorsOnImage weights mix :=\n",
        "theorem weights_do_not_determine_mix : FactorsOnImage weights mix :=\n",
    ),
    (
        "M2_report_already_contains_quad",
        "    ¬ FactorsOnImage (fun p => (weights p, mix p)) quad :=\n",
        "    ¬ FactorsOnImage (fun p => (weights p, mix p, quad p)) quad :=\n",
    ),
    (
        "M3_interference_factor_three",
        "    mix p = (weights p).1 + (weights p).2 + 2 * relCos p := by\n",
        "    mix p = (weights p).1 + (weights p).2 + 3 * relCos p := by\n",
    ),
    (
        "M4_quadrature_sign",
        "    quad p = (weights p).1 + (weights p).2 - 2 * relSin p := by\n",
        "    quad p = (weights p).1 + (weights p).2 + 2 * relSin p := by\n",
    ),
    (
        "M5_decode_a_gauge_dependent_coordinate",
        "      (fun p => (2 * relCos p, 2 * relSin p)) := by\n",
        "      (fun p => (p.1.re, 2 * relSin p)) := by\n",
    ),
    (
        "M6_two_cycle_holonomy_sum",
        "theorem two_cycle_hol (x1 x2 : Int) : hol 2 (pot [x1, -x2]) = x1 - x2 := by\n",
        "theorem two_cycle_hol (x1 x2 : Int) : hol 2 (pot [x1, -x2]) = x1 + x2 := by\n",
    ),
    (
        "M7_two_edge_bound_too_strong",
        "    (∀ u, qabs (x1 - x2) ≤ cost 2 (fun _ => 1) (pot [x1, -x2]) u) ∧\n",
        "    (∀ u, qabs (x1 - x2) + 1 ≤ cost 2 (fun _ => 1) (pot [x1, -x2]) u) ∧\n",
    ),
    (
        "M8_triple_A_bound_three",
        "    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a) ∧\n",
        "    (∀ n1 n2 n3 a : Int, 3 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a) ∧\n",
    ),
    (
        "M9_triple_B_bound_three",
        "    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧\n",
        "    (∀ n1 n2 n3 a : Int, 3 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧\n",
    ),
    (
        "M10_triple_A_attains_one",
        "    threeEdgeCost 0 0 2 0 = 2 := by\n",
        "    threeEdgeCost 0 0 2 0 = 1 := by\n",
    ),
    (
        "M11_triple_B_wrong_repair",
        "    threeEdgeCost 0 1 2 1 = 2 := by\n",
        "    threeEdgeCost 0 1 2 0 = 2 := by\n",
    ),
    (
        "M12_half_turn_lifts",
        "    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a) ∧\n",
        "    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 3 * n3) a) ∧\n",
    ),
    (
        "M13_intensities_swapped",
        "theorem three_path_intensities : intensity3 (0, 0, 2) = 3 ∧ intensity3 (0, 1, 2) = 4 := by\n",
        "theorem three_path_intensities : intensity3 (0, 0, 2) = 4 ∧ intensity3 (0, 1, 2) = 3 := by\n",
    ),
    (
        "M14_equal_cost_equal_intensity",
        "    intensity3 (0, 0, 2) ≠ intensity3 (0, 1, 2) :=\n",
        "    intensity3 (0, 0, 2) = intensity3 (0, 1, 2) :=\n",
    ),
    (
        "M15_table_period_three",
        "    (∀ k, sixthRoot (k + 6) = sixthRoot k) ∧\n",
        "    (∀ k, sixthRoot (k + 3) = sixthRoot k) ∧\n",
    ),
    (
        "M16_table_half_turn_is_one",
        "    sixthRoot 3 = (-1, 0) ∧\n",
        "    sixthRoot 3 = (1, 0) ∧\n",
    ),
    (
        "M17_quad_without_quarter_turn",
        "def quad (p : GaussianInt × GaussianInt) : Int := mix (p.1, gmul gi p.2)\n",
        "def quad (p : GaussianInt × GaussianInt) : Int := mix (p.1, p.2)\n",
    ),
    (
        "M18_relsin_without_conjugate",
        "def relSin (p : GaussianInt × GaussianInt) : Int := (gmul (gconj p.1) p.2).im\n",
        "def relSin (p : GaussianInt × GaussianInt) : Int := (gmul p.1 p.2).im\n",
    ),
    (
        "M19_norm_sign",
        "def eNorm (z : Eis) : Int := z.1 * z.1 - z.1 * z.2 + z.2 * z.2\n",
        "def eNorm (z : Eis) : Int := z.1 * z.1 + z.1 * z.2 + z.2 * z.2\n",
    ),
    (
        "M20_cost_drops_an_edge",
        "def threeEdgeCost (x1 x2 x3 a : Int) : Int := qabs (x1 - a) + qabs (x2 - a) + qabs (x3 - a)\n",
        "def threeEdgeCost (x1 x2 x3 a : Int) : Int := qabs (x1 - a) + qabs (x2 - a)\n",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}
