//! Statement mutations of BornNormalizationLaws (DER-9701) that must fail to compile.
//!
//! The 12 mutations below each make a theorem statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it. They cover the normalization laws (M01, M02), the finite l1 defect
//! (M03, M04), the natural-power identity and the witness-root strict step (M05, M06), the
//! parametric Hadamard witness (M07 to M09, M12) and the trace form (M10, M11).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness {
    timeout: true,
    ..Harness::new("fm/lean/Math/WitnessedDifference/BornNormalizationLaws.lean", "BornNormalizationLawsMutant.lean")
};

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M01_normalized_weight_strictly_below_one",
        "0 ≤ normalizedWeight indices w i ∧ normalizedWeight indices w i ≤ 1 := by",
        "0 ≤ normalizedWeight indices w i ∧ normalizedWeight indices w i < 1 := by",
    ),
    (
        "M02_scale_invariance_without_a_nonzero_scale",
        "(ha : a ≠ 0) (nonzero : sectorTotal indices w ≠ 0) (i : I) :",
        "(nonzero : sectorTotal indices w ≠ 0) (i : I) :",
    ),
    (
        "M03_zero_defect_iff_every_pair_has_opposite_signs",
        "l1Defect L = 0 ↔ ∀ p ∈ L, ¬ OppositeSigns p := by",
        "l1Defect L = 0 ↔ ∀ p ∈ L, OppositeSigns p := by",
    ),
    (
        "M04_positive_defect_iff_every_pair_has_opposite_signs",
        "0 < l1Defect L ↔ ∃ p ∈ L, OppositeSigns p := by",
        "0 < l1Defect L ↔ ∀ p ∈ L, OppositeSigns p := by",
    ),
    (
        "M05_power_sum_at_exponent_zero",
        "(n : Nat) (positive : 0 < n) :",
        "(n : Nat) (positive : 0 ≤ n) :",
    ),
    (
        "M06_strict_step_at_exponent_one",
        "(p : Nat) (hp : 2 ≤ p) (a b : Int) (ha : 0 < a) (hb : 0 < b)",
        "(p : Nat) (hp : 1 ≤ p) (a b : Int) (ha : 0 < a) (hb : 0 < b)",
    ),
    (
        "M07_imbalance_doubled",
        "= 2 * (x * y) * mixTotal x y := by",
        "= 4 * (x * y) * mixTotal x y := by",
    ),
    (
        "M08_flip_distance_halved",
        "8 * ((x * x) * (y * y)) * (mixTotal x y * mixTotal x y) := by",
        "4 * ((x * x) * (y * y)) * (mixTotal x y * mixTotal x y) := by",
    ),
    (
        "M09_branch_distances_with_a_wrong_denominator",
        "(mixTotal x y * localMass x y) * (mixTotal x y * localMass x y) := by",
        "(mixTotal x y * localMass x y) * (mixTotal x y * mixTotal x y) := by",
    ),
    (
        "M10_frobenius_representative_without_the_half",
        "f sigmaX / 2, f sigmaY / 2⟩ H := by",
        "f sigmaX, f sigmaY / 2⟩ H := by",
    ),
    (
        "M11_rank_one_pairing_with_a_sign_error",
        "(x1 * v1 - y1 * u1 + x2 * v2 - y2 * u2) * (x1 * v1 - y1 * u1 + x2 * v2 - y2 * u2) := by",
        "(x1 * v1 + y1 * u1 + x2 * v2 - y2 * u2) * (x1 * v1 + y1 * u1 + x2 * v2 - y2 * u2) := by",
    ),
    (
        "M12_hadamard_certificate_without_nonzero_product",
        "theorem hadamard_mixing_certificate {x y : Int} (hxy : x * y ≠ 0) :",
        "theorem hadamard_mixing_certificate {x y : Int} :",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 12);
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail_parallel(MUTATIONS);
}
