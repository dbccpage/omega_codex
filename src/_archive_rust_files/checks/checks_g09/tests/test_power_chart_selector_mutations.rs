//! Statement mutations of `WitnessedDifference.PowerChartSelector` (DER-12300) that must fail
//! to compile.
//!
//! Each row makes a definition, a hypothesis or a conclusion false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_selector_picks_exponent_one",
        "    KeepsWeight w₀ w₁ p ↔ w₀ = w₁ ∧ p = 2 := by",
        "    KeepsWeight w₀ w₁ p ↔ w₀ = w₁ ∧ p = 1 := by",
    ),
    (
        "M02_selector_admits_exponent_zero",
        "theorem selector (w₀ w₁ : Int) (p : Nat) (hp : 1 ≤ p)",
        "theorem selector (w₀ w₁ : Int) (p : Nat) (hp : 0 ≤ p)",
    ),
    (
        "M03_selector_admits_zero_weight",
        "theorem selector (w₀ w₁ : Int) (p : Nat) (hp : 1 ≤ p) (h0 : 0 < w₀) (h1 : 0 < w₁) :",
        "theorem selector (w₀ w₁ : Int) (p : Nat) (hp : 1 ≤ p) (h0 : 0 ≤ w₀) (h1 : 0 < w₁) :",
    ),
    (
        "M04_scale_forced_to_one",
        "    (h0 : 0 < w₀) (h1 : 0 < w₁) (h : KeepsWeightAt w₀ w₁ p c) : c = 2 ∧ w₀ = w₁ := by",
        "    (h0 : 0 < w₀) (h1 : 0 < w₁) (h : KeepsWeightAt w₀ w₁ p c) : c = 1 ∧ w₀ = w₁ := by",
    ),
    (
        "M05_mixing_map_is_a_shear",
        "  ∀ a b : Int, G w₀ w₁ p (a + b) (a - b) = c * G w₀ w₁ p a b",
        "  ∀ a b : Int, G w₀ w₁ p (a + b) b = c * G w₀ w₁ p a b",
    ),
    (
        "M06_parseval_factor_three",
        "      = 4 * (x0.norm + x1.norm + x2.norm + x3.norm) := by",
        "      = 3 * (x0.norm + x1.norm + x2.norm + x3.norm) := by",
    ),
    (
        "M07_l1_replaced_by_squares",
        "theorem l1_does_not_keep : ¬ KeepsWeight 1 1 1 := by",
        "theorem l1_does_not_keep : ¬ KeepsWeight 1 1 2 := by",
    ),
    (
        "M08_unit_scale_replaced_by_two",
        "    ¬ KeepsWeightAt w₀ w₁ p 1 := by",
        "    ¬ KeepsWeightAt w₀ w₁ p 2 := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/PowerChartSelector.lean", "PowerChartSelectorMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
