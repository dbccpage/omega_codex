//! Statement mutations of `PhaseKernels.SiteCost` (DER-11506) that must fail to compile.
//!
//! Each row makes a definition, a term or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_drift_without_two",
        "def drift (α β : Int → Int) (y : Int) : Int := β y - 2 * α y * y",
        "def drift (α β : Int → Int) (y : Int) : Int := β y - α y * y",
    ),
    (
        "M02_linear_coefficient_divisible",
        "      ↔ ((p : Int) ∣ A ∧ ¬ (p : Int) ∣ L) := by",
        "      ↔ ((p : Int) ∣ A ∧ (p : Int) ∣ L) := by",
    ),
    (
        "M03_bumped_rows_pair_to_zero",
        "(x : Int))) 3 ≠ 0 := by decide",
        "(x : Int))) 3 = 0 := by decide",
    ),
    (
        "M04_coefficients_sum_not_difference",
        "(y y' : Nat) (hy : y < p) (hy' : y' < p) : (p : Int) ∣ (α y - α y') := by",
        "(y y' : Nat) (hy : y < p) (hy' : y' < p) : (p : Int) ∣ (α y + α y') := by",
    ),
    (
        "M05_zero_coefficient_allowed",
        "(h2 : ¬ (p : Int) ∣ 2) (a b : Int) (ha : ¬ (p : Int) ∣ a) (y y' : Int)",
        "(h2 : ¬ (p : Int) ∣ 2) (a b : Int) (y y' : Int)",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/SiteCost.lean", "SiteCostMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 5);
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
