//! Statement mutations of `WitnessedDifference.UnitCalibration` (DER-12305) that must fail to
//! compile.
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
        "M01_homogeneous_dropped",
        "theorem homogeneous_cannot_fix (Law : (P → Int) → Prop) (hh : Homogeneous Law) (w₀ : Int)",
        "theorem homogeneous_cannot_fix (Law : (P → Int) → Prop) (hh : True) (w₀ : Int)",
    ),
    (
        "M02_coprime_any_weight",
        "theorem coprime_count_iff (w : Int) : CoprimeCount (qw w) ↔ w = 1 := by",
        "theorem coprime_count_iff (w : Int) : CoprimeCount (qw w) ↔ 0 < w := by",
    ),
    (
        "M03_marks_everywhere",
        "theorem square_eq_mark_on_unit_box (m n : Int) (hm : -1 ≤ m ∧ m ≤ 1) (hn : -1 ≤ n ∧ n ≤ 1) :",
        "theorem square_eq_mark_on_unit_box (m n : Int) (hm : -1 ≤ m ∧ m ≤ 2) (hn : -1 ≤ n ∧ n ≤ 1) :",
    ),
    (
        "M04_exchange_any_weights",
        "theorem exchange_iff (wj wk : Int) : (∀ z, qw wj z = qw wk z) ↔ wj = wk := by",
        "theorem exchange_iff (wj wk : Int) : (∀ z, qw wj z = qw wk z) ↔ 0 < wj := by",
    ),
    (
        "M05_calibration_zero_denominator",
        "theorem calibration_unique (D t w₁ w₂ : Int) (hD : D ≠ 0) (h₁ : w₁ * D = t) (h₂ : w₂ * D = t) :",
        "theorem calibration_unique (D t w₁ w₂ : Int) (hD : True) (h₁ : w₁ * D = t) (h₂ : w₂ * D = t) :",
    ),
    (
        "M06_ratio_to_marks_is_one",
        "theorem ratio_to_marks_reads_w (w : Int) : qw w (1, 0) = w * L (1, 0) := by",
        "theorem ratio_to_marks_reads_w (w : Int) : qw w (1, 0) = L (1, 0) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/UnitCalibration.lean", "UnitCalibrationMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 6);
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
