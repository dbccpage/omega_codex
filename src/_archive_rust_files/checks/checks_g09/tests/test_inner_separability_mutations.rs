//! Statement mutations of `WitnessedDifference.InnerSeparability` (DER-12304) that must fail to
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
        "M01_split_dropped",
        "    (hq : ∀ z, 0 ≤ q z) (hs : Split q) (h : MixLaw q p k) :",
        "    (hq : ∀ z, 0 ≤ q z) (hs : True) (h : MixLaw q p k) :",
    ),
    (
        "M02_scale_three",
        "    0 ≤ q (1, 0) ∧ (∀ m n, q (m, n) = q (1, 0) * (m * m + n * n)) ∧ (p = 2 * k ∨ q (1, 0) = 0) := by",
        "    0 ≤ q (1, 0) ∧ (∀ m n, q (m, n) = q (1, 0) * (m * m + n * n)) ∧ (p = 3 * k ∨ q (1, 0) = 0) := by",
    ),
    (
        "M03_m_law_forces_square",
        "theorem m_law_iff (A D C : Int) : MLaw A D C ↔ C = A - D := by",
        "theorem m_law_iff (A D C : Int) : MLaw A D C ↔ C = A ∧ D = 0 := by",
    ),
    (
        "M04_mprime_law_keeps_cross_term",
        "theorem mprime_law_iff (A D C : Int) : MPrimeLaw A D C ↔ A = C ∧ D = 0 := by",
        "theorem mprime_law_iff (A D C : Int) : MPrimeLaw A D C ↔ A = C := by",
    ),
    (
        "M05_certificate_one_equality",
        "    (h1 : qf A D C (1, 1) = 2 * qf A D C (1, 0)) (h2 : qf A D C (1, 1) = qf A D C (1, 0) + qf A D C (0, 1)) :",
        "    (h1 : qf A D C (1, 1) = 2 * qf A D C (1, 0)) (h2 : True) :",
    ),
    (
        "M06_mod3_is_square",
        "      ¬ ∃ w : Int, ∀ m n, q3 (m, n) = w * (m * m + n * n) := by",
        "      ∃ w : Int, ∀ m n, q3 (m, n) = w * (m * m + n * n) := by",
    ),
    (
        "M07_inner_law_without_positive_k",
        "      (¬ ∃ w : Int, ∀ z, qf 1 0 2 z = w * norm z) ∧ ∀ p k : Int, 0 < k → ¬ MixLaw (qf 1 0 2) p k := by",
        "      (¬ ∃ w : Int, ∀ z, qf 1 0 2 z = w * norm z) ∧ ∀ p k : Int, 0 ≤ k → ¬ MixLaw (qf 1 0 2) p k := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/InnerSeparability.lean", "InnerSeparabilityMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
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
