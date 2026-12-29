//! Statement mutations of `PhaseKernels.TransferSums` (DER-11508) that must fail to compile.
//!
//! Each row makes a headline statement, a term or a fixture value false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_trace_bound_reversed",
        "(tr n (mpow n T m)).natAbs ≤ ntr n (npow n (absM T) m) :=",
        "ntr n (npow n (absM T) m) ≤ (tr n (mpow n T m)).natAbs :=",
    ),
    (
        "M02_entry_bound_strict",
        "∀ i j, (mpow n T m i j).natAbs ≤ npow n (absM T) m i j := by",
        "∀ i j, (mpow n T m i j).natAbs < npow n (absM T) m i j := by",
    ),
    (
        "M03_nonneg_on_diagonal_only",
        "theorem nonneg_equal (n : Nat) (T : Mat) (hT : ∀ i j, 0 ≤ T i j) (m : Nat) :",
        "theorem nonneg_equal (n : Nat) (T : Mat) (hT : ∀ i j, 0 ≤ T i i) (m : Nat) :",
    ),
    (
        "M04_no_negative_paths",
        "count (-8) = 6",
        "count (-8) = 0",
    ),
    (
        "M05_sums_equal_at_three",
        "(tr 3 (mpow 3 T3 3)).natAbs < ntr 3",
        "(tr 3 (mpow 3 T3 3)).natAbs = ntr 3",
    ),
    (
        "M06_eigenvalue_positive",
        "sumTo 3 (fun k => T3 i k * 1) = -1 := by decide",
        "sumTo 3 (fun k => T3 i k * 1) = 1 := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/TransferSums.lean", "TransferSumsMutant.lean") }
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
