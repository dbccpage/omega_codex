//! Statement mutations of `PhaseKernels.QuadraticCycle` (DER-11502) that must fail to compile.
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
        "M01_mode_zero_allowed",
        "theorem mode_period {p t k : Nat} (hp : IsPrime p) (hk : ¬ p ∣ k) :",
        "theorem mode_period {p t k : Nat} (hp : IsPrime p) :",
    ),
    (
        "M02_period_below_or_at_p",
        "(pos : 0 < t) (lt : t < p) :",
        "(pos : 0 < t) (lt : t ≤ p) :",
    ),
    (
        "M03_even_prime_allowed",
        "theorem realign_iff {p a e t k : Nat} (hp : IsPrime p) (odd : p % 2 = 1)\n",
        "theorem realign_iff {p a e t k : Nat} (hp : IsPrime p)\n",
    ),
    (
        "M04_period_four_at_p5",
        "theorem p5_a2 : pattern 5 2 = [false, false, false, false, true] := by decide",
        "theorem p5_a2 : pattern 5 2 = [false, false, false, true, true] := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/QuadraticCycle.lean", "QuadraticCycleMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 4);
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
