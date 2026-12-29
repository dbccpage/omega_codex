//! Statement mutations of `WitnessedDifference.WeightKeepingNotForced` (DER-12302) that must
//! fail to compile.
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
        "M01_output_parity_dropped",
        "  (t.1 - t.2) % 2 = 0 ∧ -(2 * n) ≤ t.1 + t.2 ∧ t.1 + t.2 ≤ 2 * n ∧",
        "  -(2 * n) ≤ t.1 + t.2 ∧ t.1 + t.2 ≤ 2 * n ∧",
    ),
    (
        "M02_additivity_without_sign_condition",
        "theorem r1_additive (x y : State) (h1 : 0 ≤ x.1 * y.1) (h2 : 0 ≤ x.2 * y.2) :",
        "theorem r1_additive (x y : State) (h1 : True) (h2 : 0 ≤ x.2 * y.2) :",
    ),
    (
        "M03_diagonal_reads_one",
        "theorem r1_table_11 : R1 (M (1, 1)) = 2 ∧ R1 (1, 1) = 2 := ⟨rfl, rfl⟩",
        "theorem r1_table_11 : R1 (M (1, 1)) = 2 ∧ R1 (1, 1) = 1 := ⟨rfl, rfl⟩",
    ),
    (
        "M04_mixing_is_the_swap",
        "def M (s : State) : State := (s.1 + s.2, s.1 - s.2)",
        "def M (s : State) : State := (s.2, s.1)",
    ),
    (
        "M05_unit_has_preimage",
        "theorem mix_not_onto : ¬ ∃ s : State, M s = (1, 0) := by",
        "theorem mix_not_onto : ¬ ∃ s : State, M s = (1, 1) := by",
    ),
    (
        "M06_mix_twice_is_identity",
        "theorem mix_twice (s : State) : M (M s) = (2 * s.1, 2 * s.2) := by",
        "theorem mix_twice (s : State) : M (M s) = (s.1, s.2) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/WeightKeepingNotForced.lean", "WeightKeepingNotForcedMutant.lean")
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
