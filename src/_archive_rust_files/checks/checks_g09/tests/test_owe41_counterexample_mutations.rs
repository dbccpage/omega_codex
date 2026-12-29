//! Statement mutations of Owe41Counterexample (DER-503) that must fail to compile.
//!
//! Each mutation changes a fixture value or a theorem statement of
//! `fm/lean/WitnessedDifference/Owe41Counterexample.lean` so that it becomes false. A mutation
//! that still compiles means the refutation of OWE-41 as worded did not carry the content it
//! claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness {
    timeout: true,
    ..Harness::new("fm/lean/WitnessedDifference/Owe41Counterexample.lean", "Owe41CounterexampleMutant.lean")
};

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_cost_of_clearedRev_is_three",
        "theorem clearedRev_cost : costA clearedRev = 4 := by",
        "theorem clearedRev_cost : costA clearedRev = 3 := by",
    ),
    (
        "M2_counterexample_asserts_a_run",
        "    ¬ ∃ n, Reach17 givenA clearedRev n ∧ n + 3 = costA clearedRev := by",
        "    ∃ n, Reach17 givenA clearedRev n ∧ n + 3 = costA clearedRev := by",
    ),
    (
        "M3_counterexample_shifts_the_bound",
        "    ¬ ∃ n, Reach17 givenA clearedRev n ∧ n + 3 = costA clearedRev := by",
        "    ¬ ∃ n, Reach17 givenA clearedRev n ∧ n + 2 = costA clearedRev := by",
    ),
    (
        "M4_clearedRev_has_a_one",
        "    clearedRev.a = 0 ∧ (clearedRev.b = 0 ∨ clearedRev.b = 1) := by",
        "    clearedRev.a = 1 ∧ (clearedRev.b = 0 ∨ clearedRev.b = 1) := by",
    ),
    (
        "M5_owe41_as_worded_holds",
        "    ¬ ∀ g : St, St.WF g → LoopFree g → g.a = 0 → (g.b = 0 ∨ g.b = 1) →",
        "    ∀ g : St, St.WF g → LoopFree g → g.a = 0 → (g.b = 0 ∨ g.b = 1) →",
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
