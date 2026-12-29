//! Statement mutations of HornAbovePointConverse that must fail to compile.
//!
//! Ported from tests/test_horn_above_point_converse_mutations.py at dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08 (the
//! historical Python suite whose schema /1 receipt is kept in docs/gated_execution_receipts/).
//! The 7 mutations below are that suite's table, unchanged: label, text to replace,
//! replacement. Each makes a definition or theorem statement false; a mutant that still
//! compiles means the theorem did not carry the content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean", "HornAbovePointConverseMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_conclusion_irrefl_clause",
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=\n",
        "    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r irreflClause :=\n",
    ),
    (
        "M2_seed_at_the_other_corner",
        "def seed : Bool → Bool → Bool := fun u v => !u && !v",
        "def seed : Bool → Bool → Bool := fun u v => u && v",
    ),
    (
        "M3_update_adds_nothing",
        "  fun u v => g u v || (u == u' && v == v')",
        "  fun u v => g u v",
    ),
    (
        "M4_below_reversed",
        "  ∀ u v, g u v = true → r (emb x y u) (emb x y v)",
        "  ∀ u v, g u v = true → r (emb x y v) (emb x y u)",
    ),
    (
        "M5_violation_with_true_head",
        "  (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ ¬ c.head.eval (tbl g) u v",
        "  (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ c.head.eval (tbl g) u v",
    ),
    (
        "M6_count_grows",
        "    falseCount (upd g u' v') < falseCount g := by",
        "    falseCount g < falseCount (upd g u' v') := by",
    ),
    (
        "M7_embedding_swapped",
        "fun u => cond u y x",
        "fun u => cond u x y",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 7);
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
