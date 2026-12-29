//! Statement mutations of LocatedCellPrices that must fail to compile.
//!
//! Ported from tests/test_located_cell_prices_mutations.py at dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08 (the
//! historical Python suite whose schema /1 receipt is kept in docs/gated_execution_receipts/).
//! The 7 mutations below are that suite's table, unchanged: label, text to replace,
//! replacement. Each makes a definition or theorem statement false; a mutant that still
//! compiles means the theorem did not carry the content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean", "LocatedCellPricesMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_cell_a_priced_by_em_alone",
        "theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ BoolComp :=",
        "theorem cell_a_bl_iff : (∀ S : Setting, A S → Bl S) ↔ EM :=",
    ),
    (
        "M2_boolcomp_is_em_alone",
        "theorem boolComp_iff : BoolComp ↔ EM ∧ UniqueChoiceBool :=",
        "theorem boolComp_iff : BoolComp ↔ EM :=",
    ),
    (
        "M3_located_schema_priced_by_em",
        "Located (obsApart O)) ↔ WLEM ∧ UniqueChoiceBool :=\n  located_schema_iff_negBoolComp",
        "Located (obsApart O)) ↔ EM ∧ UniqueChoiceBool :=\n  located_schema_iff_negBoolComp",
    ),
    (
        "M4_level_relation_not_oriented",
        "Prop := ¬ lvl p u ∧ lvl p v",
        "Prop := lvl p u ∧ lvl p v",
    ),
    (
        "M5_two_point_relation_with_loop",
        "fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0 ∧ P)",
        "fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1 ∧ P)",
    ),
    (
        "M6_edge_schema_on_the_diagonal",
        "(h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a b)) : EM := by",
        "(h : ∀ (X : Type) (a b : X), a ≠ b → Located (edge a a)) : EM := by",
    ),
    (
        "M7_negated_comprehension_doubly_negated",
        "∃ f : X → Bool, ∀ x, ¬ p x ↔ f x = true\n",
        "∃ f : X → Bool, ∀ x, ¬ ¬ p x ↔ f x = true\n",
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
