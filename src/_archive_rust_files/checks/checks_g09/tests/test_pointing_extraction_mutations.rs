//! Statement mutations of PointingExtraction that must fail to compile.
//!
//! Ported from tests/test_pointing_extraction_mutations.py at dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08 (the
//! historical Python suite whose schema /1 receipt is kept in docs/gated_execution_receipts/).
//! The 6 mutations below are that suite's table, unchanged: label, text to replace,
//! replacement. Each makes a definition or theorem statement false; a mutant that still
//! compiles means the theorem did not carry the content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/PointingExtraction.lean", "PointingExtractionMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_single_edge_allows_loop",
        "  ∃ a b : X, a ≠ b ∧ ∀ x y, r x y ↔ x = a ∧ y = b",
        "  ∃ a b : X, ∀ x y, r x y ↔ x = a ∧ y = b",
    ),
    (
        "M2_priced_by_choice_into_bool",
        "theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoice :=",
        "theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoiceBool :=",
    ),
    (
        "M3_option_relation_forgets_R",
        "  fun u v => u = none ∧ ∃ y, v = some y ∧ R x y",
        "  fun u v => u = none ∧ ∃ y, v = some y",
    ),
    (
        "M4_one_occurrence_reversed",
        "    qRel s t x y ↔ x = s () ∧ y = t () :=",
        "    qRel s t x y ↔ x = t () ∧ y = s () :=",
    ),
    (
        "M5_search_returns_reversed_pair",
        "firstEdge g l = some (a, b) := by",
        "firstEdge g l = some (b, a) := by",
    ),
    (
        "M6_one_occurrence_always_single_edge",
        "    SingleEdge (qRel s t) ↔ s () ≠ t () := by",
        "    SingleEdge (qRel s t) ↔ True := by",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(MUTATIONS.len(), 6);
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
