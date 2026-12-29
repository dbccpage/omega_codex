//! Statement mutations of TwonessSupply that must fail to compile.
//!
//! Ported from tests/test_twoness_supply_mutations.py at dfe9bdce495cbcc0385a20ba3cd8d5e2d246ea08 (the
//! historical Python suite whose schema /1 receipt is kept in docs/gated_execution_receipts/).
//! The 7 mutations below are that suite's table, unchanged: label, text to replace,
//! replacement. Each makes a definition or theorem statement false; a mutant that still
//! compiles means the theorem did not carry the content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { timeout: true, ..Harness::new("fm/lean/Math/WitnessedDifference/TwonessSupply.lean", "TwonessSupplyMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_related_without_irreflexivity",
        "    a ≠ b ↔ ∃ r : X → X → Prop, Irrefl r ∧ r a b := by",
        "    a ≠ b ↔ ∃ r : X → X → Prop, r a b := by",
    ),
    (
        "M2_unit_code_read_as_bool",
        "  | .unit => Unit\n",
        "  | .unit => Bool\n",
    ),
    (
        "M3_product_has_two",
        "theorem sum_two : Two (Unit ⊕ Unit) :=",
        "theorem sum_two : Two (Unit × Unit) :=",
    ),
    (
        "M4_forward_property_gives_equal_points",
        "      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a ≠ S.b := by",
        "      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a = S.b := by",
    ),
    (
        "M5_label_ends_without_an_occurrence",
        "↔ (Nonempty Oc → e0 ≠ e1) := by",
        "↔ e0 ≠ e1 := by",
    ),
    (
        "M6_prop_two_same_point",
        "theorem prop_two : Two Prop := ⟨False, True,",
        "theorem prop_two : Two Prop := ⟨True, True,",
    ),
    (
        "M7_separation_gives_excluded_middle",
        "theorem boolSeparation_wlem : BoolSeparation → WLEM := by",
        "theorem boolSeparation_wlem : BoolSeparation → WitnessedDifference.LocatedCellPrices.EM := by",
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
