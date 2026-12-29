//! Statement mutations of BinaryVisibility that must fail to compile.
//!
//! Each mutation changes one statement, definition, hypothesis or fixture so that a stated
//! fact becomes false. A mutation that still compiles means the module did not carry the
//! content it claims. Gated like the other real-Lean mutation tests. The module imports
//! RungIso, so the mutants compile with plain `lean` against the built library
//! (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/BinaryVisibility.lean", "BinaryVisibilityMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_visible_self_clause_crossed",
        "    (¬ (derivableRung r (f, [u, u]) ↔ derivableRung r (f, [v, v])) ∨\n",
        "    (¬ (derivableRung r (f, [u, u]) ↔ derivableRung r (f, [v, u])) ∨\n",
    ),
    (
        "M2_binary_arity_at_most_two",
        "def Binary (r : RungRegime) : Prop := ∀ a ∈ r.forms, a = 2\n",
        "def Binary (r : RungRegime) : Prop := ∀ a ∈ r.forms, a ≤ 2\n",
    ),
    (
        "M3_wfCtx_binary_drops_column_shape",
        "∃ w, w < r.data ∧ (c.slots = [none, some w] ∨ c.slots = [some w, none])) :=\n",
        "∃ z, z < r.data ∧ (c.slots = [none, some w])) :=\n",
    ),
    (
        "M4_collapsed_iff_visible",
        "    collapsed r u v ↔ ¬ Visible r u v := by\n",
        "    collapsed r u v ↔ Visible r u v := by\n",
    ),
    (
        "M5_rows_columns_drops_admitted_y",
        "theorem visible_iff_rows_columns {r : RungRegime} {u v : Nat} (hu : u < r.data)\n    (hv : v < r.data) :\n",
        "theorem visible_iff_rows_columns {r : RungRegime} {u v : Nat} (hu : u < r.data) :\n",
    ),
    (
        "M6_A_separable_drops_irreflexivity",
        "    (hlink : derivableRung r (f, [a, b])) (hself : ¬ derivableRung r (f, [b, b])) :\n    separable r a b :=\n",
        "    (hlink : derivableRung r (f, [a, b])) (hself : derivableRung r (f, [b, b])) :\n    separable r a b :=\n",
    ),
    (
        "M7_bothLinks_theorem_names_everyPair",
        "theorem bothLinks_separable : separable bothLinks 0 1 ∧",
        "theorem bothLinks_separable : separable everyPair 0 1 ∧",
    ),
    (
        "M8_everyPair_missing_pair",
        "(0, [0, 1]), (0, [1, 0]), (0, [1, 1])]\n",
        "(0, [0, 1]), (0, [1, 0])]\n",
    ),
    (
        "M9_ternary_fixture_no_instance",
        "def ternaryForm : RungRegime := ⟨2, [3], [(0, [0, 0, 1])], [], []⟩\n",
        "def ternaryForm : RungRegime := ⟨2, [3], [], [], []⟩\n",
    ),
    (
        "M10_unary_fixture_made_binary",
        "def unaryForm : RungRegime := ⟨2, [1], [(0, [0])], [], []⟩\n",
        "def unaryForm : RungRegime := ⟨2, [2], [(0, [0])], [], []⟩\n",
    ),
    (
        "M11_needs_admitted_wrong_datum",
        "    Visible (pairRegime [(0, [5, 5])]) 5 0 ∧\n",
        "    Visible (pairRegime [(0, [5, 5])]) 0 0 ∧\n",
    ),
    (
        "M13_A_separable_rev_same_endpoint",
        "    separable r b a := by\n",
        "    separable r b b := by\n",
    ),
    (
        "M14_row_context_three_slots",
        "(hw : w < r.data) : wfCtx r ⟨f, [none, some w]⟩ :=\n",
        "(hw : w < r.data) : wfCtx r ⟨f, [none, none, some w]⟩ :=\n",
    ),
    (
        "M15_column_context_no_hole",
        "(hw : w < r.data) : wfCtx r ⟨f, [some w, none]⟩ :=\n",
        "(hw : w < r.data) : wfCtx r ⟨f, [some w, some w]⟩ :=\n",
    ),
    (
        "M16_visible_of_ctx_drops_wf",
        "    (hc : wfCtx r c)\n    (hne :",
        "    (hne :",
    ),
    (
        "M17_noPair_separable",
        "theorem noPair_collapsed : collapsed noPair 0 1 ∧",
        "theorem noPair_collapsed : separable noPair 0 1 ∧",
    ),
    (
        "M18_pair_regime_two_forms",
        "RungRegime := ⟨2, [2], is, [], []⟩\n",
        "RungRegime := ⟨2, [2, 3], is, [], []⟩\n",
    ),
    (
        "M19_iff_gap_conjunction",
        "    (h : ¬ (A ↔ C)) : ¬ (B ↔ C) ∨ ¬ (A ↔ B) := by\n",
        "    (h : ¬ (A ↔ C)) : ¬ (B ↔ C) ∧ ¬ (A ↔ B) := by\n",
    ),
    (
        "M20_slots_shape_wrong_column",
        "(sl = [none, some w] ∨ sl = [some w, none])) := by\n",
        "(sl = [none, some w] ∨ sl = [some w, some w])) := by\n",
    ),
    (
        "M21_needs_admitted_rev_wrong_datum",
        "    Visible (pairRegime [(0, [5, 5])]) 0 5 ∧\n",
        "    Visible (pairRegime [(0, [5, 5])]) 0 0 ∧\n",
    ),
    (
        "M12_witness_wrong_pair",
        "    derivableRung everyPair (0, [0, 1]) ∧ collapsed everyPair 0 1 :=\n",
        "    derivableRung everyPair (0, [0, 2]) ∧ collapsed everyPair 0 1 :=\n",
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
