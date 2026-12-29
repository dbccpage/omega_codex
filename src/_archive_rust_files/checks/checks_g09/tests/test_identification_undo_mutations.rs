//! Statement mutations of IdentificationUndo that must fail to compile.
//!
//! Each mutation changes one theorem statement, one definition, one table entry or one
//! fixture so that a stated fact becomes false. A mutation that still compiles means the
//! module did not carry the content it claims. Gated like the other real-Lean mutation
//! tests. The module imports TwoRelationChangeCost, so the mutants compile
//! with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/WitnessedDifference/IdentificationUndo.lean", "IdentificationUndoMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_criterion_needs_both_bare",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∨ Bare G v :=\n",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∧ Bare G v :=\n",
    ),
    (
        "M2_criterion_only_left_bare",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∨ Bare G v :=\n",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u :=\n",
    ),
    (
        "M3_clearable_iff_not_bare",
        "Leftover.holds .clearable G (G.identify u v) ↔ Bare G u ∨ Bare G v := by\n",
        "Leftover.holds .clearable G (G.identify u v) ↔ ¬ (Bare G u ∨ Bare G v) := by\n",
    ),
    (
        "M4_uncleared_iff_bare",
        "↔ ¬ (Bare G u ∨ Bare G v) := by\n",
        "↔ (Bare G u ∨ Bare G v) := by\n",
    ),
    (
        "M5_between_fixture_without_assertion",
        "def twoBetween : St := ⟨2, [⟨.r, 0, 1⟩]⟩\n",
        "def twoBetween : St := ⟨2, []⟩\n",
    ),
    (
        "M6_two_empty_fixture_has_assertion",
        "def twoEmpty : St := ⟨2, []⟩\n",
        "def twoEmpty : St := ⟨2, [⟨.r, 0, 1⟩]⟩\n",
    ),
    (
        "M7_addition_leaves_size_plus_two",
        "  | .nothingLeft, G, H => H.size = G.size + 1\n",
        "  | .nothingLeft, G, H => H.size = G.size + 2\n",
    ),
    (
        "M8_removal_countermodel_is_wf",
        "theorem removal_needs_wf :\n    ¬ (⟨0, [⟨.r, 0, 0⟩]⟩ : St).WF ∧\n",
        "theorem removal_needs_wf :\n    (⟨0, [⟨.r, 0, 0⟩]⟩ : St).WF ∧\n",
    ),
    (
        "M9_bare_ignores_second_term",
        "def Bare (G : St) (u : Nat) : Prop := ∀ a ∈ G.A, a.x ≠ u ∧ a.y ≠ u\n",
        "def Bare (G : St) (u : Nat) : Prop := ∀ a ∈ G.A, a.x ≠ u\n",
    ),
    (
        "M10_undone_counts_change_from_start",
        "def Undone (G H : St) : Prop := ∃ K, Step H K ∧ Renaming K G\n",
        "def Undone (G H : St) : Prop := ∃ K, Step G K ∧ Renaming K G\n",
    ),
    (
        "M11_transposition_not_involution",
        "def swp (a b x : Nat) : Nat := if x = a then b else if x = b then a else x\n",
        "def swp (a b x : Nat) : Nat := if x = a then b else if x = b then b else x\n",
    ),
    (
        "M12_distinct_count_drops_by_two",
        "    ∀ l : List Nat, u ∈ l → v ∈ l → ndist (l.map h) < ndist l\n",
        "    ∀ l : List Nat, u ∈ l → v ∈ l → ndist (l.map h) + 1 < ndist l\n",
    ),
    (
        "M13_endpoints_drop_second_term",
        "  | a :: l => a.x :: a.y :: ends l\n",
        "  | a :: l => a.x :: ends l\n",
    ),
    (
        "M15_same_fixture_term_is_bare",
        "      ¬ (Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0 ∨ Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0) := by\n",
        "      (Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0 ∨ Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0) := by\n",
    ),
    (
        "M18_exclusive_cl_un_clearable_twice",
        "    ¬ (Leftover.holds .clearable G H ∧ Leftover.holds .uncleared G H) :=\n",
        "    ¬ (Leftover.holds .clearable G H ∧ Leftover.holds .clearable G H) :=\n",
    ),
    (
        "M19_removal_is_uncleared",
        "    ¬ Leftover.holds .nothingLeft G (G.remove a) ∧ ¬ Leftover.holds .uncleared G (G.remove a) :=\n",
        "    ¬ Leftover.holds .nothingLeft G (G.remove a) ∧ Leftover.holds .uncleared G (G.remove a) :=\n",
    ),
    (
        "M16_removal_uncleared",
        "    Leftover.holds .clearable G (G.remove a) := by\n",
        "    Leftover.holds .uncleared G (G.remove a) := by\n",
    ),
    (
        "M17_exclusive_nl_cl_swapped",
        "    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .clearable G H) :=\n",
        "    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .nothingLeft G H) :=\n",
    ),
    (
        "M14_exact_undo_one_side_only",
        "    (h : Step (G.identify u v) G) : Bare G u ∨ Bare G v :=\n",
        "    (h : Step (G.identify u v) G) : Bare G u :=\n",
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
