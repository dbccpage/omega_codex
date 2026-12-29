//! Statement mutations of TwoRelationChangeCost that must fail to compile.
//!
//! Each mutation changes one theorem statement, a definition or a negative fixture so that the
//! statement becomes false. A mutation that still compiles means the theorem did not carry the
//! content it claims. Gated like the other real-Lean mutation tests. The module imports
//! WitnessedDifference.PairExcessCost, so the library build must be on LEAN_PATH.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/WitnessedDifference/TwoRelationChangeCost.lean", "TwoRelationChangeCostMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_minimum_off_by_one",
        "theorem fewest_changes_size {g : St} (hw : g.WF) : IsMin (Reach empty g) g.size :=",
        "theorem fewest_changes_size {g : St} (hw : g.WF) : IsMin (Reach empty g) (g.size + 1) :=",
    ),
    (
        "M2_step_parity_even",
        "(G.size + H.size) % 2 = 1 := by",
        "(G.size + H.size) % 2 = 0 := by",
    ),
    (
        "M3_reach_parity_odd",
        "(G.size + H.size + k) % 2 = 0 := by",
        "(G.size + H.size + k) % 2 = 1 := by",
    ),
    (
        "M4_additivity_wrong_total",
        "c = a + total q.other g :=",
        "c = a + total q g :=",
    ),
    (
        "M5_parts_sum_without_terms",
        "a + b = c + g.n :=",
        "a + b = c :=",
    ),
    (
        "M6_addition_raises_by_two",
        "theorem addStep_size {G H : St} (h : AddStep G H) : H.size = G.size + 1 := by",
        "theorem addStep_size {G H : St} (h : AddStep G H) : H.size = G.size + 2 := by",
    ),
    (
        "M7_shortest_length_too_long",
        "{k : Nat} (r : Reach empty g k) (hk : k = g.size) :",
        "{k : Nat} (r : Reach empty g k) (hk : k = g.size + 2) :",
    ),
    (
        "M8_criterion_drops_empty_start",
        "(∃ k, ReachOn p G H k) ↔ 0 < H.n ∨ G.n = 0 := by",
        "(∃ k, ReachOn p G H k) ↔ 0 < H.n := by",
    ),
    (
        "M9_bad_state_made_well_formed",
        "def badState : St := ⟨0, [⟨.r, 0, 0⟩]⟩",
        "def badState : St := ⟨1, [⟨.r, 0, 0⟩]⟩",
    ),
    (
        "M10_pair_state_size_wrong",
        "have hs : pairState.size = 3 := by decide",
        "have hs : pairState.size = 2 := by decide",
    ),
    (
        "M11_one_term_fixture_size",
        "have e'' : oneTerm.size = 1 := by decide",
        "have e'' : oneTerm.size = 2 := by decide",
    ),
    (
        "M12_part_decided_by_wrong_criterion",
        "(∃ k, Reach G H k) ↔ ∃ k, ReachOn (isOn q) (part q G) (part q H) k := by",
        "(∃ k, Reach G H k) ↔ ∃ k, ReachOn (isOn q) (part q H) (part q G) k := by",
    ),
    (
        "M13_exact_vs_result_wrong_result_cost",
        "      (∃ H, Same H pairState ∧ Reach empty H 1) ∧",
        "      (∃ H, Same H pairState ∧ Reach empty H 0) ∧",
    ),
    (
        "M14_part_minimum_off_by_one",
        "    IsMin (ReachOn (isOn q) empty (part q g)) (part q g).size := by",
        "    IsMin (ReachOn (isOn q) empty (part q g)) ((part q g).size + 1) := by",
    ),
    (
        "M15_restricted_class_not_smaller",
        "      ¬ StepOn (isOn .r) oneTerm (oneTerm.add ⟨.s, 0, 0⟩) := by",
        "      ¬ StepOn (isOn .s) oneTerm (oneTerm.add ⟨.s, 0, 0⟩) := by",
    ),
    (
        "M16_hp_fixture_atom_is_r",
        "  refine ⟨⟨1, [⟨.s, 0, 0⟩]⟩, ?_, Or.inl (by decide), ?_⟩",
        "  refine ⟨⟨1, [⟨.r, 0, 0⟩]⟩, ?_, Or.inl (by decide), ?_⟩",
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
