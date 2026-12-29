//! Statement mutations of PairExcessCost that must fail to compile.
//!
//! Each mutation weakens, strengthens, or drops one hypothesis or conclusion of a
//! seed-22 cost or reachability theorem. A mutation that still compiles means the
//! theorem did not carry the content it claims. Gated like the other real-Lean
//! mutation tests.
//!
//! Ported from `tests/test_pair_excess_cost_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/WitnessedDifference/PairExcessCost.lean"],
    mutant_file: "PairExcessCostMutant.lean",
    lake_build: Some("WitnessedDifference.PairExcessCost"),
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_fewest_lower_bound_strict",
            source: 0,
            old: "      ∀ H k, Same H G → Reach empty H k → phi G ≤ k := by\n",
            new: "      ∀ H k, Same H G → Reach empty H k → phi G + 1 ≤ k := by\n",
        },
        Mutation {
            label: "M2_step_phi_never_rises",
            source: 0,
            old: "theorem Step.phi_le {G H : St} (st : Step G H) : phi H ≤ phi G + 1 := by\n",
            new: "theorem Step.phi_le {G H : St} (st : Step G H) : phi H ≤ phi G := by\n",
        },
        Mutation {
            label: "M3_step_returns",
            source: 0,
            old: "theorem Step.not_same {G H : St} (st : Step G H) : ¬ Same G H := by\n",
            new: "theorem Step.not_same {G H : St} (st : Step G H) : Same G H := by\n",
        },
        Mutation {
            label: "M4_two_changes_no_return",
            source: 0,
            old: "theorem two_changes_return : Reach oneTerm pairState 2 ∧ Same pairState oneTerm := by\n",
            new: "theorem two_changes_return : Reach oneTerm pairState 2 ∧ ¬ Same pairState oneTerm := by\n",
        },
        Mutation {
            label: "M5_fixture_phi_is_size",
            source: 0,
            old: "theorem fixture_phi_lt_size : phi pairState < pairState.size ∧ phi pairState = 1 := by\n",
            new: "theorem fixture_phi_lt_size : phi pairState < pairState.size ∧ phi pairState = 3 := by\n",
        },
        Mutation {
            label: "M6_phi_eq_excess_no_wf",
            source: 0,
            old: "theorem phi_eq_excess {G : St} (hw : G.WF) :\n",
            new: "theorem phi_eq_excess {G : St} :\n",
        },
        Mutation {
            label: "M7_reach_criterion_drop_empty_start",
            source: 0,
            old: "    ReachR G H ↔ 0 < H.n ∨ G.n = 0 := by\n",
            new: "    ReachR G H ↔ 0 < H.n := by\n",
        },
        Mutation {
            label: "M8_bridge_drop_term_count",
            source: 0,
            old: "    Same G H ↔ G.n = H.n ∧ WdpBatch4.Same22 (excess G) (excess H) :=\n",
            new: "    Same G H ↔ WdpBatch4.Same22 (excess G) (excess H) :=\n",
        },
        Mutation {
            label: "M9_first_change_stays_empty",
            source: 0,
            old: "theorem first_change_adds_term {H : St} (st : Step empty H) : H = empty.addTerm := by\n",
            new: "theorem first_change_adds_term {H : St} (st : Step empty H) : H = empty := by\n",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
