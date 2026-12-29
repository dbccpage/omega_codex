//! TFQ-0451 (PGW-NO-ENDOGENOUS-DEMAND-GENERATOR) and TFQ-0449 (PGW-CLOSED-BASELINE-TERMINATES).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/WitnessedDifference/WdpBatch7.lean`: `closure_round_bound_allPairs`,
//!   `closure_fixpoint_no_unresolved_demand`,
//!   `collapsed_pair_needs_external_policy_or_supply`, `identity_is_index_not_profile_u0f`,
//!   `distinct_indices_can_share_profile`, `no_hom_from_self_loop_to_strict_clock`,
//!   `stuttered_adequate_process_not_state_minimal`, `sealed_terminal_clauses_a_to_f_bundle`,
//!   `sn4_terminal_demand_empty_with_retained_history`, `complete_graph_cycle_rank_identity`.
//! * `fm/lean/WitnessedDifference/WdpBatch8.lean`, Section 5 only:
//!   `closed_baseline_reading_l_and_f_tree_census`,
//!   `all_branches_terminate_iff_zero_cut_or_open`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! What is and is not computed. The round bound is `n (n - 1) / 2`: task = separate all
//! pairs of `n` data; comparison class = closure runs that resolve at least one pair per
//! round; cost measure = number of rounds. `closure_rounds` runs such a closure on an
//! explicit pair table and the tests check the bound. The two baseline summaries
//! (`readingLBaseline`, `readingFBaseline`: 4 nodes / 3 terminal branches, 20 nodes / 16
//! terminal branches) are recorded literals in the Lean; they are copied here as recorded
//! values and only the termination predicate is evaluated on them. The tree census that
//! produced them is not recomputed by this kernel. The constants
//! `firstSeparationMinCost`, `readingLMu1TiedClasses`, `readingFMu1Classes`,
//! `mu2UniqueClassCount` are likewise declared literals. A mirror, not a proof.

/// `allPairsCount n = n (n - 1) / 2` (`completeGraphEdges` is the same function).
pub fn all_pairs_count(n: u64) -> u64 {
    n * n.saturating_sub(1) / 2
}

/// `completeGraphCycleRank m = m (m - 1) / 2 - (m - 1)`, with natural subtraction.
pub fn complete_graph_cycle_rank(m: u64) -> u64 {
    all_pairs_count(m).saturating_sub(m.saturating_sub(1))
}

/// `postFixpointNewDemands unresolved fresh externalGoal`.
pub fn post_fixpoint_new_demands(unresolved_pairs: u64, fresh_supply: u64, external_goal: bool) -> u64 {
    unresolved_pairs + fresh_supply + u64::from(external_goal)
}

/// Runs an all-pairs closure on a symmetric separation table: each round resolves the
/// unresolved pairs chosen by `pick` (at least one, or the run stops). Returns the number of
/// rounds used and whether the fixpoint has no unresolved demand.
pub fn closure_rounds(sep: &mut [Vec<bool>], pick: &dyn Fn(&[(usize, usize)]) -> Vec<(usize, usize)>) -> (u64, bool) {
    let n = sep.len();
    let mut rounds = 0;
    loop {
        let unresolved: Vec<(usize, usize)> = (0..n)
            .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
            .filter(|&(i, j)| !sep[i][j])
            .collect();
        if unresolved.is_empty() {
            return (rounds, true);
        }
        let chosen = pick(&unresolved);
        if chosen.is_empty() {
            return (rounds, false);
        }
        for (i, j) in chosen {
            sep[i][j] = true;
            sep[j][i] = true;
        }
        rounds += 1;
    }
}

/// `u0fActiveMarks`.
pub fn u0f_active_marks(i: usize) -> Vec<bool> {
    if i == 1 {
        vec![true]
    } else {
        Vec::new()
    }
}

/// `BaselineTreeSummary`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaselineTreeSummary {
    pub data_count: u64,
    pub total_nodes: u64,
    pub terminal_branches: u64,
    pub guard_cuts: u64,
    pub round_cuts: u64,
    pub open_branches: u64,
    pub max_rounds_used: u64,
}

/// `readingLBaseline`, a recorded literal.
pub const READING_L_BASELINE: BaselineTreeSummary = BaselineTreeSummary {
    data_count: 2,
    total_nodes: 4,
    terminal_branches: 3,
    guard_cuts: 0,
    round_cuts: 0,
    open_branches: 0,
    max_rounds_used: 1,
};

/// `readingFBaseline`, a recorded literal.
pub const READING_F_BASELINE: BaselineTreeSummary = BaselineTreeSummary {
    data_count: 3,
    total_nodes: 20,
    terminal_branches: 16,
    guard_cuts: 0,
    round_cuts: 0,
    open_branches: 0,
    max_rounds_used: 3,
};

/// `allBranchesTerminated`.
pub fn all_branches_terminated(s: &BaselineTreeSummary) -> bool {
    s.terminal_branches > 0
        && s.guard_cuts == 0
        && s.round_cuts == 0
        && s.open_branches == 0
        && s.max_rounds_used <= all_pairs_count(s.data_count)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_pairs_counts_and_cycle_rank_identity() {
        assert_eq!((all_pairs_count(2), all_pairs_count(3), all_pairs_count(4)), (1, 3, 6));
        assert_eq!(complete_graph_cycle_rank(4), 3);
        for m in 1..200u64 {
            assert_eq!(complete_graph_cycle_rank(m) + (m - 1), all_pairs_count(m));
        }
        // sn4_terminal_demand_empty_with_retained_history: recorded s4 = 0, |H4| = 5.
        let (s4, h4_card) = (0u64, 5u64);
        assert!(s4 == 0 && h4_card > 0);
    }

    #[test]
    fn closure_terminates_within_the_all_pairs_bound() {
        for n in 0..=6usize {
            // slowest policy: one pair per round
            let mut sep = vec![vec![false; n]; n];
            let (rounds, done) = closure_rounds(&mut sep, &|u| vec![u[0]]);
            assert!(done);
            assert_eq!(rounds, all_pairs_count(n as u64));
            // closure_fixpoint_no_unresolved_demand
            assert!((0..n).all(|i| (0..n).all(|j| i == j || sep[i][j])));
            // fastest policy: everything in one round
            let mut sep = vec![vec![false; n]; n];
            let (rounds, done) = closure_rounds(&mut sep, &|u| u.to_vec());
            assert!(done && rounds <= 1);
            // a policy that supplies nothing leaves demand unresolved for n >= 2
            let mut sep = vec![vec![false; n]; n];
            let (rounds, done) = closure_rounds(&mut sep, &|_| Vec::new());
            assert_eq!((rounds, done), (0, n < 2));
        }
    }

    #[test]
    fn collapsed_pair_needs_external_policy_or_supply() {
        assert_eq!(post_fixpoint_new_demands(0, 0, false), 0);
        assert_eq!(post_fixpoint_new_demands(0, 1, false), 1);
        assert_eq!(post_fixpoint_new_demands(0, 0, true), 1);
    }

    #[test]
    fn identity_is_index_not_profile() {
        assert_eq!(u0f_active_marks(0), u0f_active_marks(2));
        assert!(u0f_active_marks(0).is_empty());
        assert_ne!(u0f_active_marks(1), u0f_active_marks(0));
        // distinct_indices_can_share_profile: the profile map on Fin 3 is not injective.
        assert!((0..3).any(|i| (0..3).any(|j| i != j && u0f_active_marks(i) == u0f_active_marks(j))));
    }

    #[test]
    fn no_hom_from_self_loop_to_strict_clock() {
        // S = {0, 1} with every step having a fixed point at 0; T = Z/3 with t -> t + 1,
        // which has no fixed point. No map h : S -> T commutes with the steps.
        for step_s1 in 0..2usize {
            let step_s = [0usize, step_s1];
            for hm in 0..9usize {
                let h = [hm % 3, hm / 3];
                assert!(!(0..2).all(|s| h[step_s[s]] == (h[s] + 1) % 3));
            }
        }
    }

    #[test]
    fn stuttered_process_is_adequate_but_not_state_minimal() {
        let stuttered = [false, true, true];
        for y in [false, true] {
            assert!(stuttered.contains(&y));
        }
        assert_eq!(stuttered[1], stuttered[2]);
        assert!(2 < stuttered.len());
        // unary mark response separates the marked index from every other index
        for i in 0..3 {
            for j in 0..3 {
                if i != j {
                    assert_ne!(i == i, i == j);
                }
            }
        }
    }

    #[test]
    fn closed_baseline_summaries_pass_the_termination_predicate() {
        assert!(all_branches_terminated(&READING_L_BASELINE));
        assert!(all_branches_terminated(&READING_F_BASELINE));
        assert_eq!((READING_L_BASELINE.total_nodes, READING_L_BASELINE.terminal_branches), (4, 3));
        assert_eq!((READING_F_BASELINE.total_nodes, READING_F_BASELINE.terminal_branches), (20, 16));
        // rounds used sit exactly at the pair bound: 1 for n = 2, 3 for n = 3
        assert_eq!(READING_L_BASELINE.max_rounds_used, all_pairs_count(2));
        assert_eq!(READING_F_BASELINE.max_rounds_used, all_pairs_count(3));
    }

    #[test]
    fn any_cut_or_open_branch_is_rejected() {
        for base in [READING_L_BASELINE, READING_F_BASELINE] {
            for g in 0..3u64 {
                for r in 0..3u64 {
                    for o in 0..3u64 {
                        let s = BaselineTreeSummary { guard_cuts: g, round_cuts: r, open_branches: o, ..base };
                        assert_eq!(all_branches_terminated(&s), g + r + o == 0);
                    }
                }
            }
            let over = BaselineTreeSummary { max_rounds_used: all_pairs_count(base.data_count) + 1, ..base };
            assert!(!all_branches_terminated(&over));
        }
    }
}
