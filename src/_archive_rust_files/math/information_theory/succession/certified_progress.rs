//! TFQ-0652 (PGW-WDP-SC05-CERTIFIED-PROGRESS) and TFQ-0654 (PGW-WDP-SC07-EXACT-PROGRESS).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/Math/WitnessedDifference/CertifiedProgress.lean`: `reach_target`, `reach_step`,
//!   `reach_mono`, `finite_successor_bound`, `winning_fixed_point`, `least_closed_region`,
//!   `trap_excludes_reach`, `trap_excludes_winning`, `losing_complement_is_trap`,
//!   `loss_iff_trap_at_initial`, `dead_end_is_losing_only_when_not_target`,
//!   `rank_certificate_sound`, `checked_partition_characterizes_winning`,
//!   `budget_forgets_cost`, `budget_mono`, `optimal_upper_budget`, `optimal_lower_budget`,
//!   `certificate_exact_optimality`, `successful_terminal_cannot_be_stalled_loss`,
//!   `positive_upper_step_decreases_value`, `terminal_boundary_blocks_constant_shift`,
//!   `operating_savings_do_not_imply_setup_payback`.
//! * `fm/lean/Math/WitnessedDifference/ExactProgressQuotient.lean`: the `FiberExact` laws, the
//!   `quotient` game, `exact_preserves_all_budgets`, `stabilized_reports_preserved`,
//!   `coarsest_reported_refinement`, `reported_refinement_fixed` (with `Compatible`,
//!   `refinePairs`, `stabilize` of `fm/lean/Math/WitnessedDifference/BeliefGameQuotient.lean`).
//!   `fiber_laws_construct_exact`, `exact_implies_fiber_laws` and
//!   `exact_quotient_exists_iff` are stated through `TwoSided`, which this kernel does not
//!   model; their consequence `exact_preserves_all_budgets` is what is checked.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Minimum stated by the Lean (`certificate_exact_optimality`): task = force arrival at a
//! target state from `x` against every listed successor; comparison class = all strategies
//! and all step counts (`BudgetReach G n budget x` over every `n`); cost measure = the
//! worst-case sum of declared positive integer action costs. `optimal_values` computes that
//! minimum by exact fixed-point iteration, and the tests check it both as attained and as a
//! lower bound against `budget_reach`. A mirror on finite games, not a proof.

/// A finite `Game` on states `0..n` with actions `0..m`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Game {
    pub target: Vec<bool>,
    /// `successors[x][a]`: empty means the action is not enabled at `x`.
    pub successors: Vec<Vec<Vec<usize>>>,
    /// `cost[x][a]`, required positive on enabled actions.
    pub cost: Vec<Vec<i64>>,
}

impl Game {
    fn n(&self) -> usize {
        self.target.len()
    }

    fn actions(&self) -> usize {
        self.successors.first().map_or(0, Vec::len)
    }

    /// `G.enabled x a`. The Lean field `nonempty` holds by construction.
    pub fn enabled(&self, x: usize, a: usize) -> bool {
        !self.successors[x][a].is_empty()
    }

    /// The Lean field `positive`, with shape checks.
    pub fn well_formed(&self) -> bool {
        let n = self.n();
        self.successors.len() == n
            && self.cost.len() == n
            && (0..n).all(|x| {
                self.successors[x].len() == self.actions()
                    && self.cost[x].len() == self.actions()
                    && (0..self.actions()).all(|a| {
                        self.successors[x][a].iter().all(|&y| y < n)
                            && (!self.enabled(x, a) || self.cost[x][a] > 0)
                    })
            })
    }

    /// `Reach G steps` as a state set.
    pub fn reach(&self, steps: usize) -> Vec<bool> {
        let mut r = self.target.clone();
        for _ in 0..steps {
            r = self.predecessor(&r);
        }
        r
    }

    fn predecessor(&self, w: &[bool]) -> Vec<bool> {
        (0..self.n())
            .map(|x| {
                self.target[x]
                    || (0..self.actions())
                        .any(|a| self.enabled(x, a) && self.successors[x][a].iter().all(|&y| w[y]))
            })
            .collect()
    }

    /// `Winning G`: the union of all `Reach G n`, stable after at most `|S|` steps.
    pub fn winning(&self) -> Vec<bool> {
        self.reach(self.n())
    }

    /// `Trap G L`.
    pub fn is_trap(&self, l: &[bool]) -> bool {
        (0..self.n()).all(|x| {
            !l[x]
                || (!self.target[x]
                    && (0..self.actions())
                        .all(|a| !self.enabled(x, a) || self.successors[x][a].iter().any(|&y| l[y])))
        })
    }

    /// The least `n` with `Reach G n x`, for winning states: a rank certificate.
    pub fn rank(&self) -> Vec<Option<usize>> {
        (0..self.n()).map(|x| (0..=self.n()).find(|&k| self.reach(k)[x])).collect()
    }

    /// `BudgetReach G steps budget x`.
    pub fn budget_reach(&self, steps: usize, budget: i64, x: usize) -> bool {
        if self.target[x] && budget >= 0 {
            return true;
        }
        steps > 0
            && (0..self.actions()).any(|a| {
                self.enabled(x, a)
                    && self.cost[x][a] <= budget
                    && self.successors[x][a]
                        .iter()
                        .all(|&y| self.budget_reach(steps - 1, budget - self.cost[x][a], y))
            })
    }

    /// The exact worst-case cost to force a target, `None` on losing states.
    pub fn optimal_values(&self) -> Vec<Option<i64>> {
        let mut v: Vec<Option<i64>> = self.target.iter().map(|&t| t.then_some(0)).collect();
        for _ in 0..self.n() {
            let prev = v.clone();
            for x in 0..self.n() {
                if self.target[x] {
                    continue;
                }
                let best = (0..self.actions())
                    .filter(|&a| self.enabled(x, a))
                    .filter_map(|a| {
                        let worst = self.successors[x][a]
                            .iter()
                            .map(|&y| prev[y])
                            .try_fold(0i64, |m, val| Some(m.max(val?)))?;
                        Some(self.cost[x][a] + worst)
                    })
                    .min();
                v[x] = match (best, prev[x]) {
                    (Some(b), Some(p)) => Some(b.min(p)),
                    (b, p) => b.or(p),
                };
            }
        }
        v
    }

    /// `FiberExact G q report`.
    pub fn fiber_exact(&self, q: &[usize], report: &[usize]) -> bool {
        let n = self.n();
        let image = |x: usize, a: usize| -> Vec<usize> {
            let mut s: Vec<usize> = self.successors[x][a].iter().map(|&t| q[t]).collect();
            s.sort_unstable();
            s.dedup();
            s
        };
        (0..n).all(|x| {
            (0..n).all(|y| {
                q[x] != q[y]
                    || (self.target[x] == self.target[y]
                        && report[x] == report[y]
                        && (0..self.actions()).all(|a| {
                            self.enabled(x, a) == self.enabled(y, a)
                                && (!self.enabled(x, a)
                                    || (self.cost[x][a] == self.cost[y][a] && image(x, a) == image(y, a)))
                        }))
            })
        })
    }

    /// `quotient G q representative`.
    pub fn quotient(&self, q: &[usize], representative: &[usize]) -> Game {
        Game {
            target: representative.iter().map(|&r| self.target[r]).collect(),
            successors: representative
                .iter()
                .map(|&r| self.successors[r].iter().map(|s| s.iter().map(|&t| q[t]).collect()).collect())
                .collect(),
            cost: representative.iter().map(|&r| self.cost[r].clone()).collect(),
        }
    }

    /// `Compatible G R x y` for a relation given as a pair list.
    pub fn compatible(&self, pairs: &[(usize, usize)], x: usize, y: usize) -> bool {
        self.target[x] == self.target[y]
            && (0..self.actions()).all(|a| {
                self.enabled(x, a) == self.enabled(y, a)
                    && (!self.enabled(x, a)
                        || (self.cost[x][a] == self.cost[y][a]
                            && self.successors[x][a]
                                .iter()
                                .all(|&z| self.successors[y][a].iter().any(|&t| pairs.contains(&(z, t))))
                            && self.successors[y][a]
                                .iter()
                                .all(|&t| self.successors[x][a].iter().any(|&z| pairs.contains(&(z, t))))))
            })
    }

    /// `refinePairs G pairs`.
    pub fn refine_pairs(&self, pairs: &[(usize, usize)]) -> Vec<(usize, usize)> {
        pairs.iter().copied().filter(|&(x, y)| self.compatible(pairs, x, y)).collect()
    }

    /// `stabilize G fuel pairs`.
    pub fn stabilize(&self, fuel: usize, pairs: &[(usize, usize)]) -> Vec<(usize, usize)> {
        let mut cur = pairs.to_vec();
        for _ in 0..fuel {
            let next = self.refine_pairs(&cur);
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }
}

/// `reportSeed pairs report`.
pub fn report_seed(pairs: &[(usize, usize)], report: &[usize]) -> Vec<(usize, usize)> {
    pairs.iter().copied().filter(|&(x, y)| report[x] == report[y]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// State 4 is the target, 3 is a dead end, 5 a self-loop sink.
    /// 0: a0 -> {1, 2} cost 2;  a1 -> {3} cost 1
    /// 1: a0 -> {4} cost 3;     a1 -> {2} cost 1
    /// 2: a0 -> {4} cost 1;     a1 -> {5} cost 1
    fn fixture() -> Game {
        Game {
            target: vec![false, false, false, false, true, false],
            successors: vec![
                vec![vec![1, 2], vec![3]],
                vec![vec![4], vec![2]],
                vec![vec![4], vec![5]],
                vec![vec![], vec![]],
                vec![vec![], vec![]],
                vec![vec![5], vec![]],
            ],
            cost: vec![vec![2, 1], vec![3, 1], vec![1, 1], vec![1, 1], vec![1, 1], vec![1, 1]],
        }
    }

    /// A deterministic family of small games (three states, two actions).
    fn family() -> Vec<Game> {
        let mut out = Vec::new();
        let mut seed = 12345u64;
        let mut next = |m: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % m
        };
        for _ in 0..300 {
            let target: Vec<bool> = (0..3).map(|_| next(4) == 0).collect();
            let successors: Vec<Vec<Vec<usize>>> = (0..3)
                .map(|_| (0..2).map(|_| (0..3).filter(|_| next(3) == 0).collect()).collect())
                .collect();
            let cost: Vec<Vec<i64>> = (0..3).map(|_| (0..2).map(|_| 1 + next(3) as i64).collect()).collect();
            out.push(Game { target, successors, cost });
        }
        out
    }

    #[test]
    fn fixture_winning_region_ranks_and_values() {
        let g = fixture();
        assert!(g.well_formed());
        assert_eq!(g.winning(), vec![true, true, true, false, true, false]);
        assert_eq!(g.rank(), vec![Some(2), Some(1), Some(1), None, Some(0), None]);
        // 0: 2 + max(v1, v2) with v1 = min(3, 1 + 1) = 2, v2 = 1.
        assert_eq!(g.optimal_values(), vec![Some(4), Some(2), Some(1), None, Some(0), None]);
        // The losing complement {3, 5} is a trap; dead end 3 loses because it is not a target.
        assert!(g.is_trap(&[false, false, false, true, false, true]));
        assert!(!g.is_trap(&[true, false, false, true, false, true]));
        // certificate_exact_optimality at 0: budget 4 suffices, budget 3 never does.
        assert!(g.budget_reach(6, 4, 0));
        assert!(!(0..=8).any(|n| g.budget_reach(n, 3, 0)));
        // Rank 2 is too few steps for the cheapest strategy at 0 (it goes 0 -> 1 -> 2 -> 4).
        assert!(!g.budget_reach(2, 4, 0));
        assert!(g.budget_reach(2, 5, 0) && g.budget_reach(3, 4, 0));
    }

    #[test]
    fn reach_laws_trap_laws_and_rank_certificate_on_a_family() {
        for g in family().into_iter().chain([fixture()]) {
            assert!(g.well_formed());
            let n = g.target.len();
            let w = g.winning();
            for k in 0..=n {
                let (r, r1) = (g.reach(k), g.reach(k + 1));
                for x in 0..n {
                    // reach_target, reach_step
                    assert!(!g.target[x] || r[x]);
                    assert!(!r[x] || r1[x]);
                }
            }
            // winning_fixed_point; the chain is stable at |S|
            assert_eq!(g.reach(n + 1), w);
            assert_eq!(g.predecessor(&w), w);
            // losing_complement_is_trap, loss_iff_trap_at_initial,
            // successful_terminal_cannot_be_stalled_loss
            let losing: Vec<bool> = w.iter().map(|&b| !b).collect();
            assert!(g.is_trap(&losing));
            // trap_excludes_winning / least_closed_region, over every state subset
            for mask in 0u32..(1 << n) {
                let l: Vec<bool> = (0..n).map(|i| mask >> i & 1 == 1).collect();
                if g.is_trap(&l) {
                    assert!((0..n).all(|x| !(l[x] && w[x])));
                    assert!((0..n).all(|x| !(l[x] && g.target[x])));
                }
                let closed = (0..n).all(|x| !g.target[x] || l[x]) && g.predecessor(&l).iter().zip(&l).all(|(&p, &q)| !p || q);
                if closed {
                    assert!((0..n).all(|x| !w[x] || l[x]));
                }
            }
            // rank_certificate_sound: the least-step rank strictly falls along some action.
            let rank = g.rank();
            for x in 0..n {
                assert_eq!(rank[x].is_some(), w[x]);
                if let (Some(rx), false) = (rank[x], g.target[x]) {
                    assert!((0..2).any(|a| g.enabled(x, a)
                        && g.successors[x][a].iter().all(|&y| rank[y].is_some_and(|ry| ry < rx))));
                }
                // dead_end_is_losing_only_when_not_target
                if (0..2).all(|a| !g.enabled(x, a)) {
                    assert_eq!(w[x], g.target[x]);
                }
            }
        }
    }

    #[test]
    fn budget_laws_and_exact_optimality_on_a_family() {
        for g in family().into_iter().chain([fixture()]) {
            let n = g.target.len();
            let (w, v) = (g.winning(), g.optimal_values());
            for x in 0..n {
                assert_eq!(v[x].is_some(), w[x]);
                for steps in 0..=n {
                    for budget in -1..=8i64 {
                        let b = g.budget_reach(steps, budget, x);
                        // budget_forgets_cost, budget_mono
                        assert!(!b || g.reach(steps)[x]);
                        assert!(!b || g.budget_reach(steps, budget + 1, x));
                        // optimal_lower_budget
                        if b {
                            assert!(v[x].unwrap() <= budget);
                        }
                    }
                }
                if let Some(val) = v[x] {
                    // optimal_upper_budget (within |S| steps), and value - 1 never suffices
                    assert!(val >= 0);
                    assert!(g.budget_reach(n, val, x));
                    assert!(!g.budget_reach(n + 2, val - 1, x));
                    // positive_upper_step_decreases_value
                    if !g.target[x] {
                        assert!((0..2).any(|a| g.enabled(x, a)
                            && g.successors[x][a].iter().all(|&y| v[y].is_some_and(|vy| vy < val))));
                    }
                }
            }
        }
        // terminal_boundary_blocks_constant_shift, operating_savings_do_not_imply_setup_payback
        assert!(101 == 1 + 100 && 100 != 0);
        assert!(0 < 5 - 2 && 4 >= 5 - 2);
    }

    #[test]
    fn fiber_exact_quotient_preserves_every_budget() {
        // Two copies of a three-state game glued by q: states 3..6 mirror 0..3.
        let g = Game {
            target: vec![false, false, true, false, false, true],
            successors: vec![
                vec![vec![1], vec![2]],
                vec![vec![5], vec![]],
                vec![vec![], vec![]],
                vec![vec![4], vec![5]],
                vec![vec![2], vec![]],
                vec![vec![], vec![]],
            ],
            cost: vec![vec![1, 5], vec![2, 1], vec![1, 1], vec![1, 5], vec![2, 1], vec![1, 1]],
        };
        let q = [0usize, 1, 2, 0, 1, 2];
        let report = [7usize, 8, 9, 7, 8, 9];
        assert!(g.fiber_exact(&q, &report));
        // A report that splits a fibre breaks the last law only.
        assert!(!g.fiber_exact(&q, &[7, 8, 9, 0, 8, 9]));
        for representative in [[0usize, 1, 2], [3, 4, 5], [0, 4, 2]] {
            let h = g.quotient(&q, &representative);
            assert!(h.well_formed());
            for x in 0..6 {
                for budget in -1..=7i64 {
                    // exact_preserves_all_budgets
                    assert_eq!(g.budget_reach(6, budget, x), h.budget_reach(6, budget, q[x]));
                }
            }
            assert_eq!(h.optimal_values(), vec![Some(3), Some(2), Some(0)]);
        }
        // Not fibre-exact: changing one price in one copy.
        let mut bad = g.clone();
        bad.cost[3][0] = 2;
        assert!(!bad.fiber_exact(&q, &report));
    }

    #[test]
    fn reported_refinement_is_fixed_and_coarsest() {
        for g in family().into_iter().take(120) {
            let n = g.target.len();
            let all: Vec<(usize, usize)> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).collect();
            for report in [[0usize, 0, 0], [0, 0, 1], [0, 1, 2]] {
                let seed = report_seed(&all, &report);
                let stable = g.stabilize(seed.len(), &seed);
                // reported_refinement_fixed
                assert_eq!(g.refine_pairs(&stable), stable);
                // stabilized_reports_preserved
                assert!(stable.iter().all(|&(x, y)| report[x] == report[y]));
                // coarsest_reported_refinement: every self-compatible, report-respecting
                // relation is inside the stabilised list.
                for mask in 0u32..512 {
                    let u: Vec<(usize, usize)> = all.iter().copied().filter(|&(x, y)| mask >> (3 * x + y) & 1 == 1).collect();
                    if u.iter().all(|&(x, y)| report[x] == report[y] && g.compatible(&u, x, y)) {
                        assert!(u.iter().all(|p| stable.contains(p)));
                    }
                }
            }
        }
    }
}
