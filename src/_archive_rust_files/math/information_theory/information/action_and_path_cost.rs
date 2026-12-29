//! DER-117, DER-125. Action sufficiency on listed carriers (fibre policies, a Helly-2
//! failure, acting cost 1 against identifying cost 11) and additive against exact
//! path costs.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.ActionSufficiency` (DER-117): `fiberOK`, `policy`,
//!   `policy_iff_fibers`, `helly_pairwise_share`, `helly_no_common_action`,
//!   `helly_no_constant_policy`, `outcome`, `price`, `Tree`, `nr`, `pathOf`, `costOf`,
//!   `worst`, `solvesAct`, `solvesId`, `allTrees`, `allTrees_length`,
//!   `allTrees_nonrepeating`, `act_min_cost`, `identify_min_cost`, `stop_not_acting`,
//!   `t2_alone_acting`, `t1_alone_not_identifying`, `t2_alone_not_identifying`,
//!   `full_signature_policy`.
//! * `WitnessedDifference.PathDependentCost` (DER-125): `act`, `Additive`, `edgeSum`,
//!   `edgeSum_additive`, `Closed`, `Exact`, `exact_agrees_on_routes`,
//!   `not_exact_of_routes`, `closed_walk_instance`, `closed_walk_needs_mono`, the
//!   commit-span model (`span_reads_state`, `span_square_commutes`, `span_prices_order`,
//!   `span_additive`, `span_not_exact`, `unit_count_blind`) and the writes model
//!   (`writes_closed`, `writes_loop_cost`, `loop_returns`, `writes_not_exact`,
//!   `writes_swap_needs_commute`, `writes_closed_instance`), `natDiff_not_additive`.
//!
//! Legacy source: new, no legacy Rust source. DER-117 reconstructs
//! CW@15df75f8c153e30a7f5902447fef7e310ed10b2d `lean4/Finite.lean`; DER-125 reconstructs
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b.
//!
//! Minima, DER-117 fixture (task, comparison class, cost measure). Comparison class:
//! non-repeating adaptive test trees over the two tests `t1` (price 1) and `t2`
//! (price 10), nine trees in all. Cost measure: worst-case summed price over the three
//! models. Task "act" (choose an action permitted in every model consistent with the
//! outcomes): minimum 1. Task "identify" (outcomes determine the model): minimum 11.
//!
//! DER-125 states no minimum; it separates additive costs from exact (potential
//! difference) costs by countermodels. A mechanised mirror on fixtures, not a proof.

/// Lean `policy_iff_fibers`, right side: every occurring fibre of `q` on the models
/// `0..models` has one action (of `0..actions`) allowed at all its points. Returns the
/// policy as a table over the reports `0..reports` when it exists.
pub fn fibre_policy(
    models: usize,
    reports: usize,
    actions: usize,
    q: &dyn Fn(usize) -> usize,
    allowed: &dyn Fn(usize, usize) -> bool,
) -> Option<Vec<usize>> {
    (0..reports)
        .map(|d| (0..actions).find(|&a| (0..models).all(|p| q(p) != d || allowed(p, a))))
        .collect::<Option<Vec<usize>>>()
}

/// Lean `perm` on models `m1, m2, m3` and actions `a, b, c` (indices 0, 1, 2).
pub fn perm(m: usize, a: usize) -> bool {
    matches!((m, a), (0, 0) | (0, 1) | (1, 1) | (1, 2) | (2, 0) | (2, 2))
}

/// Lean `outcome` for tests `t1` (index 0) and `t2` (index 1).
pub fn outcome(t: usize, m: usize) -> bool {
    if t == 0 { m != 0 } else { m == 2 }
}

/// Lean `price`.
pub fn price(t: usize) -> u64 {
    if t == 0 { 1 } else { 10 }
}

/// Lean `Tree`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Stop,
    Run(usize, Box<Tree>, Box<Tree>),
}

/// Lean `nr used t`: no test repeats along a branch.
pub fn non_repeating(used: &[usize], t: &Tree) -> bool {
    match t {
        Tree::Stop => true,
        Tree::Run(x, z, o) => {
            let mut u = used.to_vec();
            u.push(*x);
            !used.contains(x) && non_repeating(&u, z) && non_repeating(&u, o)
        }
    }
}

/// Lean `pathOf m t` and `costOf m t`.
pub fn path_and_cost(m: usize, t: &Tree) -> (Vec<(usize, bool)>, u64) {
    match t {
        Tree::Stop => (vec![], 0),
        Tree::Run(x, z, o) => {
            let ans = outcome(*x, m);
            let (mut p, c) = path_and_cost(m, if ans { o } else { z });
            p.insert(0, (*x, ans));
            (p, price(*x) + c)
        }
    }
}

/// Lean `worst t`.
pub fn worst(t: &Tree) -> u64 {
    (0..3).map(|m| path_and_cost(m, t).1).max().unwrap_or(0)
}

/// Lean `solvesAct t`.
pub fn solves_act(t: &Tree) -> bool {
    (0..3).all(|p0| (0..3).any(|x| (0..3).all(|p| path_and_cost(p, t).0 != path_and_cost(p0, t).0 || perm(p, x))))
}

/// Lean `solvesId t`.
pub fn solves_id(t: &Tree) -> bool {
    (0..3).all(|p| (0..3).all(|q| p == q || path_and_cost(p, t).0 != path_and_cost(q, t).0))
}

/// Lean `allTrees`: the nine non-repeating trees over two tests.
pub fn all_trees() -> Vec<Tree> {
    let sub = |x: usize| vec![Tree::Stop, Tree::Run(x, Box::new(Tree::Stop), Box::new(Tree::Stop))];
    let mut out = vec![Tree::Stop];
    for (root, other) in [(0usize, 1usize), (1, 0)] {
        for z in sub(other) {
            for o in sub(other) {
                out.push(Tree::Run(root, Box::new(z.clone()), Box::new(o)));
            }
        }
    }
    out
}

/// Lean `act step s d`.
pub fn act<S: Clone, I>(step: &dyn Fn(&S, &I) -> S, s: &S, d: &[I]) -> S {
    d.iter().fold(s.clone(), |cur, i| step(&cur, i))
}

/// Lean `edgeSum w step s d`.
pub fn edge_sum<S: Clone, I>(w: &dyn Fn(&S, &I) -> i64, step: &dyn Fn(&S, &I) -> S, s: &S, d: &[I]) -> i64 {
    let mut cur = s.clone();
    let mut total = 0;
    for i in d {
        total += w(&cur, i);
        cur = step(&cur, i);
    }
    total
}

/// Commit-span model: state `(n, committed)`, moves grow / commit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Move {
    Grow,
    Commit,
}

pub fn span_step(s: &(i64, bool), m: &Move) -> (i64, bool) {
    match m {
        Move::Grow => (s.0 + 1, s.1),
        Move::Commit => (s.0, true),
    }
}

/// Lean `span`: a commit costs the current size, a grow costs nothing.
pub fn span(s: &(i64, bool), m: &Move) -> i64 {
    match m {
        Move::Grow => 0,
        Move::Commit => s.0,
    }
}

/// Writes model: state `(budget, license)`, events set one of the two fields.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ev {
    SetBudget(u8),
    SetLicense(bool),
}

pub fn writes_step(s: &(u8, bool), e: &Ev) -> (u8, bool) {
    match e {
        Ev::SetBudget(m) => (*m, s.1),
        Ev::SetLicense(b) => (s.0, *b),
    }
}

/// Lean `writes`: an event costs 1 when it changes the field, 0 otherwise.
pub fn writes(s: &(u8, bool), e: &Ev) -> i64 {
    match e {
        Ev::SetBudget(m) => i64::from(*m != s.0),
        Ev::SetLicense(b) => i64::from(*b != s.1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn helly_two_failure() {
        // helly_pairwise_share, helly_no_common_action, helly_no_constant_policy,
        // full_signature_policy, policy_iff_fibers on the fixture.
        for p in 0..3 {
            for q in 0..3 {
                assert!((0..3).any(|x| perm(p, x) && perm(q, x)));
            }
        }
        assert!(!(0..3).any(|x| (0..3).all(|p| perm(p, x))));
        assert_eq!(fibre_policy(3, 1, 3, &|_| 0, &perm), None);
        let signature = |m: usize| usize::from(outcome(0, m)) + 2 * usize::from(outcome(1, m));
        // the reports that occur are 0 (m1), 1 (m2), 3 (m3); report 2 does not occur
        let pi = fibre_policy(3, 4, 3, &signature, &perm).expect("full signature policy");
        assert!((0..3).all(|m| perm(m, pi[signature(m)])));
    }

    #[test]
    fn policy_iff_fibers_exhaustive() {
        // policy_iff_fibers on every q : 3 -> 2 and allowed : 3 x 2 -> Bool: a policy
        // table exists iff exhaustive search over the 4 maps 2 -> 2 finds one.
        for qc in 0..8usize {
            let q = |p: usize| (qc >> p) & 1;
            for ac in 0..64usize {
                let allowed = |p: usize, a: usize| (ac >> (2 * p + a)) & 1 == 1;
                let brute = (0..4usize).any(|pc| (0..3).all(|p| allowed(p, (pc >> q(p)) & 1)));
                assert_eq!(fibre_policy(3, 2, 2, &q, &allowed).is_some(), brute);
            }
        }
    }

    #[test]
    fn act_one_identify_eleven() {
        // allTrees_length, allTrees_nonrepeating, act_min_cost, identify_min_cost,
        // stop_not_acting, t2_alone_acting, t1/t2_alone_not_identifying.
        let trees = all_trees();
        assert_eq!(trees.len(), 9);
        assert!(trees.iter().all(|t| non_repeating(&[], t)));
        let act_min = trees.iter().filter(|t| solves_act(t)).map(worst).min();
        let id_min = trees.iter().filter(|t| solves_id(t)).map(worst).min();
        assert_eq!((act_min, id_min), (Some(1), Some(11)));
        assert!(!solves_act(&Tree::Stop));
        let leaf = |x| Tree::Run(x, Box::new(Tree::Stop), Box::new(Tree::Stop));
        assert!(solves_act(&leaf(1)));
        assert_eq!(worst(&leaf(1)), 10);
        assert!(!solves_id(&leaf(0)) && !solves_id(&leaf(1)));
    }

    #[test]
    fn span_additive_not_exact() {
        // span_reads_state, span_square_commutes, span_prices_order, span_additive
        // (edgeSum_additive on all words of length <= 4), span_not_exact via
        // not_exact_of_routes, unit_count_blind.
        assert_ne!(span(&(0, false), &Move::Commit), span(&(1, false), &Move::Commit));
        let cost = |s: &(i64, bool), d: &[Move]| edge_sum(&span, &span_step, s, d);
        for n in 0i64..6 {
            let s = (n, false);
            let (early, late) = ([Move::Commit, Move::Grow], [Move::Grow, Move::Commit]);
            assert_eq!(act(&span_step, &s, &early), act(&span_step, &s, &late));
            assert_eq!((cost(&s, &early), cost(&s, &late)), (n, n + 1));
            // the unit cost counts 2 on both routes
            let unit = |_: &(i64, bool), _: &Move| 1i64;
            assert_eq!(edge_sum(&unit, &span_step, &s, &early), edge_sum(&unit, &span_step, &s, &late));
        }
        let moves = [Move::Grow, Move::Commit];
        let words: Vec<Vec<Move>> = (0..=4usize)
            .flat_map(|len| (0..1usize << len).map(move |c| (0..len).map(|i| moves[(c >> i) & 1]).collect()))
            .collect();
        for d in words.iter().filter(|w| w.len() <= 2) {
            for e in words.iter().filter(|w| w.len() <= 2) {
                let s = (1i64, false);
                let de: Vec<Move> = d.iter().chain(e.iter()).copied().collect();
                assert_eq!(cost(&s, &de), cost(&s, d) + cost(&act(&span_step, &s, d), e));
            }
        }
        // exact costs agree on two routes to the same state; here they differ: not exact
        let s = (3i64, false);
        assert_ne!(cost(&s, &[Move::Commit, Move::Grow]), cost(&s, &[Move::Grow, Move::Commit]));
    }

    #[test]
    fn writes_closed_not_exact() {
        // writes_closed (on budgets 0..3, both licenses, all event pairs),
        // writes_loop_cost, loop_returns, writes_not_exact, writes_swap_needs_commute,
        // writes_closed_instance.
        let evs: Vec<Ev> = (0..3).map(Ev::SetBudget).chain([Ev::SetLicense(false), Ev::SetLicense(true)]).collect();
        let cost = |s: &(u8, bool), d: &[Ev]| edge_sum(&writes, &writes_step, s, d);
        for n in 0..3u8 {
            for l in [false, true] {
                let s = (n, l);
                for &a in &evs {
                    for &b in &evs {
                        if act(&writes_step, &s, &[a, b]) == act(&writes_step, &s, &[b, a]) {
                            assert_eq!(cost(&s, &[a, b]), cost(&s, &[b, a]));
                        }
                    }
                }
            }
        }
        let s0 = (0u8, true);
        let lp = [Ev::SetBudget(1), Ev::SetBudget(0)];
        assert_eq!(act(&writes_step, &s0, &lp), s0);
        assert_eq!(cost(&s0, &lp), 2);
        // a closed loop with nonzero cost: no potential difference gives it (not exact)
        assert_ne!(cost(&s0, &lp), 0);
        let rev = [Ev::SetBudget(0), Ev::SetBudget(1)];
        assert_ne!(act(&writes_step, &s0, &lp), act(&writes_step, &s0, &rev));
        assert_ne!(cost(&s0, &lp), cost(&s0, &rev));
        let mixed = [Ev::SetBudget(1), Ev::SetLicense(false)];
        let mixed_rev = [Ev::SetLicense(false), Ev::SetBudget(1)];
        assert_eq!(act(&writes_step, &s0, &mixed), act(&writes_step, &s0, &mixed_rev));
        assert_eq!(cost(&s0, &mixed), 2);
    }

    #[test]
    fn closed_walk_and_nat_difference() {
        // closed_walk_instance; closed_walk_needs_mono; natDiff_not_additive (truncated
        // subtraction: with step _ i = i and P = id, 5 -> 0 -> 5 is not additive).
        let add = |n: &u64, i: &u64| n + i;
        assert_eq!(act(&add, &5, &[0]), 5);
        let flip = |n: &u64, _: &()| (n + 1) % 2;
        assert_eq!(act(&flip, &0, &[(), ()]), 0);
        assert_ne!(act(&flip, &0, &[()]), 0);
        let jump = |_: &u64, i: &u64| *i;
        let nat_diff = |s: u64, d: &[u64]| act(&jump, &s, d).saturating_sub(s);
        assert_ne!(nat_diff(5, &[0, 5]), nat_diff(5, &[0]) + nat_diff(0, &[5]));
    }
}
