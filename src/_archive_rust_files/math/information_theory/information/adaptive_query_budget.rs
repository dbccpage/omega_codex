//! DER-152. Adaptive query budget: exact plan depth, and depth 2 against a fixed panel of 3.
//!
//! Lean module mirrored: `WitnessedDifference.AdaptiveQueryBudget`
//! (`fm/lean/Math/WitnessedDifference/AdaptiveQueryBudget.lean`): `Plan`, `depth`, `branch`,
//! `valid`, `possible`, `possible_iff_bounded_plan`, `rejected_budget_excludes_plan`,
//! `leafBelief`, `leaf_sound`, `leaf_identifies`, `fixtureObserve`,
//! `fixture_two_queries_suffice`, `fixture_one_query_insufficient`, `adaptive_minimum_two`,
//! `fixture_every_fixed_pair_collides`, `fixture_fixed_three_identify`,
//! `panel_three_identifies`, `fixed_panel_minimum_three`, `fixture_empty_allowed_refuses`,
//! `fixture_restricted_allowed_refuses`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module reconstructs
//! CW@15df75f8c153e30a7f5902447fef7e310ed10b2d; nothing is ported from a legacy Rust tree.
//!
//! Minima on the fixture (task, comparison class, cost measure). Task: identify the
//! actual world among `[0, 1, 2, 3]` (belief shrinks to at most one world). Adaptive
//! class: decision plans over the allowed yes/no queries, next query chosen from the
//! answers; cost measure, plan depth (worst-case number of queries); minimum 2. Fixed
//! class: a panel of queries asked regardless of answers; cost measure, panel size;
//! minimum 3.
//!
//! A mechanised mirror on the fixture and on small plans, not a proof.

/// Lean `Plan Q` with queries named by index.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Plan {
    Leaf,
    Ask(usize, Box<Plan>, Box<Plan>),
}

/// Lean `depth`.
pub fn depth(p: &Plan) -> usize {
    match p {
        Plan::Leaf => 0,
        Plan::Ask(_, no, yes) => 1 + depth(no).max(depth(yes)),
    }
}

/// Lean `branch observe s q ans`.
pub fn branch(observe: &dyn Fn(usize, usize) -> bool, s: &[usize], q: usize, ans: bool) -> Vec<usize> {
    s.iter().copied().filter(|&w| observe(q, w) == ans).collect()
}

/// Lean `valid observe allowed done plan s`.
pub fn valid(
    observe: &dyn Fn(usize, usize) -> bool,
    allowed: &[usize],
    done: &dyn Fn(&[usize]) -> bool,
    plan: &Plan,
    s: &[usize],
) -> bool {
    match plan {
        Plan::Leaf => done(s),
        Plan::Ask(q, no, yes) => {
            allowed.contains(q)
                && valid(observe, allowed, done, no, &branch(observe, s, *q, false))
                && valid(observe, allowed, done, yes, &branch(observe, s, *q, true))
        }
    }
}

/// Lean `possible observe allowed done n s`: does a valid plan of depth at most `n` exist.
/// Returns such a plan as the witness (`possible_iff_bounded_plan`).
pub fn possible(
    observe: &dyn Fn(usize, usize) -> bool,
    allowed: &[usize],
    done: &dyn Fn(&[usize]) -> bool,
    n: usize,
    s: &[usize],
) -> Option<Plan> {
    if done(s) {
        return Some(Plan::Leaf);
    }
    if n == 0 {
        return None;
    }
    allowed.iter().find_map(|&q| {
        let no = possible(observe, allowed, done, n - 1, &branch(observe, s, q, false))?;
        let yes = possible(observe, allowed, done, n - 1, &branch(observe, s, q, true))?;
        Some(Plan::Ask(q, Box::new(no), Box::new(yes)))
    })
}

/// Lean `leafBelief observe w plan s`: the belief at the leaf the world `w` reaches.
pub fn leaf_belief(observe: &dyn Fn(usize, usize) -> bool, w: usize, plan: &Plan, s: &[usize]) -> Vec<usize> {
    match plan {
        Plan::Leaf => s.to_vec(),
        Plan::Ask(q, no, yes) => {
            let ans = observe(*q, w);
            leaf_belief(observe, w, if ans { yes } else { no }, &branch(observe, s, *q, ans))
        }
    }
}

/// Lean `atMostOne`.
pub fn at_most_one(s: &[usize]) -> bool {
    s.len() <= 1
}

/// Lean `fixtureObserve q w`.
pub fn fixture_observe(q: usize, w: usize) -> bool {
    match q {
        0 => w >= 2,
        1 => w == 1,
        _ => w == 3,
    }
}

/// Lean `panelIdentifies panel` on the worlds `0..4`.
pub fn panel_identifies(panel: &[usize]) -> bool {
    (0..4).all(|x| (0..4).all(|y| x == y || panel.iter().any(|&a| fixture_observe(a, x) != fixture_observe(a, y))))
}

#[cfg(test)]
mod tests {
    use super::*;

    const WORLDS: [usize; 4] = [0, 1, 2, 3];

    #[test]
    fn adaptive_minimum_two() {
        // fixture_two_queries_suffice, fixture_one_query_insufficient, adaptive_minimum_two.
        let plan = possible(&fixture_observe, &[0, 1, 2], &at_most_one, 2, &WORLDS).expect("depth 2");
        assert!(valid(&fixture_observe, &[0, 1, 2], &at_most_one, &plan, &WORLDS));
        assert_eq!(depth(&plan), 2);
        assert!(possible(&fixture_observe, &[0, 1, 2], &at_most_one, 1, &WORLDS).is_none());
        assert!(possible(&fixture_observe, &[0, 1, 2], &at_most_one, 0, &WORLDS).is_none());
        // leaf_sound / leaf_identifies: every world reaches a leaf whose belief is itself.
        for w in WORLDS {
            assert_eq!(leaf_belief(&fixture_observe, w, &plan, &WORLDS), vec![w]);
        }
    }

    #[test]
    fn rejected_budget_excludes_every_plan() {
        // rejected_budget_excludes_plan at budget 1: enumerate every plan of depth <= 1
        // over queries 0..3 and check none is valid.
        let mut plans = vec![Plan::Leaf];
        for q in 0..3 {
            plans.push(Plan::Ask(q, Box::new(Plan::Leaf), Box::new(Plan::Leaf)));
        }
        assert!(plans.iter().all(|p| !valid(&fixture_observe, &[0, 1, 2], &at_most_one, p, &WORLDS)));
    }

    #[test]
    fn fixed_panel_minimum_three() {
        // fixture_every_fixed_pair_collides, fixture_fixed_three_identify,
        // panel_three_identifies, fixed_panel_minimum_three: over all 8 sub-panels of
        // {0, 1, 2}, only the full panel identifies.
        for mask in 0..8usize {
            let panel: Vec<usize> = (0..3).filter(|q| (mask >> q) & 1 == 1).collect();
            assert_eq!(panel_identifies(&panel), panel.len() == 3, "{panel:?}");
        }
        for a in 0..3 {
            for b in 0..3 {
                assert!(!panel_identifies(&[a, b]));
            }
        }
    }

    #[test]
    fn restricted_queries_refuse() {
        // fixture_empty_allowed_refuses, fixture_restricted_allowed_refuses.
        assert!(possible(&fixture_observe, &[], &at_most_one, 4, &WORLDS).is_none());
        for k in 0..=4 {
            assert!(possible(&fixture_observe, &[1, 2], &at_most_one, k, &WORLDS).is_none());
        }
    }
}
