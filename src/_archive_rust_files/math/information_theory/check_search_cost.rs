//! Milestone 9, slice 1 (DER-12900): checking against blind search for the reach checker of
//! DER-702, with the counted cost model of `lean4/Computation/CheckSearchCost.lean`.
//!
//! Cost model (declared): one unit per mark compared, per list cell walked and per mark
//! written into a new word. `check_counted` returns the verdict of `own_language::check` with
//! that count; `check_budget` is the Lean bound `n (R + 1 + 2(|s| + nL) + 2L) + |t| + 1`.
//! `blind_search` tries the `(R (B + 1))^n` certificates of length `n` in the Lean order
//! (earlier moves vary slowest) and counts the tries.
//!
//! Scope: one algorithm (blind enumeration) on one cost model. No lower bound for search is
//! claimed, and nothing here bears on P versus NP (OWE-51). Integers only, no floats.
//! New code; nothing is copied from a legacy repository.

use super::own_language::{Move, Rules, Word};

const OUT_OF_RANGE: &str = "check_search_cost: exact value out of the u64 range (no verdict)";
const RULES_OUT_OF_RANGE: &str =
    "check_search_cost: rules length out of the u32 Move range (no verdict)";

fn add_cost(a: u64, b: u64) -> u64 {
    a.checked_add(b).expect(OUT_OF_RANGE)
}

fn mul_cost(a: u64, b: u64) -> u64 {
    a.checked_mul(b).expect(OUT_OF_RANGE)
}

fn rule_count_u32(len: usize) -> u32 {
    u32::try_from(len).expect(RULES_OUT_OF_RANGE)
}

/// `stripC`: strip `l` from the front of `w`, one unit per mark compared.
pub fn strip_counted<'a>(l: &[u32], w: &'a [u32]) -> (Option<&'a [u32]>, u64) {
    let mut cost = 0u64;
    for (i, a) in l.iter().enumerate() {
        match w.get(i) {
            None => return (None, cost),
            Some(b) => {
                cost = add_cost(cost, 1);
                if a != b {
                    return (None, cost);
                }
            }
        }
    }
    (Some(&w[l.len()..]), cost)
}

/// `getC`: walk to rule `i`, one unit per cell, plus one at the end.
pub fn get_counted(rules: &Rules, i: u32) -> (Option<&(Word, Word)>, u64) {
    let idx = usize::try_from(i).expect(OUT_OF_RANGE);
    if idx < rules.len() {
        (Some(&rules[idx]), add_cost(u64::from(i), 1))
    } else {
        let r_len = u64::try_from(rules.len()).expect(OUT_OF_RANGE);
        (None, add_cost(r_len, 1))
    }
}

/// `applyMoveC`: one counted move.
pub fn apply_move_counted(rules: &Rules, w: &[u32], m: Move) -> (Option<Word>, u64) {
    let (lr, g) = get_counted(rules, m.0);
    let Some((l, r)) = lr else { return (None, g) };
    let k = usize::try_from(m.1).expect(OUT_OF_RANGE).min(w.len());
    let d = u64::try_from(k).expect(OUT_OF_RANGE);
    let (rest, s) = strip_counted(l, &w[k..]);
    let Some(rest) = rest else { return (None, add_cost(add_cost(g, d), s)) };
    let mut out = w[..k].to_vec();
    out.extend_from_slice(r);
    out.extend_from_slice(rest);
    let written = u64::try_from(out.len()).expect(OUT_OF_RANGE);
    (Some(out), add_cost(add_cost(add_cost(g, d), s), written))
}

/// `eqC`: compare two words, one unit per mark compared plus one for the end.
pub fn eq_counted(x: &[u32], y: &[u32]) -> (bool, u64) {
    let mut cost = 1u64;
    for i in 0.. {
        match (x.get(i), y.get(i)) {
            (None, None) => return (true, cost),
            (Some(a), Some(b)) if a == b => cost = add_cost(cost, 1),
            _ => return (false, cost),
        }
    }
    unreachable!()
}

/// `checkC`: the checker with its cost.
pub fn check_counted(rules: &Rules, s: &[u32], t: &[u32], cert: &[Move]) -> (bool, u64) {
    let mut w = s.to_vec();
    let mut cost = 0u64;
    for &m in cert {
        let (next, c) = apply_move_counted(rules, &w, m);
        cost = add_cost(cost, c);
        match next {
            Some(x) => w = x,
            None => return (false, cost),
        }
    }
    let (ok, c) = eq_counted(&w, t);
    (ok, add_cost(cost, c))
}

/// `checkBudget R L s t n`.
pub fn check_budget(r: u64, l: u64, s: u64, t: u64, n: u64) -> u64 {
    let nl = mul_cost(n, l);
    let two_s_nl = mul_cost(2, add_cost(s, nl));
    let two_l = mul_cost(2, l);
    let inner = add_cost(add_cost(add_cost(r, 1), two_s_nl), two_l);
    add_cost(add_cost(mul_cost(n, inner), t), 1)
}

/// `movesUpTo R B`, in the Lean order.
pub fn moves_up_to(r: u32, b: u32) -> Vec<Move> {
    (0..r).flat_map(|i| (0..=b).map(move |k| (i, k))).collect()
}

/// `blindSearch`: the first accepted certificate of length `n` with offsets at most `b`, and
/// the number of candidates tried.
pub fn blind_search(rules: &Rules, s: &[u32], t: &[u32], b: u32, n: usize) -> (Option<Vec<Move>>, u64) {
    let ms = moves_up_to(rule_count_u32(rules.len()), b);
    let mut tries = 0u64;
    if ms.is_empty() && n > 0 {
        return (None, 0);
    }
    // Odometer over indices into `ms`; the last position varies fastest, as in `certs`.
    let mut idx = vec![0usize; n];
    loop {
        let cand: Vec<Move> = idx.iter().map(|&i| ms[i]).collect();
        tries = add_cost(tries, 1);
        if super::own_language::check(rules, s, t, &cand) {
            return (Some(cand), tries);
        }
        let mut p = n;
        loop {
            if p == 0 {
                return (None, tries);
            }
            p -= 1;
            idx[p] += 1;
            if idx[p] < ms.len() {
                break;
            }
            idx[p] = 0;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spine::own_language::check;

    fn swap() -> Rules {
        vec![(vec![1, 2], vec![2, 1])]
    }

    #[test]
    fn lean_fixtures() {
        let c3 = [(0, 0), (0, 1), (0, 2)];
        assert_eq!(check_counted(&swap(), &[1, 2, 2, 2], &[2, 2, 2, 1], &c3), (true, 29));
        assert_eq!(check_budget(1, 2, 4, 4, 3), 83);
        assert_eq!(blind_search(&swap(), &[1, 2, 2, 2], &[2, 2, 2, 1], 3, 3), (Some(c3.to_vec()), 7));
        assert_eq!(blind_search(&swap(), &[1, 2, 2, 2], &[2, 1, 2, 2], 3, 3), (None, 64));
        let c5 = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)];
        assert_eq!(check_counted(&swap(), &[1, 2, 2, 2, 2, 2], &[2, 2, 2, 2, 2, 1], &c5), (true, 62));
        assert_eq!(
            blind_search(&swap(), &[1, 2, 2, 2, 2, 2], &[2, 2, 2, 2, 2, 1], 5, 5),
            (Some(c5.to_vec()), 311)
        );
    }

    #[test]
    fn counted_checker_agrees_and_stays_in_budget() {
        let rules: Rules = vec![(vec![1, 2], vec![2, 1]), (vec![2], vec![]), (vec![], vec![1])];
        let moves = moves_up_to(4, 3);
        let starts: [&[u32]; 4] = [&[], &[1, 2], &[2, 1, 2], &[1, 1, 2]];
        for s in starts {
            for a in &moves {
                for b in &moves {
                    let cert = [*a, *b];
                    let reached = crate::spine::own_language::run(&rules, s, &cert);
                    let t = reached.clone().unwrap_or_default();
                    let (ok, cost) = check_counted(&rules, s, &t, &cert);
                    assert_eq!(ok, check(&rules, s, &t, &cert));
                    assert!(cost <= check_budget(3, 2, s.len() as u64, t.len() as u64, 2));
                }
            }
        }
    }

    #[test]
    fn search_tries_bounded_and_refusal_exhaustive() {
        let rules = swap();
        for n in 0..=3usize {
            let total = (rules.len() as u64 * 4).pow(n as u32);
            let (found, tries) = blind_search(&rules, &[1, 2, 2, 2], &[2, 2, 2, 1], 3, n);
            assert!(tries <= total);
            if n == 3 {
                assert!(found.is_some());
            } else {
                assert_eq!((found, tries), (None, total));
            }
        }
    }

    #[test]
    fn checked_cost_and_u32_rule_count_bounds() {
        assert_eq!(get_counted(&swap(), u32::MAX), (None, 2));
        assert_eq!(rule_count_u32(0), 0);
        assert_eq!(rule_count_u32(u32::MAX as usize), u32::MAX);
        #[cfg(target_pointer_width = "64")]
        {
            let over = (u32::MAX as usize) + 1;
            let err = std::panic::catch_unwind(|| rule_count_u32(over))
                .expect_err("rules length > u32::MAX must stop instead of truncating");
            let msg = err
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| err.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("");
            assert!(msg.contains(RULES_OUT_OF_RANGE));
        }
        assert!(std::panic::catch_unwind(|| add_cost(u64::MAX, 1)).is_err());
        assert!(std::panic::catch_unwind(|| check_budget(u64::MAX, 1, 1, 1, 1)).is_err());
    }
}
