//! Milestone 9 slice 1 (DER-12900): an independent check of
//! `lean4/Computation/CheckSearchCost.lean`. FINITE_COMPUTATION at the stated bounds.
//!
//! This file does not use the kernel module `code/rust/src/spine/check_search_cost.rs`. It
//! restates the counted checker and blind search over `u64` marks (Lean: `Nat`), repeats the
//! Lean fixtures with their exact counts, and runs a census: for every one-rule system whose
//! sides have length at most 2 over marks {1, 2}, every start word of length at most 3 over
//! {1, 2}, and every certificate length n <= 2, it compares the words reachable in exactly n
//! steps (breadth-first, every offset) with the targets blind search accepts at offset bound
//! 7, checks each counted check against the Lean budget, and checks that every refusal tried
//! exactly 8^n candidates. Exhaustive at those bounds only.

use std::collections::BTreeSet;

type Word = Vec<u64>;
type Rules = Vec<(Word, Word)>;
type Move = (u64, u64);

fn add_u64(a: u64, b: u64) -> u64 {
    a.checked_add(b).expect("test_check_search_cost: u64 overflow")
}

fn mul_u64(a: u64, b: u64) -> u64 {
    a.checked_mul(b).expect("test_check_search_cost: u64 overflow")
}

fn apply_counted(rules: &Rules, w: &[u64], (i, k): Move) -> (Option<Word>, u64) {
    let Some((l, r)) = usize::try_from(i).ok().and_then(|idx| rules.get(idx)) else {
        let r_len = u64::try_from(rules.len()).expect("rules.len() fits u64");
        return (None, add_u64(r_len, 1));
    };
    let mut cost = add_u64(i, 1);
    let k = usize::try_from(k).map(|v| v.min(w.len())).unwrap_or(w.len());
    cost = add_u64(cost, u64::try_from(k).expect("k fits u64"));
    let rest = &w[k..];
    for (j, a) in l.iter().enumerate() {
        match rest.get(j) {
            None => return (None, cost),
            Some(b) => {
                cost = add_u64(cost, 1);
                if a != b {
                    return (None, cost);
                }
            }
        }
    }
    let mut out = w[..k].to_vec();
    out.extend_from_slice(r);
    out.extend_from_slice(&rest[l.len()..]);
    cost = add_u64(cost, u64::try_from(out.len()).expect("out.len() fits u64"));
    (Some(out), cost)
}

fn check_counted(rules: &Rules, s: &[u64], t: &[u64], cert: &[Move]) -> (bool, u64) {
    let mut w = s.to_vec();
    let mut cost = 0u64;
    for &m in cert {
        let (next, c) = apply_counted(rules, &w, m);
        cost = add_u64(cost, c);
        match next {
            Some(x) => w = x,
            None => return (false, cost),
        }
    }
    let common = u64::try_from(w.iter().zip(t).take_while(|(a, b)| a == b).count()).expect("common fits u64");
    if w == t {
        let w_len = u64::try_from(w.len()).expect("w.len() fits u64");
        (true, add_u64(add_u64(cost, w_len), 1))
    } else {
        (false, add_u64(add_u64(cost, common), 1))
    }
}

fn budget(r: u64, l: u64, s: u64, t: u64, n: u64) -> u64 {
    let nl = mul_u64(n, l);
    let two_s_nl = mul_u64(2, add_u64(s, nl));
    let two_l = mul_u64(2, l);
    let inner = add_u64(add_u64(add_u64(r, 1), two_s_nl), two_l);
    add_u64(add_u64(mul_u64(n, inner), t), 1)
}

/// Every certificate of length n over `ms`, earlier moves varying slowest (Lean `certs`).
fn certs(ms: &[Move], n: usize) -> Vec<Vec<Move>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out.iter().flat_map(|c| ms.iter().map(move |m| {
            let mut d = c.clone();
            d.push(*m);
            d
        })).collect();
    }
    out
}

fn blind(rules: &Rules, s: &[u64], t: &[u64], b: u64, n: usize) -> (Option<Vec<Move>>, u64, u64) {
    let ms: Vec<Move> = (0..rules.len() as u64).flat_map(|i| (0..=b).map(move |k| (i, k))).collect();
    let mut tries = 0;
    let mut max_cost = 0;
    for c in certs(&ms, n) {
        tries += 1;
        let (ok, cost) = check_counted(rules, s, t, &c);
        max_cost = max_cost.max(cost);
        if ok {
            return (Some(c), tries, max_cost);
        }
    }
    (None, tries, max_cost)
}

fn words(alphabet: &[u64], max_len: usize) -> Vec<Word> {
    let mut out = vec![vec![]];
    let mut layer = vec![vec![]];
    for _ in 0..max_len {
        layer = layer.iter().flat_map(|w: &Word| alphabet.iter().map(move |a| {
            let mut v = w.clone();
            v.push(*a);
            v
        })).collect();
        out.extend(layer.iter().cloned());
    }
    out
}

fn step_all(rules: &Rules, w: &[u64]) -> BTreeSet<Word> {
    let mut out = BTreeSet::new();
    for (l, r) in rules {
        for k in 0..=w.len() {
            if w[k..].starts_with(l) {
                let mut v = w[..k].to_vec();
                v.extend_from_slice(r);
                v.extend_from_slice(&w[k + l.len()..]);
                out.insert(v);
            }
        }
    }
    out
}

fn swap() -> Rules {
    vec![(vec![1, 2], vec![2, 1])]
}

#[test]
fn lean_fixtures_exact() {
    let c3 = vec![(0, 0), (0, 1), (0, 2)];
    assert_eq!(check_counted(&swap(), &[1, 2, 2, 2], &[2, 2, 2, 1], &c3), (true, 29));
    assert_eq!(budget(1, 2, 4, 4, 3), 83);
    let (f, tries, _) = blind(&swap(), &[1, 2, 2, 2], &[2, 2, 2, 1], 3, 3);
    assert_eq!((f, tries), (Some(c3), 7));
    let (f, tries, _) = blind(&swap(), &[1, 2, 2, 2], &[2, 1, 2, 2], 3, 3);
    assert_eq!((f, tries), (None, 64));
    let c5 = vec![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)];
    assert_eq!(check_counted(&swap(), &[1, 2, 2, 2, 2, 2], &[2, 2, 2, 2, 2, 1], &c5), (true, 62));
    let (f, tries, _) = blind(&swap(), &[1, 2, 2, 2, 2, 2], &[2, 2, 2, 2, 2, 1], 5, 5);
    assert_eq!((f, tries), (Some(c5), 311));
}

#[test]
fn wrong_counts_are_refused() {
    // The fixture count is not loose: one more or one fewer unit is a different number.
    let c3 = vec![(0, 0), (0, 1), (0, 2)];
    let (_, cost) = check_counted(&swap(), &[1, 2, 2, 2], &[2, 2, 2, 1], &c3);
    assert_ne!(cost, 28);
    assert_ne!(cost, 30);
    // A certificate that names a missing rule pays only the walk to the end of the list.
    assert_eq!(check_counted(&swap(), &[1, 2], &[2, 1], &[(5, 0)]), (false, 2));
}

#[test]
fn census_search_agrees_with_breadth_first_reach() {
    let sides = words(&[1, 2], 2);
    let starts = words(&[1, 2], 3);
    let b = 7u64;
    let (mut searches, mut found_count) = (0u64, 0u64);
    for l in &sides {
        for r in &sides {
            let rules: Rules = vec![(l.clone(), r.clone())];
            let ll = l.len().max(r.len()) as u64;
            for s in &starts {
                let mut layer: BTreeSet<Word> = [s.clone()].into();
                for n in 0..=2usize {
                    // Candidate targets: everything reachable in exactly n steps, plus words
                    // of length at most 3 that may not be.
                    let mut targets: BTreeSet<Word> = layer.clone();
                    targets.extend(starts.iter().cloned());
                    for t in &targets {
                        let (found, tries, max_cost) = blind(&rules, s, t, b, n);
                        searches += 1;
                        assert!(max_cost <= budget(1, ll, s.len() as u64, t.len() as u64, n as u64));
                        assert_eq!(found.is_some(), layer.contains(t), "rules {rules:?} s {s:?} t {t:?} n {n}");
                        match found {
                            Some(c) => {
                                found_count += 1;
                                assert!(tries <= (b + 1).pow(n as u32));
                                assert!(check_counted(&rules, s, t, &c).0);
                            }
                            None => assert_eq!(tries, (b + 1).pow(n as u32)),
                        }
                    }
                    layer = layer.iter().flat_map(|w| step_all(&rules, w)).collect();
                }
            }
        }
    }
    assert!(searches > 10_000, "census too small: {searches}");
    assert!(found_count > 1_000, "too few accepted searches: {found_count}");
}
