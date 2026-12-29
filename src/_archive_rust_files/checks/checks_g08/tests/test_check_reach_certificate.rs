//! Spine rung 7 (DER-702, DER-703): an independent check of the reach-certificate checker of
//! `lean4/Computation/ReachCertificate.lean`. FINITE_COMPUTATION at the stated bounds.
//!
//! This file does not use the kernel module `code/rust/src/spine/own_language.rs`. It restates
//! the checker over `u64` marks (Lean: `Nat`), repeats the Lean fixtures with their exact words,
//! and compares, for every one-rule system with sides of length at most 2 over marks {0, 1} and
//! every start word of length at most 3, the words reached by breadth-first search within 3 steps
//! with the words for which a certificate is accepted. Exhaustive at those bounds only; two-rule
//! systems are not covered here.

use std::collections::BTreeMap;

type Word = Vec<u64>;
type Rules = Vec<(Word, Word)>;

fn apply(rules: &Rules, w: &[u64], (i, k): (u64, u64)) -> Option<Word> {
    let (l, r) = rules.get(i as usize)?;
    let k = (k as usize).min(w.len());
    let rest = &w[k..];
    if rest.len() < l.len() || &rest[..l.len()] != l.as_slice() {
        return None;
    }
    let mut out = w[..k].to_vec();
    out.extend_from_slice(r);
    out.extend_from_slice(&rest[l.len()..]);
    Some(out)
}

fn check(rules: &Rules, s: &[u64], t: &[u64], cert: &[(u64, u64)]) -> bool {
    let mut w = s.to_vec();
    for &m in cert {
        match apply(rules, &w, m) {
            Some(x) => w = x,
            None => return false,
        }
    }
    w == t
}

fn enc(ws: &[Word]) -> Word {
    let mut out = Vec::new();
    for w in ws {
        out.extend(w.iter().map(|a| a + 1));
        out.push(0);
    }
    out
}

fn dec(w: &[u64]) -> Option<Vec<Word>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    for &a in w {
        if a == 0 {
            out.push(std::mem::take(&mut cur));
        } else {
            cur.push(a - 1);
        }
    }
    if cur.is_empty() { Some(out) } else { None }
}

fn encode_input(rules: &Rules, s: &[u64], t: &[u64], cert: &[(u64, u64)]) -> Word {
    let er = enc(&rules.iter().flat_map(|(l, r)| [l.clone(), r.clone()]).collect::<Vec<_>>());
    let ec = enc(&cert.iter().map(|&(i, k)| vec![i, k]).collect::<Vec<_>>());
    enc(&[er, s.to_vec(), t.to_vec(), ec])
}

fn check_word(input: &[u64]) -> bool {
    let Some(f) = dec(input) else { return false };
    if f.len() != 4 {
        return false;
    }
    let Some(rw) = dec(&f[0]) else { return false };
    if rw.len() % 2 != 0 {
        return false;
    }
    let rules: Rules = rw.chunks(2).map(|c| (c[0].clone(), c[1].clone())).collect();
    let Some(cw) = dec(&f[3]) else { return false };
    if cw.iter().any(|m| m.len() != 2) {
        return false;
    }
    let cert: Vec<(u64, u64)> = cw.iter().map(|m| (m[0], m[1])).collect();
    check(&rules, &f[1], &f[2], &cert)
}

fn swap() -> Rules {
    vec![(vec![1, 2], vec![2, 1])]
}

#[test]
fn lean_fixtures() {
    // swap_certificate_accepted, move_past_rules_refused, move_wrong_offset_refused,
    // wrong_target_refused, swap_input_word, swap_input_word_accepted, malformed_input_refused
    assert!(check(&swap(), &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]));
    assert_eq!(apply(&swap(), &[1, 2], (1, 0)), None);
    assert_eq!(apply(&swap(), &[1, 2], (0, 1)), None);
    assert!(!check(&swap(), &[1, 2, 2], &[2, 1, 2], &[(0, 0), (0, 1)]));
    let w = encode_input(&swap(), &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]);
    assert_eq!(w, vec![3, 4, 1, 4, 3, 1, 0, 2, 3, 3, 0, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 0]);
    assert!(check_word(&w));
    assert!(!check_word(&[5, 0]));
}

#[test]
fn marks_past_u32_round_trip_here() {
    // Lean marks are unbounded; the kernel (u32) refuses these, this restatement (u64) carries them.
    let big = u32::MAX as u64;
    let rules: Rules = vec![(vec![big], vec![0])];
    let w = encode_input(&rules, &[big], &[0], &[(0, 0)]);
    assert!(check_word(&w));
}

#[test]
fn one_rule_census_search_agrees_with_checker() {
    let mut words: Vec<Word> = vec![vec![]];
    for len in 1..=2u32 {
        for code in 0..(1u64 << len) {
            words.push((0..len).map(|b| (code >> b) & 1).collect());
        }
    }
    let mut starts: Vec<Word> = vec![vec![]];
    for len in 1..=3u32 {
        for code in 0..(1u64 << len) {
            starts.push((0..len).map(|b| (code >> b) & 1).collect());
        }
    }
    let mut systems = 0;
    let mut accepted = 0;
    for l in &words {
        for r in &words {
            let rules: Rules = vec![(l.clone(), r.clone())];
            systems += 1;
            for s in &starts {
                let mut seen: BTreeMap<Word, Vec<(u64, u64)>> = BTreeMap::new();
                seen.insert(s.clone(), vec![]);
                let mut frontier = vec![s.clone()];
                for _ in 0..3 {
                    let mut next = Vec::new();
                    for w in &frontier {
                        for k in 0..=w.len() as u64 {
                            if let Some(w2) = apply(&rules, w, (0, k)) {
                                if !seen.contains_key(&w2) {
                                    let mut c = seen[w].clone();
                                    c.push((0, k));
                                    seen.insert(w2.clone(), c);
                                    next.push(w2);
                                }
                            }
                        }
                    }
                    frontier = next;
                }
                for (t, c) in &seen {
                    assert!(check(&rules, s, t, c));
                    assert!(check_word(&encode_input(&rules, s, t, c)));
                    accepted += 1;
                }
                for k in 0..=s.len() as u64 + 1 {
                    if let Some(t) = apply(&rules, s, (0, k)) {
                        assert!(seen.contains_key(&t));
                    }
                }
            }
        }
    }
    assert_eq!((systems, starts.len()), (49, 15));
    assert!(accepted > 500, "{accepted}");
}
