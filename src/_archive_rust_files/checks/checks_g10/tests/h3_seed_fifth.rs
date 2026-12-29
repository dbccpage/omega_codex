//! Fifth-seed finite check of the path that clears `arb`.
//!
//! Pin `dbccpage/H3V7N5QF` `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/fifth/changes.py`, `code/fifth/cost.py` (`lost`, anchored, no `bra`),
//! `paper/fifth/claim_ledger.md` D8, `lean4/Fifth/Step.lean`, `lean4/Fifth/Cost.lean`.
//!
//! The shortest fifth-seed sequence is the length of a breadth-first walk.
//! It is not a constant substituted for that walk.
//! Task: reach one term, both names on it, nothing asserted, from `a b; arb`.
//! Comparison class: fifth changes (no added loop, no identification of a related pair).
//! Cost measure: number of changes. The walk's length is compared with
//! `cost5(target) - cost5(start)`.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Kind {
    AddTerm,
    AddAssertion(u8, u8),
    Remove(u8, u8),
    Identify(u8, u8),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct St {
    n: u8,
    atoms: Vec<(u8, u8)>,
    a: u8,
    b: u8,
}

fn count(atoms: &[(u8, u8)], p: (u8, u8)) -> usize {
    atoms.iter().filter(|q| **q == p).count()
}

fn merge(u: u8, v: u8, t: u8) -> u8 {
    if t == v {
        u
    } else if v < t {
        t - 1
    } else {
        t
    }
}

fn perform(s: &St, k: Kind) -> St {
    match k {
        Kind::AddTerm => St { n: s.n + 1, ..s.clone() },
        Kind::AddAssertion(x, y) => {
            let mut atoms = s.atoms.clone();
            atoms.push((x, y));
            St { atoms, ..s.clone() }
        }
        Kind::Remove(x, y) => {
            let mut atoms = s.atoms.clone();
            if let Some(i) = atoms.iter().position(|p| *p == (x, y)) {
                atoms.remove(i);
            }
            St { atoms, ..s.clone() }
        }
        Kind::Identify(u, v) => St {
            n: s.n - 1,
            atoms: s.atoms.iter().map(|&(x, y)| (merge(u, v, x), merge(u, v, y))).collect(),
            a: merge(u, v, s.a),
            b: merge(u, v, s.b),
        },
    }
}

fn is_step5(s: &St, k: Kind) -> bool {
    match k {
        Kind::AddTerm => true,
        Kind::AddAssertion(x, y) => x < s.n && y < s.n && x != y,
        Kind::Remove(x, y) => count(&s.atoms, (x, y)) != 0,
        Kind::Identify(u, v) => {
            u < v
                && v < s.n
                && count(&s.atoms, (u, v)) == 0
                && count(&s.atoms, (v, u)) == 0
        }
    }
}

fn lost5(s: &St) -> u32 {
    if s.a == s.b {
        2
    } else if count(&s.atoms, (s.a, s.b)) == 0 {
        1
    } else {
        0
    }
}

fn cost5(s: &St) -> u32 {
    u32::from(s.n) + s.atoms.len() as u32 + 2 * lost5(s)
}

fn steps(s: &St) -> Vec<Kind> {
    let mut out = vec![Kind::AddTerm];
    for x in 0..s.n {
        for y in 0..s.n {
            let add = Kind::AddAssertion(x, y);
            if is_step5(s, add) {
                out.push(add);
            }
            let rem = Kind::Remove(x, y);
            if is_step5(s, rem) {
                out.push(rem);
            }
        }
    }
    for v in 0..s.n {
        for u in 0..v {
            let id = Kind::Identify(u, v);
            if is_step5(s, id) {
                out.push(id);
            }
        }
    }
    out
}

fn canon(mut s: St) -> St {
    s.atoms.sort();
    s
}

/// Shortest fifth-seed walk inside `n ≤ bound_n` and at most `bound_atoms` assertions.
fn shortest(start: &St, goal: &St, bound_n: u8, bound_atoms: usize) -> Option<u32> {
    let start = canon(start.clone());
    let goal = canon(goal.clone());
    let mut seen = BTreeSet::new();
    let mut q = VecDeque::new();
    seen.insert(start.clone());
    q.push_back((start, 0u32));
    while let Some((s, d)) = q.pop_front() {
        if s == goal {
            return Some(d);
        }
        for k in steps(&s) {
            let t = canon(perform(&s, k));
            if t.n > bound_n || t.atoms.len() > bound_atoms || !seen.insert(t.clone()) {
                continue;
            }
            q.push_back((t, d + 1));
        }
    }
    None
}

#[test]
fn clearing_arb_takes_the_computed_cost_gap() {
    let given = St { n: 2, atoms: vec![(0, 1)], a: 0, b: 1 };
    let cleared = St { n: 1, atoms: vec![], a: 0, b: 0 };
    let gap = cost5(&cleared) - cost5(&given);
    let rounds = shortest(&given, &cleared, 3, 3).expect("the cleared state is reached");
    assert_eq!(rounds, gap);
    assert_eq!(rounds, 2);
    assert!(is_step5(&given, Kind::Remove(0, 1)));
    assert!(!is_step5(&given, Kind::Identify(0, 1)));
    let bare = perform(&given, Kind::Remove(0, 1));
    assert!(is_step5(&bare, Kind::Identify(0, 1)));
    assert_eq!(canon(perform(&bare, Kind::Identify(0, 1))), canon(cleared));
}
