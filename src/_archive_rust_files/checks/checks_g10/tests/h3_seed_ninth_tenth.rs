//! Performed witnessing for seeds ninth and tenth, past the bound in
//! `checks_g06` `two_relation_counts` (`n ≤ 3` and total `≤ 6`; rounds `r ≤ 8`
//! with at most two terms; one-term shortest sequences `p + q ≤ 3`).
//!
//! Pin H3V7N5QF `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
//! `evidence/ninth/counts.csv`, `paper/ninth/paper.md` D11, `paper/tenth/paper.md` D12.
//! A state is a pair of `n × n` multiplicity tables. A term permutation acts on
//! both tables at once: `new(p x, p y) = e(x, y)`. Orbits are counted by the
//! lex-least joint representative and, separately, by Burnside. Identification
//! in the sequence counts sends the higher label onto the lower (`x < y`), the
//! same neighbour as `two_relation_counts.rs`, which agrees with `glue` for `u < v`.
//!
//! Layer: performed witnessing. `two_term_orbits_formula` and
//! `round_at_most_two_pin` are the Lean closed forms. `tagged_clearable_minimum`
//! is the Lean minimum. This file enumerates; it does not restate DER-99.
//!
//! A pass shows the enumerated cells below. A pass does not show `n > 4`, totals
//! above the enumerated maxima, or a round outside `0..=12`.

use checks_g10::h3_accounts as a;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

fn convolve(a: &[u64], b: &[u64]) -> Vec<u64> {
    (0..a.len())
        .map(|t| (0..=t).map(|i| a[i].checked_mul(b[t - i]).expect("product overflow")).sum())
        .collect()
}

fn round_closed_form(r: u64) -> u64 {
    let mut out = u64::from(r == 0);
    if r >= 1 {
        out += r;
    }
    if r >= 2 {
        let even = if r % 2 == 0 { a::comb_u64(r / 2 + 2, 3) } else { 0 };
        out += (a::comb_u64(r + 5, 7) + even) / 2;
    }
    out
}

type Atom = (u8, u8, u8);
type SeqState = (u8, Vec<Atom>);

fn seq_neighbours(st: &SeqState) -> Vec<SeqState> {
    let (n, atoms) = st;
    let n = *n;
    let mut out = vec![(n + 1, atoms.clone())];
    for q in 0..2u8 {
        for x in 0..n {
            for y in 0..n {
                let mut next = atoms.clone();
                next.push((q, x, y));
                next.sort_unstable();
                out.push((n, next));
            }
        }
    }
    let mut seen = BTreeSet::new();
    for a in atoms {
        if seen.insert(*a) {
            let mut next = atoms.clone();
            let pos = next.iter().position(|b| b == a).expect("atom present");
            next.remove(pos);
            out.push((n, next));
        }
    }
    for x in 0..n {
        for y in (x + 1)..n {
            let mv = |v: u8| -> u8 {
                let v = if v == y { x } else { v };
                if v > y { v - 1 } else { v }
            };
            let mut next: Vec<Atom> = atoms.iter().map(|&(q, a, b)| (q, mv(a), mv(b))).collect();
            next.sort_unstable();
            out.push((n - 1, next));
        }
    }
    out
}

fn shortest_sequence_count(p: usize, q: usize) -> u64 {
    let mut atoms = vec![(0u8, 0u8, 0u8); p];
    atoms.extend(vec![(1u8, 0u8, 0u8); q]);
    let target: SeqState = (1, atoms);
    let length = 1 + p + q;
    let mut layer: BTreeMap<SeqState, u64> = BTreeMap::new();
    layer.insert((0, Vec::new()), 1);
    for k in 0..=length {
        if k < length && layer.contains_key(&target) {
            panic!("a shorter sequence reaches ({p}, {q}) at length {k}");
        }
        if k == length {
            break;
        }
        let mut next: BTreeMap<SeqState, u64> = BTreeMap::new();
        for (st, ways) in &layer {
            for nb in seq_neighbours(st) {
                *next.entry(nb).or_insert(0) += ways;
            }
        }
        layer = next;
    }
    *layer.get(&target).unwrap_or_else(|| panic!("no sequence of length {length} reaches ({p}, {q})"))
}

#[test]
fn ninth_counts_past_two_relation_bound() {
    let two1 = a::relation_orbit_counts(1, 11, 2);
    let two2 = a::relation_orbit_counts(2, 10, 2);
    let two3 = a::relation_orbit_counts(3, 7, 2);
    let two4 = a::relation_orbit_counts(4, 4, 2);
    assert_eq!(two1, a::relation_burnside_counts(1, 11, 2));
    assert_eq!(two2, a::relation_burnside_counts(2, 10, 2));
    assert_eq!(two3, a::relation_burnside_counts(3, 7, 2));
    assert_eq!(two4, a::relation_burnside_counts(4, 4, 2));

    for t in 0..=11 {
        assert_eq!(two1[t], (t as u64) + 1, "one term has a trivial renaming group");
    }
    for t in 0..=10 {
        assert_eq!(two2[t], a::two_term_count(t as u64));
    }
    assert_ne!(a::comb_u64(15, 7) / 2, two2[8]);

    let one2 = a::relation_orbit_counts(2, 10, 1);
    let one3 = a::relation_orbit_counts(3, 7, 1);
    let one4 = a::relation_orbit_counts(4, 4, 1);
    assert_eq!(one2, a::relation_burnside_counts(2, 10, 1));
    assert_eq!(one3, a::relation_burnside_counts(3, 7, 1));
    assert_eq!(one4, a::relation_burnside_counts(4, 4, 1));
    let prod2 = convolve(&one2, &one2);
    let prod3 = convolve(&one3, &one3);
    let prod4 = convolve(&one4, &one4);
    assert_ne!(prod2[2], two2[2]);
    assert_ne!(prod2[7], two2[7]);
    assert_ne!(prod3[7], two3[7]);
    assert_ne!(prod4[2], two4[2]);

    for r in 0..=12 {
        let mut count = u64::from(r == 0);
        if r >= 1 {
            count += two1[r - 1];
        }
        if r >= 2 {
            count += two2[r - 2];
        }
        assert_eq!(count, round_closed_form(r as u64));
    }

    let perms2 = a::relation_permutations(2);
    let original = vec![vec![1, 0, 0, 0], vec![0, 0, 0, 0]];
    let (rep, wit) = a::relation_joint_min(&original, 2, &perms2);
    assert_eq!(rep, vec![vec![0, 0, 0, 1], vec![0, 0, 0, 0]]);
    assert_eq!(wit, vec![1, 0]);
    assert!(a::relation_replay_joint(&original, 2, &rep, &wit, &perms2));
    assert!(!a::relation_replay_joint(&original, 2, &original, &wit, &perms2));
    assert!(!a::relation_replay_joint(&original, 2, &rep, &[0, 1], &perms2));
    assert!(!a::relation_replay_joint(&original, 2, &rep, &[0, 0], &perms2));
    assert!(!a::relation_replay_joint(&original, 2, &rep, &[0, 2], &perms2));
}

#[test]
fn ninth_shortest_sequences_past_pq_bound() {
    let anchors = [
        (0, 0, 1),
        (1, 0, 1),
        (0, 1, 1),
        (2, 0, 1),
        (1, 1, 2),
        (0, 2, 1),
        (3, 0, 1),
        (2, 1, 3),
        (1, 2, 3),
        (0, 3, 1),
    ];
    for (p, q, expected) in anchors {
        let got = shortest_sequence_count(p, q);
        assert_eq!(got, expected);
        assert_eq!(got, a::comb_u64((p + q) as u64, p as u64));
    }
    let past = [(4, 0, 1), (3, 1, 4), (2, 2, 6), (1, 3, 4), (0, 4, 1)];
    for (p, q, expected) in past {
        let got = shortest_sequence_count(p, q);
        assert_eq!(got, expected, "C({p}+{q}, {p}) past p+q ≤ 3");
        assert_eq!(got, a::comb_u64((p + q) as u64, p as u64));
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Tag {
    NothingLeft,
    Clearable,
    Uncleared,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Tagged {
    n: u8,
    atoms: Vec<Atom>,
    tag: Tag,
}

fn bare(atoms: &[Atom], term: u8) -> bool {
    atoms.iter().all(|&(_, x, y)| x != term && y != term)
}

fn tagged_neighbours(st: &Tagged) -> Vec<Tagged> {
    let mut out = Vec::new();
    out.push(Tagged {
        n: st.n + 1,
        atoms: st.atoms.clone(),
        tag: Tag::NothingLeft,
    });
    for q in 0..2u8 {
        for x in 0..st.n {
            for y in 0..st.n {
                let mut atoms = st.atoms.clone();
                atoms.push((q, x, y));
                atoms.sort_unstable();
                out.push(Tagged { n: st.n, atoms, tag: Tag::NothingLeft });
            }
        }
    }
    let mut seen = BTreeSet::new();
    for a in &st.atoms {
        if seen.insert(*a) {
            let mut atoms = st.atoms.clone();
            let pos = atoms.iter().position(|b| b == a).expect("atom present");
            atoms.remove(pos);
            out.push(Tagged { n: st.n, atoms, tag: Tag::Clearable });
        }
    }
    for x in 0..st.n {
        for y in (x + 1)..st.n {
            let mv = |v: u8| -> u8 {
                let v = if v == y { x } else { v };
                if v > y { v - 1 } else { v }
            };
            let mut atoms: Vec<Atom> = st.atoms.iter().map(|&(q, a, b)| (q, mv(a), mv(b))).collect();
            atoms.sort_unstable();
            let tag = if bare(&st.atoms, x) || bare(&st.atoms, y) {
                Tag::Clearable
            } else {
                Tag::Uncleared
            };
            out.push(Tagged { n: st.n - 1, atoms, tag });
        }
    }
    out
}

fn add_term(st: &Tagged) -> Tagged {
    Tagged { n: st.n + 1, atoms: st.atoms.clone(), tag: Tag::NothingLeft }
}

fn identify_higher_onto_lower(st: &Tagged, x: u8, y: u8) -> Tagged {
    assert!(x < y && y < st.n);
    tagged_neighbours(st)
        .into_iter()
        .find(|nxt| nxt.n == st.n - 1 && {
            let mv = |v: u8| -> u8 {
                let v = if v == y { x } else { v };
                if v > y { v - 1 } else { v }
            };
            let mut atoms: Vec<Atom> = st.atoms.iter().map(|&(q, a, b)| (q, mv(a), mv(b))).collect();
            atoms.sort_unstable();
            nxt.atoms == atoms
        })
        .expect("x < y identification is a neighbour")
}

#[test]
fn tenth_tagged_clearable_minimum_witness() {
    let start = Tagged { n: 0, atoms: Vec::new(), tag: Tag::NothingLeft };
    let one_nothing = add_term(&start);
    let two_empty = add_term(&one_nothing);
    let clearable = identify_higher_onto_lower(&two_empty, 0, 1);
    assert_eq!(one_nothing.n, 1);
    assert!(one_nothing.atoms.is_empty());
    assert_eq!(one_nothing.tag, Tag::NothingLeft);
    assert_eq!(two_empty.n, 2);
    assert!(two_empty.atoms.is_empty());
    assert_eq!(two_empty.tag, Tag::NothingLeft);
    assert_eq!(
        clearable,
        Tagged { n: 1, atoms: Vec::new(), tag: Tag::Clearable }
    );
    assert_eq!(one_nothing.n as u32 + one_nothing.atoms.len() as u32, 1);

    let mut dist: BTreeMap<Tagged, u8> = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(start.clone(), 0);
    queue.push_back(start);
    while let Some(st) = queue.pop_front() {
        let d = dist[&st];
        if d == 3 {
            continue;
        }
        for nxt in tagged_neighbours(&st) {
            if dist.insert(nxt.clone(), d + 1).is_none() {
                queue.push_back(nxt);
            }
        }
    }
    let one_clear = Tagged { n: 1, atoms: Vec::new(), tag: Tag::Clearable };
    assert_eq!(dist[&one_nothing], 1);
    assert_eq!(dist[&one_clear], 3);
    for (st, d) in &dist {
        if *d <= 2 {
            assert_eq!(st.tag, Tag::NothingLeft, "depth {d} still carries nothing-left");
        }
    }
}
