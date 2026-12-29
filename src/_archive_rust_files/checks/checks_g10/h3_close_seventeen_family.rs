//! Computed censuses for seeds seventeen, eighteenth, twentieth, and twenty-first.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`,
//! read from `code/eighteenth/writing.py`, `code/eighteenth/explore.py`,
//! `code/twentieth/order.py`, `code/twentyfirst/refusal.py`,
//! `code/xry/changes.py`, `code/xry/state.py`, `code/xry/cost.py`.
//! The index model is the pin's: terms `0 .. n-1`, bit `x * n + y`, canonical
//! least writing. It is not the list carrier of `H3SeedSeventeenFamily.lean`.
//! Counts are computed. Historical totals are not hard-coded as the result.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Ix {
    pub n: u8,
    pub mask: u32,
    pub names: Option<(u8, u8)>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Kind {
    Identify,
    Remove,
    AddTerm,
    AddAssertion,
}

#[derive(Clone, Copy, Debug)]
pub struct Change {
    pub kind: Kind,
    pub x: i8,
    pub y: i8,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Listing {
    Base,
    Reverse,
    ByAdditions,
}

pub fn has(s: Ix, x: u8, y: u8) -> bool {
    let bit = (x as u32) * (s.n as u32) + (y as u32);
    (s.mask >> bit) & 1 == 1
}

pub fn pairs(s: Ix) -> Vec<(u8, u8)> {
    let mut out = Vec::new();
    for x in 0..s.n {
        for y in 0..s.n {
            if has(s, x, y) {
                out.push((x, y));
            }
        }
    }
    out
}

pub fn from_pairs(n: u8, ps: impl IntoIterator<Item = (u8, u8)>, names: Option<(u8, u8)>) -> Ix {
    let mut mask = 0u32;
    for (x, y) in ps {
        let bit = (x as u32) * (n as u32) + (y as u32);
        mask |= 1 << bit;
    }
    Ix { n, mask, names }
}

pub fn given(bra: bool, anchored: bool) -> Ix {
    let mut ps = vec![(0u8, 1u8)];
    if bra {
        ps.push((1, 0));
    }
    let names = if anchored { Some((0, 1)) } else { None };
    from_pairs(2, ps, names)
}

pub fn kind_label(kind: Kind) -> &'static str {
    match kind {
        Kind::Identify => "identify two terms",
        Kind::Remove => "remove an assertion",
        Kind::AddTerm => "add a term",
        Kind::AddAssertion => "add an assertion",
    }
}

pub fn additions(c: Change) -> (i8, i8) {
    match c.kind {
        Kind::AddTerm => (1, 0),
        Kind::AddAssertion => (0, 1),
        Kind::Identify | Kind::Remove => (0, 0),
    }
}

pub fn changes(s: Ix) -> Vec<Change> {
    let mut out = Vec::new();
    for x in 0..s.n {
        for y in (x + 1)..s.n {
            out.push(Change { kind: Kind::Identify, x: x as i8, y: y as i8 });
        }
    }
    for (x, y) in pairs(s) {
        out.push(Change { kind: Kind::Remove, x: x as i8, y: y as i8 });
    }
    out.push(Change { kind: Kind::AddTerm, x: -1, y: -1 });
    for x in 0..s.n {
        for y in 0..s.n {
            if !has(s, x, y) {
                out.push(Change { kind: Kind::AddAssertion, x: x as i8, y: y as i8 });
            }
        }
    }
    out
}

pub fn identification_map(n: u8, x: u8, y: u8) -> Vec<u8> {
    (0..n)
        .map(|t| if t == y { x } else if t > y { t - 1 } else { t })
        .collect()
}

pub fn perform(s: Ix, c: Change) -> Ix {
    match c.kind {
        Kind::AddTerm => from_pairs(s.n + 1, pairs(s), s.names),
        Kind::Identify => {
            let x = c.x as u8;
            let y = c.y as u8;
            let q = identification_map(s.n, x, y);
            let names = s.names.map(|(a, b)| (q[a as usize], q[b as usize]));
            let ps = pairs(s).into_iter().map(|(u, v)| (q[u as usize], q[v as usize]));
            from_pairs(s.n - 1, ps, names)
        }
        Kind::Remove => {
            let bit = (c.x as u32) * (s.n as u32) + (c.y as u32);
            Ix { n: s.n, mask: s.mask & !(1 << bit), names: s.names }
        }
        Kind::AddAssertion => {
            let bit = (c.x as u32) * (s.n as u32) + (c.y as u32);
            Ix { n: s.n, mask: s.mask | (1 << bit), names: s.names }
        }
    }
}

pub fn obstructed(s: Ix, c: Change) -> bool {
    match c.kind {
        Kind::Identify => {
            let x = c.x as u8;
            let y = c.y as u8;
            has(s, x, y) || has(s, y, x)
        }
        Kind::AddAssertion => c.x == c.y,
        Kind::Remove | Kind::AddTerm => false,
    }
}

pub fn legal(s: Ix) -> bool {
    (0..s.n).all(|x| !has(s, x, x))
}

pub fn perms(n: u8) -> Vec<Vec<u8>> {
    fn rec(n: u8, used: &mut [bool], cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == n as usize {
            out.push(cur.clone());
            return;
        }
        for i in 0..n {
            if !used[i as usize] {
                used[i as usize] = true;
                cur.push(i);
                rec(n, used, cur, out);
                cur.pop();
                used[i as usize] = false;
            }
        }
    }
    let mut out = Vec::new();
    if n == 0 {
        out.push(Vec::new());
        return out;
    }
    rec(n, &mut vec![false; n as usize], &mut Vec::new(), &mut out);
    out
}

pub fn apply_perm(s: Ix, p: &[u8]) -> Ix {
    let ps = pairs(s).into_iter().map(|(x, y)| (p[x as usize], p[y as usize]));
    let names = s.names.map(|(a, b)| (p[a as usize], p[b as usize]));
    from_pairs(s.n, ps, names)
}

pub fn canonical(s: Ix) -> Ix {
    let mut best: Option<(u32, u8, u8)> = None;
    for p in perms(s.n) {
        let img = apply_perm(s, &p);
        let (a, b) = match s.names {
            None => (0, 0),
            Some(_) => img.names.expect("a rewriting keeps names"),
        };
        let cand = (img.mask, a, b);
        if best.map(|b0| cand < b0).unwrap_or(true) {
            best = Some(cand);
        }
    }
    let (mask, a, b) = best.expect("the identity rewriting is one permutation");
    Ix {
        n: s.n,
        mask,
        names: s.names.map(|_| (a, b)),
    }
}

pub fn order_key(s: Ix) -> (u8, u32, i8, i8) {
    let (a, b) = match s.names {
        Some((a, b)) => (a as i8, b as i8),
        None => (-1, -1),
    };
    (s.n, s.mask, a, b)
}

pub fn added_sum(s: Ix) -> i32 {
    s.n as i32 - 2 + s.mask.count_ones() as i32 - 1
}

pub fn falling_product(letters: u128, n: u128) -> u128 {
    let mut ways = 1u128;
    for offset in 0..n {
        ways *= letters - offset;
    }
    ways
}

pub fn falling_recursive(letters: u128, k: u128) -> u128 {
    if k == 0 {
        1
    } else if letters < k {
        0
    } else {
        falling_recursive(letters, k - 1) * (letters - (k - 1))
    }
}

pub fn letter_supply(n: u128, aut: u128, letters: u128) -> u128 {
    assert!(letters >= n && aut > 0);
    falling_product(letters, n) / aut
}

pub fn fact(n: u8) -> u64 {
    let mut a = 1u64;
    for i in 1..=n as u64 {
        a *= i;
    }
    a
}

pub fn orbit_and_aut(s: Ix) -> (usize, usize) {
    let mut images = BTreeSet::new();
    let mut aut = 0usize;
    for p in perms(s.n) {
        let img = apply_perm(s, &p);
        if img == s {
            aut += 1;
        }
        images.insert(img);
    }
    (images.len(), aut)
}

pub fn list_changes(s: Ix, listing: Listing) -> Vec<Change> {
    let mut pending = changes(s);
    match listing {
        Listing::Base => {}
        Listing::Reverse => pending.reverse(),
        Listing::ByAdditions => pending.sort_by(|c, d| {
            (additions(*c), kind_label(c.kind), c.x, c.y).cmp(&(
                additions(*d),
                kind_label(d.kind),
                d.x,
                d.y,
            ))
        }),
    }
    pending
}

pub fn bfs(start: Ix, bound: u8, rounds: usize, listing: Listing) -> BTreeMap<Ix, usize> {
    let root = canonical(start);
    let mut depth = BTreeMap::new();
    depth.insert(root, 0usize);
    let mut wave = vec![root];
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        let mut ordered = wave.clone();
        ordered.sort_by_key(|s| order_key(*s));
        for state in ordered {
            for change in list_changes(state, listing) {
                if obstructed(state, change) {
                    continue;
                }
                let out = perform(state, change);
                if out.n > bound {
                    continue;
                }
                let out = canonical(out);
                if !depth.contains_key(&out) {
                    depth.insert(out, rnd);
                    found.push(out);
                }
            }
        }
        if found.is_empty() {
            break;
        }
        wave = found;
    }
    depth
}

pub fn expand_capped(start: Ix, bound: u8, expansions: usize, by_additions: bool) -> BTreeMap<Ix, usize> {
    let root = canonical(start);
    let mut depth = BTreeMap::new();
    depth.insert(root, 0usize);
    let mut pending = vec![root];
    let mut expanded = 0usize;
    while !pending.is_empty() && expanded < expansions {
        if by_additions {
            pending.sort_by_key(|s| (added_sum(*s), depth[s], order_key(*s)));
        } else {
            pending.sort_by_key(|s| (depth[s], order_key(*s)));
        }
        let state = pending.remove(0);
        expanded += 1;
        let next_depth = depth[&state] + 1;
        for change in changes(state) {
            if obstructed(state, change) {
                continue;
            }
            let out = perform(state, change);
            if out.n > bound {
                continue;
            }
            let out = canonical(out);
            if !depth.contains_key(&out) {
                depth.insert(out, next_depth);
                pending.push(out);
            }
        }
    }
    depth
}

pub fn keys_of(depth: &BTreeMap<Ix, usize>) -> BTreeSet<Ix> {
    depth.keys().copied().collect()
}

pub fn frontier_of(depth: &BTreeMap<Ix, usize>, bound: u8) -> BTreeSet<Ix> {
    depth.keys().copied().filter(|s| s.n == bound).collect()
}

pub fn has_two_way(s: Ix) -> bool {
    pairs(s).into_iter().any(|(x, y)| has(s, y, x))
}

pub fn cost_anchored(s: Ix, bra: bool) -> i32 {
    let (a, b) = s.names.expect("anchored cost reads the names");
    let m0 = if bra { 2 } else { 1 };
    let given_size = 2 + m0;
    let initial = if bra { 2 } else { 1 };
    let destroyed = if a == b {
        1 + initial
    } else {
        let mut d = 0;
        if !has(s, a, b) {
            d += 1;
        }
        if bra && !has(s, b, a) {
            d += 1;
        }
        d
    };
    s.n as i32 + s.mask.count_ones() as i32 - given_size + 2 * destroyed
}

pub fn cost_free(s: Ix, bra: bool) -> i32 {
    let m0 = if bra { 2 } else { 1 };
    let given_size = 2 + m0;
    let m = s.mask.count_ones();
    let lost = if s.n == 1 {
        1 + m0
    } else if m == 0 {
        m0
    } else if bra && !has_two_way(s) {
        1
    } else {
        0
    };
    s.n as i32 + m as i32 - given_size + 2 * lost
}

pub fn explore_written(start: Ix, bound: u8, rounds: usize) -> BTreeMap<Ix, usize> {
    let mut depth = BTreeMap::new();
    depth.insert(start, 0usize);
    let mut wave = vec![start];
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        for state in &wave {
            for change in changes(*state) {
                if obstructed(*state, change) {
                    continue;
                }
                let out = perform(*state, change);
                assert!(legal(out), "an unobstructed change asserted xrx");
                if out.n > bound {
                    continue;
                }
                if !depth.contains_key(&out) {
                    depth.insert(out, rnd);
                    found.push(out);
                }
            }
        }
        if found.is_empty() {
            break;
        }
        found.sort_by_key(|s| order_key(*s));
        wave = found;
    }
    depth
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Closure {
    Base,
    Refusing,
}

pub fn explore_closure(start: Ix, bound: u8, rounds: usize, mode: Closure) -> (BTreeMap<Ix, usize>, u64) {
    let root = canonical(start);
    let mut depth = BTreeMap::new();
    depth.insert(root, 0usize);
    let mut wave = vec![root];
    let mut counted = 0u64;
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        let mut ordered = wave.clone();
        ordered.sort_by_key(|s| order_key(*s));
        for state in ordered {
            for change in changes(state) {
                let out = perform(state, change);
                let bad = !legal(out);
                let blocked = obstructed(state, change);
                if blocked {
                    assert!(bad, "an obstructed change on a legal state left no xrx");
                }
                if bad {
                    assert!(blocked, "an xrx outcome was not the local obstruction");
                }
                let recorded = match mode {
                    Closure::Base => {
                        if blocked {
                            counted += 1;
                            continue;
                        }
                        out
                    }
                    Closure::Refusing => {
                        if bad {
                            counted += 1;
                            state
                        } else {
                            out
                        }
                    }
                };
                if recorded.n > bound {
                    continue;
                }
                let recorded = canonical(recorded);
                if !depth.contains_key(&recorded) {
                    depth.insert(recorded, rnd);
                    found.push(recorded);
                }
            }
        }
        if found.is_empty() {
            break;
        }
        wave = found;
    }
    (depth, counted)
}
