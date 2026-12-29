//! Performed checks for the H3 account carriers.
//!
//! Each function walks the same changes the Lean account names.
//! A test compares the walk's length, or the computed count, with the cost
//! measure stated on that account. Pin `dbccpage/H3V7N5QF` at
//! `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Seventh {
    pub n: u8,
    pub m: u8,
}

/// Breadth-first length of a seventh-seed walk from the empty state.
/// States are kept inside `0 ..= cap` so the search is finite.
pub fn seventh_distance(target: Seventh, cap: u8) -> Option<usize> {
    let start = Seventh { n: 0, m: 0 };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = Vec::new();
        if s.n < cap {
            next.push(Seventh { n: s.n + 1, m: s.m });
        }
        if s.n > 0 && s.m < cap {
            next.push(Seventh { n: s.n, m: s.m + 1 });
        }
        if s.m > 0 {
            next.push(Seventh { n: s.n, m: s.m - 1 });
        }
        if s.n > 1 {
            next.push(Seventh { n: s.n - 1, m: s.m });
        }
        for t in next {
            if seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Tag {
    Add,
    Remove,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fourteenth {
    pub n: u8,
    pub loops: u8,
    pub tag: Tag,
}

pub fn fourteenth_distance(target: Fourteenth, cap: u8) -> Option<usize> {
    let start = Fourteenth { n: 0, loops: 0, tag: Tag::Add };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = vec![Fourteenth { n: s.n.saturating_add(1).min(cap), loops: s.loops, tag: Tag::Add }];
        if s.n > 0 && s.loops < cap {
            next.push(Fourteenth { n: s.n, loops: s.loops + 1, tag: Tag::Add });
        }
        if s.loops > 0 {
            next.push(Fourteenth { n: s.n, loops: s.loops - 1, tag: Tag::Remove });
        }
        if s.n > 1 {
            next.push(Fourteenth { n: s.n - 1, loops: s.loops, tag: Tag::Add });
        }
        for t in next {
            if t.n <= cap && seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Fifteenth {
    pub n: u8,
    pub admitted: bool,
}

pub fn fifteenth_distance(target: Fifteenth, cap: u8) -> Option<usize> {
    let start = Fifteenth { n: 0, admitted: false };
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([(start, 0usize)]);
    while let Some((s, d)) = queue.pop_front() {
        if s == target {
            return Some(d);
        }
        let mut next = vec![
            Fifteenth { n: s.n.saturating_add(1).min(cap), admitted: false },
            Fifteenth { n: s.n, admitted: false },
            Fifteenth { n: s.n, admitted: true },
        ];
        if s.n > 0 {
            next.push(Fifteenth { n: s.n - 1, admitted: false });
        }
        for t in next {
            if t.n <= cap && seen.insert(t) {
                queue.push_back((t, d + 1));
            }
        }
    }
    None
}

pub fn coarse(mr: u32, ms: u32) -> u32 {
    mr + ms
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Recorded {
    pub n: u8,
    pub tagged: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TwelfthKind {
    AddTerm,
    AddAssertion,
    Remove,
    Identify,
}

pub fn twelfth_perform(s: Recorded, k: TwelfthKind) -> Recorded {
    match k {
        TwelfthKind::AddTerm => Recorded { n: s.n + 1, tagged: s.tagged },
        TwelfthKind::AddAssertion | TwelfthKind::Remove => s,
        TwelfthKind::Identify => Recorded { n: s.n.saturating_sub(1), tagged: true },
    }
}

pub fn twelfth_run(mut s: Recorded, ks: &[TwelfthKind]) -> Recorded {
    for k in ks {
        s = twelfth_perform(s, *k);
    }
    s
}

pub fn determines(m: u32, w0: u32, w1: u32) -> bool {
    m == 0 || w0 != w1
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Written {
    pub atom: (u8, u8),
    pub a: u8,
    pub b: u8,
}

pub fn letter_past(n: u32) -> (u32, u32) {
    (0, n + 1)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PartialState {
    pub n: u8,
    pub pair: Option<(u8, u8)>,
}

fn rewrite(old: u8, survivor: u8, t: u8) -> u8 {
    if t == old { survivor } else { t }
}

pub fn nineteenth_rewrite(s: PartialState, old: u8, survivor: u8) -> PartialState {
    match s.pair {
        None => s,
        Some((x, y)) => PartialState {
            n: s.n,
            pair: Some((rewrite(old, survivor, x), rewrite(old, survivor, y))),
        },
    }
}

/// Least term-count among states reached in at most `depth` nineteenth changes.
pub fn nineteenth_min_terms(start: PartialState, depth: usize) -> u8 {
    fn walk(s: PartialState, left: usize, best: &mut u8) {
        if s.n < *best {
            *best = s.n;
        }
        if left == 0 {
            return;
        }
        let branches = [
            PartialState { n: s.n + 1, pair: s.pair },
            PartialState { n: s.n, pair: Some((0, 1)) },
            PartialState { n: s.n, pair: None },
            nineteenth_rewrite(s, 0, 1),
        ];
        for t in branches {
            walk(t, left - 1, best);
        }
    }
    let mut best = start.n;
    walk(start, depth, &mut best);
    best
}

pub fn added_count(n: i64, assertions: i64, given_n: i64, given_a: i64) -> i64 {
    (n + assertions) - (given_n + given_a)
}

pub fn binom(n: u32, k: u32) -> u32 {
    match k {
        0 => 1,
        _ => match n {
            0 => 0,
            _ => binom(n - 1, k - 1) + binom(n - 1, k),
        },
    }
}

pub fn pair_count(n: u32) -> u32 {
    match n {
        0 => 0,
        _ => pair_count(n - 1) + (n - 1),
    }
}

pub fn spike(a: u32, b: u32, i: u32, j: u32) -> i64 {
    if i == a && j == b { 1 } else { 0 }
}

pub fn hol(e: impl Fn(u32, u32) -> i64, x: u32, y: u32, z: u32) -> i64 {
    e(x, y) + e(y, z) - e(x, z)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    pub n: u8,
    pub asserted: bool,
    pub legal: bool,
}

pub fn twentyfirst_identify(s: Refused) -> Refused {
    Refused { n: s.n.saturating_sub(1), asserted: false, legal: false }
}

pub fn twentyfirst_add(s: Refused) -> Refused {
    Refused { n: s.n + 1, ..s }
}

pub fn twentyfirst_remove(s: Refused) -> Refused {
    Refused { asserted: false, ..s }
}

/// Base seed. Three orbits. Cost is the explored-round count.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BaseOrbit {
    GivenA,
    GivenB,
    Looped,
}

pub fn base_cost(o: BaseOrbit) -> u8 {
    match o {
        BaseOrbit::GivenA | BaseOrbit::GivenB => 0,
        BaseOrbit::Looped => 1,
    }
}

pub fn base_answers_at(cost: u8) -> Vec<BaseOrbit> {
    [BaseOrbit::GivenA, BaseOrbit::GivenB, BaseOrbit::Looped]
        .into_iter()
        .filter(|o| base_cost(*o) == cost)
        .collect()
}

/// Second seed. One swap of the two names, then the image of an edge.
pub fn swap01(x: u32) -> u32 {
    if x == 0 { 1 } else if x == 1 { 0 } else { x }
}

pub fn edge_image(e: (u32, u32)) -> (u32, u32) {
    (swap01(e.0), swap01(e.1))
}

/// Third seed. A writing is a list of marks. Containment is membership.
pub fn writing_contains(sub: &[u32], sup: &[u32]) -> bool {
    sub.iter().all(|a| sup.contains(a))
}

/// Fourth seed. `i ≤ r` indexes one ordered writing.
pub fn fourth_canon(a: u128, b: u128) -> (u128, u128) {
    if a <= b { (a, b) } else { (b, a) }
}

pub fn fourth_ordered_set(r: u128) -> BTreeSet<(u128, u128)> {
    (0..=r).map(|i| (1 + i, r - i)).collect()
}

pub fn fourth_free_set(r: u128) -> BTreeSet<(u128, u128)> {
    (0..=r).map(|i| fourth_canon(1 + i, r - i)).collect()
}

pub fn fourth_free_bra_set(r: u128) -> BTreeSet<(u128, u128)> {
    (0..=r).map(|i| fourth_canon(1 + i, r - i + 1)).collect()
}

pub fn fourth_ordered(r: u128) -> u128 {
    r + 1
}

pub fn fourth_free(r: u128) -> u128 {
    (r + 1) / 2 + 1
}

pub fn fourth_free_bra(r: u128) -> u128 {
    r / 2 + 1
}

pub fn fourth_result_sum(max_r: u128) -> u128 {
    (0..=max_r).map(fourth_ordered).sum()
}

/// Ninth seed. Binomial closed form, and the orbit walk it is compared with.
pub fn comb_u64(n: u64, mut k: u64) -> u64 {
    if k > n {
        return 0;
    }
    k = k.min(n - k);
    let mut acc = 1u64;
    for i in 0..k {
        acc = acc * (n - i) / (i + 1);
    }
    acc
}

pub fn two_term_count(t: u64) -> u64 {
    let fixed = if t % 2 == 0 { comb_u64(t / 2 + 3, 3) } else { 0 };
    (comb_u64(t + 7, 7) + fixed) / 2
}

pub fn two_term_orbits(t: i64) -> i64 {
    let mut seen = BTreeSet::new();
    for a in -t..=t {
        for b in -t..=t {
            for c in -t..=t {
                for d in -t..=t {
                    if a.abs() + b.abs() + c.abs() + d.abs() == t {
                        let tuple = [a, b, c, d];
                        let rev = [d, c, b, a];
                        seen.insert(if rev < tuple { rev } else { tuple });
                    }
                }
            }
        }
    }
    seen.len() as i64
}

/// Eighth seed. Lost reads the name bit and the r-atom counts, not the s-count.
#[derive(Clone, Copy, Debug)]
pub struct Eighth {
    pub n: u32,
    pub b: u32,
    pub loops: u32,
    pub arb: u32,
    pub other_r: u32,
    pub s_count: u32,
}

pub fn eighth_lost(g: Eighth) -> u32 {
    if g.b == 0 {
        let cap = if g.loops == 0 { 0 } else { 1 };
        2 - cap
    } else if g.arb == 0 {
        1
    } else {
        0
    }
}

pub fn eighth_cost(g: Eighth) -> u32 {
    g.n + g.loops + g.arb + g.other_r + g.s_count + 2 * eighth_lost(g)
}

pub fn eighth_r_part(g: Eighth) -> Eighth {
    Eighth { s_count: 0, ..g }
}

/// Sixteenth seed. The four one-term states, then the pairs among them.
#[derive(Clone, Copy, Debug)]
pub enum OneTerm {
    Empty,
    Term,
    Loop,
    Pair,
}

pub fn one_term_states() -> [OneTerm; 4] {
    [OneTerm::Empty, OneTerm::Term, OneTerm::Loop, OneTerm::Pair]
}

pub fn one_term_potential(s: OneTerm) -> u8 {
    match s {
        OneTerm::Empty => 0,
        OneTerm::Term => 1,
        OneTerm::Loop | OneTerm::Pair => 2,
    }
}

pub fn one_term_n(s: OneTerm) -> u8 {
    match s {
        OneTerm::Empty => 0,
        _ => 1,
    }
}

pub fn one_term_pair_count() -> usize {
    let kept: Vec<OneTerm> = one_term_states()
        .into_iter()
        .filter(|s| one_term_n(*s) <= 1 && one_term_potential(*s) <= 2)
        .collect();
    kept.len() * kept.len()
}

/// Twenty-fourth reading C-I3 on a concrete glue.
pub fn glue_name(n: u32, u: u32, v: u32, w: u32) -> u32 {
    let mapped = if w == v { u } else { w };
    if mapped == n - 1 { v } else { mapped }
}

fn any_below(n: u32, pred: impl Fn(u32) -> bool) -> bool {
    (0..n).any(pred)
}

fn all_below(n: u32, pred: impl Fn(u32) -> bool) -> bool {
    (0..n).all(pred)
}

pub fn id_either(n: u32, u: u32, v: u32, w: u32, fill: impl Fn(u32) -> bool) -> bool {
    w < n - 1 && any_below(n, |w2| fill(w2) && glue_name(n, u, v, w2) == w)
}

pub fn id_both(n: u32, u: u32, v: u32, w: u32, fill: impl Fn(u32) -> bool) -> bool {
    w < n - 1 && all_below(n, |w2| glue_name(n, u, v, w2) != w || fill(w2))
}

pub fn id_never(n: u32, u: u32, v: u32, w: u32, fill: impl Fn(u32) -> bool) -> bool {
    w < n - 1
        && any_below(n, |w2| {
            fill(w2) && w2 != u && w2 != v && glue_name(n, u, v, w2) == w
        })
}

pub fn record_of(n: u32, atoms: &[(bool, u32, u32)]) -> (u32, u32, u32) {
    let r_count = atoms.iter().filter(|a| a.0).count() as u32;
    let s_count = atoms.iter().filter(|a| !a.0).count() as u32;
    (n, r_count, s_count)
}

pub fn excess_at(atoms: &[(bool, u32, u32)], x: u32, y: u32) -> i32 {
    let r = atoms.iter().filter(|a| a.0 && a.1 == x && a.2 == y).count() as i32;
    let s = atoms.iter().filter(|a| !a.0 && a.1 == x && a.2 == y).count() as i32;
    r - s
}

/// L1 row. `ways(d, t)` is the entry at index `t`.
pub fn ways_row(d: u32, max_t: u32) -> Vec<i128> {
    if d == 0 {
        let mut row = vec![0; max_t as usize + 1];
        row[0] = 1;
        return row;
    }
    let prev = ways_row(d - 1, max_t);
    let mut row = Vec::with_capacity(max_t as usize + 1);
    for t in 0..=max_t {
        if t == 0 {
            row.push(1);
        } else {
            let prev_sum: i128 = prev[..=(t as usize - 1)].iter().sum();
            row.push(prev[t as usize] + 2 * prev_sum);
        }
    }
    row
}

pub fn ways(d: u32, t: u32) -> i128 {
    ways_row(d, t)[t as usize]
}

pub fn supported_two_term(t: u32) -> i128 {
    let fixed = if t % 2 == 0 { ways(2, t / 2) } else { 0 };
    (ways(4, t) + fixed) / 2
}

/// Ninth seed. A state is `relations` many `n × n` multiplicity tables.
/// A ground-set permutation acts on every table at once.
/// `two_term_orbits` is the L1 four-tuple reversal walk and is a different count.
/// Task: count joint renaming orbits. Comparison class: lex-least representatives
/// against the Burnside average, and for `n = 2`, `relations = 2` against
/// `two_term_count`. Cost measure: the total of all cells.
pub fn relation_permutations(n: usize) -> Vec<Vec<usize>> {
    fn rec(n: usize, cur: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for v in 0..n {
            if !used[v] {
                used[v] = true;
                cur.push(v);
                rec(n, cur, used, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = Vec::new();
    rec(n, &mut Vec::new(), &mut vec![false; n], &mut out);
    out
}

fn relation_permute_table(e: &[u32], n: usize, p: &[usize]) -> Vec<u32> {
    let mut out = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            out[p[x] * n + p[y]] = e[x * n + y];
        }
    }
    out
}

fn relation_permute_all(tables: &[Vec<u32>], n: usize, p: &[usize]) -> Vec<Vec<u32>> {
    tables.iter().map(|t| relation_permute_table(t, n, p)).collect()
}

fn relation_for_each_comp(total: u32, parts: usize, mut visit: impl FnMut(&[u32])) {
    let mut cur = vec![0u32; parts];
    fn rec(remaining: u32, filled: usize, cur: &mut [u32], visit: &mut impl FnMut(&[u32])) {
        if filled + 1 == cur.len() {
            cur[filled] = remaining;
            visit(cur);
            return;
        }
        for head in 0..=remaining {
            cur[filled] = head;
            rec(remaining - head, filled + 1, cur, visit);
        }
    }
    rec(total, 0, &mut cur, &mut visit);
}

fn relation_tables_of(flat: &[u32], n: usize, relations: usize) -> Vec<Vec<u32>> {
    let cells = n * n;
    (0..relations)
        .map(|i| flat[i * cells..(i + 1) * cells].to_vec())
        .collect()
}

pub fn relation_joint_min(
    tables: &[Vec<u32>],
    n: usize,
    perms: &[Vec<usize>],
) -> (Vec<Vec<u32>>, Vec<usize>) {
    let mut best: Option<(Vec<Vec<u32>>, Vec<usize>)> = None;
    for p in perms {
        let cand = relation_permute_all(tables, n, p);
        if best.as_ref().is_none_or(|(b, _)| cand < *b) {
            best = Some((cand, p.clone()));
        }
    }
    best.expect("n >= 1 has a permutation")
}

pub fn relation_replay_joint(
    tables: &[Vec<u32>],
    n: usize,
    representative: &[Vec<u32>],
    witness: &[usize],
    perms: &[Vec<usize>],
) -> bool {
    let mut sorted = witness.to_vec();
    sorted.sort_unstable();
    if sorted != (0..n).collect::<Vec<_>>() {
        return false;
    }
    if relation_permute_all(tables, n, witness) != representative {
        return false;
    }
    perms.iter().all(|p| {
        let image = relation_permute_all(tables, n, p);
        image.as_slice() >= representative
    })
}

/// Lex-least joint representatives at each total `0..=max_total`.
pub fn relation_orbit_counts(n: usize, max_total: usize, relations: usize) -> Vec<u64> {
    let perms = relation_permutations(n);
    let cells = n * n;
    let parts = relations * cells;
    let mut counts = Vec::with_capacity(max_total + 1);
    for t in 0..=max_total {
        let mut reps = BTreeSet::new();
        let mut self_min = 0u64;
        relation_for_each_comp(t as u32, parts, |flat| {
            let tables = relation_tables_of(flat, n, relations);
            let (rep, _) = relation_joint_min(&tables, n, &perms);
            if rep == tables {
                self_min += 1;
            }
            reps.insert(rep);
        });
        assert_eq!(
            self_min, reps.len() as u64,
            "each orbit contributes its lex-least state once (n={n}, total={t}, relations={relations})"
        );
        counts.push(reps.len() as u64);
    }
    counts
}

fn relation_cycle_lengths(perm: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; perm.len()];
    let mut out = Vec::new();
    for i in 0..perm.len() {
        if !seen[i] {
            let (mut length, mut j) = (0usize, i);
            while !seen[j] {
                seen[j] = true;
                j = perm[j];
                length += 1;
            }
            out.push(length);
        }
    }
    out
}

pub fn relation_burnside_counts(n: usize, max_total: usize, relations: usize) -> Vec<u64> {
    let perms = relation_permutations(n);
    let mut acc = vec![0u64; max_total + 1];
    for p in &perms {
        let on_cells: Vec<usize> = (0..n)
            .flat_map(|x| (0..n).map(move |y| p[x] * n + p[y]))
            .collect();
        let once = relation_cycle_lengths(&on_cells);
        let mut series = vec![0u64; max_total + 1];
        series[0] = 1;
        for _ in 0..relations {
            for &length in &once {
                let mut new = vec![0u64; max_total + 1];
                for (i, &a) in series.iter().enumerate() {
                    if a != 0 {
                        let mut k = 0;
                        while i + k <= max_total {
                            new[i + k] = new[i + k].checked_add(a).expect("Burnside series overflow");
                            k += length;
                        }
                    }
                }
                series = new;
            }
        }
        for (a, b) in acc.iter_mut().zip(&series) {
            *a = a.checked_add(*b).expect("Burnside sum overflow");
        }
    }
    let nfact = perms.len() as u64;
    assert!(acc.iter().all(|a| a % nfact == 0), "Burnside sum divides by n!");
    acc.into_iter().map(|a| a / nfact).collect()
}
