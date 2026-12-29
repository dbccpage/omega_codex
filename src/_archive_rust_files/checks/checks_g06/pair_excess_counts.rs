//! Finite computation: orbit counts of two-relation excess tables (seeds 22 and
//! 23) and the census of deciding triple sets (seed 25).  Replaces
//! `scripts/check_pair_excess_counts.py`.
//!
//! Source: H3V7N5QF @ e38945d, paper/twentysecond/paper.md (D11),
//! paper/twentythird/paper.md (D14), paper/twentyfifth/paper.md (D7, ledger K10).
//! Reconstructed from the paper statements; no explorer code is read or copied.
//!
//! Layer: performed witnessing (a bounded finite computation).  Every figure
//! printed is labelled FINITE_COMPUTATION together with the bounds it was
//! computed at.  Nothing here states a general criterion; in particular no rank
//! criterion C(n - 1, 2) is asserted.  The deciding test is computed directly at
//! each set: "balancing every triple of F forces balancing every triple" (rank
//! of F equals rank of all triples over Q), with an integer witness for every
//! set that does not decide.
//!
//! Objects.
//! - Seed 22.  A result on n terms is an excess table e: n x n -> Z (ordered
//!   pairs, loops included) up to a rewriting (a permutation of the terms acting
//!   on both coordinates).  Its weight is t = sum |e|; its round is n + t.
//! - Seed 23.  As seed 22, with e also identified with e + dg,
//!   dg(x, y) = g(x) - g(y) for any g: n -> Z.  Its weight is the least
//!   sum |e + dg|; here the least is taken over g with g(0) = 0 and
//!   |g(x)| <= 2t + 1, a bounded search.
//! - Seed 25.  With every loop and two-way sum zero, a filled triple {x, y, z}
//!   balances e when e(x, y) + e(y, z) + e(z, x) = 0.  A set F of triples decides
//!   when every such e balancing F balances every triple.  The census counts
//!   unoriented sets up to rewriting.
//!
//! Conventions stated explicitly (H3V ledger 22:D11 omits the first):
//! - two(0) = 1: the two-term table that is zero everywhere is one result.  The
//!   closed form 4t(t^2 + 2)/3 + [t even] t gives 0 at t = 0, so dropping the
//!   convention gives round 2 the count one(1) + 0 = 2 instead of 3.
//! - one(0) = 1, one(t) = 2 for t >= 1.
//! - Round r with at most two terms:
//!   [r = 0] + [r >= 1] one(r - 1) + [r >= 2] two(r - 2).
//!
//! Every closed form entering a round sum (one, two for seed 22; 2t^2 + t + 1
//! for seed 23) is checked by Burnside at every weight that sum uses, so the
//! 100-round totals do not rest on the closed forms alone.  For seed 23 that
//! Burnside count is over the reduced coordinates (d0, d1, S) of a two-term
//! table; the reduction itself is checked by listing only up to `max_t23`.
//!
//! Counts are `i128`; rational elimination uses `BigRational`.

use crate::jobj;
use crate::pyjson::J;
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;

pub const LABEL: &str = "FINITE_COMPUTATION";

// --------------------------------------------------------------------------
// Generic helpers
// --------------------------------------------------------------------------

fn l1_fill(dim: usize, t: i64, at: usize, cur: &mut Vec<i64>, out: &mut Vec<Vec<i64>>) {
    if at == dim {
        if t == 0 {
            out.push(cur.clone());
        }
        return;
    }
    for v in -t..=t {
        cur[at] = v;
        l1_fill(dim, t - v.abs(), at + 1, cur, out);
    }
}

/// All integer vectors of length `dim` with sum of absolute values exactly `t`.
pub fn l1_points(dim: usize, t: i64) -> Vec<Vec<i64>> {
    let mut out = Vec::new();
    let mut cur = vec![0; dim];
    l1_fill(dim, t, 0, &mut cur, &mut out);
    out
}

/// All permutations of 0..n in lexicographic order.
pub fn permutations(n: usize) -> Vec<Vec<usize>> {
    fn go(n: usize, cur: &mut Vec<usize>, used: &mut Vec<bool>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for v in 0..n {
            if !used[v] {
                used[v] = true;
                cur.push(v);
                go(n, cur, used, out);
                cur.pop();
                used[v] = false;
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut vec![false; n], &mut out);
    out
}

/// Rewrite an n x n table (row-major) by the permutation p: new(p x, p y) = e(x, y).
pub fn permute_table(e: &[i64], n: usize, p: &[usize]) -> Vec<i64> {
    let mut out = vec![0; n * n];
    for x in 0..n {
        for y in 0..n {
            out[p[x] * n + p[y]] = e[x * n + y];
        }
    }
    out
}

/// Product of two polynomials truncated at degree `deg` (`a.len() <= deg + 1`).
pub fn poly_mul(a: &[i128], b: &[i128], deg: usize) -> Vec<i128> {
    let mut out = vec![0; deg + 1];
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        for (j, &bj) in b.iter().enumerate() {
            if i + j > deg {
                break;
            }
            out[i + j] += ai * bj;
        }
    }
    out
}

pub fn cycle_lengths(p: &[usize]) -> Vec<usize> {
    let mut seen = vec![false; p.len()];
    let mut lens = Vec::new();
    for i in 0..p.len() {
        if !seen[i] {
            let mut len = 0;
            let mut j = i;
            while !seen[j] {
                seen[j] = true;
                j = p[j];
                len += 1;
            }
            lens.push(len);
        }
    }
    lens
}

/// Every tuple of length `len` with entries in -bound..=bound, in odometer order.
fn for_each_box(len: usize, bound: i64, mut f: impl FnMut(&[i64])) {
    if bound < 0 && len > 0 {
        return;
    }
    let mut cur = vec![-bound; len];
    loop {
        f(&cur);
        let mut at = len;
        loop {
            if at == 0 {
                return;
            }
            at -= 1;
            if cur[at] < bound {
                cur[at] += 1;
                break;
            }
            cur[at] = -bound;
        }
    }
}

// --------------------------------------------------------------------------
// Seed 22: excess tables up to rewriting
// --------------------------------------------------------------------------

/// Orbits of n x n integer tables of weight t under rewriting, by listing.
pub fn brute22(n: usize, t: i64) -> i128 {
    let perms = permutations(n);
    let mut seen: BTreeSet<Vec<i64>> = BTreeSet::new();
    for e in l1_points(n * n, t) {
        let least = perms.iter().map(|p| permute_table(&e, n, p)).min().expect("at least the identity");
        seen.insert(least);
    }
    seen.len() as i128
}

/// Burnside count: average over rewritings of the product over cycles of ordered
/// pairs of (1 + x^L) / (1 - x^L), as a power series truncated at degree `deg`.
pub fn burnside22(n: usize, deg: i64) -> Result<Vec<i128>, String> {
    if deg < 0 {
        return Err("IndexError: burnside22 needs a degree of at least 0".to_string());
    }
    let deg = deg as usize;
    let mut total = vec![0i128; deg + 1];
    let perms = permutations(n);
    for p in &perms {
        // the permutation induced on ordered pairs
        let mut pair_perm = Vec::with_capacity(n * n);
        for x in 0..n {
            for y in 0..n {
                pair_perm.push(p[x] * n + p[y]);
            }
        }
        let mut series = vec![0i128; deg + 1];
        series[0] = 1;
        for len in cycle_lengths(&pair_perm) {
            // (1 + x^L)/(1 - x^L) = 1 + 2 x^L + 2 x^{2L} + ...
            let mut factor = vec![0i128; deg + 1];
            factor[0] = 1;
            let mut k = len;
            while k <= deg {
                factor[k] = 2;
                k += len;
            }
            series = poly_mul(&series, &factor, deg);
        }
        for (a, b) in total.iter_mut().zip(series.iter()) {
            *a += b;
        }
    }
    let order = perms.len() as i128;
    if total.iter().any(|c| c % order != 0) {
        return Err("AssertionError: Burnside average is not integral".to_string());
    }
    Ok(total.iter().map(|c| c / order).collect())
}

pub fn one(t: i64) -> i128 {
    if t == 0 {
        1
    } else {
        2
    }
}

pub fn two22(t: i64) -> i128 {
    if t == 0 {
        return 1; // convention two(0) = 1, stated explicitly
    }
    let t = t as i128;
    let num = 4 * t * (t * t + 2);
    // t (t^2 + 2) = t^3 - t (mod 3) = 0, so this never fires.
    assert!(num.rem_euclid(3) == 0, "4t(t^2+2) not divisible by 3");
    num / 3 + if t % 2 == 0 { t } else { 0 }
}

/// The closed form without the t = 0 convention (as the H3V ledger D11 reads).
pub fn two22_closed_form_only(t: i64) -> i128 {
    let t = t as i128;
    (4 * t * (t * t + 2)).div_euclid(3) + if t % 2 == 0 { t } else { 0 }
}

pub fn round_count(r: i64, two: &dyn Fn(i64) -> i128) -> i128 {
    (if r == 0 { 1 } else { 0 }) + (if r >= 1 { one(r - 1) } else { 0 }) + (if r >= 2 { two(r - 2) } else { 0 })
}

// --------------------------------------------------------------------------
// Seed 23: excess tables up to rewriting and coboundaries dg
// --------------------------------------------------------------------------

/// `e + dg` with g(0) = 0 and g(x) = rest[x - 1] for x >= 1.
fn add_coboundary_rest(e: &[i64], n: usize, rest: &[i64]) -> Vec<i64> {
    let g = |x: usize| if x == 0 { 0 } else { rest[x - 1] };
    let mut out = Vec::with_capacity(n * n);
    for x in 0..n {
        for y in 0..n {
            out.push(e[x * n + y] + g(x) - g(y));
        }
    }
    out
}

pub fn add_coboundary(e: &[i64], n: usize, g: &[i64]) -> Vec<i64> {
    let mut out = Vec::with_capacity(n * n);
    for x in 0..n {
        for y in 0..n {
            out.push(e[x * n + y] + g[x] - g[y]);
        }
    }
    out
}

/// Least sum |e + dg| over g with g(0) = 0 and |g(x)| <= bound.
pub fn weight23(e: &[i64], n: usize, bound: i64) -> Option<i64> {
    let mut best: Option<i64> = None;
    for_each_box(n.saturating_sub(1), bound, |rest| {
        let w: i64 = add_coboundary_rest(e, n, rest).iter().map(|v| v.abs()).sum();
        if best.map_or(true, |b| w < b) {
            best = Some(w);
        }
    });
    best
}

/// Orbits of seed-23 results on n terms with weight t, by listing.
///
/// Tables of plain weight t whose bounded seed-23 weight is t are listed, and two
/// of them are joined when a rewriting and a coboundary with entries in
/// -(2t + 1)..=(2t + 1) carry one to the other.
pub fn brute23(n: usize, t: i64) -> i128 {
    let perms = permutations(n);
    let bound = 2 * t + 1;
    let reps: Vec<Vec<i64>> = l1_points(n * n, t).into_iter().filter(|e| weight23(e, n, bound) == Some(t)).collect();
    let rep_set: BTreeSet<&Vec<i64>> = reps.iter().collect();
    let mut seen: BTreeSet<Vec<i64>> = BTreeSet::new();
    for e in &reps {
        let mut least: Option<Vec<i64>> = None;
        for p in &perms {
            let pe = permute_table(e, n, p);
            for_each_box(n.saturating_sub(1), bound, |rest| {
                let f = add_coboundary_rest(&pe, n, rest);
                if rep_set.contains(&f) && least.as_ref().map_or(true, |b| &f < b) {
                    least = Some(f);
                }
            });
        }
        seen.insert(least.expect("the table itself is in its orbit"));
    }
    seen.len() as i128
}

pub fn two23(t: i64) -> i128 {
    let t = t as i128;
    if t == 0 {
        1
    } else {
        2 * t * t + t + 1
    }
}

// --------------------------------------------------------------------------
// Seed 25: deciding sets of triples
// --------------------------------------------------------------------------

pub type Triple = (usize, usize, usize);

fn pairs(n: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            out.push((a, b));
        }
    }
    out
}

fn triples(n: usize) -> Vec<Triple> {
    let mut out = Vec::new();
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                out.push((a, b, c));
            }
        }
    }
    out
}

/// Sum around x -> y -> z -> x on antisymmetric e, as a row over pairs x < y.
pub fn around(n: usize, tri: Triple) -> Vec<i64> {
    let idx = pairs(n);
    let pos = |a: usize, b: usize| idx.iter().position(|&pr| pr == (a, b)).expect("pair of distinct terms below n");
    let mut row = vec![0; idx.len()];
    let (x, y, z) = tri;
    for (a, b) in [(x, y), (y, z), (z, x)] {
        if a < b {
            row[pos(a, b)] += 1;
        } else {
            row[pos(b, a)] -= 1;
        }
    }
    row
}

type Q = BigRational;

/// Reduced row echelon form over Q: the nonzero rows and the pivot columns.
pub fn rref(rows: &[Vec<i64>], ncols: usize) -> (Vec<Vec<Q>>, Vec<usize>) {
    let mut m: Vec<Vec<Q>> = rows.iter().map(|r| r.iter().map(|&v| Q::from(BigInt::from(v))).collect()).collect();
    let mut pivots = Vec::new();
    let mut r = 0;
    if m.is_empty() {
        return (m, pivots);
    }
    for c in 0..ncols {
        let piv = match (r..m.len()).find(|&i| !m[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        m.swap(r, piv);
        let pv = m[r][c].clone();
        for v in m[r].iter_mut() {
            *v = &*v / &pv;
        }
        let pivot_row = m[r].clone();
        for (i, row) in m.iter_mut().enumerate() {
            if i != r && !row[c].is_zero() {
                let f = row[c].clone();
                for (a, b) in row.iter_mut().zip(pivot_row.iter()) {
                    *a = &*a - &f * b;
                }
            }
        }
        pivots.push(c);
        r += 1;
        if r == m.len() {
            break;
        }
    }
    m.truncate(r);
    (m, pivots)
}

pub fn kernel_basis(rows: &[Vec<i64>], ncols: usize) -> Vec<Vec<Q>> {
    let (red, pivots) = rref(rows, ncols);
    let mut basis = Vec::new();
    for f in (0..ncols).filter(|c| !pivots.contains(c)) {
        let mut v = vec![Q::zero(); ncols];
        v[f] = Q::one();
        for (i, &pc) in pivots.iter().enumerate() {
            v[pc] = -red[i][f].clone();
        }
        basis.push(v);
    }
    basis
}

/// Multiply a rational vector by the least common denominator of its entries.
pub fn integer_scale(v: &[Q]) -> Vec<BigInt> {
    let mut den = BigInt::one();
    for x in v {
        den = den.lcm(x.denom());
    }
    v.iter().map(|x| (x * Q::from(den.clone())).to_integer()).collect()
}

pub fn dot(a: &[i64], b: &[BigInt]) -> BigInt {
    a.iter().zip(b.iter()).map(|(&x, y)| BigInt::from(x) * y).sum()
}

fn dot_small(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b.iter()).map(|(x, y)| x * y).sum()
}

/// Return (decides, witness).  The witness is an integer antisymmetric excess
/// (over pairs x < y) balancing every triple of `tris` and not balancing some
/// triple; it is `None` exactly when the set decides.
pub fn decide_set(n: usize, tris: &[Triple], all_rows: &[Vec<i64>]) -> Result<(bool, Option<Vec<BigInt>>), String> {
    let ncols = all_rows.first().map(|r| r.len()).ok_or("IndexError: no triples")?;
    let rows: Vec<Vec<i64>> = tris.iter().map(|&t| around(n, t)).collect();
    for v in kernel_basis(&rows, ncols) {
        let w = integer_scale(&v);
        if all_rows.iter().any(|r| !dot(r, &w).is_zero()) {
            if rows.iter().any(|r| !dot(r, &w).is_zero()) {
                return Err("AssertionError: kernel vector does not balance the set".to_string());
            }
            return Ok((false, Some(w)));
        }
    }
    Ok((true, None))
}

fn size_table(by: &BTreeMap<usize, (i128, i128)>) -> J {
    J::Obj(by.iter().map(|(k, v)| (k.to_string(), jobj! { "sets" => v.0, "deciding" => v.1 })).collect())
}

/// Census of all sets of triples on n terms: which decide, counted as labelled
/// sets and up to rewriting.  With `brute_entries = Some(b)`, no deciding set may
/// be balanced by a non-balanced antisymmetric table with entries in -b..=b.
pub fn census(n: usize, brute_entries: Option<i64>) -> Result<J, String> {
    let tri_list = triples(n);
    let all_rows: Vec<Vec<i64>> = tri_list.iter().map(|&t| around(n, t)).collect();
    let ncols = all_rows.first().map(|r| r.len()).ok_or("IndexError: no triples")?;
    let perms = permutations(n);
    let tri_pos = |t: Triple| tri_list.iter().position(|&u| u == t).expect("sorted triple below n");

    let canon = |mask: u64| -> u64 {
        let mut best: Option<u64> = None;
        for p in &perms {
            let mut m = 0u64;
            for (i, &(a, b, c)) in tri_list.iter().enumerate() {
                if mask >> i & 1 == 1 {
                    let mut img = [p[a], p[b], p[c]];
                    img.sort();
                    m |= 1 << tri_pos((img[0], img[1], img[2]));
                }
            }
            if best.map_or(true, |b| m < b) {
                best = Some(m);
            }
        }
        best.expect("at least the identity")
    };

    // balanced-triple masks of non-coboundary tables with small entries
    let mut brute_masks: Option<BTreeSet<u64>> = None;
    if let Some(b) = brute_entries {
        let mut masks = BTreeSet::new();
        let full = (1u64 << tri_list.len()) - 1;
        for_each_box(ncols, b, |w| {
            let mut m = 0u64;
            for (i, r) in all_rows.iter().enumerate() {
                if dot_small(r, w) == 0 {
                    m |= 1 << i;
                }
            }
            if m != full {
                masks.insert(m);
            }
        });
        brute_masks = Some(masks);
    }

    let mut orbits: BTreeMap<u64, (usize, bool)> = BTreeMap::new();
    let mut labelled: BTreeMap<usize, (i128, i128)> = BTreeMap::new();
    for mask in 0u64..(1u64 << tri_list.len()) {
        let tris: Vec<Triple> = tri_list.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, &t)| t).collect();
        let (dec, wit) = decide_set(n, &tris, &all_rows)?;
        if let Some(wit) = &wit {
            // verify the witness: balances the set, unbalances some triple
            if !tris.iter().all(|&t| dot(&around(n, t), wit).is_zero()) {
                return Err("AssertionError: witness does not balance the set".to_string());
            }
            if !all_rows.iter().any(|r| !dot(r, wit).is_zero()) {
                return Err("AssertionError: witness balances every triple".to_string());
            }
        }
        if let Some(masks) = &brute_masks {
            if dec && masks.iter().any(|m| m & mask == mask) {
                return Err(format!("AssertionError: brute force refutes deciding set {tris:?}"));
            }
        }
        let size = tris.len();
        let slot = labelled.entry(size).or_insert((0, 0));
        slot.0 += 1;
        slot.1 += dec as i128;
        let c = canon(mask);
        match orbits.get(&c) {
            Some(&(_, d)) => {
                if d != dec {
                    return Err("AssertionError: deciding is not constant on an orbit".to_string());
                }
            }
            None => {
                orbits.insert(c, (size, dec));
            }
        }
    }
    let mut by_size: BTreeMap<usize, (i128, i128)> = BTreeMap::new();
    for &(size, dec) in orbits.values() {
        let slot = by_size.entry(size).or_insert((0, 0));
        slot.0 += 1;
        slot.1 += dec as i128;
    }
    Ok(jobj! {
        "terms" => n,
        "triple_sets_up_to_writing" => orbits.len(),
        "orbits_by_size" => size_table(&by_size),
        "labelled_by_size" => size_table(&labelled),
        "rank_all_triples" => rref(&all_rows, ncols).1.len(),
        "brute_force_entries" => brute_entries,
    })
}

// --------------------------------------------------------------------------
// Driver
// --------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    pub max_t: i64,
    pub max_t3: i64,
    pub rounds: i64,
    pub census_terms: i64,
    pub layer_rounds: i64,
    pub max_t23: i64,
}

impl Default for Bounds {
    fn default() -> Bounds {
        Bounds { max_t: 10, max_t3: 5, rounds: 100, census_terms: 5, layer_rounds: 7, max_t23: 8 }
    }
}

/// `items[:k]` with a possibly negative k, as a list slice in the source.
fn prefix<T>(items: &[T], k: i64) -> &[T] {
    let len = items.len() as i64;
    let end = if k >= 0 { k.min(len) } else { (len + k).max(0) };
    &items[..end as usize]
}

fn list_text(items: &[i128]) -> String {
    format!("[{}]", items.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", "))
}

fn sets_deciding(v: &J) -> (Option<i128>, Option<i128>) {
    (v["sets"].as_i128(), v["deciding"].as_i128())
}

fn sets_deciding_text(v: &J) -> String {
    match sets_deciding(v) {
        (Some(s), Some(d)) => format!("{{'sets': {s}, 'deciding': {d}}}"),
        _ => "None".to_string(),
    }
}

/// Run every comparison at the given bounds and return the summary; the
/// comparisons that disagree are listed under `failures`.  `Err` for a broken
/// internal invariant (the source's assertions).
pub fn run_all_checks(b: Bounds) -> Result<J, String> {
    let Bounds { max_t, max_t3, rounds, census_terms, layer_rounds, max_t23 } = b;
    let mut failures: Vec<String> = Vec::new();
    let mut check = |cond: bool, what: String| {
        if !cond {
            failures.push(what);
        }
    };
    let upto = |tmax: i64, f: &dyn Fn(i64) -> i128| -> Vec<i128> { (0..=tmax).map(f).collect() };

    // Seed 22: listing versus Burnside, n = 1, 2 up to max_t, n = 3 up to max_t3
    let mut s22: Vec<Vec<i128>> = Vec::new();
    for (n, tmax) in [(1usize, max_t), (2, max_t), (3, max_t3)] {
        let bs = burnside22(n, tmax)?;
        let br = upto(tmax, &|t| brute22(n, t));
        check(bs == br, format!("seed22 n={n}: Burnside {} != listing {}", list_text(&bs), list_text(&br)));
        s22.push(br);
    }
    check(s22[0] == upto(max_t, &one), "seed22 one(t) mismatch".to_string());
    check(s22[1] == upto(max_t, &two22), "seed22 two(t) mismatch".to_string());
    check(two22(0) == 1 && s22[1].first() == Some(&1), "two(0) = 1 convention".to_string());
    check(two22_closed_form_only(0) == 0, "closed form at t = 0 is 0".to_string());
    check(round_count(2, &two22) == 3, "round 2 count with two(0) = 1 is 3".to_string());
    check(round_count(2, &two22_closed_form_only) == 2, "round 2 count without the convention is 2".to_string());
    let rounds22 = upto(rounds, &|r| round_count(r, &two22));
    let total22: i128 = rounds22.iter().sum();
    check(prefix(&rounds22, 10) == [1, 1, 3, 6, 20, 46, 102, 182, 312, 478], "seed22 round prefix".to_string());
    // the closed forms used in the round sum, checked by Burnside at every weight summed
    if rounds >= 2 {
        check(
            burnside22(2, rounds - 2)? == upto(rounds - 2, &two22),
            "seed22 two(t): Burnside != closed form within the rounds summed".to_string(),
        );
    }
    if rounds >= 1 {
        check(
            burnside22(1, rounds - 1)? == upto(rounds - 1, &one),
            "seed22 one(t): Burnside != closed form within the rounds summed".to_string(),
        );
    }
    if rounds == 100 {
        check(total22 == 31_391_855, format!("seed22 sum to 100 rounds {total22}"));
    }

    // Seed 22, every number of terms: layer counts up to layer_rounds by listing and Burnside
    let mut layers_brute = Vec::new();
    let mut layers_burn = Vec::new();
    for r in 0..=layer_rounds {
        let mut lb: i128 = if r == 0 { 1 } else { 0 }; // zero terms: the empty result at round 0
        let mut lburn = lb;
        for n in 1..=r {
            lb += brute22(n as usize, r - n);
            lburn += burnside22(n as usize, r - n)?[(r - n) as usize];
        }
        layers_brute.push(lb);
        layers_burn.push(lburn);
    }
    check(layers_brute == layers_burn, "seed22 layer counts: listing != Burnside".to_string());
    check(
        layers_brute == prefix(&[1i128, 1, 3, 7, 25, 83, 316, 1272], layer_rounds + 1),
        format!("seed22 layer counts {}", list_text(&layers_brute)),
    );

    // Seed 23: listing versus 2t^2 + t + 1 (two terms) and one(t) (one term)
    let s23_one = upto(max_t23, &|t| brute23(1, t));
    let s23_two = upto(max_t23, &|t| brute23(2, t));
    check(s23_one == upto(max_t23, &one), "seed23 one-term mismatch".to_string());
    check(s23_two == upto(max_t23, &two23), format!("seed23 two-term {}", list_text(&s23_two)));
    let rounds23 = upto(rounds, &|r| round_count(r, &two23));
    let total23: i128 = rounds23.iter().sum();
    check(prefix(&rounds23, 9) == [1, 1, 3, 6, 13, 24, 39, 58, 81], "seed23 round prefix".to_string());
    // 2t^2 + t + 1 at every weight summed: Burnside over (d0, d1, S) up to exchanging
    // the loops (identity: all points of weight t; exchange: d0 = d1)
    for t in 0..rounds - 1 {
        let mut pts: i128 = 0;
        let mut fixed: i128 = 0;
        for a in -t..=t {
            for b in -t..=t {
                let r = t - a.abs() - b.abs();
                if r >= 0 {
                    pts += if r == 0 { 1 } else { 2 };
                }
                if 2 * a.abs() + b.abs() == t {
                    fixed += 1;
                }
            }
        }
        if (pts + fixed) % 2 != 0 || (pts + fixed) / 2 != two23(t) {
            check(false, format!("seed23 two(t) Burnside at t={t}"));
            break;
        }
    }
    if rounds == 100 {
        check(total23 == 642_248, format!("seed23 sum to 100 rounds {total23}"));
    }

    // Seed 25: census of deciding triple sets
    let mut cens: Vec<(i64, J)> = Vec::new();
    for n in 3..=census_terms {
        cens.push((n, census(n as usize, Some(1))?));
    }
    let cens_of = |n: i64| cens.iter().find(|(k, _)| *k == n).map(|(_, v)| v);
    if let (true, Some(c4)) = (census_terms >= 4, cens_of(4)) {
        let all_ok = c4["orbits_by_size"].as_obj().unwrap_or(&[]).iter().all(|(k, v)| {
            let (sets, deciding) = sets_deciding(v);
            let size: i64 = k.parse().unwrap_or(0);
            deciding == if size >= 3 { sets } else { Some(0) }
        });
        check(all_ok, "four terms: exactly the sets of three or four triples decide".to_string());
    }
    if let (true, Some(c5)) = (census_terms >= 5, cens_of(5)) {
        check(c5["triple_sets_up_to_writing"] == J::Int(34), "five terms: 34 sets up to writing".to_string());
        let ob = &c5["orbits_by_size"];
        let at = |k: i64| &ob[k.to_string().as_str()];
        check((0..6).all(|k| at(k)["deciding"] == J::Int(0)), "five terms: none of size <= 5 decides".to_string());
        check(sets_deciding(at(6)) == (Some(6), Some(3)), format!("five terms size six {}", sets_deciding_text(at(6))));
        check(sets_deciding(at(7)) == (Some(4), Some(3)), format!("five terms size seven {}", sets_deciding_text(at(7))));
        check(
            [8, 9, 10].iter().all(|&k| at(k)["sets"] != J::Null && at(k)["deciding"] == at(k)["sets"]),
            "five terms: every set of 8-10 decides".to_string(),
        );
        check(
            sets_deciding(&c5["labelled_by_size"]["6"]) == (Some(210), Some(125)),
            "five terms: 125 of 210 labelled size-six sets decide".to_string(),
        );
    }

    let checked = failures.is_empty();
    Ok(jobj! {
        "label" => LABEL,
        "bounds" => jobj! {
            "seed22_listing" => jobj! {
                "terms_1_2_max_weight" => max_t, "terms_3_max_weight" => max_t3,
                "layer_rounds_all_terms" => layer_rounds,
            },
            "seed23_listing" => jobj! { "terms_1_2_max_weight" => max_t23 },
            "rounds_summed" => rounds,
            "seed25_census_terms" => census_terms,
            "seed25_brute_force_entries" => vec![-1, 0, 1],
        },
        "conventions" => jobj! {
            "one(0)" => 1, "two(0)" => 1,
            "round_2_with_convention" => round_count(2, &two22),
            "round_2_without_convention" => round_count(2, &two22_closed_form_only),
        },
        "seed22" => jobj! {
            "one_term" => s22[0].clone(), "two_term" => s22[1].clone(), "three_term" => s22[2].clone(),
            "round_counts_prefix" => prefix(&rounds22, 12).to_vec(), "sum_rounds" => total22,
            "layer_counts_all_terms" => layers_brute,
        },
        "seed23" => jobj! {
            "one_term" => s23_one, "two_term" => s23_two,
            "round_counts_prefix" => prefix(&rounds23, 12).to_vec(), "sum_rounds" => total23,
        },
        "seed25_census" => J::Obj(cens.into_iter().map(|(k, v)| (k.to_string(), v)).collect()),
        "not_claimed" => "no general rank criterion C(n-1,2); figures hold at the stated bounds only",
        "failures" => failures,
        "checked" => checked,
    })
}

// --------------------------------------------------------------------------
// Command line
// --------------------------------------------------------------------------

const FLAGS: [&str; 6] = ["--max-t", "--max-t3", "--max-t23", "--rounds", "--census-terms", "--layer-rounds"];

pub const USAGE: &str = "usage: check_pair_excess_counts [-h] [--max-t MAX_T] [--max-t3 MAX_T3] [--max-t23 MAX_T23]\n                                [--rounds ROUNDS] [--census-terms CENSUS_TERMS]\n                                [--layer-rounds LAYER_ROUNDS]";

pub const DESCRIPTION: &str =
    "Finite computation: orbit counts of two-relation excess tables (seeds 22 and 23)";

#[derive(Debug, PartialEq, Eq)]
pub enum Parsed {
    Run(Bounds),
    Help,
    /// A usage error (exit status 2).
    Error(String),
}

/// Parse the flags: `--flag N`, `--flag=N`, unambiguous prefixes of a flag, and
/// `-h` / `--help`.
pub fn parse_args(args: &[String]) -> Parsed {
    let mut b = Bounds::default();
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-h" || arg == "--help" {
            return Parsed::Help;
        }
        let (name, inline) = match arg.split_once('=') {
            Some((n, v)) => (n, Some(v.to_string())),
            None => (arg.as_str(), None),
        };
        if !name.starts_with("--") || name.len() < 3 {
            return Parsed::Error(format!("unrecognized arguments: {arg}"));
        }
        let flag = if FLAGS.contains(&name) {
            name
        } else if "--help".starts_with(name) && !FLAGS.iter().any(|f| f.starts_with(name)) {
            return Parsed::Help;
        } else {
            let hits: Vec<&str> = FLAGS.iter().copied().filter(|f| f.starts_with(name)).collect();
            match hits.len() {
                1 => hits[0],
                0 => return Parsed::Error(format!("unrecognized arguments: {arg}")),
                _ => {
                    return Parsed::Error(format!("ambiguous option: {name} could match {}", hits.join(", ")));
                }
            }
        };
        let text = match inline {
            Some(v) => v,
            None => {
                i += 1;
                match args.get(i) {
                    Some(v) => v.clone(),
                    None => return Parsed::Error(format!("argument {flag}: expected one argument")),
                }
            }
        };
        let value: i64 = match text.trim().parse() {
            Ok(v) => v,
            Err(_) => return Parsed::Error(format!("argument {flag}: invalid int value: '{text}'")),
        };
        match flag {
            "--max-t" => b.max_t = value,
            "--max-t3" => b.max_t3 = value,
            "--max-t23" => b.max_t23 = value,
            "--rounds" => b.rounds = value,
            "--census-terms" => b.census_terms = value,
            _ => b.layer_rounds = value,
        }
        i += 1;
    }
    Parsed::Run(b)
}

/// The command: print the summary (indent 2, sorted keys), the bounds line and
/// PASS or FAIL with the failed comparisons.  Returns the exit status: 0 exactly
/// when every comparison agrees, 1 otherwise, 2 for a usage error.
pub fn main_with(args: &[String], out: &mut dyn Write) -> i32 {
    let bounds = match parse_args(args) {
        Parsed::Run(b) => b,
        Parsed::Help => {
            let _ = writeln!(out, "{USAGE}\n\n{DESCRIPTION}");
            return 0;
        }
        Parsed::Error(e) => {
            eprintln!("{USAGE}\ncheck_pair_excess_counts: error: {e}");
            return 2;
        }
    };
    let summary = match run_all_checks(bounds) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("{e}");
            return 1;
        }
    };
    let checked = summary["checked"] == J::Bool(true);
    let _ = writeln!(out, "{}", summary.dumps(Some(2), true));
    let _ = writeln!(out, "{LABEL}: bounds {}", summary["bounds"].dumps(None, true));
    if checked {
        let _ = writeln!(out, "PASS");
        0
    } else {
        let failures: Vec<&str> = summary["failures"].as_arr().unwrap_or(&[]).iter().filter_map(|f| f.as_str()).collect();
        let _ = writeln!(out, "FAIL: {}", failures.join("; "));
        1
    }
}
