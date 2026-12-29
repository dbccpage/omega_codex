//! Exact finite check: on a connected graph with a spanning tree, chord-only repair is an
//! exact coboundary, and under tree-dominant weights it is a minimum weighted-L1 repair,
//! certified by the dual z = sum_m sgn(r_m) w_{g_m} gamma_m with zero duality gap.
//!
//! Setting. G = (V, E) connected, edges oriented u -> v with u < v, (d0 p)_e = p(v) - p(u), a
//! spanning tree T and chords g_1..g_b (b = |E| - |V| + 1). For a claim vector c, p_T is the
//! potential with p_T(0) = 0 that satisfies every tree claim; the fundamental cycle gamma_m
//! has +1 on g_m and minus the signed tree path from u_m to v_m, so that
//! r_m = <gamma_m, c> = c_{g_m} - (p_T(v_m) - p_T(u_m)). Chord-only repair sets
//! c'_{g_m} = c_{g_m} - r_m and keeps the tree claims. TASK: minimise
//! sum_e w_e |c_e - (d0 p)_e| over p. COMPARISON CLASS: all rational potentials p. COST
//! MEASURE: that weighted L1 sum. Tree-dominant weights: w_e >= sum of w_{g_m} over the
//! chords whose cycle contains e, for every tree edge e.
//!
//! What is recomputed, for K4, K3,3, Q3, K5 and the Petersen graph, each with its
//! breadth-first spanning tree from vertex 0, ten seeded pseudo-random instances (claims in
//! -9..9, chord weights in 1..5, tree weights the dominance load plus 0..3) and one exact
//! instance. The instances are the ones the Python original drew from `random.Random(SEED)`;
//! the generator is reimplemented in [`PyRandom`].
//!  1. Decoupling: the cycle-chord incidence restricted to the chords is the b x b identity.
//!  2. Exactness: c' = d0 p_T, so the repaired claim has zero residual on every edge.
//!  3. Optimality by a dual certificate: z is checked for d0^T z = 0 at every vertex (z is a
//!     cycle, so <z, d0 p> = 0 for every p), |z_e| <= w_e on every edge (the box), and
//!     <z, c> = sum_m w_{g_m} |r_m| (zero gap). Weak duality, sum_e w_e |x_e| >= <z, x> for
//!     |z_e| <= w_e, applied to x = c - d0 p then gives cost(p) >= <z, c> = cost of the
//!     chord-only repair, for every p. (The weak-duality step itself is this argument, not a
//!     computation.)
//!  4. An independent minimum: the weighted L1 objective is minimised at a basic solution, a
//!     potential that is tight on the edges of some spanning tree; every spanning tree of the
//!     graph (acyclic subsets of |V| - 1 edges) is enumerated and its tight potential
//!     evaluated, with the zero potential first. The minimum equals the chord-only cost on
//!     every instance. This enumerated minimum and the chord-only repair share
//!     `tight_potential` and `cost`, so a fault in either helper would affect both alike.
//!  4b. A third minimum that shares neither helper: [`simplex_minimum`], an exact simplex over
//!     the rationals written in this file (no spanning trees), is run on every instance and
//!     must equal the chord-only cost; on the non-dominant K4 it must equal the enumerated
//!     minimum 1. NOTE: the Python original used the repository kernel
//!     `wdp.obstruction.exact_quotient_l1` here. This crate has no dependency on the kernel
//!     crate, so the reference is the local simplex; [`run_checks_with`] takes the reference
//!     as a parameter so the kernel solver can be supplied instead.
//!  5. The hypothesis is used: on K4 with its star tree, tree weights 1, chord weights 3,
//!     chord claims (1, 1, 0) and tree claims 0, chord-only repair costs 6 while the
//!     enumerated minimum is 1, and the instance is refused as R_NOT_TREE_DOMINANT.
//!
//! Refusal controls (each must be refused with its code): the non-dominant K4 instance
//! (R_NOT_TREE_DOMINANT); a dual with one cycle sign flipped (R_DUALITY_GAP); a dual doubled
//! (R_DUAL_OUT_OF_BOX); a dual changed by 1 on one tree edge (R_DUAL_NOT_CYCLE); a tree with
//! one edge removed (R_NOT_SPANNING_TREE); a disconnected graph (R_NOT_CONNECTED); a weight 0
//! (R_WEIGHT_NOT_POSITIVE); a floating-point claim (R_NOT_EXACT).
//!
//! Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths
//! papers/pfp/publication/author_review_2026_10_23/027/paper.md (section 5.5, Theorem 7 part
//! 1; the higher-Betti graph list of section 5.6) and 027/code/replay.py. The code is written
//! anew; the dual certificate is the one named in the integration plan, not a construction
//! of the source.
//!
//! A pass shows: for these five graphs, these trees and these instances, the identities 1-4b
//! and every refusal. A pass does not show: the statement for other graphs, trees or weights,
//! the partial-guard visibility gap of Theorem 7 part 2, or any behaviour of a guard or
//! solver.
//!
//! Omega counterpart: DAG node DER-64 (fm/lean/WitnessedDifference/MarkedGaugeTransport.lean);
//! related, not instantiated: DER-47 and DER-51.
//!
//! AuthorityEffect: None; finite rational check.

use crate::jobj;
use crate::pyjson::J;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::BTreeSet;
use std::fmt;
use std::io::Write;

pub type Rat = BigRational;
pub type Edge = (usize, usize);

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const SEED: u32 = 20261111;
pub const TRIALS: usize = 10;

fn rat(i: i64) -> Rat {
    Rat::from_integer(BigInt::from(i))
}

// ------------------------------------------------------------------ refusals and inputs

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: String,
    pub detail: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.detail.is_empty() {
            write!(f, "{}", self.code)
        } else {
            write!(f, "{}: {}", self.code, self.detail)
        }
    }
}

pub fn require(cond: bool, code: &str, detail: &str) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code: code.to_string(), detail: detail.to_string() })
    }
}

/// A weight or claim as supplied. Floating-point values are representable so that they can
/// be refused: only integers and rationals are admitted by [`exact`].
#[derive(Clone, Debug, PartialEq)]
pub enum Num {
    Int(i64),
    Frac(Rat),
    Float(f64),
}

pub fn nums(values: &[i64]) -> Vec<Num> {
    values.iter().map(|&v| Num::Int(v)).collect()
}

fn rats(values: &[i64]) -> Vec<Rat> {
    values.iter().map(|&v| rat(v)).collect()
}

pub fn exact(v: &Num) -> Result<Rat, Refusal> {
    match v {
        Num::Int(i) => Ok(rat(*i)),
        Num::Frac(q) => Ok(q.clone()),
        Num::Float(x) => Err(Refusal { code: "R_NOT_EXACT".into(), detail: format!("{x:?}") }),
    }
}

// ------------------------------------------------------------------ the generator of the instances

/// The Mersenne Twister MT19937 as Python's `random.Random(seed)` seeds and reads it, for a
/// seed in 0..2^32: `init_by_array` with the single key word `seed`, `getrandbits(k)` as the
/// top k bits of one 32-bit output, and `randint` by rejection on `getrandbits`.
pub struct PyRandom {
    mt: [u32; 624],
    index: usize,
}

impl PyRandom {
    pub fn new(seed: u32) -> Self {
        let mut mt = [0u32; 624];
        mt[0] = 19650218;
        for i in 1..624 {
            mt[i] = 1812433253u32.wrapping_mul(mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_add(i as u32);
        }
        let mut i = 1;
        for _ in 0..624 {
            mt[i] = (mt[i] ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1664525)).wrapping_add(seed);
            i += 1;
            if i >= 624 {
                mt[0] = mt[623];
                i = 1;
            }
        }
        for _ in 0..623 {
            mt[i] = (mt[i] ^ (mt[i - 1] ^ (mt[i - 1] >> 30)).wrapping_mul(1566083941)).wrapping_sub(i as u32);
            i += 1;
            if i >= 624 {
                mt[0] = mt[623];
                i = 1;
            }
        }
        mt[0] = 0x8000_0000;
        PyRandom { mt, index: 624 }
    }

    pub fn next_u32(&mut self) -> u32 {
        if self.index >= 624 {
            for k in 0..624 {
                let y = (self.mt[k] & 0x8000_0000) | (self.mt[(k + 1) % 624] & 0x7fff_ffff);
                let mut next = self.mt[(k + 397) % 624] ^ (y >> 1);
                if y & 1 == 1 {
                    next ^= 0x9908_b0df;
                }
                self.mt[k] = next;
            }
            self.index = 0;
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^ (y >> 18)
    }

    /// A uniform integer in a..=b (b - a + 1 below 2^31).
    pub fn randint(&mut self, a: i64, b: i64) -> i64 {
        let n = (b - a + 1) as u32;
        let k = 32 - n.leading_zeros();
        loop {
            let r = self.next_u32() >> (32 - k);
            if r < n {
                return a + r as i64;
            }
        }
    }
}

// ------------------------------------------------------------------ graphs

pub fn complete(n: usize) -> (usize, Vec<Edge>) {
    (n, (0..n).flat_map(|a| (a + 1..n).map(move |b| (a, b))).collect())
}

pub fn k33() -> (usize, Vec<Edge>) {
    (6, (0..3).flat_map(|a| (3..6).map(move |b| (a, b))).collect())
}

pub fn q3() -> (usize, Vec<Edge>) {
    let mut edges: Vec<Edge> = (0..8usize).flat_map(|a| (0..3).map(move |k| (a, a ^ (1 << k)))).filter(|&(a, b)| a < b).collect();
    edges.sort();
    (8, edges)
}

pub fn petersen() -> (usize, Vec<Edge>) {
    let mut edges: Vec<Edge> = Vec::new();
    edges.extend((0..5).map(|i| (i, (i + 1) % 5)));
    edges.extend((0..5).map(|i| (i, i + 5)));
    edges.extend((0..5).map(|i| (5 + i, 5 + (i + 2) % 5)));
    let mut edges: Vec<Edge> = edges.into_iter().map(|(a, b)| (a.min(b), a.max(b))).collect();
    edges.sort();
    (10, edges)
}

pub fn graphs() -> Vec<(&'static str, usize, Vec<Edge>)> {
    let named = [("K4", complete(4)), ("K33", k33()), ("Q3", q3()), ("K5", complete(5)), ("Petersen", petersen())];
    named.into_iter().map(|(name, (n, edges))| (name, n, edges)).collect()
}

/// Per vertex, the sorted list of (neighbour, edge index).
fn adjacency(n: usize, edges: &[Edge]) -> Vec<Vec<(usize, usize)>> {
    let mut adj = vec![Vec::new(); n];
    for (i, &(u, v)) in edges.iter().enumerate() {
        adj[u].push((v, i));
        adj[v].push((u, i));
    }
    for list in &mut adj {
        list.sort();
    }
    adj
}

/// The breadth-first spanning tree from vertex 0, as sorted edge indices.
pub fn bfs_tree(n: usize, edges: &[Edge]) -> Result<Vec<usize>, Refusal> {
    let adj = adjacency(n, edges);
    let mut seen = vec![false; n];
    seen[0] = true;
    let mut order = vec![0usize];
    let mut tree = Vec::new();
    let mut at = 0;
    while at < order.len() {
        let x = order[at];
        at += 1;
        for &(y, i) in &adj[x] {
            if !seen[y] {
                seen[y] = true;
                order.push(y);
                tree.push(i);
            }
        }
    }
    require(order.len() == n, "R_NOT_CONNECTED", "")?;
    tree.sort();
    Ok(tree)
}

/// Admits a graph (distinct edges u < v below n, connected) with a spanning tree given as
/// edge indices. A tree index outside the edge list is refused as R_NOT_SPANNING_TREE.
pub fn admit(n: usize, edges: &[Edge], tree: &[usize]) -> Result<(), Refusal> {
    let distinct = edges.iter().collect::<BTreeSet<_>>().len() == edges.len();
    require(n >= 1 && distinct && edges.iter().all(|&(u, v)| u < v && v < n), "R_SCHEMA", "")?;
    let adj = adjacency(n, edges);
    let mut seen = vec![false; n];
    seen[0] = true;
    let mut stack = vec![0usize];
    while let Some(x) = stack.pop() {
        for &(y, _) in &adj[x] {
            if !seen[y] {
                seen[y] = true;
                stack.push(y);
            }
        }
    }
    require(seen.iter().all(|&s| s), "R_NOT_CONNECTED", "")?;
    let spanning = tree.len() == n - 1
        && tree.iter().collect::<BTreeSet<_>>().len() == n - 1
        && tree.iter().all(|&i| i < edges.len())
        && acyclic(n, &tree.iter().map(|&i| edges[i]).collect::<Vec<_>>());
    require(spanning, "R_NOT_SPANNING_TREE", "")
}

pub fn acyclic(n: usize, es: &[Edge]) -> bool {
    let mut parent: Vec<usize> = (0..n).collect();
    fn root(parent: &mut [usize], mut x: usize) -> usize {
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    for &(u, v) in es {
        let (a, b) = (root(&mut parent, u), root(&mut parent, v));
        if a == b {
            return false;
        }
        parent[a] = b;
    }
    true
}

/// Potential with p(0) = 0 that satisfies the claims on every listed tree edge. The listed
/// edges must span (callers pass admitted trees or acyclic sets of n - 1 edges).
pub fn tight_potential(n: usize, edges: &[Edge], tree: &[usize], c: &[Rat]) -> Vec<Rat> {
    let mut adj: Vec<Vec<(usize, Rat)>> = vec![Vec::new(); n];
    for &i in tree {
        let (u, v) = edges[i];
        adj[u].push((v, c[i].clone()));
        adj[v].push((u, -c[i].clone()));
    }
    let mut p: Vec<Option<Rat>> = vec![None; n];
    p[0] = Some(Rat::zero());
    let mut stack = vec![0usize];
    while let Some(x) = stack.pop() {
        let px = p[x].clone().expect("a stacked vertex has a potential");
        for (y, d) in &adj[x] {
            if p[*y].is_none() {
                p[*y] = Some(&px + d);
                stack.push(*y);
            }
        }
    }
    p.into_iter().map(|v| v.expect("the listed edges span the graph")).collect()
}

/// Signed tree edges on the path a -> b: (edge index, +1 along the orientation, -1 against).
pub fn tree_path(n: usize, edges: &[Edge], tree: &[usize], a: usize, b: usize) -> Vec<(usize, i64)> {
    let mut adj: Vec<Vec<(usize, usize, i64)>> = vec![Vec::new(); n];
    for &i in tree {
        let (u, v) = edges[i];
        adj[u].push((v, i, 1));
        adj[v].push((u, i, -1));
    }
    let mut prev: Vec<Option<Option<(usize, usize, i64)>>> = vec![None; n];
    prev[a] = Some(None);
    let mut stack = vec![a];
    while let Some(x) = stack.pop() {
        for &(y, i, s) in &adj[x] {
            if prev[y].is_none() {
                prev[y] = Some(Some((x, i, s)));
                stack.push(y);
            }
        }
    }
    let mut path = Vec::new();
    let mut x = b;
    while let Some((px, i, s)) = prev[x].expect("the tree reaches every vertex") {
        path.push((i, s));
        x = px;
    }
    path.reverse();
    path
}

/// The chords (edge indices outside the tree) and their fundamental cycles as edge vectors.
pub fn cycles(n: usize, edges: &[Edge], tree: &[usize]) -> (Vec<usize>, Vec<Vec<i64>>) {
    let chords: Vec<usize> = (0..edges.len()).filter(|i| !tree.contains(i)).collect();
    let mut out = Vec::new();
    for &g in &chords {
        let (u, v) = edges[g];
        let mut gam = vec![0i64; edges.len()];
        gam[g] = 1;
        for (i, s) in tree_path(n, edges, tree, u, v) {
            gam[i] -= s;
        }
        out.push(gam);
    }
    (chords, out)
}

/// sum_e w_e |c_e - (p(v) - p(u))|.
pub fn cost(w: &[Rat], c: &[Rat], edges: &[Edge], p: &[Rat]) -> Rat {
    let mut total = Rat::zero();
    for (i, &(u, v)) in edges.iter().enumerate() {
        total += &w[i] * (&c[i] - (&p[v] - &p[u])).abs();
    }
    total
}

pub fn divergence(n: usize, edges: &[Edge], z: &[Rat]) -> Vec<Rat> {
    let mut div = vec![Rat::zero(); n];
    for (i, &(u, v)) in edges.iter().enumerate() {
        div[v] += &z[i];
        div[u] -= &z[i];
    }
    div
}

/// The three conditions on a dual: a cycle, inside the box, and <z, c> equal to `value`.
pub fn check_dual(n: usize, edges: &[Edge], w: &[Rat], c: &[Rat], z: &[Rat], value: &Rat) -> Result<bool, Refusal> {
    require(z.len() == edges.len(), "R_SCHEMA", "dual length")?;
    require(divergence(n, edges, z).iter().all(Zero::is_zero), "R_DUAL_NOT_CYCLE", "")?;
    require((0..edges.len()).all(|i| z[i].abs() <= w[i]), "R_DUAL_OUT_OF_BOX", "")?;
    let pairing = (0..edges.len()).fold(Rat::zero(), |acc, i| acc + &z[i] * &c[i]);
    require(&pairing == value, "R_DUALITY_GAP", "")?;
    Ok(true)
}

fn sgn(x: &Rat) -> Rat {
    if x.is_positive() {
        rat(1)
    } else if x.is_negative() {
        rat(-1)
    } else {
        rat(0)
    }
}

#[derive(Clone, Debug)]
pub struct Certificate {
    pub value: Rat,
    pub decoupling_identity: bool,
    pub repair_exact: bool,
    pub residuals: Vec<Rat>,
    pub dual: Vec<Rat>,
}

/// The certificate of the chord-only repair, refusing non-dominant weights. With `dual`
/// supplied, that vector is checked in place of the constructed one.
pub fn chord_repair(n: usize, edges: &[Edge], tree: &[usize], w: &[Num], c: &[Num], dual: Option<&[Rat]>) -> Result<Certificate, Refusal> {
    admit(n, edges, tree)?;
    let w: Vec<Rat> = w.iter().map(exact).collect::<Result<_, _>>()?;
    let c: Vec<Rat> = c.iter().map(exact).collect::<Result<_, _>>()?;
    require(w.len() == edges.len() && edges.len() == c.len(), "R_SCHEMA", "")?;
    require(w.iter().all(|x| x.is_positive()), "R_WEIGHT_NOT_POSITIVE", "")?;
    let (chords, gams) = cycles(n, edges, tree);
    let identity = (0..chords.len()).all(|a| (0..chords.len()).all(|b| gams[a][chords[b]] == i64::from(a == b)));
    for &i in tree {
        let load = chords.iter().zip(&gams).filter(|(_, gam)| gam[i] != 0).fold(Rat::zero(), |acc, (&g, _)| acc + &w[g]);
        require(w[i] >= load, "R_NOT_TREE_DOMINANT", &format!("edge {:?}: {} < {}", edges[i], w[i], load))?;
    }
    let p = tight_potential(n, edges, tree, &c);
    let r: Vec<Rat> = gams.iter().map(|gam| (0..edges.len()).fold(Rat::zero(), |acc, i| acc + rat(gam[i]) * &c[i])).collect();
    let mut repaired = c.clone();
    for (&g, rm) in chords.iter().zip(&r) {
        repaired[g] = &c[g] - rm;
    }
    let exact_ok = edges.iter().enumerate().all(|(i, &(u, v))| repaired[i] == &p[v] - &p[u]);
    let value = chords.iter().zip(&r).fold(Rat::zero(), |acc, (&g, rm)| acc + &w[g] * rm.abs());
    require(value == cost(&w, &c, edges, &p), "R_INTERNAL", "")?;
    let z: Vec<Rat> = match dual {
        Some(z) => z.to_vec(),
        None => {
            let mut z = vec![Rat::zero(); edges.len()];
            for ((&g, gam), rm) in chords.iter().zip(&gams).zip(&r) {
                for i in 0..edges.len() {
                    z[i] += sgn(rm) * &w[g] * rat(gam[i]);
                }
            }
            z
        }
    };
    check_dual(n, edges, &w, &c, &z, &value)?;
    Ok(Certificate { value, decoupling_identity: identity, repair_exact: exact_ok, residuals: r, dual: z })
}

/// Minimum over the zero potential and every spanning-tree tight potential, and the number
/// of spanning trees.
pub fn enumerated_minimum(n: usize, edges: &[Edge], w: &[Rat], c: &[Rat]) -> (Rat, u64) {
    let mut best = cost(w, c, edges, &vec![Rat::zero(); n]);
    let mut trees = 0u64;
    let mut sub: Vec<usize> = (0..n - 1).collect();
    if edges.len() + 1 < n {
        return (best, 0);
    }
    loop {
        if acyclic(n, &sub.iter().map(|&i| edges[i]).collect::<Vec<_>>()) {
            trees += 1;
            let v = cost(w, c, edges, &tight_potential(n, edges, &sub, c));
            if v < best {
                best = v;
            }
        }
        // next subset of size n - 1 in lexicographic order
        let k = sub.len();
        let Some(pos) = (0..k).rev().find(|&j| sub[j] < edges.len() - (k - j)) else {
            break;
        };
        sub[pos] += 1;
        for j in pos + 1..k {
            sub[j] = sub[j - 1] + 1;
        }
    }
    (best, trees)
}

/// A minimum that uses neither `tight_potential` nor `cost`: the linear programme
/// minimise sum_e w_e (a_e + b_e) subject to a_e - b_e + (d0 (p - q))_e = c_e, all variables
/// >= 0, with the potential of the last vertex fixed to 0, solved by the simplex method over
/// the rationals with Bland's rule. The starting basis takes a_e where c_e >= 0 and b_e
/// otherwise, so no first phase is needed. Refuses (R_REFERENCE_REFUSED) on a malformed
/// input, an unbounded ray or more than 100000 pivots.
pub fn simplex_minimum(n: usize, edges: &[Edge], w: &[Rat], c: &[Rat]) -> Result<Rat, Refusal> {
    let ne = edges.len();
    let well_formed = n >= 1 && w.len() == ne && c.len() == ne && edges.iter().all(|&(u, v)| u < n && v < n) && w.iter().all(|x| x.is_positive());
    require(well_formed, "R_REFERENCE_REFUSED", "malformed input")?;
    let kv = n - 1;
    let nvars = 2 * ne + 2 * kv;
    let mut costs = vec![Rat::zero(); nvars];
    for e in 0..ne {
        costs[e] = w[e].clone();
        costs[ne + e] = w[e].clone();
    }
    let mut rows: Vec<Vec<Rat>> = Vec::with_capacity(ne);
    let mut basis: Vec<usize> = Vec::with_capacity(ne);
    for (e, &(u, v)) in edges.iter().enumerate() {
        let mut row = vec![Rat::zero(); nvars + 1];
        row[e] = rat(1);
        row[ne + e] = rat(-1);
        if v < kv {
            row[2 * ne + v] += rat(1);
            row[2 * ne + kv + v] -= rat(1);
        }
        if u < kv {
            row[2 * ne + u] -= rat(1);
            row[2 * ne + kv + u] += rat(1);
        }
        row[nvars] = c[e].clone();
        if c[e].is_negative() {
            for x in &mut row {
                *x = -x.clone();
            }
            basis.push(ne + e);
        } else {
            basis.push(e);
        }
        rows.push(row);
    }
    let mut reduced = costs.clone();
    for (i, row) in rows.iter().enumerate() {
        for j in 0..nvars {
            reduced[j] -= &costs[basis[i]] * &row[j];
        }
    }
    for _ in 0..100_000 {
        let Some(enter) = (0..nvars).find(|&j| reduced[j].is_negative()) else {
            return Ok(rows.iter().enumerate().fold(Rat::zero(), |acc, (i, row)| acc + &costs[basis[i]] * &row[nvars]));
        };
        let mut leave: Option<(usize, Rat)> = None;
        for (i, row) in rows.iter().enumerate() {
            if row[enter].is_positive() {
                let ratio = &row[nvars] / &row[enter];
                let better = match &leave {
                    None => true,
                    Some((l, best)) => ratio < *best || (ratio == *best && basis[i] < basis[*l]),
                };
                if better {
                    leave = Some((i, ratio));
                }
            }
        }
        let Some((l, _)) = leave else {
            return Err(Refusal { code: "R_REFERENCE_REFUSED".into(), detail: "unbounded".into() });
        };
        let pivot = rows[l][enter].clone();
        for x in &mut rows[l] {
            *x = &*x / &pivot;
        }
        let pivot_row = rows[l].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != l && !row[enter].is_zero() {
                let factor = row[enter].clone();
                for j in 0..=nvars {
                    row[j] -= &factor * &pivot_row[j];
                }
            }
        }
        let factor = reduced[enter].clone();
        for j in 0..nvars {
            reduced[j] -= &factor * &pivot_row[j];
        }
        basis[l] = enter;
    }
    Err(Refusal { code: "R_REFERENCE_REFUSED".into(), detail: "pivot limit".into() })
}

/// The reference minimum used in item 4b: (n, edges, weights, claims) -> value.
pub type Reference<'a> = &'a dyn Fn(usize, &[Edge], &[Rat], &[Rat]) -> Result<Rat, Refusal>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    pub name: &'static str,
    pub trial: usize,
    pub n: usize,
    pub edges: Vec<Edge>,
    pub tree: Vec<usize>,
    pub w: Vec<i64>,
    pub c: Vec<i64>,
}

/// Eleven instances per graph: ten with random claims and one exact (a coboundary).
pub fn instances() -> Result<Vec<Instance>, Refusal> {
    let mut rng = PyRandom::new(SEED);
    let mut out = Vec::new();
    for (name, n, edges) in graphs() {
        let tree = bfs_tree(n, &edges)?;
        let (chords, gams) = cycles(n, &edges, &tree);
        for t in 0..=TRIALS {
            let mut w = vec![0i64; edges.len()];
            for &g in &chords {
                w[g] = rng.randint(1, 5);
            }
            for &i in &tree {
                let load: i64 = chords.iter().zip(&gams).filter(|(_, gam)| gam[i] != 0).map(|(&g, _)| w[g]).sum();
                w[i] = load + rng.randint(0, 3);
            }
            let c: Vec<i64> = if t < TRIALS {
                edges.iter().map(|_| rng.randint(-9, 9)).collect()
            } else {
                let p: Vec<i64> = (0..n).map(|_| rng.randint(-9, 9)).collect();
                edges.iter().map(|&(u, v)| p[v] - p[u]).collect()
            };
            out.push(Instance { name, trial: t, n, edges: edges.clone(), tree: tree.clone(), w, c });
        }
    }
    Ok(out)
}

/// K4 with the star at 0 as tree, tree weights 1, chord weights 3, chord claims (1, 1, 0).
pub fn nondominant_k4() -> (usize, Vec<Edge>, Vec<usize>, Vec<i64>, Vec<i64>) {
    let (n, edges) = complete(4);
    (n, edges, vec![0, 1, 2], vec![1, 1, 1, 3, 3, 3], vec![0, 0, 0, 1, 1, 0])
}

fn integer(q: &Rat) -> J {
    J::from(q.to_integer())
}

/// Per graph the counts over its instances, and the three costs on the non-dominant K4.
pub fn compute(reference: Reference) -> Result<J, Refusal> {
    struct Row {
        name: &'static str,
        vertices: usize,
        edges: usize,
        spanning_trees: u64,
        instances: u64,
        agree: u64,
        reference_agree: u64,
        decoupling: u64,
        exact: u64,
        zero_value: u64,
    }
    let mut rows: Vec<Row> = Vec::new();
    for inst in instances()? {
        let cert = chord_repair(inst.n, &inst.edges, &inst.tree, &nums(&inst.w), &nums(&inst.c), None)?;
        let (w, c) = (rats(&inst.w), rats(&inst.c));
        let (best, trees) = enumerated_minimum(inst.n, &inst.edges, &w, &c);
        if !rows.iter().any(|r| r.name == inst.name) {
            rows.push(Row {
                name: inst.name,
                vertices: inst.n,
                edges: inst.edges.len(),
                spanning_trees: trees,
                instances: 0,
                agree: 0,
                reference_agree: 0,
                decoupling: 0,
                exact: 0,
                zero_value: 0,
            });
        }
        let row = rows.iter_mut().find(|r| r.name == inst.name).expect("row was just ensured");
        row.instances += 1;
        row.agree += u64::from(cert.value == best);
        row.reference_agree += u64::from(cert.value == reference(inst.n, &inst.edges, &w, &c)?);
        row.decoupling += u64::from(cert.decoupling_identity);
        row.exact += u64::from(cert.repair_exact);
        row.zero_value += u64::from(cert.value.is_zero());
    }
    let mut graphs = jobj! {};
    for r in rows {
        graphs.set(
            r.name,
            jobj! {
                "vertices" => r.vertices, "edges" => r.edges, "b1" => r.edges + 1 - r.vertices,
                "spanning_trees" => r.spanning_trees, "instances" => r.instances, "agree" => r.agree,
                "reference_agree" => r.reference_agree, "decoupling" => r.decoupling, "exact" => r.exact,
                "zero_value_instances" => r.zero_value,
            },
        );
    }
    let (n, edges, tree, w, c) = nondominant_k4();
    let (w, c) = (rats(&w), rats(&c));
    let p = tight_potential(n, &edges, &tree, &c);
    let nd = jobj! {
        "chord_only_cost" => integer(&cost(&w, &c, &edges, &p)),
        "enumerated_minimum" => integer(&enumerated_minimum(n, &edges, &w, &c).0),
        "reference_minimum" => integer(&reference(n, &edges, &w, &c)?),
    };
    Ok(jobj! {"graphs" => graphs, "nondominant_k4" => nd})
}

/// (name, expected code, raised code) for each control; the last row is a valid instance.
pub fn refusal_controls() -> Result<Vec<(&'static str, Option<&'static str>, Option<String>)>, Refusal> {
    let mut rows = Vec::new();
    let mut attempt = |name: &'static str, code: Option<&'static str>, outcome: Result<Certificate, Refusal>| {
        rows.push((name, code, outcome.err().map(|r| r.code)));
    };
    let (n, edges, tree, w, c) = nondominant_k4();
    attempt("nondominant_k4", Some("R_NOT_TREE_DOMINANT"), chord_repair(n, &edges, &tree, &nums(&w), &nums(&c), None));
    let inst = instances()?.swap_remove(0);
    let (n, edges, tree) = (inst.n, inst.edges, inst.tree);
    let (w, c) = (nums(&inst.w), nums(&inst.c));
    let cert = chord_repair(n, &edges, &tree, &w, &c, None)?;
    let (chords, gams) = cycles(n, &edges, &tree);
    let m = cert.residuals.iter().position(|rm| !rm.is_zero()).ok_or(Refusal { code: "R_INTERNAL".into(), detail: "the first instance has no non-zero residual".into() })?;
    let flipped: Vec<Rat> =
        (0..edges.len()).map(|i| &cert.dual[i] - rat(2) * sgn(&cert.residuals[m]) * rat(inst.w[chords[m]]) * rat(gams[m][i])).collect();
    attempt("dual_one_sign_flipped", Some("R_DUALITY_GAP"), chord_repair(n, &edges, &tree, &w, &c, Some(&flipped)));
    let doubled: Vec<Rat> = cert.dual.iter().map(|x| rat(2) * x).collect();
    attempt("dual_doubled", Some("R_DUAL_OUT_OF_BOX"), chord_repair(n, &edges, &tree, &w, &c, Some(&doubled)));
    let mut bumped = cert.dual.clone();
    bumped[tree[0]] += rat(1);
    attempt("dual_bumped_on_tree_edge", Some("R_DUAL_NOT_CYCLE"), chord_repair(n, &edges, &tree, &w, &c, Some(&bumped)));
    attempt("tree_missing_edge", Some("R_NOT_SPANNING_TREE"), chord_repair(n, &edges, &tree[1..], &w, &c, None));
    attempt("disconnected_graph", Some("R_NOT_CONNECTED"), chord_repair(5, &edges, &tree, &w, &c, None));
    let mut w0 = w.clone();
    w0[chords[0]] = Num::Int(0);
    attempt("zero_weight", Some("R_WEIGHT_NOT_POSITIVE"), chord_repair(n, &edges, &tree, &w0, &c, None));
    let mut cf = c.clone();
    cf[0] = Num::Float(0.5);
    attempt("float_claim", Some("R_NOT_EXACT"), chord_repair(n, &edges, &tree, &w, &cf, None));
    attempt("valid_instance_accepted", None, chord_repair(n, &edges, &tree, &w, &c, None));
    Ok(rows)
}

#[derive(Clone, Debug)]
pub struct Expected {
    /// Per graph: vertices, edges, b1, spanning_trees.
    pub graphs: Vec<(&'static str, Vec<(&'static str, i64)>)>,
    /// Required of every graph row.
    pub per_graph: Vec<(&'static str, i64)>,
    pub nondominant_k4: Vec<(&'static str, i64)>,
    pub refusals_refused: i64,
}

pub fn expected() -> Expected {
    let row = |v: i64, e: i64, b1: i64, trees: i64| vec![("vertices", v), ("edges", e), ("b1", b1), ("spanning_trees", trees)];
    let all = TRIALS as i64 + 1;
    Expected {
        graphs: vec![("K4", row(4, 6, 3, 16)), ("K33", row(6, 9, 4, 81)), ("Q3", row(8, 12, 5, 384)), ("K5", row(5, 10, 6, 125)), ("Petersen", row(10, 15, 6, 2000))],
        per_graph: vec![("instances", all), ("agree", all), ("reference_agree", all), ("decoupling", all), ("exact", all)],
        nondominant_k4: vec![("chord_only_cost", 6), ("enumerated_minimum", 1), ("reference_minimum", 1)],
        refusals_refused: 8,
    }
}

/// [`run_checks_with`] using the local simplex as the reference minimum.
pub fn run_checks(expected: &Expected) -> Result<J, Refusal> {
    run_checks_with(expected, &simplex_minimum)
}

/// Recomputes everything and compares with `expected`. An `Err` is a refusal raised outside
/// the refusal controls (an instance that should have been accepted was not).
pub fn run_checks_with(expected: &Expected, reference: Reference) -> Result<J, Refusal> {
    let mut got = compute(reference)?;
    let mut mism: Vec<J> = Vec::new();
    for (g, e) in &expected.graphs {
        let row = got["graphs"].get(g).cloned().unwrap_or(jobj! {});
        for &(k, v) in e.iter().chain(&expected.per_graph) {
            if row.get(k) != Some(&J::from(v)) {
                mism.push(jobj! {"count" => format!("{g}.{k}"), "got" => row.get(k).cloned(), "expected" => v});
            }
        }
        if row.get("zero_value_instances").map_or(0, |z| z.as_i128().unwrap_or(0)) < 1 {
            mism.push(jobj! {"count" => format!("{g}.zero_value_instances"), "got" => row.get("zero_value_instances").cloned(), "expected" => ">= 1"});
        }
    }
    let nd = &got["nondominant_k4"];
    let nd_expected = J::Obj(expected.nondominant_k4.iter().map(|&(k, v)| (k.to_string(), J::from(v))).collect());
    let same = nd.len() == nd_expected.len() && expected.nondominant_k4.iter().all(|&(k, v)| nd.get(k).is_some_and(|x| x.dumps(None, false) == v.to_string()));
    if !same {
        mism.push(jobj! {"count" => "nondominant_k4", "got" => nd.clone(), "expected" => nd_expected});
    }
    let rows = refusal_controls()?;
    let mut refused = 0i64;
    for (name, code, raised) in &rows {
        if raised.as_deref() != *code {
            mism.push(jobj! {"count" => format!("refusal:{name}"), "got" => raised.clone(), "expected" => *code});
        } else if code.is_some() {
            refused += 1;
        }
    }
    if refused != expected.refusals_refused {
        mism.push(jobj! {"count" => "refusals_refused", "got" => refused, "expected" => expected.refusals_refused});
    }
    got.set("refusals", J::Arr(rows.iter().map(|(n, c, r)| jobj! {"name" => *n, "expected" => *c, "raised" => r.clone()}).collect()));
    Ok(jobj! {"ok" => mism.is_empty(), "mismatches" => J::Arr(mism), "label" => LABEL, "source" => SOURCE, "seed" => SEED, "results" => got})
}

/// Prints the report (one line, keys sorted) and PASS or FAIL; returns the exit code.
pub fn main_with(out: &mut dyn Write) -> i32 {
    match run_checks(&expected()) {
        Ok(r) => {
            let ok = r["ok"] == J::Bool(true);
            let _ = writeln!(out, "{}", r.dumps(None, true));
            let _ = writeln!(out, "{}", if ok { "PASS" } else { "FAIL" });
            if ok {
                0
            } else {
                1
            }
        }
        Err(refusal) => {
            eprintln!("Refusal: {refusal}");
            1
        }
    }
}
