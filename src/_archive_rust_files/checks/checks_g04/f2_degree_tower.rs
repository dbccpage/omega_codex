//! Exact F2 check of the degree-tower repair cost, the witness trichotomy on gauge boards,
//! and the per-operation checker with its negative fixtures. Port of the former
//! `scripts/check_f2_degree_tower.py`. Every figure is FINITE_COMPUTATION on bit masks.
//!
//! Sources (read-only references, reconstructed from the stated claims; nothing is copied):
//! TFQM 127b1519ded2786543d727ecb666dcdf079c1795, code/rust/src/wdp/ddc/degree_tower.rs,
//! functional/phi1.rs, functional/gamma2.rs, functional/binary_degree.rs and
//! wdp/ddc/op_verification.rs; PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
//! code/rust/pfp_runtime/src/f2.rs and core_majorana/src/complexes.rs (the 2x2 torus).
//!
//! Degree tower. A segment is previous: F2^a -> F2^b and next: F2^b -> F2^c, given as row
//! lists (rows index the codomain). next o previous = 0 is checked on every basis vector of
//! F2^a and refused otherwise. For a residual r in F2^b:
//!   TASK: the least number of bit flips taking r into im(previous).
//!   COMPARISON CLASS: every u in F2^b (equivalently every source vector in F2^a).
//!   COST MEASURE: Hamming weight of u. This is phi(r) = min_x |r - previous(x)|.
//!   gamma(r) is the number of nonzero coordinates of next(r).
//! phi enumerates all 2^a source vectors when a <= 20. Above 20 it answers only 0 (r in the
//! image, by elimination) or the weight of r when that weight is at most one, and refuses
//! otherwise. On `simplex_boundary_segment(k)` the unit residual e0 has phi = gamma = 1 and
//! the repair u = e0 costs 1 = phi, for k = 1..4 (exhaustive) and k = 62 (weight-one branch).
//!
//! Witness trichotomy. A board is (D0, D1) over F2. BOARD_INVALID when D1 D0 != 0 (checked
//! first); LOCAL_CURVATURE with the syndrome D1 a != 0; GAUGE_EXACT with lambda,
//! D0 lambda = a; GLOBAL_H1_OBSTRUCTION with a separator z, D0^T z = 0 and <a, z> = 1.
//! Every verdict is replayed from (D0, D1, a) alone by `verify_verdict`.
//!
//! Per-operation checker: see `verify_step` and `Trace`.
//!
//! Not checked here: the refusal-reason codes of the operation alphabet, any H^1 class
//! coordinates beyond the two separator pairings on the torus, and anything outside these
//! finite fixtures. Residual and edge spaces are limited to 64 coordinates (one machine
//! word); a larger codomain is an internal error, not a verdict.

use crate::cli::CaseRow;
use crate::pyjson::J;
use std::collections::BTreeMap;
use std::fmt;

pub const MAX_EXHAUSTIVE_DOMAIN_DIM: usize = 20;
pub const MAX_SIMPLEX_DEGREE: i64 = 62;

#[derive(Clone, Debug, PartialEq)]
pub enum TowerErr {
    /// A refusal carrying a stable code.
    Coded { code: &'static str, detail: String },
    /// A broken invariant of this checker (never a verdict about the input).
    Internal(String),
    /// A stated value of a valid control did not come out as stated.
    Check(String),
}

impl TowerErr {
    pub fn code(&self) -> Option<&'static str> {
        match self {
            TowerErr::Coded { code, .. } => Some(code),
            _ => None,
        }
    }
}

impl fmt::Display for TowerErr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TowerErr::Coded { code, detail } if detail.is_empty() => write!(f, "{code}"),
            TowerErr::Coded { code, detail } => write!(f, "{code}: {detail}"),
            TowerErr::Internal(m) => write!(f, "InternalError: {m}"),
            TowerErr::Check(m) => write!(f, "CheckFailed: {m}"),
        }
    }
}

pub type Res<T> = Result<T, TowerErr>;

fn coded<T>(code: &'static str, detail: impl Into<String>) -> Res<T> {
    Err(TowerErr::Coded { code, detail: detail.into() })
}

macro_rules! want {
    ($cond:expr) => {
        if !($cond) {
            return Err(TowerErr::Check(format!("check failed: {}", stringify!($cond))));
        }
    };
    ($cond:expr, $($arg:tt)+) => {
        if !($cond) {
            return Err(TowerErr::Check(format!($($arg)+)));
        }
    };
}

// ---------------------------------------------------------------- bits and maps

fn bit(x: i64, name: &str) -> Res<u8> {
    if x == 0 || x == 1 {
        Ok(x as u8)
    } else {
        coded("EntryNotBinary", format!("{name}: {x}"))
    }
}

pub fn check_bits(v: &[i64], n: usize, name: &str) -> Res<Vec<u8>> {
    if v.len() != n {
        return coded("InputDimensionMismatch", format!("{name}: expected {n}, got {}", v.len()));
    }
    v.iter().map(|&x| bit(x, name)).collect()
}

pub fn to_mask(v: &[u8]) -> u64 {
    v.iter().enumerate().filter(|(_, &x)| x != 0).fold(0, |m, (i, _)| m | 1 << i)
}

pub fn from_mask(m: u64, n: usize) -> Vec<i64> {
    (0..n).map(|i| (m >> i & 1) as i64).collect()
}

pub fn weight(m: u64) -> u32 {
    m.count_ones()
}

fn bits_mask(v: &[i64], n: usize, name: &str) -> Res<u64> {
    Ok(to_mask(&check_bits(v, n, name)?))
}

/// F2^domain -> F2^rows; rows index the codomain. Columns are kept as bit masks over the
/// codomain, which is limited to 64 coordinates.
#[derive(Clone, Debug)]
pub struct BinaryMap {
    pub domain_dim: usize,
    pub codomain_dim: usize,
    pub rows: Vec<Vec<u8>>,
    pub cols: Vec<u64>,
}

impl PartialEq for BinaryMap {
    fn eq(&self, o: &BinaryMap) -> bool {
        self.domain_dim == o.domain_dim && self.rows == o.rows
    }
}

impl BinaryMap {
    pub fn new(domain_dim: usize, rows: &[Vec<i64>], name: &str) -> Res<BinaryMap> {
        let mut out = Vec::with_capacity(rows.len());
        for (r, row) in rows.iter().enumerate() {
            if row.len() != domain_dim {
                return coded("RaggedMatrix", format!("{name}: row {r}"));
            }
            out.push(row.iter().map(|&x| bit(x, name)).collect::<Res<Vec<u8>>>()?);
        }
        if out.len() > 64 {
            return Err(TowerErr::Internal(format!("{name}: codomain {} exceeds 64 coordinates", out.len())));
        }
        let cols = (0..domain_dim).map(|c| (0..out.len()).filter(|&r| out[r][c] != 0).fold(0u64, |m, r| m | 1 << r)).collect();
        Ok(BinaryMap { domain_dim, codomain_dim: out.len(), rows: out, cols })
    }

    pub fn zero(domain_dim: usize, codomain_dim: usize) -> BinaryMap {
        BinaryMap { domain_dim, codomain_dim, rows: vec![vec![0; domain_dim]; codomain_dim], cols: vec![0; domain_dim] }
    }

    /// The image of the source vector whose coordinates are the bits of `x` (the first 64
    /// source coordinates; every map this is applied to has a domain of at most 64).
    pub fn apply_mask(&self, x: u64) -> u64 {
        (0..self.domain_dim.min(64)).filter(|&c| x >> c & 1 == 1).fold(0, |out, c| out ^ self.cols[c])
    }

    /// Rows as bit masks over the domain; `None` when the domain exceeds 64 coordinates.
    pub fn row_masks(&self) -> Option<Vec<u64>> {
        (self.domain_dim <= 64).then(|| self.rows.iter().map(|r| to_mask(r)).collect())
    }
}

/// Reduced echelon basis {pivot: vector} of the F2 span of `masks`.
pub fn span_basis(masks: &[u64]) -> BTreeMap<u32, u64> {
    let mut basis: BTreeMap<u32, u64> = BTreeMap::new();
    for &m in masks {
        let v = reduce(m, &basis);
        if v != 0 {
            let p = 63 - v.leading_zeros();
            for b in basis.values_mut() {
                if *b >> p & 1 == 1 {
                    *b ^= v;
                }
            }
            basis.insert(p, v);
        }
    }
    basis
}

pub fn reduce(mut v: u64, basis: &BTreeMap<u32, u64>) -> u64 {
    for (&p, &b) in basis.iter().rev() {
        if v >> p & 1 == 1 {
            v ^= b;
        }
    }
    v
}

pub fn in_image(bmap: &BinaryMap, target: u64) -> bool {
    reduce(target, &span_basis(&bmap.cols)) == 0
}

pub fn rank(masks: &[u64]) -> usize {
    span_basis(masks).len()
}

/// Least Hamming distance from `target` to im(bmap).
pub fn phi(bmap: &BinaryMap, target: u64) -> Res<u32> {
    let n = bmap.domain_dim;
    if n > MAX_EXHAUSTIVE_DOMAIN_DIM {
        if in_image(bmap, target) {
            return Ok(0);
        }
        let w = weight(target);
        if w <= 1 {
            return Ok(w);
        }
        return coded("ExhaustiveSearchTooLarge", format!("domain {n} > {MAX_EXHAUSTIVE_DOMAIN_DIM}"));
    }
    let mut best = bmap.codomain_dim as u32;
    let mut image = 0u64;
    // Gray-code walk over all 2^n source vectors: one column xor per step.
    for step in 0u64..(1 << n) {
        if step != 0 {
            image ^= bmap.cols[step.trailing_zeros() as usize];
        }
        best = best.min(weight(image ^ target));
    }
    Ok(best)
}

/// The number of nonzero coordinates of next(residual).
pub fn gamma(next_map: &BinaryMap, residual: u64) -> Res<u32> {
    let rows = next_map.row_masks().ok_or_else(|| TowerErr::Internal("gamma: domain exceeds 64 coordinates".into()))?;
    Ok(rows.iter().map(|row| weight(row & residual) & 1).sum())
}

// ---------------------------------------------------------------- degree tower

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Exact,
    StabilizedSurvivor,
    Open,
}

impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::Exact => "Exact",
            Class::StabilizedSurvivor => "StabilizedSurvivor",
            Class::Open => "Open",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Diag {
    pub degree: i64,
    pub phi: u32,
    pub gamma: u32,
    pub class: Class,
}

impl fmt::Display for Diag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{{'degree': {}, 'phi': {}, 'gamma': {}, 'class': '{}'}}", self.degree, self.phi, self.gamma, self.class.name())
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Segment {
    pub degree: i64,
    pub previous: BinaryMap,
    pub next: BinaryMap,
}

impl Segment {
    pub fn new(degree: i64, previous: BinaryMap, next: BinaryMap) -> Res<Segment> {
        if previous.codomain_dim != next.domain_dim {
            return coded("CompositionDimensionMismatch", format!("{} != {}", previous.codomain_dim, next.domain_dim));
        }
        for c in 0..previous.domain_dim {
            let target = next.apply_mask(previous.cols[c]);
            if target != 0 {
                return coded("CochainIdentityViolation", format!("source basis {c}, target row {}", target.trailing_zeros()));
            }
        }
        Ok(Segment { degree, previous, next })
    }

    pub fn residual_dim(&self) -> usize {
        self.previous.codomain_dim
    }

    pub fn diagnose(&self, residual: u64) -> Res<Diag> {
        let (p, g) = (phi(&self.previous, residual)?, gamma(&self.next, residual)?);
        let class = if p == 0 {
            Class::Exact
        } else if g == 0 {
            Class::StabilizedSurvivor
        } else {
            Class::Open
        };
        Ok(Diag { degree: self.degree, phi: p, gamma: g, class })
    }

    pub fn diagnose_bits(&self, residual: &[i64]) -> Res<Diag> {
        self.diagnose(bits_mask(residual, self.residual_dim(), "residual")?)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Packet {
    pub before: Diag,
    pub after: Diag,
    pub repair_cost: u32,
}

/// Detect-then-repair: Open before, Exact with gamma 0 after, cost equal to phi.
pub fn verify_packet(segment: &Segment, residual: &[i64], update: &[i64]) -> Res<Packet> {
    let r = bits_mask(residual, segment.residual_dim(), "residual")?;
    let u = bits_mask(update, segment.residual_dim(), "repair_update")?;
    let before = segment.diagnose(r)?;
    if before.class != Class::Open {
        return coded("DetectionIsNotOpen", before.class.name());
    }
    let after = segment.diagnose(r ^ u)?;
    if after.class != Class::Exact || after.gamma != 0 {
        return coded("RepairIsNotResolved", after.to_string());
    }
    let cost = weight(u);
    if cost != before.phi {
        return coded("RepairIsNotMinimal", format!("expected {}, got {cost}", before.phi));
    }
    Ok(Packet { before, after, repair_cost: cost })
}

/// The k-subsets of 0..n as bit masks, in lexicographic order.
fn subsets(n: usize, k: usize) -> Vec<u64> {
    let mut out = Vec::new();
    if k > n {
        return out;
    }
    let mut idx: Vec<usize> = (0..k).collect();
    loop {
        out.push(idx.iter().fold(0u64, |m, &i| m | 1 << i));
        let mut i = k;
        loop {
            if i == 0 {
                return out;
            }
            i -= 1;
            if idx[i] != i + n - k {
                idx[i] += 1;
                for j in i + 1..k {
                    idx[j] = idx[j - 1] + 1;
                }
                break;
            }
        }
    }
}

/// k+2 vertices; previous is the incidence of k-subsets in (k+1)-subsets, next the all-ones row.
pub fn simplex_boundary_segment(degree: i64) -> Res<Segment> {
    if degree <= 0 {
        return coded("DegreeMustBePositive", degree.to_string());
    }
    if degree > MAX_SIMPLEX_DEGREE {
        return coded("SimplexDegreeTooLarge", format!("{degree} > {MAX_SIMPLEX_DEGREE}"));
    }
    let nv = degree as usize + 2;
    let prev_cells = subsets(nv, degree as usize);
    let res_cells = subsets(nv, degree as usize + 1);
    let rows: Vec<Vec<i64>> = res_cells.iter().map(|r| prev_cells.iter().map(|p| (p & r == *p) as i64).collect()).collect();
    let previous = BinaryMap::new(prev_cells.len(), &rows, "previous")?;
    let next = BinaryMap::new(res_cells.len(), &[vec![1; res_cells.len()]], "next")?;
    Segment::new(degree, previous, next)
}

pub fn unit_packet(degree: i64) -> Res<(Segment, Packet)> {
    let seg = simplex_boundary_segment(degree)?;
    let mut e0 = vec![0i64; seg.residual_dim()];
    e0[0] = 1;
    let pk = verify_packet(&seg, &e0, &e0)?;
    Ok((seg, pk))
}

// ---------------------------------------------------------------- gauge boards

pub type Rows = Vec<Vec<i64>>;

fn rows01(m: &[Vec<i64>], name: &str) -> Res<()> {
    if m.is_empty() {
        return coded("ShapeMismatch", format!("{name}: empty"));
    }
    let w = m[0].len();
    if w < 1 || m.iter().any(|r| r.len() != w) {
        return coded("ShapeMismatch", format!("{name}: ragged"));
    }
    for r in m {
        for &x in r {
            bit(x, name)?;
        }
    }
    Ok(())
}

/// (D0: vertices -> edges, D1: edges -> faces).
pub fn board(d0: &[Vec<i64>], d1: &[Vec<i64>]) -> Res<(BinaryMap, BinaryMap)> {
    rows01(d0, "d0")?;
    rows01(d1, "d1")?;
    if d1[0].len() != d0.len() {
        return coded("DimensionMismatch", "d1 columns != d0 rows");
    }
    Ok((BinaryMap::new(d0[0].len(), d0, "d0")?, BinaryMap::new(d0.len(), d1, "d1")?))
}

/// D1 D0 over F2 from the bit masks, cross-checked against the integer product mod 2.
pub fn chain_product(d0: &BinaryMap, d1: &BinaryMap) -> Res<Rows> {
    let prod: Vec<u64> = d0.cols.iter().map(|&c| d1.apply_mask(c)).collect();
    let mod2: Rows = d1
        .rows
        .iter()
        .map(|r1| (0..d0.domain_dim).map(|v| (0..d0.codomain_dim).map(|e| (r1[e] * d0.rows[e][v]) as i64).sum::<i64>() % 2).collect())
        .collect();
    let as_masks: Vec<u64> = (0..d0.domain_dim).map(|v| (0..mod2.len()).filter(|&f| mod2[f][v] != 0).fold(0u64, |m, f| m | 1 << f)).collect();
    if as_masks != prod {
        return Err(TowerErr::Internal("bit-mask and integer chain products disagree".into()));
    }
    Ok(mod2)
}

/// A basis of ker D0^T, i.e. of {z in F2^E : <col_v, z> = 0 for every vertex v}.
pub fn kernel_basis_transpose(d0: &BinaryMap) -> Res<Vec<u64>> {
    let edges = d0.codomain_dim;
    let cons = span_basis(&d0.cols);
    let mut basis = Vec::new();
    for free in 0..edges as u32 {
        if cons.contains_key(&free) {
            continue;
        }
        let mut z = 1u64 << free;
        for (&p, &v) in &cons {
            if v >> free & 1 == 1 {
                z |= 1 << p;
            }
        }
        basis.push(z);
    }
    for &z in &basis {
        if d0.cols.iter().any(|&c| weight(c & z) & 1 == 1) {
            return Err(TowerErr::Internal("kernel basis vector not annihilated".into()));
        }
    }
    if basis.len() + cons.len() != edges {
        return Err(TowerErr::Internal("rank plus nullity differs from the edge count".into()));
    }
    Ok(basis)
}

/// lambda with D0 lambda = a, or None.
pub fn solve(d0: &BinaryMap, mut a: u64) -> Option<u64> {
    let mut basis: BTreeMap<u32, (u64, u64)> = BTreeMap::new();
    for (c, &col) in d0.cols.iter().enumerate() {
        let (mut v, mut t) = (col, 1u64 << c);
        for (&p, &(bv, bt)) in basis.iter().rev() {
            if v >> p & 1 == 1 {
                v ^= bv;
                t ^= bt;
            }
        }
        if v != 0 {
            basis.insert(63 - v.leading_zeros(), (v, t));
        }
    }
    let mut lam = 0u64;
    for (&p, &(bv, bt)) in basis.iter().rev() {
        if a >> p & 1 == 1 {
            a ^= bv;
            lam ^= bt;
        }
    }
    (a == 0).then_some(lam)
}

#[derive(Clone, Debug, PartialEq)]
pub enum Verdict {
    BoardInvalid { product: Rows },
    LocalCurvature { syndrome: Vec<i64> },
    GaugeExact { lambda: Vec<i64> },
    GlobalH1Obstruction { separator: Vec<i64> },
    /// A claimed verdict of a kind the classifier never issues.
    Unknown(String),
}

impl Verdict {
    pub fn name(&self) -> &str {
        match self {
            Verdict::BoardInvalid { .. } => "BOARD_INVALID",
            Verdict::LocalCurvature { .. } => "LOCAL_CURVATURE",
            Verdict::GaugeExact { .. } => "GAUGE_EXACT",
            Verdict::GlobalH1Obstruction { .. } => "GLOBAL_H1_OBSTRUCTION",
            Verdict::Unknown(k) => k,
        }
    }
}

fn nonzero(prod: &Rows) -> bool {
    prod.iter().any(|r| r.iter().any(|&x| x != 0))
}

pub fn classify(d0: &[Vec<i64>], d1: &[Vec<i64>], a: &[i64]) -> Res<Verdict> {
    let (m0, m1) = board(d0, d1)?;
    let av = bits_mask(a, m0.codomain_dim, "a")?;
    let prod = chain_product(&m0, &m1)?;
    if nonzero(&prod) {
        return Ok(Verdict::BoardInvalid { product: prod });
    }
    let syn = m1.apply_mask(av);
    if syn != 0 {
        return Ok(Verdict::LocalCurvature { syndrome: from_mask(syn, m1.codomain_dim) });
    }
    if let Some(lam) = solve(&m0, av) {
        return Ok(Verdict::GaugeExact { lambda: from_mask(lam, m0.domain_dim) });
    }
    let basis = kernel_basis_transpose(&m0)?;
    for &z in &basis {
        if weight(av & z) & 1 == 1 {
            return Ok(Verdict::GlobalH1Obstruction { separator: from_mask(z, m0.codomain_dim) });
        }
    }
    // a closed non-exact cochain always has a separator in a kernel basis of D0^T
    Err(TowerErr::Internal(format!("SeparatorMissing (dim ker = {})", basis.len())))
}

/// Replay a verdict from (d0, d1, a) alone; a forged one is refused with its code.
pub fn verify_verdict(d0: &[Vec<i64>], d1: &[Vec<i64>], a: &[i64], verdict: &Verdict) -> Res<()> {
    let (m0, m1) = board(d0, d1)?;
    let av = bits_mask(a, m0.codomain_dim, "a")?;
    let invalid = nonzero(&chain_product(&m0, &m1)?);
    if let Verdict::BoardInvalid { .. } = verdict {
        return if invalid { Ok(()) } else { coded("ForgedBoardInvalid", "") };
    }
    if invalid {
        return coded("BoardInvalidNotReported", "");
    }
    let syn = m1.apply_mask(av);
    if let Verdict::LocalCurvature { syndrome } = verdict {
        if syn == 0 || &from_mask(syn, m1.codomain_dim) != syndrome {
            return coded("ForgedSyndrome", "");
        }
        return Ok(());
    }
    if syn != 0 {
        return coded("CurvatureNotReported", "");
    }
    match verdict {
        Verdict::GaugeExact { lambda } => {
            let lam = bits_mask(lambda, m0.domain_dim, "lambda")?;
            if m0.apply_mask(lam) != av {
                return coded("ForgedGauge", "D0 lambda != a");
            }
            Ok(())
        }
        Verdict::GlobalH1Obstruction { separator } => {
            let z = bits_mask(separator, m0.codomain_dim, "separator")?;
            if m0.cols.iter().any(|&c| weight(c & z) & 1 == 1) {
                return coded("ForgedSeparator", "D0^T z != 0");
            }
            if weight(av & z) & 1 == 0 {
                return coded("ForgedSeparator", "<a, z> = 0");
            }
            Ok(())
        }
        other => coded("UnknownVerdict", format!("'{}'", other.name())),
    }
}

fn rows(m: &[&[i64]]) -> Rows {
    m.iter().map(|r| r.to_vec()).collect()
}

pub fn tri_d0() -> Rows {
    rows(&[&[1, 1, 0], &[0, 1, 1], &[1, 0, 1]])
}
pub fn tri_d1() -> Rows {
    rows(&[&[1, 1, 1]])
}
pub fn loop_d1() -> Rows {
    rows(&[&[0, 0, 0]])
}
pub fn bad_d1() -> Rows {
    rows(&[&[1, 0, 0]])
}
pub fn torus_d0() -> Rows {
    rows(&[&[1, 1, 0, 0], &[1, 1, 0, 0], &[0, 0, 1, 1], &[0, 0, 1, 1], &[1, 0, 1, 0], &[0, 1, 0, 1], &[1, 0, 1, 0], &[0, 1, 0, 1]])
}
pub fn torus_d1() -> Rows {
    rows(&[&[1, 0, 1, 0, 1, 1, 0, 0], &[0, 1, 0, 1, 1, 1, 0, 0], &[1, 0, 1, 0, 0, 0, 1, 1], &[0, 1, 0, 1, 0, 0, 1, 1]])
}
pub const LOGICAL_X: [i64; 8] = [0, 1, 0, 1, 0, 0, 0, 0];
pub const LOGICAL_Z: [i64; 8] = [0, 0, 0, 0, 1, 1, 0, 0];
pub const SEP_X: [i64; 8] = [1, 1, 0, 0, 0, 0, 0, 0];
pub const SEP_Z: [i64; 8] = [0, 0, 0, 0, 1, 0, 1, 0];

pub fn pair(u: &[i64], v: &[i64]) -> i64 {
    u.iter().zip(v).map(|(x, y)| x & y).sum::<i64>() & 1
}

/// The periodic m x n plaquette grid (edge order: horizontal row-major, then vertical).
pub fn torus_build(m: usize, n: usize) -> (Rows, Rows) {
    let vid = |r: usize, c: usize| (r % m) * n + (c % n);
    let mut edges = Vec::new();
    for r in 0..m {
        for c in 0..n {
            edges.push((vid(r, c), vid(r, c + 1)));
        }
    }
    for r in 0..m {
        for c in 0..n {
            edges.push((vid(r, c), vid(r + 1, c)));
        }
    }
    let d0 = edges.iter().map(|&(a, b)| (0..m * n).map(|x| (x == a || x == b) as i64).collect()).collect();
    let mut d1 = Vec::new();
    for pr in 0..m {
        for pc in 0..n {
            let mut row = vec![0i64; 2 * m * n];
            for e in [(pr % m) * n + pc % n, m * n + (pr % m) * n + (pc + 1) % n, ((pr + 1) % m) * n + pc % n, m * n + (pr % m) * n + pc % n] {
                row[e] ^= 1;
            }
            d1.push(row);
        }
    }
    (d0, d1)
}

// ---------------------------------------------------------------- operation checker

#[derive(Clone, Debug, PartialEq)]
pub struct State {
    pub segment: Segment,
    pub residual: Vec<u8>,
    pub adequate: bool,
}

impl State {
    pub fn new(segment: Segment, residual: &[i64], adequate: bool) -> Res<State> {
        let residual = check_bits(residual, segment.residual_dim(), "residual")?;
        Ok(State { segment, residual, adequate })
    }
    pub fn diagnose(&self) -> Res<Diag> {
        self.segment.diagnose(to_mask(&self.residual))
    }
    pub fn same_carrier(&self, other: &State) -> bool {
        self.segment == other.segment
    }
}

/// What a step may present besides the two states.
#[derive(Clone, Copy, Debug, Default)]
pub struct Witness {
    pub receipt: bool,
    pub lift_licence: bool,
    pub loss_ledger: bool,
}

const FIXED: [&str; 2] = ["ExactRepair", "ResidualProjection"];
const INERT: [&str; 3] = ["Integration", "Refusal", "Terminalize"];
const RESTRUCTURE: [&str; 3] = ["ContextExposure", "Lift", "Descent"];

/// One operation between two states. ExactRepair needs the same carrier, an Exact state
/// with gamma 0 before and after, the zero residual after and an adequate detector.
/// ResidualProjection keeps the carrier and both phi and gamma. Integration, Refusal and
/// Terminalize do not change the state; Terminalize needs gamma = 0 and an adequate
/// detector. ContextExposure, Lift and Descent must change the carrier; with a witness, Lift
/// needs a licence and a closed non-exact state (or an inadequate detector), Descent a loss
/// ledger, Integration a receipt; ContextExposure may not lower phi or gamma. A refused
/// step must leave the state unchanged.
pub fn verify_step(op: &str, before: &State, after: &State, witness: Option<&Witness>, refused: bool) -> Res<(Diag, Diag)> {
    let (b, a) = (before.diagnose()?, after.diagnose()?);
    if refused {
        if before != after {
            return coded("InertOpMutatedState", op);
        }
        return Ok((b, a));
    }
    if FIXED.contains(&op) && !before.same_carrier(after) {
        return coded("FixedCarrierOpChangedCarrier", op);
    }
    if INERT.contains(&op) && before != after {
        return coded("InertOpMutatedState", op);
    }
    if RESTRUCTURE.contains(&op) && before.same_carrier(after) {
        return coded("CarrierUnchangedUnderRestructure", op);
    }
    match op {
        "ExactRepair" => {
            if b.class != Class::Exact || b.gamma != 0 {
                return coded("ExactRepairFromNonExactClass", "");
            }
            if a.class != Class::Exact || a.gamma != 0 {
                return coded("ExactRepairLeftResidual", format!("phi {}, gamma {}", a.phi, a.gamma));
            }
            if after.residual.iter().any(|&x| x != 0) {
                return coded("ExactRepairLeftDefect", "");
            }
            if !before.adequate {
                return coded("BlindDetector", "");
            }
        }
        "ResidualProjection" => {
            if b.phi != a.phi {
                return coded("ResidualProjectionChangedMass", format!("{} -> {}", b.phi, a.phi));
            }
            if b.gamma != a.gamma {
                return coded("ResidualProjectionChangedClosure", format!("{} -> {}", b.gamma, a.gamma));
            }
            if !before.adequate {
                return coded("BlindDetector", "");
            }
        }
        "Integration" => {
            if matches!(witness, Some(w) if !w.receipt) {
                return coded("MissingReceipt", "");
            }
        }
        "Terminalize" => {
            if a.gamma != 0 {
                return coded("TerminalizedOpenResidual", format!("gamma {}", a.gamma));
            }
            if !before.adequate {
                return coded("BlindDetector", "");
            }
        }
        "ContextExposure" => {
            if a.phi < b.phi || a.gamma < b.gamma {
                return coded("ContextExposureLoweredObstruction", "");
            }
        }
        "Lift" => {
            if let Some(w) = witness {
                if !w.lift_licence {
                    return coded("UnlicensedLift", "");
                }
                let closed_non_exact = b.class == Class::StabilizedSurvivor;
                if !(closed_non_exact || !before.adequate) {
                    return coded("LiftWithoutTrigger", "");
                }
            }
        }
        "Descent" => {
            if matches!(witness, Some(w) if !w.loss_ledger) {
                return coded("MissingLossLedger", "");
            }
        }
        "Refusal" => {}
        other => return coded("UnknownLetter", other),
    }
    Ok((b, a))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    Open,
    Refused,
    Terminalized,
}

/// A trace absorbs after Terminalize and, after a refusal, only admits ContextExposure,
/// Lift or Terminalize. A rejected step leaves the trace as it was.
pub struct Trace {
    pub state: State,
    pub control: Control,
    pub letters: Vec<String>,
}

impl Trace {
    pub fn new(state: State) -> Trace {
        Trace { state, control: Control::Open, letters: Vec::new() }
    }

    pub fn step(&mut self, op: &str, nxt: Option<State>, witness: Option<&Witness>, refused: bool) -> Res<()> {
        let nxt = nxt.unwrap_or_else(|| self.state.clone());
        if self.control == Control::Terminalized {
            return coded("TerminalAbsorbing", op);
        }
        if self.control == Control::Refused && !["ContextExposure", "Lift", "Terminalize"].contains(&op) {
            return coded("RefusalAbsorbing", op);
        }
        verify_step(op, &self.state, &nxt, witness, refused)?;
        if op == "Terminalize" {
            self.control = Control::Terminalized;
        } else if op == "Refusal" || refused {
            self.control = Control::Refused;
        } else if self.control == Control::Refused {
            self.control = Control::Open;
        }
        self.letters.push(op.to_string());
        self.state = nxt;
        Ok(())
    }
}

/// previous = (1, 0)^T on F2^1 -> F2^2, next = (0 1): the source's small fixture.
pub fn op_segment() -> Res<Segment> {
    Segment::new(1, BinaryMap::new(1, &rows(&[&[1], &[0]]), "map")?, BinaryMap::new(2, &rows(&[&[0, 1]]), "map")?)
}

pub fn survivor_segment() -> Res<Segment> {
    Segment::new(1, BinaryMap::zero(1, 1), BinaryMap::zero(1, 1))
}

pub fn other_segment() -> Res<Segment> {
    Segment::new(1, BinaryMap::new(2, &rows(&[&[1, 0], &[0, 0]]), "map")?, BinaryMap::new(2, &rows(&[&[0, 1]]), "map")?)
}

// ---------------------------------------------------------------- cases

type Case = Box<dyn Fn() -> Res<String>>;

fn st(r: &[i64]) -> Res<State> {
    State::new(op_segment()?, r, true)
}

fn tower(k: i64, dims: (usize, usize)) -> Res<String> {
    let (seg, pk) = unit_packet(k)?;
    let got = (seg.previous.domain_dim, seg.residual_dim(), seg.next.codomain_dim);
    want!(got == (dims.0, dims.1, 1), "dimensions {got:?}");
    let (b, a) = (pk.before, pk.after);
    want!((b.phi, b.gamma, b.class) == (1, 1, Class::Open), "before {b}");
    want!((a.phi, a.gamma, a.class) == (0, 0, Class::Exact), "after {a}");
    want!(pk.repair_cost == b.phi && b.phi == 1);
    Ok(format!("dims ({}, {}, {}), phi = gamma = 1 before, Exact after, repair cost 1 = phi", got.0, got.1, got.2))
}

fn exhaustive_matches_elimination() -> Res<String> {
    // On k = 1..4 every residual: phi == 0 iff in the image; gamma == 0 whenever phi == 0
    // (next o previous = 0 makes the closure check after an exact verdict redundant).
    let mut n = 0;
    for k in 1..=4 {
        let seg = simplex_boundary_segment(k)?;
        for r in 0u64..(1 << seg.residual_dim()) {
            let d = seg.diagnose(r)?;
            want!((d.phi == 0) == in_image(&seg.previous, r));
            want!(d.phi != 0 || d.gamma == 0);
            want!(d.class != Class::StabilizedSurvivor); // the full simplex has no closed survivor
            if weight(r) == 1 {
                want!(d.phi == 1);
            }
            n += 1;
        }
    }
    Ok(format!("{n} residuals: phi = 0 iff in image, exact implies gamma = 0, no survivor"))
}

fn large_branch_sound() -> Res<String> {
    // The weight-one branch agrees with exhaustive search where both apply (k = 4 and a
    // padded copy of its previous map with 6 zero columns, domain 21 > 20).
    let seg = simplex_boundary_segment(4)?;
    let padded_rows: Rows = seg.previous.rows.iter().map(|row| row.iter().map(|&x| x as i64).chain([0; 6]).collect()).collect();
    let padded = BinaryMap::new(21, &padded_rows, "padded")?;
    for r in 0u64..(1 << seg.residual_dim()) {
        if in_image(&seg.previous, r) || weight(r) <= 1 {
            want!(phi(&padded, r)? == phi(&seg.previous, r)?);
        }
    }
    Ok("weight<=1 or image branch equals exhaustive phi on all 64 residuals".into())
}

fn source_classes() -> Res<String> {
    let ex = Segment::new(1, BinaryMap::new(1, &rows(&[&[1]]), "map")?, BinaryMap::zero(1, 1))?;
    let sv = Segment::new(1, BinaryMap::zero(0, 1), BinaryMap::zero(1, 1))?;
    let op = simplex_boundary_segment(1)?;
    let got = (ex.diagnose_bits(&[1])?.class, sv.diagnose_bits(&[1])?.class, op.diagnose_bits(&[1, 0, 0])?.class);
    want!(got == (Class::Exact, Class::StabilizedSurvivor, Class::Open), "{got:?}");
    Ok("Exact, StabilizedSurvivor, Open on the three source segments".into())
}

fn tri_all() -> Res<String> {
    let mut out = Vec::new();
    for (d1, a, wanted) in [
        (tri_d1(), [1, 0, 0], "LOCAL_CURVATURE"),
        (tri_d1(), [1, 0, 1], "GAUGE_EXACT"),
        (loop_d1(), [1, 1, 1], "GLOBAL_H1_OBSTRUCTION"),
        (bad_d1(), [0, 0, 0], "BOARD_INVALID"),
    ] {
        let v = classify(&tri_d0(), &d1, &a)?;
        want!(v.name() == wanted, "{v:?}");
        verify_verdict(&tri_d0(), &d1, &a, &v)?;
        out.push(wanted);
    }
    Ok(format!("{} (each witness replayed)", out.join(", ")))
}

fn gauge_invariance() -> Res<String> {
    let base = classify(&tri_d0(), &tri_d1(), &[1, 0, 0])?;
    let (m0, _) = board(&tri_d0(), &tri_d1())?;
    for lam in 0u64..8 {
        let shifted = from_mask(0b001 ^ m0.apply_mask(lam), 3);
        want!(classify(&tri_d0(), &tri_d1(), &shifted)? == base);
    }
    want!(matches!(base, Verdict::LocalCurvature { .. }));
    Ok("syndrome unchanged under all 8 vertex gauges".into())
}

fn torus() -> Res<String> {
    let (d0, d1) = torus_build(2, 2);
    want!(d0 == torus_d0() && d1 == torus_d1(), "torus literals differ from the builder");
    let (vx, vz) = (classify(&d0, &d1, &LOGICAL_X)?, classify(&d0, &d1, &LOGICAL_Z)?);
    want!(vx.name() == "GLOBAL_H1_OBSTRUCTION" && vz.name() == "GLOBAL_H1_OBSTRUCTION");
    verify_verdict(&d0, &d1, &LOGICAL_X, &vx)?;
    verify_verdict(&d0, &d1, &LOGICAL_Z, &vz)?;
    let (m0, m1) = board(&d0, &d1)?;
    for sep in [SEP_X, SEP_Z] {
        // the fixed class readout of the Lean module
        let z = bits_mask(&sep, 8, "separator")?;
        want!(!m0.cols.iter().any(|&c| weight(c & z) & 1 == 1));
    }
    let rx = (pair(&LOGICAL_X, &SEP_X), pair(&LOGICAL_X, &SEP_Z));
    let rz = (pair(&LOGICAL_Z, &SEP_X), pair(&LOGICAL_Z, &SEP_Z));
    want!((rx, rz) == ((1, 0), (0, 1)));
    let sum: Vec<i64> = LOGICAL_X.iter().zip(LOGICAL_Z).map(|(a, b)| a ^ b).collect();
    want!(classify(&d0, &d1, &sum)?.name() == "GLOBAL_H1_OBSTRUCTION");
    let d1_rows = m1.row_masks().ok_or_else(|| TowerErr::Internal("d1 too wide".into()))?;
    let h1 = (m0.codomain_dim - rank(&d1_rows)) - rank(&m0.cols);
    want!(h1 == 2);
    want!(classify(&d0, &d1, &[1, 0, 0, 0, 0, 0, 0, 0])?.name() == "LOCAL_CURVATURE");
    Ok(format!("X and Z share GLOBAL_H1_OBSTRUCTION; class readouts ({}, {}) vs ({}, {}); dim H1 = {h1}", rx.0, rx.1, rz.0, rz.1))
}

fn honest_ops() -> Res<String> {
    verify_step("ExactRepair", &st(&[1, 0])?, &st(&[0, 0])?, None, false)?;
    verify_step("Terminalize", &st(&[0, 0])?, &st(&[0, 0])?, None, false)?;
    let sv = State::new(survivor_segment()?, &[1], true)?;
    want!(sv.diagnose()?.class == Class::StabilizedSurvivor);
    verify_step("Terminalize", &sv, &sv, None, false)?;
    let licence = Witness { lift_licence: true, ..Witness::default() };
    verify_step("Lift", &sv, &State::new(op_segment()?, &[0, 0], true)?, Some(&licence), false)?;
    verify_step("Refusal", &st(&[0, 1])?, &st(&[0, 1])?, None, true)?;
    let mut t = Trace::new(st(&[1, 0])?);
    t.step("ExactRepair", Some(st(&[0, 0])?), None, false)?;
    t.step("Integration", None, None, false)?;
    t.step("Terminalize", None, None, false)?;
    want!(t.letters == ["ExactRepair", "Integration", "Terminalize"]);
    want!(t.control == Control::Terminalized);
    Ok("honest repair, terminalize (exact and survivor), licensed lift, refusal, trace E I T".into())
}

pub fn valid_cases() -> Vec<(String, Case)> {
    let mut cases: Vec<(String, Case)> = Vec::new();
    for (k, dims) in [(1, (3, 3)), (2, (6, 4)), (3, (10, 5)), (4, (15, 6)), (62, (2016, 64))] {
        cases.push((format!("tower:simplex_degree_{k}"), Box::new(move || tower(k, dims))));
    }
    let named: [(&str, fn() -> Res<String>); 7] = [
        ("tower:exhaustive_vs_elimination", exhaustive_matches_elimination),
        ("tower:large_dimension_branch", large_branch_sound),
        ("tower:three_classes", source_classes),
        ("trichotomy:triangle_loop_invalid", tri_all),
        ("trichotomy:syndrome_gauge_invariant", gauge_invariance),
        ("trichotomy:torus_terminal_vs_class", torus),
        ("ops:honest_controls", honest_ops),
    ];
    for (name, f) in named {
        cases.push((name.to_string(), Box::new(f)));
    }
    cases
}

fn step_case(op: &'static str, before: fn() -> Res<State>, after: fn() -> Res<State>, witness: Option<Witness>, refused: bool) -> Case {
    Box::new(move || verify_step(op, &before()?, &after()?, witness.as_ref(), refused).map(|_| String::new()))
}

fn other(r: &[i64]) -> Res<State> {
    State::new(other_segment()?, r, true)
}

/// (case name, expected refusal code, the action). The Python original also refused a float
/// and a bool matrix entry; integer-typed entries make those two inputs unrepresentable
/// here, so only the out-of-range entry (2) remains.
pub fn refusal_cases() -> Vec<(&'static str, &'static str, Case)> {
    let w = |receipt, lift_licence, loss_ledger| Some(Witness { receipt, lift_licence, loss_ledger });
    vec![
        ("refusal:lying_exact_repair", "ExactRepairLeftDefect", step_case("ExactRepair", || st(&[1, 0]), || st(&[1, 0]), None, false)),
        ("refusal:exact_repair_left_residual", "ExactRepairLeftResidual", step_case("ExactRepair", || st(&[1, 0]), || st(&[0, 1]), None, false)),
        ("refusal:repair_from_open_class", "ExactRepairFromNonExactClass", step_case("ExactRepair", || st(&[0, 1]), || st(&[0, 0]), None, false)),
        (
            "refusal:repair_from_survivor",
            "ExactRepairFromNonExactClass",
            step_case("ExactRepair", || State::new(survivor_segment()?, &[1], true), || State::new(survivor_segment()?, &[1], true), None, false),
        ),
        ("refusal:repair_changes_carrier", "FixedCarrierOpChangedCarrier", step_case("ExactRepair", || st(&[0, 1]), || other(&[0, 0]), None, false)),
        ("refusal:projection_repairs", "ResidualProjectionChangedMass", step_case("ResidualProjection", || st(&[0, 1]), || st(&[0, 0]), None, false)),
        ("refusal:integration_mutates", "InertOpMutatedState", step_case("Integration", || st(&[0, 1]), || st(&[0, 0]), None, false)),
        ("refusal:refused_step_mutates", "InertOpMutatedState", step_case("Lift", || st(&[0, 1]), || st(&[0, 0]), None, true)),
        ("refusal:terminalize_open_residual", "TerminalizedOpenResidual", step_case("Terminalize", || st(&[0, 1]), || st(&[0, 1]), None, false)),
        ("refusal:restructure_changes_nothing", "CarrierUnchangedUnderRestructure", step_case("Descent", || st(&[0, 1]), || st(&[0, 1]), None, false)),
        ("refusal:unlicensed_lift", "UnlicensedLift", step_case("Lift", || st(&[0, 1]), || other(&[0, 1]), w(false, false, false), false)),
        ("refusal:lift_without_trigger", "LiftWithoutTrigger", step_case("Lift", || st(&[0, 1]), || other(&[0, 1]), w(false, true, false), false)),
        (
            "refusal:blind_detector_terminalize",
            "BlindDetector",
            step_case("Terminalize", || State::new(op_segment()?, &[0, 0], false), || State::new(op_segment()?, &[0, 0], false), None, false),
        ),
        (
            "refusal:terminal_absorbing",
            "TerminalAbsorbing",
            Box::new(|| {
                let mut t = Trace::new(st(&[0, 0])?);
                t.step("Terminalize", None, None, false)?;
                t.step("Integration", None, None, false)?;
                Ok(String::new())
            }),
        ),
        (
            "refusal:trace_rejects_lie_state_kept",
            "ExactRepairLeftDefect",
            Box::new(|| {
                let mut t = Trace::new(st(&[1, 0])?);
                let r = t.step("ExactRepair", Some(st(&[1, 0])?), None, false);
                want!(t.letters.is_empty() && t.state.residual == [1, 0], "a rejected step changed the trace");
                r.map(|_| String::new())
            }),
        ),
        (
            "refusal:packet_detection_not_open",
            "DetectionIsNotOpen",
            Box::new(|| verify_packet(&simplex_boundary_segment(2)?, &[0; 4], &[0; 4]).map(|_| String::new())),
        ),
        (
            // e0 + (1,0,1,1) = (0,0,1,1) = previous({2,3}) is exact, but the repair costs 3 > phi = 1
            "refusal:packet_repair_not_minimal",
            "RepairIsNotMinimal",
            Box::new(|| verify_packet(&simplex_boundary_segment(2)?, &[1, 0, 0, 0], &[1, 0, 1, 1]).map(|_| String::new())),
        ),
        (
            "refusal:packet_repair_not_resolved",
            "RepairIsNotResolved",
            Box::new(|| verify_packet(&simplex_boundary_segment(2)?, &[1, 0, 0, 0], &[1, 1, 0, 0]).map(|_| String::new())),
        ),
        (
            "refusal:cochain_identity_violation",
            "CochainIdentityViolation",
            Box::new(|| Segment::new(1, BinaryMap::new(1, &rows(&[&[1]]), "map")?, BinaryMap::new(1, &rows(&[&[1]]), "map")?).map(|_| String::new())),
        ),
        ("refusal:degree_zero", "DegreeMustBePositive", Box::new(|| simplex_boundary_segment(0).map(|_| String::new()))),
        ("refusal:degree_above_62", "SimplexDegreeTooLarge", Box::new(|| simplex_boundary_segment(63).map(|_| String::new()))),
        ("refusal:exhaustive_search_too_large", "ExhaustiveSearchTooLarge", Box::new(|| phi(&BinaryMap::zero(21, 2), 0b11).map(|_| String::new()))),
        (
            "refusal:forged_gauge",
            "ForgedGauge",
            Box::new(|| verify_verdict(&tri_d0(), &tri_d1(), &[1, 0, 1], &Verdict::GaugeExact { lambda: vec![0, 1, 0] }).map(|_| String::new())),
        ),
        (
            "refusal:forged_separator_not_in_kernel",
            "ForgedSeparator",
            Box::new(|| verify_verdict(&tri_d0(), &loop_d1(), &[1, 1, 1], &Verdict::GlobalH1Obstruction { separator: vec![1, 1, 0] }).map(|_| String::new())),
        ),
        (
            "refusal:forged_separator_pairs_zero",
            "ForgedSeparator",
            Box::new(|| {
                let (d0, d1) = torus_build(2, 2);
                verify_verdict(&d0, &d1, &LOGICAL_X, &Verdict::GlobalH1Obstruction { separator: SEP_Z.to_vec() }).map(|_| String::new())
            }),
        ),
        (
            "refusal:curvature_reported_as_h1",
            "CurvatureNotReported",
            Box::new(|| verify_verdict(&tri_d0(), &tri_d1(), &[1, 0, 0], &Verdict::GlobalH1Obstruction { separator: vec![1, 1, 1] }).map(|_| String::new())),
        ),
        (
            "refusal:invalid_board_reported_exact",
            "BoardInvalidNotReported",
            Box::new(|| verify_verdict(&tri_d0(), &bad_d1(), &[1, 0, 1], &Verdict::GaugeExact { lambda: vec![1, 0, 0] }).map(|_| String::new())),
        ),
        (
            "refusal:forged_syndrome",
            "ForgedSyndrome",
            Box::new(|| verify_verdict(&tri_d0(), &tri_d1(), &[1, 0, 0], &Verdict::LocalCurvature { syndrome: vec![0] }).map(|_| String::new())),
        ),
        (
            "refusal:board_invalid_on_valid_board",
            "ForgedBoardInvalid",
            Box::new(|| verify_verdict(&tri_d0(), &tri_d1(), &[1, 0, 0], &Verdict::BoardInvalid { product: vec![vec![1]] }).map(|_| String::new())),
        ),
        (
            "refusal:context_exposure_lowers_obstruction",
            "ContextExposureLoweredObstruction",
            step_case("ContextExposure", || st(&[0, 1]), || other(&[0, 0]), None, false),
        ),
        ("refusal:descent_without_loss_ledger", "MissingLossLedger", step_case("Descent", || st(&[0, 1]), || other(&[0, 1]), w(false, false, false), false)),
        ("refusal:integration_without_receipt", "MissingReceipt", step_case("Integration", || st(&[0, 1]), || st(&[0, 1]), w(false, false, false), false)),
        (
            // (1,0): phi 1, gamma 0; (0,1): phi 1, gamma 1
            "refusal:projection_changes_closure",
            "ResidualProjectionChangedClosure",
            Box::new(|| {
                let seg = Segment::new(1, BinaryMap::zero(1, 2), BinaryMap::new(2, &rows(&[&[0, 1]]), "map")?)?;
                verify_step("ResidualProjection", &State::new(seg.clone(), &[1, 0], true)?, &State::new(seg, &[0, 1], true)?, None, false).map(|_| String::new())
            }),
        ),
        (
            "refusal:refusal_absorbing",
            "RefusalAbsorbing",
            Box::new(|| {
                let mut t = Trace::new(st(&[0, 1])?);
                t.step("Refusal", None, None, false)?;
                t.step("Integration", None, None, false)?;
                Ok(String::new())
            }),
        ),
        (
            "refusal:blind_detector_exact_repair",
            "BlindDetector",
            step_case("ExactRepair", || State::new(op_segment()?, &[1, 0], false), || State::new(op_segment()?, &[0, 0], false), None, false),
        ),
        ("refusal:entry_two", "EntryNotBinary", Box::new(|| BinaryMap::new(1, &rows(&[&[2]]), "map").map(|_| String::new()))),
    ]
}

pub fn run_cases() -> Vec<CaseRow> {
    let mut out = Vec::new();
    for (name, f) in valid_cases() {
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            Err(e) => (format!("valid control failed: {e}"), false),
        };
        out.push(CaseRow { case: name, expect_accept: true, code: None, ok, detail: J::Str(detail) });
    }
    for (name, code, f) in refusal_cases() {
        let (detail, ok) = match f() {
            Ok(_) => ("NOT refused".to_string(), false),
            Err(e @ TowerErr::Coded { .. }) => {
                let got = e.code().unwrap_or("");
                if got == code {
                    (format!("refused: {e}"), true)
                } else {
                    (format!("refused with {got}, expected {code}"), false)
                }
            }
            // a wrong failure type is not a refusal
            Err(e) => (format!("crashed instead of refusing: {e}"), false),
        };
        out.push(CaseRow { case: name.to_string(), expect_accept: false, code: Some(code.to_string()), ok, detail: J::Str(detail) });
    }
    out
}
