//! Theorem Slice 1: Full Compact Fourier-Dita 2-Torus & Positive-Radius Tubular Collar.
//!
//! A successful global replay certifies direct 4-MUB quartet exclusion
//! (`QuartetBipartiteCliqueExclusion`) over the entire
//! compact fundamental triangle `Omega_FT subset [-1/12, 0] x [0, 1/6]` of `F^T(2*pi*a, 2*pi*b)`
//! (and hence all of `T^2` via `W`-symmetry `Terms` in `DESIGN.md` Section 3.3) together with an
//! explicit positive-radius entrywise `L^inf` tubular collar `eps_cert > sqrt(2) * eps_target`.
//!
//! Zero floating-point operations (binary32/binary64) anywhere in this module.

use std::collections::{BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};

use crate::n6_cover::cover_tree::{
    verify_cover_tree, CertWitness, CoverError, CoverNode, CoverReceipt, ExactCoverTreeV1,
    ExactRat, RatBox, RatInterval, WitnessTag,
};
use crate::n6_cover::hadamard::{flat_vector_from_5_cycles, normalized_overlap_sq, rat_i64, ComplexMatrix6};
use crate::n6_cover::interval::{exp_2pi_i, ScaleR, ScaleZ, I256};

/// Precomputed 1D dyadic circle table depth (`2^10 = 1024` intervals at finest level).
const CIRCLE_TABLE_MAX_DEPTH: u8 = 10;

/// Global 3-column prefilter depth (`1/16` per axis, `16^5 = 1,048,576` boxes).
const T012_PREFILTER_DEPTH: u8 = 4;

/// Initial per-2D-tile 5D ray depth (`1/512` per axis).
const RAY_INIT_DEPTH: u8 = 9;

/// Maximum per-axis 5D depth during targeted conflict refinement (`1/1024` per axis).
const RAY_REFINED_PER_AXIS_DEPTH: u8 = 10;

/// Maximum total binary splits (`5 * 10 = 50`) during targeted refinement / verification.
const VERIFY_MAX_TOTAL_DEPTH: u16 = 50;

/// Maximum number of surviving 5D labels per 2D leaf before bisecting the 2D tile.
const MAX_LABELS_PER_LEAF: usize = 448;

/// Each former depth-eight box can have 32 depth-nine children in five dimensions.
/// Preserve the per-tile coverage budget and subdivide when the bound is reached.
const MAX_SURVIVING_RAY_BOXES: usize = 150_000 * 32;

/// Maximum 2D bisection depth (safety guard against non-termination).
const MAX_2D_DEPTH: usize = 20;

fn progress_enabled() -> bool {
    std::env::var_os("MUB_PROGRESS").is_some()
}

/// Maximum 2D tile width before attempting 5D quartet exclusion (1/192 cycle).
fn max_2d_width_for_clique() -> BigRational {
    rat_i64(1, 192)
}

/// Canonical full fundamental rectangle `[-1/12, 0] x [0, 1/6]` in cycles.
pub fn full_dita_domain_bounds() -> [(BigRational, BigRational); 2] {
    [
        (rat_i64(-1, 12), rat_i64(0, 1)),
        (rat_i64(0, 1), rat_i64(1, 6)),
    ]
}

/// Serialized `[-1/12, 0] x [0, 1/6]` domain intervals.
pub fn full_dita_domain() -> Vec<RatInterval> {
    let b = full_dita_domain_bounds();
    vec![
        RatInterval::from_big_rationals(&b[0].0, &b[0].1),
        RatInterval::from_big_rationals(&b[1].0, &b[1].1),
    ]
}

/// Default certified tubular collar radius `eps_cert = 3/2000 > sqrt(2)/1000`.
pub fn default_eps_cert() -> ExactRat {
    ExactRat::from_i64(3, 2000).expect("3/2000 canonical")
}

/// The previously published fallback radius is now the default.
pub fn fallback_eps_cert() -> ExactRat {
    default_eps_cert()
}

/// Wider certified collar radius `eps_cert = 1/500 > sqrt(2)/1000`.
pub fn wide_eps_cert() -> ExactRat {
    ExactRat::from_i64(1, 500).expect("1/500 canonical")
}

/// Default transported Cartesian box collar target `eps_target = 1/1000` on `T^2`.
pub fn default_eps_target() -> ExactRat {
    ExactRat::from_i64(1, 1000).expect("1/1000 canonical")
}

/// Verify `eps_cert > sqrt(2) * eps_target` (`eps_cert^2 > 2 * eps_target^2`) in exact `BigRational`.
pub fn check_collar_transport_terms(
    eps_cert: &ExactRat,
    eps_target: &ExactRat,
) -> Result<(), CoverError> {
    let ec = eps_cert.to_big_rational("eps_cert")?;
    let et = eps_target.to_big_rational("eps_target")?;
    if !ec.is_positive() {
        return Err(CoverError::NonPositiveMinMargin(ec.to_string()));
    }
    if !et.is_positive() {
        return Err(CoverError::NonPositiveMinMargin(et.to_string()));
    }
    let lhs = &ec * &ec;
    let rhs = BigRational::from_integer(BigInt::from(2u32)) * &et * &et;
    if lhs <= rhs {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: format!(
                "eps_cert ({ec}) does not strictly dominate sqrt(2) * eps_target ({et})"
            ),
        });
    }
    Ok(())
}

/// The search works with unit-modulus entries, whose real or imaginary
/// coordinates differ by at most two. Reject larger search radii before
/// converting to fixed point. A Diţă block product has components at most
/// two before padding and four after padding. A six-term overlap then has
/// components at most 48, safely inside the signed fixed-point kernels.
fn active_collar_interval(eps_cert: &ExactRat) -> Result<ScaleR, CoverError> {
    let eps = eps_cert.to_big_rational("eps_cert")?;
    if eps > rat_i64(2, 1) {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: "active search supports entrywise collar radii through 2".to_string(),
        });
    }
    ScaleR::from_rational(&eps).map_err(|detail| CoverError::InvalidWitness {
        tag: WitnessTag::QuartetBipartiteCliqueExclusion,
        detail,
    })
}

/// Summary statistics and custody digest for a verified Fourier-Dita 2-torus cover or slice.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DitaCoverSummary {
    pub eps_cert: ExactRat,
    pub eps_target_box: ExactRat,
    pub leaf_count: usize,
    pub triangle_exterior_count: usize,
    pub quartet_clique_count: usize,
    pub max_labels_per_leaf: usize,
    pub total_labels: usize,
    pub observed_min_margin: ExactRat,
    pub sha256_manifest: String,
    pub cover_receipt: CoverReceipt,
}

// ---------------------------------------------------------------------------
// Exact 5D Dyadic Box & Precomputed Circle / Column Product Tables
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct DyadicBox5 {
    depth: [u8; 5],
    idx: [u32; 5],
}

impl DyadicBox5 {
    #[inline]
    const fn root() -> Self {
        Self {
            depth: [0; 5],
            idx: [0; 5],
        }
    }

    #[inline]
    fn total_depth(&self) -> u16 {
        self.depth[0] as u16
            + self.depth[1] as u16
            + self.depth[2] as u16
            + self.depth[3] as u16
            + self.depth[4] as u16
    }

    #[inline]
    fn split_axis(&self) -> usize {
        let mut best = 0usize;
        let mut min_d = self.depth[0];
        for (k, &d) in self.depth.iter().enumerate().skip(1) {
            if d < min_d {
                min_d = d;
                best = k;
            }
        }
        best
    }

    #[inline]
    fn split(&self) -> (Self, Self) {
        let axis = self.split_axis();
        let mut left = *self;
        let mut right = *self;
        left.depth[axis] += 1;
        right.depth[axis] += 1;
        left.idx[axis] *= 2;
        right.idx[axis] = left.idx[axis] + 1;
        (left, right)
    }

    fn to_rat_bounds(self) -> [(BigRational, BigRational); 5] {
        std::array::from_fn(|k| {
            let den = BigInt::one() << (self.depth[k] as usize);
            let lo = BigRational::new(BigInt::from(self.idx[k]), den.clone());
            let hi = BigRational::new(BigInt::from(self.idx[k] + 1), den);
            (lo, hi)
        })
    }

    /// Midpoint `((2*i + 1) / 2^{d+1})` evaluated as a `ScaleZ` 6-vector (`v[0] = 1`).
    fn midpoint_flat_vector(&self) -> [ScaleZ; 6] {
        let mut phases = [ScaleR::ZERO; 5];
        for (k, phase) in phases.iter_mut().enumerate() {
            let num = (2 * self.idx[k] + 1) as i128;
            let den = 1i128 << (self.depth[k] + 1);
            *phase = ScaleR::from_ratio_i128(num, den).expect("dyadic midpoint fits ScaleR");
        }
        flat_vector_from_5_cycles(&phases)
    }
}

struct CircleTable {
    max_depth: u8,
    levels: Vec<Vec<ScaleZ>>,
}

impl CircleTable {
    fn build(max_depth: u8) -> Self {
        let mut levels = Vec::with_capacity((max_depth as usize) + 1);
        for d in 0..=max_depth {
            let count = 1usize << (d as usize);
            let den = count as i128;
            let mut row = Vec::with_capacity(count);
            for i in 0..count {
                let lo = ScaleR::from_ratio_i128(i as i128, den).expect("dyadic lo fits");
                let hi = ScaleR::from_ratio_i128((i + 1) as i128, den).expect("dyadic hi fits");
                let sr = ScaleR::from_raw(lo.lo, hi.hi);
                row.push(exp_2pi_i(sr));
            }
            levels.push(row);
        }
        Self { max_depth, levels }
    }

    #[inline]
    fn get(&self, d: u8, idx: u32) -> ScaleZ {
        if d <= self.max_depth {
            self.levels[d as usize][idx as usize]
        } else {
            let den = 1i128 << (d as usize);
            let lo = ScaleR::from_ratio_i128(idx as i128, den).expect("dyadic lo fits");
            let hi = ScaleR::from_ratio_i128((idx + 1) as i128, den).expect("dyadic hi fits");
            exp_2pi_i(ScaleR::from_raw(lo.lo, hi.hi))
        }
    }
}

/// Precomputed `H[k][col].conj() * circle_table[d][i]` for 3 consecutive columns (`start_col..start_col+3`).
struct Col3ProdTable<'a> {
    circle: &'a CircleTable,
    h_conj: [[ScaleZ; 6]; 3],
    /// `levels[d]` is flat `[col_local * 5 * 2^d + (k-1) * 2^d + i]`, lazily populated.
    levels: Vec<Option<Vec<ScaleZ>>>,
}

impl<'a> Col3ProdTable<'a> {
    fn new(circle: &'a CircleTable, mat: &ComplexMatrix6, start_col: usize) -> Self {
        let h_conj = std::array::from_fn(|c_loc| {
            let c = start_col + c_loc;
            std::array::from_fn(|row| mat.entries[row][c].conj())
        });
        let levels = vec![None; (circle.max_depth as usize) + 1];
        Self {
            circle,
            h_conj,
            levels,
        }
    }

    fn ensure_depth(&mut self, d: u8) {
        let d_usize = d as usize;
        if d <= self.circle.max_depth && self.levels[d_usize].is_none() {
            let width = 1usize << d_usize;
            let mut buf = Vec::with_capacity(3 * 5 * width);
            let c_row = &self.circle.levels[d_usize];
            for h_col in &self.h_conj {
                for &hc in &h_col[1..6] {
                    for &v in c_row {
                        buf.push(hc * v);
                    }
                }
            }
            self.levels[d_usize] = Some(buf);
        }
    }

    #[inline]
    fn prod_term(&self, d: u8, c_loc: usize, k_row: usize, idx: u32) -> ScaleZ {
        debug_assert!((1..6).contains(&k_row));
        if d <= self.circle.max_depth {
            if let Some(ref buf) = self.levels[d as usize] {
                let width = 1usize << (d as usize);
                let offset = (c_loc * 5 + (k_row - 1)) * width + (idx as usize);
                return buf[offset];
            }
        }
        self.h_conj[c_loc][k_row] * self.circle.get(d, idx)
    }

    #[inline]
    fn unnormalized_overlap_z(&self, bx: &DyadicBox5, c_loc: usize) -> ScaleZ {
        let mut acc = self.h_conj[c_loc][0];
        for k in 0..5 {
            acc = acc + self.prod_term(bx.depth[k], c_loc, k + 1, bx.idx[k]);
        }
        acc
    }
}

// ---------------------------------------------------------------------------
// Outward-Rounded 64/128-Bit Fast Fixed-Point Interval Kernel (`S = 2^30`)
// ---------------------------------------------------------------------------

const FAST_SHIFT: u32 = 30;
const FAST_SCALE_I64: i64 = 1i64 << FAST_SHIFT;
const FAST_SCALE_SQ_I128: i128 = 1i128 << (2 * FAST_SHIFT);

#[derive(Clone, Copy, Debug, Default)]
struct FastR {
    lo: i64,
    hi: i64,
}

#[derive(Clone, Copy, Debug, Default)]
struct FastZ {
    re: FastR,
    im: FastR,
}

fn scale_ten_55_bigint() -> &'static BigInt {
    static S55: std::sync::OnceLock<BigInt> = std::sync::OnceLock::new();
    S55.get_or_init(|| ScaleR::ONE.lo.to_bigint())
}

fn scale_r_to_fast_r(x: ScaleR) -> FastR {
    let s55 = scale_ten_55_bigint();
    let num_lo = x.lo.to_bigint() << (FAST_SHIFT as usize);
    let num_hi = x.hi.to_bigint() << (FAST_SHIFT as usize);
    let (ql, rl) = num_integer::Integer::div_rem(&num_lo, s55);
    let lo_bi = if rl.is_negative() {
        ql - BigInt::one()
    } else {
        ql
    };
    let (qh, rh) = num_integer::Integer::div_rem(&num_hi, s55);
    let hi_bi = if rh.is_positive() {
        qh + BigInt::one()
    } else {
        qh
    };
    FastR {
        lo: i64::try_from(lo_bi).expect("FastR lo fits i64"),
        hi: i64::try_from(hi_bi).expect("FastR hi fits i64"),
    }
}

fn scale_z_to_fast_z(z: ScaleZ) -> FastZ {
    FastZ {
        re: scale_r_to_fast_r(z.re),
        im: scale_r_to_fast_r(z.im),
    }
}

impl FastR {
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo + rhs.lo,
            hi: self.hi + rhs.hi,
        }
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Self {
            lo: self.lo - rhs.hi,
            hi: self.hi - rhs.lo,
        }
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let p0 = (self.lo as i128) * (rhs.lo as i128);
        let p1 = (self.lo as i128) * (rhs.hi as i128);
        let p2 = (self.hi as i128) * (rhs.lo as i128);
        let p3 = (self.hi as i128) * (rhs.hi as i128);
        let min_p = p0.min(p1).min(p2).min(p3);
        let max_p = p0.max(p1).max(p2).max(p3);
        let mask = (1i128 << FAST_SHIFT) - 1;
        Self {
            lo: (min_p >> FAST_SHIFT) as i64,
            hi: ((max_p + mask) >> FAST_SHIFT) as i64,
        }
    }

    #[inline]
    fn max_abs(self) -> i64 {
        self.lo.abs().max(self.hi.abs())
    }

    #[inline]
    fn sq_i128(self) -> (i128, i128) {
        let l = self.lo as i128;
        let h = self.hi as i128;
        if l >= 0 {
            (l * l, h * h)
        } else if h <= 0 {
            (h * h, l * l)
        } else {
            let m = (-l).max(h);
            (0, m * m)
        }
    }
}

impl FastZ {
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self {
            re: self.re.add(rhs.re),
            im: self.im.add(rhs.im),
        }
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re.mul(rhs.re).sub(self.im.mul(rhs.im)),
            im: self.re.mul(rhs.im).add(self.im.mul(rhs.re)),
        }
    }

    #[inline]
    fn norm_sq_i128(self) -> (i128, i128) {
        let (rl, rh) = self.re.sq_i128();
        let (il, ih) = self.im.sq_i128();
        (rl + il, rh + ih)
    }
}

struct FastCircleTable {
    max_depth: u8,
    levels: Vec<Vec<FastZ>>,
}

impl FastCircleTable {
    fn from_circle(circle: &CircleTable) -> Self {
        let levels = circle
            .levels
            .iter()
            .map(|row| row.iter().map(|&z| scale_z_to_fast_z(z)).collect())
            .collect();
        Self {
            max_depth: circle.max_depth,
            levels,
        }
    }

    #[inline]
    fn get(&self, d: u8, idx: u32) -> FastZ {
        if d <= self.max_depth {
            self.levels[d as usize][idx as usize]
        } else {
            let den = 1i128 << (d as usize);
            let lo = ScaleR::from_ratio_i128(idx as i128, den).expect("dyadic lo fits");
            let hi = ScaleR::from_ratio_i128((idx + 1) as i128, den).expect("dyadic hi fits");
            scale_z_to_fast_z(exp_2pi_i(ScaleR::from_raw(lo.lo, hi.hi)))
        }
    }
}

struct FastCol3ProdTable<'a> {
    circle: &'a FastCircleTable,
    h_conj: [[FastZ; 6]; 3],
    levels: Vec<Option<Vec<FastZ>>>,
}

impl<'a> FastCol3ProdTable<'a> {
    fn new(circle: &'a FastCircleTable, mat: &ComplexMatrix6, start_col: usize) -> Self {
        let h_conj = std::array::from_fn(|c_loc| {
            let c = start_col + c_loc;
            std::array::from_fn(|row| scale_z_to_fast_z(mat.entries[row][c].conj()))
        });
        let levels = vec![None; (circle.max_depth as usize) + 1];
        Self {
            circle,
            h_conj,
            levels,
        }
    }

    fn ensure_depth(&mut self, d: u8) {
        let d_usize = d as usize;
        if d <= self.circle.max_depth && self.levels[d_usize].is_none() {
            let width = 1usize << d_usize;
            let mut buf = Vec::with_capacity(3 * 5 * width);
            let c_row = &self.circle.levels[d_usize];
            for h_col in &self.h_conj {
                for &hc in &h_col[1..6] {
                    for &v in c_row {
                        buf.push(hc.mul(v));
                    }
                }
            }
            self.levels[d_usize] = Some(buf);
        }
    }

    #[inline]
    fn prod_term(&self, d: u8, c_loc: usize, k_row: usize, idx: u32) -> FastZ {
        if d <= self.circle.max_depth {
            if let Some(ref buf) = self.levels[d as usize] {
                let width = 1usize << (d as usize);
                let offset = (c_loc * 5 + (k_row - 1)) * width + (idx as usize);
                return buf[offset];
            }
        }
        self.h_conj[c_loc][k_row].mul(self.circle.get(d, idx))
    }

    #[inline]
    fn overlap_z(&self, bx: &DyadicBox5, c_loc: usize) -> FastZ {
        let mut acc = self.h_conj[c_loc][0];
        for k in 0..5 {
            acc = acc.add(self.prod_term(bx.depth[k], c_loc, k + 1, bx.idx[k]));
        }
        acc
    }
}

// ---------------------------------------------------------------------------
// Global T012 Pre-Filter over [0, 1]^5
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct GlobalT012 {
    candidates: Vec<DyadicBox5>,
    pruned_count: usize,
    min_norm_margin: ScaleR,
}

#[inline]
fn unnorm_dist_i256(nsq: ScaleR, six: ScaleR) -> Option<I256> {
    if nsq.hi < six.lo {
        Some(six.lo.sub_val(nsq.hi))
    } else if nsq.lo > six.hi {
        Some(nsq.lo.sub_val(six.hi))
    } else {
        None
    }
}

/// Convert an unnormalized distance `|nsq - 6|` into a lower bound on `|nsq/36 - 1/6|`.
fn norm_margin_from_unnorm_dist(dist: I256) -> Option<ScaleR> {
    let thirty_six = ScaleR::from_int(36);
    // |nsq / 36 - 1/6| = |nsq - 6| / 36; since 1/6 has tiny ScaleR rounding (< 10^-55),
    // subtracting 2 ulps guarantees strict lower bound on |nsq/36 - 1/6|.
    let d_sr = ScaleR::from_raw(dist, dist);
    let q = d_sr.checked_div(thirty_six).ok()?;
    let two_ulp = ScaleR::from_raw(I256::from_i128(2), I256::from_i128(2));
    let safe = q - two_ulp;
    if safe.strictly_positive() {
        Some(ScaleR::from_raw(safe.lo, safe.lo))
    } else {
        None
    }
}

fn build_global_t012(circle: &CircleTable, eps_sr: ScaleR) -> Result<GlobalT012, CoverError> {
    let mat0 = ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, eps_sr)
        .map_err(|e| CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: e,
        })?;
    let mut prod012 = Col3ProdTable::new(circle, &mat0, 0);
    for d in 0..=T012_PREFILTER_DEPTH {
        prod012.ensure_depth(d);
    }

    let six = ScaleR::from_int(6);
    let target_total_depth: u16 = 5 * (T012_PREFILTER_DEPTH as u16);

    // Split top 1024 boxes `(2,2,2,2,2)` (depth 10) sequentially, then run in parallel across `rayon`.
    let mut seeds = vec![DyadicBox5::root()];
    for _ in 0..10 {
        let mut next = Vec::with_capacity(seeds.len() * 2);
        for bx in seeds {
            let (l, r) = bx.split();
            next.push(l);
            next.push(r);
        }
        seeds = next;
    }

    type SeedBatch = Result<(Vec<DyadicBox5>, usize, Option<I256>), CoverError>;
    let seed_results: Vec<SeedBatch> = seeds
        .into_par_iter()
        .map(|seed| {
            let mut stack = vec![seed];
            let mut cands = Vec::new();
            let mut pruned = 0usize;
            let mut min_dist: Option<I256> = None;
            let linf_b = ScaleR::from_ratio_i128(17, 10).expect("1.7 fits").lo.mag;
            let linf_dist = ScaleR::from_ratio_i128(11, 50).expect("0.22 fits").lo;

            while let Some(bx) = stack.pop() {
                let td = bx.total_depth();
                let should_test = matches!(td, 15 | 18 | 20);
                let mut excluded = false;
                if should_test {
                    for c_loc in 0..3 {
                        let z = prod012.unnormalized_overlap_z(&bx, c_loc);
                        if z.re.max_abs() <= linf_b && z.im.max_abs() <= linf_b {
                            min_dist = Some(match min_dist {
                                Some(cur) if linf_dist < cur => linf_dist,
                                Some(cur) => cur,
                                None => linf_dist,
                            });
                            excluded = true;
                            break;
                        }
                        let nsq = z.norm_sq();
                        if let Some(d_unnorm) = unnorm_dist_i256(nsq, six) {
                            if d_unnorm > I256::from_i128(100) {
                                min_dist = Some(match min_dist {
                                    Some(cur) if d_unnorm < cur => d_unnorm,
                                    Some(cur) => cur,
                                    None => d_unnorm,
                                });
                                excluded = true;
                                break;
                            }
                        }
                    }
                }
                if excluded {
                    pruned += 1;
                    continue;
                }
                if td < target_total_depth {
                    let (l, r) = bx.split();
                    stack.push(r);
                    stack.push(l);
                } else {
                    cands.push(bx);
                }
            }
            Ok((cands, pruned, min_dist))
        })
        .collect();

    let mut all_cands = Vec::new();
    let mut total_pruned = 0usize;
    let mut global_min_dist: Option<I256> = None;
    for res in seed_results {
        let (cands, pruned, min_d) = res?;
        all_cands.extend(cands);
        total_pruned += pruned;
        if let Some(m) = min_d {
            global_min_dist = Some(match global_min_dist {
                Some(cur) if m < cur => m,
                Some(cur) => cur,
                None => m,
            });
        }
    }

    let min_dist = global_min_dist.ok_or_else(|| CoverError::InvalidWitness {
        tag: WitnessTag::QuartetBipartiteCliqueExclusion,
        detail: "T012 prefilter unexpectedly pruned zero boxes".to_string(),
    })?;
    let min_norm_margin =
        norm_margin_from_unnorm_dist(min_dist).ok_or_else(|| CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: "T012 min margin underflowed".to_string(),
        })?;

    Ok(GlobalT012 {
        candidates: all_cands,
        pruned_count: total_pruned,
        min_norm_margin,
    })
}

// ---------------------------------------------------------------------------
// Margin Flooring & Rational Helpers
// ---------------------------------------------------------------------------

/// Floor a positive `BigRational` `raw` to a compact canonical positive rational `<= raw`
/// (preferring small powers of 2 so Lean 4 `decide` stays fast).
fn floor_compact_positive_margin(raw: &BigRational) -> Result<BigRational, CoverError> {
    if !raw.is_positive() {
        return Err(CoverError::NonPositiveLeafMargin {
            margin: raw.to_string(),
        });
    }
    for shift in [10u32, 12, 14, 16, 18, 20, 22, 24, 28, 32, 40, 52] {
        let den = BigInt::one() << (shift as usize);
        let prod = raw * BigRational::from_integer(den.clone());
        let mut k = prod.floor().to_integer();
        // Ensure strictly <= raw; if exact equality and k >= 5, nudge down by 1 for ScaleR slack.
        if k >= BigInt::from(4u32) {
            let cand = BigRational::new(k.clone(), den.clone());
            if &cand == raw && k > BigInt::from(4u32) {
                k -= BigInt::one();
                return Ok(BigRational::new(k, den));
            }
            return Ok(cand);
        }
    }
    // Fallback for extraordinarily tiny positive margins: half of raw.
    Ok(raw / BigRational::from_integer(BigInt::from(2u32)))
}

fn check_triangle_exterior_margin(
    a0: &BigRational,
    a1: &BigRational,
    b0: &BigRational,
    b1: &BigRational,
) -> Option<(BigRational, &'static str)> {
    let sixth = rat_i64(1, 6);
    let m1 = -(a1 + b1);
    let m2 = (b0 - a1) - &sixth;
    let m3 = a0.clone();

    let mut best: Option<(BigRational, &'static str)> = None;
    for (m, desc) in [(m1, "a1 + b1 < 0"), (m2, "b0 - a1 > 1/6"), (m3, "a0 > 0")] {
        if m.is_positive() {
            match best {
                Some((ref cur, _)) if m <= *cur => {}
                _ => best = Some((m, desc)),
            }
        }
    }
    best
}

// ---------------------------------------------------------------------------
// Per-Tile 5D Filter, Clustering & Targeted Bipartite 6-Clique Refinement
// ---------------------------------------------------------------------------

struct TileShared<'a> {
    fast_circle: &'a FastCircleTable,
    fast_prod012: &'a FastCol3ProdTable<'a>,
    t012: &'a GlobalT012,
    eps_sr: ScaleR,
    show_progress: bool,
    certified_tiles: AtomicUsize,
    exterior_tiles: AtomicUsize,
}

fn exclude_box_fast64(
    bx: &DyadicBox5,
    prod345: &FastCol3ProdTable<'_>,
    prod012: Option<&FastCol3ProdTable<'_>>,
) -> Option<i128> {
    let six_sq = 6i128 * FAST_SCALE_SQ_I128;
    // L^inf bound: (1.7 * 2^30)^2 * 2 = 5.78 * 2^60 < 6 * 2^60
    let linf_b: i64 = (17 * FAST_SCALE_I64) / 10;
    let linf_dist: i128 = six_sq - 2 * (linf_b as i128) * (linf_b as i128);
    // Require at least 2^30 ulp margin (~10^-9) so dividing by 36 is cleanly > 0
    let min_dist: i128 = 1i128 << (FAST_SHIFT as usize);

    for c_loc in 0..3 {
        let z = prod345.overlap_z(bx, c_loc);
        if z.re.max_abs() <= linf_b && z.im.max_abs() <= linf_b {
            return Some(linf_dist);
        }
        let (nl, nh) = z.norm_sq_i128();
        if nh < six_sq {
            let d = six_sq - nh;
            if d > min_dist {
                return Some(d);
            }
        } else if nl > six_sq {
            let d = nl - six_sq;
            if d > min_dist {
                return Some(d);
            }
        }
    }
    if let Some(p012) = prod012 {
        for c_loc in 0..3 {
            let z = p012.overlap_z(bx, c_loc);
            if z.re.max_abs() <= linf_b && z.im.max_abs() <= linf_b {
                return Some(linf_dist);
            }
            let (nl, nh) = z.norm_sq_i128();
            if nh < six_sq {
                let d = six_sq - nh;
                if d > min_dist {
                    return Some(d);
                }
            } else if nl > six_sq {
                let d = nl - six_sq;
                if d > min_dist {
                    return Some(d);
                }
            }
        }
    }
    None
}

/// Common integer grid `3 * 2^14 = 49,152` representing `1.0` cycle cleanly for widths
/// `1/16 = 3072`, `1/24 = 2048`, `1/32 = 1536`, `1/48 = 1024`, `1/64 = 768`, `1/128 = 384`.
const CLUSTER_GRID_SCALE: u32 = 49_152;
const CLUSTER_MAX_DYADIC_DEPTH: u8 = 14;

#[derive(Clone)]
struct RayCluster {
    boxes: Vec<DyadicBox5>,
    int_lo: [u32; 5],
    int_hi: [u32; 5],
    bounds: [(BigRational, BigRational); 5],
    vec6: [ScaleZ; 6],
    self_margin: ScaleR,
}

#[inline]
fn box_to_int_bounds(bx: &DyadicBox5) -> ([u32; 5], [u32; 5]) {
    let mut lo = [0u32; 5];
    let mut hi = [0u32; 5];
    for k in 0..5 {
        let unit = CLUSTER_GRID_SCALE >> bx.depth[k];
        lo[k] = bx.idx[k] * unit;
        hi[k] = (bx.idx[k] + 1) * unit;
    }
    (lo, hi)
}

fn int_bounds_to_rat(lo: [u32; 5], hi: [u32; 5]) -> [(BigRational, BigRational); 5] {
    let den = BigInt::from(CLUSTER_GRID_SCALE);
    std::array::from_fn(|k| {
        (
            BigRational::new(BigInt::from(lo[k]), den.clone()),
            BigRational::new(BigInt::from(hi[k]), den.clone()),
        )
    })
}

/// Evaluate self-exclusion of a 5D box: returns `Some((vec6, margin_above_sixth))` if
/// `0, 1/6 not in |<L, L>|^2 / 36` and `ov.lo > 1/5` (clean self-exclusion margin).
fn evaluate_cluster_self_exclusion(
    bounds: &[(BigRational, BigRational); 5],
) -> Option<([ScaleZ; 6], ScaleR)> {
    let mut phases = [ScaleR::ZERO; 5];
    for k in 0..5 {
        phases[k] = ScaleR::from_rational_pair(&bounds[k].0, &bounds[k].1).ok()?;
    }
    let vec6 = flat_vector_from_5_cycles(&phases);
    let ov = normalized_overlap_sq(&vec6, &vec6);
    let fifth = ScaleR::from_ratio_i128(1, 5).expect("1/5 fits");
    if ov.lo <= fifth.hi {
        return None;
    }
    let sixth = ScaleR::from_ratio_i128(1, 6).expect("1/6 fits");
    let diff = ov - sixth;
    if !diff.strictly_positive() {
        return None;
    }
    Some((vec6, ScaleR::from_raw(diff.lo, diff.lo)))
}

fn cluster_surviving_boxes_width(
    boxes: Vec<DyadicBox5>,
    cell_width: u32,
) -> Result<Vec<RayCluster>, CoverError> {
    let bucket_div = (cell_width / 2).max(1);
    let mut buckets: HashMap<[u32; 5], usize> = HashMap::new();
    let mut bucket_boxes: Vec<(Vec<DyadicBox5>, [u32; 5], [u32; 5])> = Vec::new();
    let mut fallback_boxes: Vec<DyadicBox5> = Vec::new();

    for bx in boxes {
        if bx.depth.iter().any(|&d| d > CLUSTER_MAX_DYADIC_DEPTH) {
            fallback_boxes.push(bx);
            continue;
        }
        let (blo, bhi) = box_to_int_bounds(&bx);
        if (0..5).any(|k| bhi[k] - blo[k] > cell_width) {
            fallback_boxes.push(bx);
            continue;
        }
        let key = [
            blo[0] / bucket_div,
            blo[1] / bucket_div,
            blo[2] / bucket_div,
            blo[3] / bucket_div,
            blo[4] / bucket_div,
        ];
        if let Some(&idx) = buckets.get(&key) {
            let entry = &mut bucket_boxes[idx];
            let mut fits = true;
            for k in 0..5 {
                let nlo = entry.1[k].min(blo[k]);
                let nhi = entry.2[k].max(bhi[k]);
                if nhi - nlo > cell_width {
                    fits = false;
                    break;
                }
            }
            if fits {
                for k in 0..5 {
                    entry.1[k] = entry.1[k].min(blo[k]);
                    entry.2[k] = entry.2[k].max(bhi[k]);
                }
                entry.0.push(bx);
            } else {
                fallback_boxes.push(bx);
            }
        } else {
            let idx = bucket_boxes.len();
            buckets.insert(key, idx);
            bucket_boxes.push((vec![bx], blo, bhi));
        }
    }

    let mut clusters: Vec<RayCluster> =
        Vec::with_capacity(bucket_boxes.len() + fallback_boxes.len());
    for (bxs, ilo, ihi) in bucket_boxes {
        let bounds = int_bounds_to_rat(ilo, ihi);
        if let Some((vec6, self_m)) = evaluate_cluster_self_exclusion(&bounds) {
            clusters.push(RayCluster {
                boxes: bxs,
                int_lo: ilo,
                int_hi: ihi,
                bounds,
                vec6,
                self_margin: self_m,
            });
        } else {
            for bx in bxs {
                fallback_boxes.push(bx);
            }
        }
    }

    for bx in fallback_boxes {
        let (slo, shi) = box_to_int_bounds(&bx);
        let sb = bx.to_rat_bounds();
        let (vec6, self_m) =
            evaluate_cluster_self_exclusion(&sb).ok_or_else(|| CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                detail: "single micro-box failed self-exclusion".to_string(),
            })?;
        clusters.push(RayCluster {
            boxes: vec![bx],
            int_lo: slo,
            int_hi: shi,
            bounds: sb,
            vec6,
            self_margin: self_m,
        });
    }

    // Multi-pass fast greedy merge across nearby clusters using integer bounding boxes + axis-0 sort
    loop {
        clusters.sort_by_key(|c| c.int_lo);
        let mut alive = vec![true; clusters.len()];
        let mut any_merged = false;
        for i in 0..clusters.len() {
            if !alive[i] {
                continue;
            }
            for j in (i + 1)..clusters.len() {
                if !alive[j] {
                    continue;
                }
                if clusters[j].int_lo[0] >= clusters[i].int_lo[0].saturating_add(cell_width) {
                    break;
                }
                let mut mlo = [0u32; 5];
                let mut mhi = [0u32; 5];
                let mut ok = true;
                for k in 0..5 {
                    mlo[k] = clusters[i].int_lo[k].min(clusters[j].int_lo[k]);
                    mhi[k] = clusters[i].int_hi[k].max(clusters[j].int_hi[k]);
                    if mhi[k] - mlo[k] > cell_width {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let hull = int_bounds_to_rat(mlo, mhi);
                if let Some((vec6, self_m)) = evaluate_cluster_self_exclusion(&hull) {
                    let mut moved = std::mem::take(&mut clusters[j].boxes);
                    clusters[i].boxes.append(&mut moved);
                    clusters[i].int_lo = mlo;
                    clusters[i].int_hi = mhi;
                    clusters[i].bounds = hull;
                    clusters[i].vec6 = vec6;
                    clusters[i].self_margin = self_m;
                    alive[j] = false;
                    any_merged = true;
                }
            }
        }
        clusters = clusters
            .into_iter()
            .zip(alive)
            .filter_map(|(c, is_alive)| if is_alive { Some(c) } else { None })
            .collect();
        if !any_merged {
            break;
        }
    }

    Ok(clusters)
}

/// Find one pair containing each still-unaccounted-for vertex. Either side of
/// a disjoint pair can be chosen first. This recovers the entire set of labels
/// to refine without materializing the potentially enormous list of six-cliques.
/// If the search budget is exhausted, refine the entire eligible set. Only an
/// exhaustive negative search may certify a tile.
fn find_bipartite_6_clique_conflicts(
    m: usize,
    ortho: &[Vec<bool>],
    unbiased: &[Vec<bool>],
) -> Option<BTreeSet<usize>> {
    let eligible: Vec<_> = (0..m)
        .filter(|&u| {
            ortho[u].iter().filter(|&&v| v).count() >= 5
                && unbiased[u].iter().filter(|&&v| v).count() >= 6
        })
        .collect();
    if eligible.len() < 12 {
        return None;
    }
    // A found pair accounts for all twelve of its labels at once.
    let mut conflicts = BTreeSet::new();
    let mut budget = 100_000usize;
    for &seed in &eligible {
        if conflicts.contains(&seed) {
            continue;
        }
        let left: Vec<_> = eligible
            .iter()
            .copied()
            .filter(|&v| ortho[seed][v])
            .collect();
        let partners: Vec<_> = eligible
            .iter()
            .copied()
            .filter(|&v| unbiased[seed][v])
            .collect();
        let mut chosen = vec![seed];
        match complete_clique_pair(&left, &partners, &mut chosen, ortho, unbiased, &mut budget) {
            Ok(Some(pair)) => conflicts.extend(pair),
            Ok(None) => {}
            Err(()) => return Some(eligible.into_iter().collect()),
        }
    }
    (!conflicts.is_empty()).then_some(conflicts)
}

fn complete_clique_pair(
    candidates: &[usize],
    partners: &[usize],
    chosen: &mut Vec<usize>,
    ortho: &[Vec<bool>],
    unbiased: &[Vec<bool>],
    budget: &mut usize,
) -> Result<Option<Vec<usize>>, ()> {
    *budget = budget.checked_sub(1).ok_or(())?;
    if chosen.len() == 12 {
        return Ok(Some(chosen.clone()));
    }
    let first_side = chosen.len() < 6;
    let needed = (if first_side { 6 } else { 12 }) - chosen.len();
    if candidates.len() < needed || (first_side && partners.len() < 6) {
        return Ok(None);
    }
    for (i, &u) in candidates
        .iter()
        .enumerate()
        .take(candidates.len() - needed + 1)
    {
        let cross: Vec<_> = partners
            .iter()
            .copied()
            .filter(|&v| unbiased[u][v])
            .collect();
        if first_side && cross.len() < 6 {
            continue;
        }
        let next: Vec<_> = candidates[i + 1..]
            .iter()
            .copied()
            .filter(|&v| ortho[u][v])
            .collect();
        chosen.push(u);
        let found = if chosen.len() == 6 {
            complete_clique_pair(&cross, &[], chosen, ortho, unbiased, budget)
        } else {
            complete_clique_pair(&next, &cross, chosen, ortho, unbiased, budget)
        };
        chosen.pop();
        if let Some(pair) = found? {
            return Ok(Some(pair));
        }
    }
    Ok(None)
}

type LabelGraphs = (
    Vec<Vec<bool>>,
    Vec<Vec<bool>>,
    Vec<(usize, usize)>,
    Vec<(usize, usize)>,
);

/// Build `ortho_edges`, `unbiased_edges`, and adjacency matrices using exact parity with
/// `cover_tree::verify_bipartite_6_clique_exclusion`.
fn build_label_graphs(clusters: &[RayCluster]) -> LabelGraphs {
    let m = clusters.len();
    let sixth = rat_i64(1, 6);
    let mut ortho_adj = vec![vec![false; m]; m];
    let mut unb_adj = vec![vec![false; m]; m];
    let mut ortho_edges = Vec::new();
    let mut unbiased_edges = Vec::new();

    for i in 0..m {
        for j in (i + 1)..m {
            let ov = normalized_overlap_sq(&clusters[i].vec6, &clusters[j].vec6);
            if ov.contains_zero() {
                ortho_adj[i][j] = true;
                ortho_adj[j][i] = true;
                ortho_edges.push((i, j));
            }
            if ov.contains_rational(&sixth) {
                unb_adj[i][j] = true;
                unb_adj[j][i] = true;
                unbiased_edges.push((i, j));
            }
        }
    }
    (ortho_adj, unb_adj, ortho_edges, unbiased_edges)
}

#[derive(Clone)]
struct ActiveTileAttempt {
    labels: Vec<RatBox>,
    ortho_edges: Vec<(usize, usize)>,
    unbiased_edges: Vec<(usize, usize)>,
    ray_cover_leaf_count: usize,
    leaf_margin: BigRational,
}

fn finalize_clusters_attempt(
    shared: &TileShared<'_>,
    clusters: &[RayCluster],
    ortho_edges: Vec<(usize, usize)>,
    unbiased_edges: Vec<(usize, usize)>,
    pruned_count: usize,
    min_fast_dist: Option<i128>,
) -> Result<ActiveTileAttempt, CoverError> {
    let mut raw_min = shared.t012.min_norm_margin.lo_rational();
    if let Some(d_fast) = min_fast_dist {
        let d_rat = BigRational::new(
            BigInt::from(d_fast),
            BigInt::from(36u32) << ((2 * FAST_SHIFT) as usize),
        );
        if d_rat < raw_min {
            raw_min = d_rat;
        }
    }
    for cl in clusters {
        let sm = cl.self_margin.lo_rational();
        if sm < raw_min {
            raw_min = sm;
        }
    }
    let compact_m = floor_compact_positive_margin(&raw_min)?;
    let mut labels = Vec::with_capacity(clusters.len());
    let mut total_surviving_boxes = 0usize;
    for cl in clusters {
        total_surviving_boxes += cl.boxes.len();
        labels.push(RatBox::from_big_bounds(&cl.bounds)?);
    }
    Ok(ActiveTileAttempt {
        labels,
        ortho_edges,
        unbiased_edges,
        ray_cover_leaf_count: pruned_count + total_surviving_boxes,
        leaf_margin: compact_m,
    })
}

fn try_targeted_conflict_refinement(
    shared: &TileShared<'_>,
    prod345: &FastCol3ProdTable<'_>,
    clusters: &[RayCluster],
    conflicts: &BTreeSet<usize>,
    sub_width: u32,
    mut pruned_count: usize,
    mut min_fast_dist: Option<i128>,
) -> Result<Option<ActiveTileAttempt>, CoverError> {
    if conflicts.is_empty() || conflicts.len() >= clusters.len() {
        return Ok(None);
    }
    let mut conflict_boxes = Vec::new();
    let mut kept_clusters = Vec::with_capacity(clusters.len() - conflicts.len());
    for (idx, cl) in clusters.iter().enumerate() {
        if conflicts.contains(&idx) {
            conflict_boxes.extend_from_slice(&cl.boxes);
        } else {
            kept_clusters.push(cl.clone());
        }
    }

    let mut refined_survivors = Vec::with_capacity(conflict_boxes.len() * 4);
    let mut stack = Vec::with_capacity(64);
    for bx_init in conflict_boxes {
        let target_td = (bx_init.total_depth() + 5).min(VERIFY_MAX_TOTAL_DEPTH);
        stack.push(bx_init);
        while let Some(bx) = stack.pop() {
            let td = bx.total_depth();
            if matches!(td, 43 | 45 | 48 | 50) {
                if let Some(d_fast) =
                    exclude_box_fast64(&bx, prod345, Some(shared.fast_prod012))
                {
                    min_fast_dist = Some(match min_fast_dist {
                        Some(cur) if d_fast < cur => d_fast,
                        Some(cur) => cur,
                        None => d_fast,
                    });
                    pruned_count += 1;
                    continue;
                }
            }
            if td < target_td {
                let (l, r) = bx.split();
                stack.push(r);
                stack.push(l);
            } else {
                if refined_survivors.len() == MAX_SURVIVING_RAY_BOXES {
                    return Ok(None);
                }
                refined_survivors.push(bx);
            }
        }
    }

    let sub_clusters = cluster_surviving_boxes_width(refined_survivors, sub_width)?;
    kept_clusters.extend(sub_clusters);
    if kept_clusters.len() <= MAX_LABELS_PER_LEAF {
        let (ortho_adj, unb_adj, ortho_edges, unbiased_edges) = build_label_graphs(&kept_clusters);
        if find_bipartite_6_clique_conflicts(kept_clusters.len(), &ortho_adj, &unb_adj).is_none() {
            return Ok(Some(finalize_clusters_attempt(
                shared,
                &kept_clusters,
                ortho_edges,
                unbiased_edges,
                pruned_count,
                min_fast_dist,
            )?));
        }
    }
    Ok(None)
}

fn try_certify_tile(
    shared: &TileShared<'_>,
    a_lo: &BigRational,
    a_hi: &BigRational,
    b_lo: &BigRational,
    b_hi: &BigRational,
) -> Result<Option<ActiveTileAttempt>, CoverError> {
    let a_sr = ScaleR::from_rational_pair(a_lo, a_hi).map_err(|e| CoverError::InvalidWitness {
        tag: WitnessTag::QuartetBipartiteCliqueExclusion,
        detail: e,
    })?;
    let b_sr = ScaleR::from_rational_pair(b_lo, b_hi).map_err(|e| CoverError::InvalidWitness {
        tag: WitnessTag::QuartetBipartiteCliqueExclusion,
        detail: e,
    })?;
    let mat = ComplexMatrix6::fourier_dita_with_collar(a_sr, b_sr, shared.eps_sr).map_err(|e| {
        CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: e,
        }
    })?;

    let mut prod345 = FastCol3ProdTable::new(shared.fast_circle, &mat, 3);
    for d in 0..=RAY_REFINED_PER_AXIS_DEPTH {
        prod345.ensure_depth(d);
    }

    let init_total_depth: u16 = 5 * (RAY_INIT_DEPTH as u16);

    let mut pruned_count = shared.t012.pruned_count;
    let mut min_fast_dist: Option<i128> = None;
    let mut survivors = Vec::new();

    let mut stack = Vec::with_capacity(64);
    for &cand in &shared.t012.candidates {
        stack.push(cand);
        while let Some(bx) = stack.pop() {
            let td = bx.total_depth();
            let should_test = matches!(td, 20 | 22 | 25 | 28 | 30 | 33 | 35 | 38 | 40 | 43 | 45);
            if should_test {
                let p012 = if td >= 22 {
                    Some(shared.fast_prod012)
                } else {
                    None
                };
                if let Some(d_fast) = exclude_box_fast64(&bx, &prod345, p012) {
                    min_fast_dist = Some(match min_fast_dist {
                        Some(cur) if d_fast < cur => d_fast,
                        Some(cur) => cur,
                        None => d_fast,
                    });
                    pruned_count += 1;
                    continue;
                }
            }
            if td < init_total_depth {
                let (l, r) = bx.split();
                stack.push(r);
                stack.push(l);
            } else {
                if survivors.len() == MAX_SURVIVING_RAY_BOXES {
                    return Ok(None);
                }
                survivors.push(bx);
            }
        }
    }

    if survivors.is_empty() {
        return Ok(None);
    }

    let tile_w = (a_hi - a_lo).max(b_hi - b_lo);

    // Try coarsest-to-finest clustering widths (1/16 -> 1/24 -> 1/32) on d=9 survivors
    // to minimize leaf/label count and JSON size.
    for &(grid_w, allow_refine, sub_w) in &[
        (3072u32, false, 1024u32), // 1/16 (~55-70 labels)
        (2048u32, true, 1024u32),  // 1/24 (~85-110 labels)
        (1536u32, true, 768u32),   // 1/32 (~140-200 labels)
    ] {
        let clusters = cluster_surviving_boxes_width(survivors.clone(), grid_w)?;
        if clusters.len() <= MAX_LABELS_PER_LEAF {
            let (ortho_adj, unb_adj, ortho_edges, unbiased_edges) = build_label_graphs(&clusters);
            if let Some(conflicts) =
                find_bipartite_6_clique_conflicts(clusters.len(), &ortho_adj, &unb_adj)
            {
                let small_conflicts =
                    conflicts.len() * 3 <= clusters.len() || tile_w <= rat_i64(1, 768);
                if allow_refine && small_conflicts {
                    if let Some(attempt) = try_targeted_conflict_refinement(
                        shared,
                        &prod345,
                        &clusters,
                        &conflicts,
                        sub_w,
                        pruned_count,
                        min_fast_dist,
                    )? {
                        return Ok(Some(attempt));
                    }
                }
                if shared.show_progress && grid_w == 1536 && tile_w <= rat_i64(1, 384) {
                    eprintln!(
                        "[progress] tile [{a_lo},{a_hi}]x[{b_lo},{b_hi}] w={tile_w} d9+1/32 conflicts={} (labels={})",
                        conflicts.len(),
                        clusters.len()
                    );
                }
            } else {
                return Ok(Some(finalize_clusters_attempt(
                    shared,
                    &clusters,
                    ortho_edges,
                    unbiased_edges,
                    pruned_count,
                    min_fast_dist,
                )?));
            }
        } else if shared.show_progress && grid_w == 1536 && tile_w <= rat_i64(1, 384) {
            eprintln!(
                "[progress] tile [{a_lo},{a_hi}]x[{b_lo},{b_hi}] w={tile_w} d9+1/32 labels={} > {MAX_LABELS_PER_LEAF}",
                clusters.len()
            );
        }
    }

    Ok(None)
}

fn build_2d_cover_node(
    shared: &TileShared<'_>,
    a_lo: BigRational,
    a_hi: BigRational,
    b_lo: BigRational,
    b_hi: BigRational,
    depth_2d: usize,
) -> Result<CoverNode, CoverError> {
    if let Some((raw_m, reason)) = check_triangle_exterior_margin(&a_lo, &a_hi, &b_lo, &b_hi) {
        let leaf_m = if raw_m.denom() <= &BigInt::from(1_000_000u32) {
            raw_m
        } else {
            floor_compact_positive_margin(&raw_m)?
        };
        if shared.show_progress {
            let n = shared.exterior_tiles.fetch_add(1, Ordering::Relaxed) + 1;
            if n.is_multiple_of(50) {
                eprintln!("[progress] exterior_tiles={n}");
            }
        }
        let box_bounds = vec![
            RatInterval::from_big_rationals(&a_lo, &a_hi),
            RatInterval::from_big_rationals(&b_lo, &b_hi),
        ];
        return Ok(CoverNode::leaf(
            box_bounds,
            WitnessTag::TriangleExterior,
            ExactRat::from_big_rational(&leaf_m),
            CertWitness::ResidualBound {
                summary: format!("Omega_FT exterior ({reason}): margin >= {leaf_m}"),
            },
        ));
    }

    let wa = &a_hi - &a_lo;
    let wb = &b_hi - &b_lo;
    let max_w = if wa >= wb { wa.clone() } else { wb.clone() };

    if max_w <= max_2d_width_for_clique() && (wa == wb || depth_2d >= MAX_2D_DEPTH) {
        if let Some(attempt) = try_certify_tile(shared, &a_lo, &a_hi, &b_lo, &b_hi)? {
            if shared.show_progress {
                let n = shared.certified_tiles.fetch_add(1, Ordering::Relaxed) + 1;
                if n <= 10 || n.is_multiple_of(25) {
                    eprintln!(
                        "[progress] certified_tiles={n} (last depth={depth_2d}, w={max_w}, labels={})",
                        attempt.labels.len()
                    );
                }
            }
            let box_bounds = vec![
                RatInterval::from_big_rationals(&a_lo, &a_hi),
                RatInterval::from_big_rationals(&b_lo, &b_hi),
            ];
            return Ok(CoverNode::leaf(
                box_bounds,
                WitnessTag::QuartetBipartiteCliqueExclusion,
                ExactRat::from_big_rational(&attempt.leaf_margin),
                CertWitness::Bipartite6Clique {
                    label_count: attempt.labels.len(),
                    max_clique_pair_tested: true,
                    ray_cover_leaf_count: attempt.ray_cover_leaf_count,
                    labels: attempt.labels,
                    ortho_edges: attempt.ortho_edges,
                    unbiased_edges: attempt.unbiased_edges,
                },
            ));
        }
    }

    if depth_2d >= MAX_2D_DEPTH {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: format!(
                "exceeded MAX_2D_DEPTH={MAX_2D_DEPTH} at tile [{a_lo}, {a_hi}] x [{b_lo}, {b_hi}]"
            ),
        });
    }

    let dim = if wa >= wb { 0 } else { 1 };
    let bounds = [(a_lo, a_hi), (b_lo, b_hi)];
    let cut = (&bounds[dim].0 + &bounds[dim].1) / rat_i64(2, 1);
    let child = |upper| {
        let mut halves = bounds.clone();
        if upper {
            halves[dim].0 = cut.clone();
        } else {
            halves[dim].1 = cut.clone();
        }
        let [(a0, a1), (b0, b1)] = halves;
        build_2d_cover_node(shared, a0, a1, b0, b1, depth_2d + 1)
    };
    let (left, right) = if depth_2d < 9 {
        let (l, r) = rayon::join(|| child(false), || child(true));
        (l?, r?)
    } else {
        (child(false)?, child(true)?)
    };
    Ok(CoverNode::split(dim, &cut, left, right))
}

fn collect_observed_min_margin(
    node: &CoverNode,
    min_m: &mut Option<BigRational>,
) -> Result<(), CoverError> {
    match node {
        CoverNode::Leaf { margin, .. } => {
            let m = margin.to_big_rational("leaf.margin")?;
            match min_m {
                Some(cur) if m < *cur => *cur = m,
                None => *min_m = Some(m),
                _ => {}
            }
            Ok(())
        }
        CoverNode::Split { left, right, .. } => {
            collect_observed_min_margin(left, min_m)?;
            collect_observed_min_margin(right, min_m)
        }
    }
}

/// Generate the full Theorem Slice 1 cover over `[-1/12, 0] x [0, 1/6]` with collar `eps_cert`.
pub fn generate_dita_torus_global_cover(
    eps_cert: &ExactRat,
) -> Result<(ExactCoverTreeV1, DitaCoverSummary), CoverError> {
    let cert = generate_dita_rectangle(full_dita_domain_bounds(), eps_cert)?;
    let summary = verify_dita_torus_global_cover(&cert, eps_cert)?;
    Ok((cert, summary))
}

fn generate_dita_rectangle(
    bounds: [(BigRational, BigRational); 2],
    eps_cert: &ExactRat,
) -> Result<ExactCoverTreeV1, CoverError> {
    let eps_target = default_eps_target();
    check_collar_transport_terms(eps_cert, &eps_target)?;
    let eps_sr = active_collar_interval(eps_cert)?;

    let circle = CircleTable::build(CIRCLE_TABLE_MAX_DEPTH);
    let fast_circle = FastCircleTable::from_circle(&circle);
    let t012 = build_global_t012(&circle, eps_sr)?;
    let mat0 = ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, eps_sr)
        .map_err(|e| CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: e,
        })?;
    let mut fast_prod012 = FastCol3ProdTable::new(&fast_circle, &mat0, 0);
    for d in 0..=RAY_REFINED_PER_AXIS_DEPTH {
        fast_prod012.ensure_depth(d);
    }
    let show_progress = progress_enabled();
    if show_progress {
        eprintln!(
            "[progress] global T012 built: candidates={}, pruned={}",
            t012.candidates.len(),
            t012.pruned_count
        );
    }
    let shared = TileShared {
        fast_circle: &fast_circle,
        fast_prod012: &fast_prod012,
        t012: &t012,
        eps_sr,
        show_progress,
        certified_tiles: AtomicUsize::new(0),
        exterior_tiles: AtomicUsize::new(0),
    };

    let domain = bounds
        .iter()
        .map(|(lo, hi)| RatInterval::from_big_rationals(lo, hi))
        .collect();
    let [(a0, a1), (b0, b1)] = bounds;
    let tree = build_2d_cover_node(&shared, a0, a1, b0, b1, 0)?;

    let mut min_m = None;
    collect_observed_min_margin(&tree, &mut min_m)?;
    let min_m = min_m.ok_or(CoverError::EmptyTree)?;

    ExactCoverTreeV1::build(domain, ExactRat::from_big_rational(&min_m), tree)
}

// ---------------------------------------------------------------------------
// Independent Parallel Verifier
// ---------------------------------------------------------------------------

struct ExactLabelBounds {
    axes: [(BigRational, BigRational); 5],
    fast_i128: Option<[(i128, i128, i128, i128); 5]>,
}

impl ExactLabelBounds {
    fn from_rat_box(rb: &RatBox) -> Result<Self, CoverError> {
        let b = rb.to_big_bounds()?;
        if b.len() != 5 {
            return Err(CoverError::DimensionMismatch {
                expected: 5,
                actual: b.len(),
            });
        }
        let axes: [(BigRational, BigRational); 5] =
            b.try_into().map_err(|_| CoverError::DimensionMismatch {
                expected: 5,
                actual: 0,
            })?;
        let mut fast = [(0i128, 0i128, 0i128, 0i128); 5];
        let mut all_fit = true;
        for (k, (lo, hi)) in axes.iter().enumerate() {
            let ln = i64::try_from(lo.numer());
            let ld = i64::try_from(lo.denom());
            let hn = i64::try_from(hi.numer());
            let hd = i64::try_from(hi.denom());
            if let (Ok(ln), Ok(ld), Ok(hn), Ok(hd)) = (ln, ld, hn, hd) {
                fast[k] = (ln as i128, ld as i128, hn as i128, hd as i128);
            } else {
                all_fit = false;
                break;
            }
        }
        Ok(Self {
            axes,
            fast_i128: if all_fit { Some(fast) } else { None },
        })
    }

    #[inline]
    fn contains_dyadic(&self, bx: &DyadicBox5) -> bool {
        if let Some(fast) = self.fast_i128 {
            if bx.depth.iter().all(|&d| d <= 30) {
                for (k, &(ln, ld, hn, hd)) in fast.iter().enumerate() {
                    let scale = 1i128 << (bx.depth[k] as usize);
                    let idx = bx.idx[k] as i128;
                    if ln * scale > idx * ld || (idx + 1) * hd > hn * scale {
                        return false;
                    }
                }
                return true;
            }
        }
        for (k, (lo, hi)) in self.axes.iter().enumerate() {
            let den = BigInt::one() << (bx.depth[k] as usize);
            let idx = BigInt::from(bx.idx[k]);
            if lo.numer() * &den > &idx * lo.denom()
                || (&idx + BigInt::one()) * hi.denom() > hi.numer() * &den
            {
                return false;
            }
        }
        true
    }

    #[inline]
    fn intersects_interior_dyadic(&self, bx: &DyadicBox5) -> bool {
        if let Some(fast) = self.fast_i128 {
            if bx.depth.iter().all(|&d| d <= 30) {
                for (k, &(ln, ld, hn, hd)) in fast.iter().enumerate() {
                    let scale = 1i128 << (bx.depth[k] as usize);
                    let idx = bx.idx[k] as i128;
                    // V_lo < L_hi && L_lo < V_hi
                    if idx * hd >= hn * scale || ln * scale >= (idx + 1) * ld {
                        return false;
                    }
                }
                return true;
            }
        }
        for (k, (lo, hi)) in self.axes.iter().enumerate() {
            let den = BigInt::one() << (bx.depth[k] as usize);
            let idx = BigInt::from(bx.idx[k]);
            if &idx * hi.denom() >= hi.numer() * &den
                || lo.numer() * &den >= (&idx + BigInt::one()) * lo.denom()
            {
                return false;
            }
        }
        true
    }
}

struct VerifierLeaf<'a> {
    box_bounds: &'a [RatInterval],
    tag: WitnessTag,
    margin: &'a ExactRat,
    witness: &'a CertWitness,
}

fn collect_verifier_leaves<'a>(node: &'a CoverNode, out: &mut Vec<VerifierLeaf<'a>>) {
    match node {
        CoverNode::Leaf {
            box_bounds,
            tag,
            margin,
            witness,
        } => out.push(VerifierLeaf {
            box_bounds,
            tag: *tag,
            margin,
            witness,
        }),
        CoverNode::Split { left, right, .. } => {
            collect_verifier_leaves(left, out);
            collect_verifier_leaves(right, out);
        }
    }
}

fn verify_quartet_leaf_5d_cover(
    leaf: &VerifierLeaf<'_>,
    fast_circle: &FastCircleTable,
    t012_cands: &[DyadicBox5],
    fast_prod012: &FastCol3ProdTable<'_>,
    eps_sr: ScaleR,
) -> Result<(), CoverError> {
    let labels = match leaf.witness {
        CertWitness::Bipartite6Clique { labels, .. } => labels,
        _ => {
            return Err(CoverError::InvalidWitness {
                tag: leaf.tag,
                detail: "expected Bipartite6Clique witness".to_string(),
            });
        }
    };

    let (a_lo, a_hi) = leaf.box_bounds[0].to_big_rationals(0)?;
    let (b_lo, b_hi) = leaf.box_bounds[1].to_big_rationals(1)?;
    let leaf_margin = leaf.margin.to_big_rational("leaf.margin")?;

    let a_sr =
        ScaleR::from_rational_pair(&a_lo, &a_hi).map_err(|e| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: e,
        })?;
    let b_sr =
        ScaleR::from_rational_pair(&b_lo, &b_hi).map_err(|e| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: e,
        })?;
    let mat = ComplexMatrix6::fourier_dita_with_collar(a_sr, b_sr, eps_sr).map_err(|e| {
        CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: e,
        }
    })?;

    // Exact unnormalized overlap thresholds corresponding to |ov_norm - 1/6| >= leaf_margin:
    // nsq <= 6 - 36 * leaf_margin OR nsq >= 6 + 36 * leaf_margin.
    let r6 = BigRational::from_integer(BigInt::from(6u32));
    let r36 = BigRational::from_integer(BigInt::from(36u32));
    let delta_36 = &r36 * &leaf_margin;
    let lo_excl_rat = &r6 - &delta_36;
    let hi_excl_rat = &r6 + &delta_36;
    let lo_thresh = ScaleR::from_rational(&lo_excl_rat)
        .map_err(|e| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: e,
        })?
        .lo;
    let hi_thresh = ScaleR::from_rational(&hi_excl_rat)
        .map_err(|e| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: e,
        })?
        .hi;
    // Outward fast i128 thresholds at scale 2^60:
    // fast_lo = floor(lo_excl_rat * 2^60), fast_hi = ceil(hi_excl_rat * 2^60).
    let scale_sq_rat = BigRational::from_integer(BigInt::from(FAST_SCALE_SQ_I128));
    let fast_lo_thresh = i128::try_from((&lo_excl_rat * &scale_sq_rat).floor().to_integer())
        .map_err(|_| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: "fast_lo_thresh overflow".to_string(),
        })?;
    let fast_hi_thresh = i128::try_from((&hi_excl_rat * &scale_sq_rat).ceil().to_integer())
        .map_err(|_| CoverError::InvalidWitness {
            tag: leaf.tag,
            detail: "fast_hi_thresh overflow".to_string(),
        })?;

    // Fast integer L^inf shortcut: if 2 * b^2 <= fast_lo_thresh, |z|^2 <= fast_lo_thresh.
    let linf_bound_opt: Option<i64> = if fast_lo_thresh > 0 {
        let half_lo = (fast_lo_thresh / 2) as u128;
        let b = half_lo.isqrt() as i64;
        if 2 * (b as i128) * (b as i128) <= fast_lo_thresh {
            Some(b)
        } else {
            None
        }
    } else {
        None
    };

    // Inner slack 10^-24 for O(1) midpoint un-excluded failure detection
    let slack = ScaleR::from_ratio_i128(1, 1_000_000_000_000_000_000_000_000)
        .expect("10^-24 fits")
        .hi;
    let lo_inner = lo_thresh.add_val(slack);
    let hi_inner = hi_thresh.sub_val(slack);

    let mut parsed_labels = Vec::with_capacity(labels.len());
    for lb in labels {
        parsed_labels.push(ExactLabelBounds::from_rat_box(lb)?);
    }

    let mut fast_prod345 = FastCol3ProdTable::new(fast_circle, &mat, 3);
    for d in 0..=RAY_REFINED_PER_AXIS_DEPTH {
        fast_prod345.ensure_depth(d);
    }

    let mut stack = Vec::with_capacity(64);
    for &cand in t012_cands {
        stack.push(cand);
        while let Some(bx) = stack.pop() {
            let td = bx.total_depth();
            let mut excluded = false;
            if matches!(
                td,
                20 | 22 | 25 | 28 | 30 | 33 | 35 | 38 | 40 | 43 | 45 | 48 | 50
            ) {
                for c_loc in 0..3 {
                    let z = fast_prod345.overlap_z(&bx, c_loc);
                    if let Some(lb) = linf_bound_opt {
                        if z.re.max_abs() <= lb && z.im.max_abs() <= lb {
                            excluded = true;
                            break;
                        }
                    }
                    let (nl, nh) = z.norm_sq_i128();
                    if nh <= fast_lo_thresh || nl >= fast_hi_thresh {
                        excluded = true;
                        break;
                    }
                }
                if !excluded && td >= 22 {
                    for c_loc in 0..3 {
                        let z = fast_prod012.overlap_z(&bx, c_loc);
                        if let Some(lb) = linf_bound_opt {
                            if z.re.max_abs() <= lb && z.im.max_abs() <= lb {
                                excluded = true;
                                break;
                            }
                        }
                        let (nl, nh) = z.norm_sq_i128();
                        if nh <= fast_lo_thresh || nl >= fast_hi_thresh {
                            excluded = true;
                            break;
                        }
                    }
                }
            }
            if excluded {
                continue;
            }
            if td >= 25 && parsed_labels.iter().any(|lb| lb.contains_dyadic(&bx)) {
                continue;
            }

            // Early fail-closed check: once reaching td >= 45 without interval exclusion,
            // if bx does not intersect any label's interior and its exact midpoint is not
            // excluded (even with inner slack), fail immediately.
            if td >= 45 {
                let intersects_any = parsed_labels
                    .iter()
                    .any(|lb| lb.intersects_interior_dyadic(&bx));
                if !intersects_any {
                    let mid_v = bx.midpoint_flat_vector();
                    let mut mid_excluded = false;
                    for c in 0..6 {
                        let col = mat.col(c);
                        let nsq_mid = crate::n6_cover::hadamard::unnormalized_overlap_sq(&col, &mid_v);
                        if nsq_mid.hi <= lo_inner || nsq_mid.lo >= hi_inner {
                            mid_excluded = true;
                            break;
                        }
                    }
                    if !mid_excluded {
                        return Err(CoverError::InvalidWitness {
                            tag: leaf.tag,
                            detail: format!(
                                "uncovered 5D box at depth {:?}, idx {:?} with non-excluded midpoint",
                                bx.depth, bx.idx
                            ),
                        });
                    }
                }
            }

            if bx.total_depth() < VERIFY_MAX_TOTAL_DEPTH {
                let (l, r) = bx.split();
                stack.push(r);
                stack.push(l);
            } else {
                return Err(CoverError::InvalidWitness {
                    tag: leaf.tag,
                    detail: format!(
                        "5D ray-cover replay exceeded depth cap {VERIFY_MAX_TOTAL_DEPTH} at {:?}, {:?}",
                        bx.depth, bx.idx
                    ),
                });
            }
        }
    }
    Ok(())
}

/// Independently verify a sub-rectangle slice certificate over `D subset [-1/12, 0] x [0, 1/6]`
/// with collar `eps_cert`.
pub fn verify_dita_torus_tile_slice(
    cert: &ExactCoverTreeV1,
    eps_cert: &ExactRat,
) -> Result<DitaCoverSummary, CoverError> {
    let eps_target = default_eps_target();
    check_collar_transport_terms(eps_cert, &eps_target)?;
    let receipt = verify_cover_tree(cert)?;
    if cert.dimension != 2 {
        return Err(CoverError::DimensionMismatch {
            expected: 2,
            actual: cert.dimension,
        });
    }
    let (a0, a1) = cert.domain[0].to_big_rationals(0)?;
    let (b0, b1) = cert.domain[1].to_big_rationals(1)?;
    let full = full_dita_domain_bounds();
    if a0 < full[0].0 || a1 > full[0].1 || b0 < full[1].0 || b1 > full[1].1 {
        return Err(CoverError::BoxMismatch);
    }

    let mut leaves = Vec::new();
    collect_verifier_leaves(&cert.tree, &mut leaves);

    let mut triangle_exterior_count = 0usize;
    let mut quartet_clique_count = 0usize;
    let mut max_labels_per_leaf = 0usize;
    let mut total_labels = 0usize;
    let mut max_quartet_margin: Option<BigRational> = None;

    for lf in &leaves {
        match lf.tag {
            WitnessTag::TriangleExterior => {
                triangle_exterior_count += 1;
            }
            WitnessTag::QuartetBipartiteCliqueExclusion => {
                quartet_clique_count += 1;
                let m = lf.margin.to_big_rational("leaf.margin")?;
                max_quartet_margin = Some(match max_quartet_margin {
                    Some(cur) if m > cur => m,
                    Some(cur) => cur,
                    None => m,
                });
                if let CertWitness::Bipartite6Clique { labels, .. } = lf.witness {
                    max_labels_per_leaf = max_labels_per_leaf.max(labels.len());
                    total_labels += labels.len();
                }
            }
            other => {
                return Err(CoverError::InvalidWitness {
                    tag: other,
                    detail: "unexpected WitnessTag in DitaTorus cover".to_string(),
                });
            }
        }
    }

    if let Some(ref max_qm) = max_quartet_margin {
        let eps_sr = active_collar_interval(eps_cert)?;
        let circle = CircleTable::build(CIRCLE_TABLE_MAX_DEPTH);
        let fast_circle = FastCircleTable::from_circle(&circle);
        let t012 = build_global_t012(&circle, eps_sr)?;
        let t012_m = t012.min_norm_margin.lo_rational();
        if &t012_m < max_qm {
            return Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                detail: format!(
                    "T012 prefilter min margin ({t012_m}) < quartet leaf margin ({max_qm})"
                ),
            });
        }

        let mat0 = ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, eps_sr)
            .map_err(|e| CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                detail: e,
            })?;
        let mut fast_prod012 = FastCol3ProdTable::new(&fast_circle, &mat0, 0);
        for d in 0..=RAY_REFINED_PER_AXIS_DEPTH {
            fast_prod012.ensure_depth(d);
        }

        let show_progress = progress_enabled();
        let verified_count = AtomicUsize::new(0);
        leaves
            .par_iter()
            .filter(|lf| lf.tag == WitnessTag::QuartetBipartiteCliqueExclusion)
            .try_for_each(|lf| {
                verify_quartet_leaf_5d_cover(
                    lf,
                    &fast_circle,
                    &t012.candidates,
                    &fast_prod012,
                    eps_sr,
                )?;
                if show_progress {
                    let n = verified_count.fetch_add(1, Ordering::Relaxed) + 1;
                    if n.is_multiple_of(50) || n == quartet_clique_count {
                        eprintln!("[progress] verified quartet leaves {n}/{quartet_clique_count}");
                    }
                }
                Ok::<(), CoverError>(())
            })?;
    }

    Ok(DitaCoverSummary {
        eps_cert: eps_cert.clone(),
        eps_target_box: eps_target,
        leaf_count: receipt.leaf_count,
        triangle_exterior_count,
        quartet_clique_count,
        max_labels_per_leaf,
        total_labels,
        observed_min_margin: receipt.minimum_declared_leaf_margin.clone(),
        sha256_manifest: receipt.sha256_manifest.clone(),
        cover_receipt: receipt,
    })
}

/// Independently verify the full global Fourier-Dita 2-torus cover over `[-1/12, 0] x [0, 1/6]`
/// with collar `eps_cert`.
pub fn verify_dita_torus_global_cover(
    cert: &ExactCoverTreeV1,
    eps_cert: &ExactRat,
) -> Result<DitaCoverSummary, CoverError> {
    if cert.dimension != 2 || cert.domain.len() != 2 {
        return Err(CoverError::DimensionMismatch {
            expected: 2,
            actual: cert.domain.len(),
        });
    }
    let (a0, a1) = cert.domain[0].to_big_rationals(0)?;
    let (b0, b1) = cert.domain[1].to_big_rationals(1)?;
    let full = full_dita_domain_bounds();
    if a0 != full[0].0 || a1 != full[0].1 || b0 != full[1].0 || b1 != full[1].1 {
        return Err(CoverError::BoxMismatch);
    }
    verify_dita_torus_tile_slice(cert, eps_cert)
}

// ---------------------------------------------------------------------------
// Lean-Sized Slice Extraction (for Milestone B3 `ReflectedSlices.lean`)
// ---------------------------------------------------------------------------

struct SliceCandidate<'a> {
    node: &'a CoverNode,
    bounds: [(BigRational, BigRational); 2],
    leaf_count: usize,
    quartet_count: usize,
    exterior_count: usize,
    score: usize,
}

fn find_slice_candidates<'a>(
    node: &'a CoverNode,
    bounds: [(BigRational, BigRational); 2],
    out: &mut Vec<SliceCandidate<'a>>,
) -> (usize, usize, usize, usize) {
    match node {
        CoverNode::Leaf { tag, witness, .. } => {
            let (q, e, lbls) = match (tag, witness) {
                (
                    WitnessTag::QuartetBipartiteCliqueExclusion,
                    CertWitness::Bipartite6Clique { labels, .. },
                ) => (1usize, 0usize, labels.len()),
                (WitnessTag::TriangleExterior, _) => (0usize, 1usize, 0usize),
                _ => (0usize, 0usize, 0usize),
            };
            if q > 0 {
                out.push(SliceCandidate {
                    node,
                    bounds,
                    leaf_count: 1,
                    quartet_count: q,
                    exterior_count: e,
                    score: lbls,
                });
            }
            (1, q, e, lbls)
        }
        CoverNode::Split {
            dim,
            cut_num,
            cut_den,
            left,
            right,
        } => {
            let cut = ExactRat {
                num: cut_num.clone(),
                den: cut_den.clone(),
            }
            .to_big_rational("split.cut")
            .expect("valid cut");
            let mut l_bounds = bounds.clone();
            l_bounds[*dim].1 = cut.clone();
            let mut r_bounds = bounds.clone();
            r_bounds[*dim].0 = cut;
            let (ll, lq, le, ls) = find_slice_candidates(left, l_bounds, out);
            let (rl, rq, re, rs) = find_slice_candidates(right, r_bounds, out);
            let total_l = ll + rl;
            let total_q = lq + rq;
            let total_e = le + re;
            let total_s = ls + rs;
            if total_q >= 1 && total_l <= 4 {
                out.push(SliceCandidate {
                    node,
                    bounds,
                    leaf_count: total_l,
                    quartet_count: total_q,
                    exterior_count: total_e,
                    score: total_s + total_l * 10,
                });
            }
            (total_l, total_q, total_e, total_s)
        }
    }
}

/// Extract a genuine, compact sub-rectangle slice containing an active `Omega_FT`
/// `QuartetBipartiteCliqueExclusion` tile (preferring a mixed 2-leaf `TriangleExterior` +
/// `QuartetBipartiteCliqueExclusion` split subtree if present) for Milestone B3 Lean kernel replay.
pub fn extract_lean_slice(cert: &ExactCoverTreeV1) -> Result<ExactCoverTreeV1, CoverError> {
    if cert.dimension != 2 || cert.domain.len() != 2 {
        return Err(CoverError::DimensionMismatch {
            expected: 2,
            actual: cert.domain.len(),
        });
    }
    verify_cover_tree(cert)?;
    let bounds = [
        cert.domain[0].to_big_rationals(0)?,
        cert.domain[1].to_big_rationals(1)?,
    ];
    let mut cands = Vec::new();
    find_slice_candidates(&cert.tree, bounds, &mut cands);
    if cands.is_empty() {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: "no active QuartetBipartiteCliqueExclusion subtree found".to_string(),
        });
    }

    // Prefer a mixed subtree (has both TriangleExterior and QuartetBipartiteCliqueExclusion)
    // with 2 leaves and minimal label count; else smallest single Quartet leaf.
    cands.sort_by_key(|c| {
        let is_mixed_2 = c.leaf_count == 2 && c.exterior_count >= 1 && c.quartet_count >= 1;
        let tier = if is_mixed_2 {
            0usize
        } else if c.quartet_count >= 1 && c.exterior_count >= 1 {
            1usize
        } else {
            2usize
        };
        (tier, c.leaf_count, c.score)
    });

    let chosen = &cands[0];
    let mut min_m = None;
    collect_observed_min_margin(chosen.node, &mut min_m)?;
    let min_m = min_m.ok_or(CoverError::EmptyTree)?;
    let domain = vec![
        RatInterval::from_big_rationals(&chosen.bounds[0].0, &chosen.bounds[0].1),
        RatInterval::from_big_rationals(&chosen.bounds[1].0, &chosen.bounds[1].1),
    ];
    ExactCoverTreeV1::build(
        domain,
        ExactRat::from_big_rational(&min_m),
        chosen.node.clone(),
    )
}

// ---------------------------------------------------------------------------
// Positive & Adversarial Negative Control Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn test_f6_point_has_at_least_16_third_basis_cliques() {
        let circle = CircleTable::build(7);
        let fast_circle = FastCircleTable::from_circle(&circle);
        let eps_sr = ScaleR::from_ratio_i128(1, 500).unwrap();
        let t012 = build_global_t012(&circle, eps_sr).unwrap();
        let a_sr = ScaleR::from_rational_pair(&rat_i64(-1, 4096), &rat_i64(0, 1)).unwrap();
        let b_sr = ScaleR::from_rational_pair(&rat_i64(0, 1), &rat_i64(1, 4096)).unwrap();
        let mat = ComplexMatrix6::fourier_dita_with_collar(a_sr, b_sr, eps_sr).unwrap();
        let mat0 =
            ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, eps_sr).unwrap();

        let mut fast_prod012 = FastCol3ProdTable::new(&fast_circle, &mat0, 0);
        let mut fast_prod345 = FastCol3ProdTable::new(&fast_circle, &mat, 3);
        for d in 0..=7 {
            fast_prod012.ensure_depth(d);
            fast_prod345.ensure_depth(d);
        }
        let mut stack = Vec::with_capacity(64);
        let mut survivors = Vec::new();
        for &cand in &t012.candidates {
            stack.push(cand);
            while let Some(bx) = stack.pop() {
                let td = bx.total_depth();
                if matches!(td, 20 | 23 | 25 | 28 | 30 | 33 | 35)
                    && exclude_box_fast64(
                        &bx,
                        &fast_prod345,
                        if td >= 23 { Some(&fast_prod012) } else { None },
                    )
                    .is_some()
                {
                    continue;
                }
                if td < 35 {
                    let (l, r) = bx.split();
                    stack.push(r);
                    stack.push(l);
                } else {
                    survivors.push(bx);
                }
            }
        }
        let clusters = cluster_surviving_boxes_width(survivors, CLUSTER_GRID_SCALE >> 4).unwrap();
        let (ortho_adj, _, _, _) = build_label_graphs(&clusters);
        let vertices: Vec<_> = (0..clusters.len()).collect();
        let mut count = 0;
        assert!(
            crate::n6_cover::cover_tree::any_six_clique(&vertices, &ortho_adj, &mut Vec::new(), &mut |_| {
                count += 1;
                count == 16
            }),
            "found only {count} candidate third-basis six-cliques near F_6"
        );
    }

    #[test]
    fn positive_control_f6_has_at_least_16_third_basis_6_cliques() {
        test_f6_point_has_at_least_16_third_basis_cliques();
    }

    #[test]
    fn collar_transport_terms_verify_strict_sqrt2_inequality() {
        assert!(check_collar_transport_terms(&default_eps_cert(), &default_eps_target()).is_ok());
        assert!(check_collar_transport_terms(&wide_eps_cert(), &default_eps_target()).is_ok());
        // 1/1000 does not strictly exceed sqrt(2)/1000
        assert!(
            check_collar_transport_terms(&default_eps_target(), &default_eps_target()).is_err()
        );
    }

    #[test]
    #[ignore = "whole-domain research run; use the release profile"]
    fn whole_domain_search_and_replay() {
        let eps = default_eps_cert();
        let cert_path = crate::n6_cover::artifact_directory(std::path::Path::new(env!("CARGO_MANIFEST_DIR")))
            .join("dita_torus_global_cover.json");

        // Verify the emitted certificate on disk if present; otherwise generate fresh.
        if cert_path.exists() {
            let raw = std::fs::read_to_string(&cert_path).expect("read global cert");
            let parsed = ExactCoverTreeV1::from_json(&raw).expect("parse global cert");
            verify_dita_torus_global_cover(&parsed, &eps).expect("verify global cert on disk");
        } else {
            let (_, summary) =
                generate_dita_torus_global_cover(&eps).expect("generate global cover");
            assert!(summary.leaf_count >= 2);
            assert!(summary.quartet_clique_count >= 1);
        }
    }

    #[test]
    fn generator_reproduces_the_deposited_lean_slice() {
        let directory = crate::n6_cover::artifact_directory(std::path::Path::new(env!("CARGO_MANIFEST_DIR")));
        let deposited = std::fs::read_to_string(directory.join("dita_torus_lean_slice.json"))
            .expect("read the deposited Dita slice");
        let expected = ExactCoverTreeV1::from_json(&deposited)
        .unwrap();
        let bounds = [
            (rat_i64(-7, 128), rat_i64(-5, 96)),
            (rat_i64(11, 96), rat_i64(23, 192)),
        ];
        let generated = generate_dita_rectangle(bounds, &default_eps_cert()).unwrap();
        assert_eq!(generated.sha256_manifest, expected.sha256_manifest);
        assert_eq!(generated, expected);
    }

    #[test]
    fn active_tile_replays_and_mutations_fail_closed() {
        // The earlier 68-label Fourier fixture was deposited at the wider collar.
        let eps = wide_eps_cert();
        let cert =
            ExactCoverTreeV1::from_json(include_str!("../tests/fixtures/dita_fourier_tile.json"))
                .unwrap();
        assert_eq!(
            verify_dita_torus_global_cover(&cert, &eps),
            Err(CoverError::BoxMismatch)
        );

        let slice = extract_lean_slice(&cert).expect("extract lean slice");
        let slice_summary = verify_dita_torus_tile_slice(&slice, &eps).expect("verify lean slice");
        assert_eq!(slice_summary.quartet_clique_count, 1);
        assert_eq!(slice_summary.total_labels, 68);
        assert_eq!(
            slice_summary.sha256_manifest,
            "99f51a5f88ec006bfc7775b992c4e009a87e683c2116d2e8f66243f3cd22f227"
        );

        // Adversarial Control 1: Margin shrunk to 0 fails closed
        let mut zero_margin_slice = slice.clone();
        zero_margin_slice.min_margin = ExactRat::from_i64(0, 1).unwrap();
        zero_margin_slice.sha256_manifest = zero_margin_slice.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_dita_torus_tile_slice(&zero_margin_slice, &eps),
            Err(CoverError::NonPositiveMinMargin(_))
        ));

        // Adversarial Control 2: Dropped / gapped 2D leaf fails closed
        let mut gapped_slice = slice.clone();
        fn shrink_first_leaf(node: &mut CoverNode) -> bool {
            match node {
                CoverNode::Leaf { box_bounds, .. } => {
                    let (lo, hi) = box_bounds[0].to_big_rationals(0).unwrap();
                    let mid = (&lo + &hi) / BigRational::from_integer(BigInt::from(2u32));
                    box_bounds[0] = RatInterval::from_big_rationals(&lo, &mid);
                    true
                }
                CoverNode::Split { left, .. } => shrink_first_leaf(left),
            }
        }
        assert!(shrink_first_leaf(&mut gapped_slice.tree));
        gapped_slice.sha256_manifest = gapped_slice.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_dita_torus_tile_slice(&gapped_slice, &eps),
            Err(CoverError::BoxMismatch)
        ));

        // Adversarial Control 3: Exterior leaf overlapping Omega_FT ([-1/12, -1/24] x [0, 1/12]) fails closed
        let forged_ext_dom = vec![
            RatInterval::from_big_rationals(&rat_i64(-1, 12), &rat_i64(-1, 24)),
            RatInterval::from_big_rationals(&rat_i64(0, 1), &rat_i64(1, 12)),
        ];
        let forged_ext_leaf = CoverNode::leaf(
            forged_ext_dom.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 24).unwrap(),
            CertWitness::ResidualBound {
                summary: "forged overlap".to_string(),
            },
        );
        let forged_ext_cert = ExactCoverTreeV1::build(
            forged_ext_dom,
            ExactRat::from_i64(1, 24).unwrap(),
            forged_ext_leaf,
        )
        .unwrap();
        assert!(matches!(
            verify_dita_torus_tile_slice(&forged_ext_cert, &eps),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::TriangleExterior,
                ..
            })
        ));

        // Adversarial Control 4: Verifying with eps_bad > eps_cert fails closed (or if eps_bad is huge)
        let eps_bad = ExactRat::from_i64(1, 10).unwrap();
        assert!(verify_dita_torus_tile_slice(&slice, &eps_bad).is_err());

        // Adversarial Control 5: Dropping a label from a QuartetBipartiteCliqueExclusion leaf fails closed!
        let mut dropped_label_slice = slice.clone();
        fn drop_one_quartet_label(node: &mut CoverNode) -> bool {
            match node {
                CoverNode::Leaf {
                    tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                    witness:
                        CertWitness::Bipartite6Clique {
                            label_count,
                            labels,
                            ortho_edges,
                            unbiased_edges,
                            ..
                        },
                    ..
                } => {
                    if labels.len() >= 2 {
                        let removed_idx = labels.len() - 1;
                        labels.pop();
                        *label_count = labels.len();
                        ortho_edges.retain(|&(u, v)| u != removed_idx && v != removed_idx);
                        unbiased_edges.retain(|&(u, v)| u != removed_idx && v != removed_idx);
                        return true;
                    }
                    false
                }
                CoverNode::Split { left, right, .. } => {
                    drop_one_quartet_label(left) || drop_one_quartet_label(right)
                }
                _ => false,
            }
        }
        assert!(drop_one_quartet_label(&mut dropped_label_slice.tree));
        dropped_label_slice.sha256_manifest =
            dropped_label_slice.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_dita_torus_tile_slice(&dropped_label_slice, &eps),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                ..
            })
        ));
    }

    #[test]
    fn exterior_slice_replays_at_its_exact_margin() {
        let domain = vec![
            RatInterval::from_big_rationals(&rat_i64(-1, 12), &rat_i64(-1, 16)),
            RatInterval::from_big_rationals(&rat_i64(0, 1), &rat_i64(1, 48)),
        ];
        let make = |den| {
            let margin = ExactRat::from_i64(1, den).unwrap();
            let leaf = CoverNode::leaf(
                domain.clone(),
                WitnessTag::TriangleExterior,
                margin.clone(),
                CertWitness::ResidualBound {
                    summary: "a+b < 0".into(),
                },
            );
            ExactCoverTreeV1::build(domain.clone(), margin, leaf).unwrap()
        };
        let cert = make(24);
        let eps = default_eps_cert();
        let receipt = verify_dita_torus_tile_slice(&cert, &eps).unwrap();
        assert_eq!(
            (
                receipt.triangle_exterior_count,
                receipt.quartet_clique_count
            ),
            (1, 0)
        );
        assert_eq!(
            verify_dita_torus_global_cover(&cert, &eps),
            Err(CoverError::BoxMismatch)
        );
        assert!(verify_dita_torus_tile_slice(&make(23), &eps).is_err());
    }

    #[test]
    fn fast_overlaps_enclose_reference_at_nonzero_parameters() {
        let circle = CircleTable::build(4);
        let fast_circle = FastCircleTable::from_circle(&circle);
        let bx = DyadicBox5 {
            depth: [4; 5],
            idx: [0, 3, 7, 11, 15],
        };
        for eps in [default_eps_cert(), ExactRat::from_i64(2, 1).unwrap()] {
            let radius = active_collar_interval(&eps).unwrap();
            let zero = ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, radius)
                .unwrap();
            let mat = ComplexMatrix6::fourier_dita_with_collar(
                ScaleR::from_ratio_i128(-1, 24).unwrap(),
                ScaleR::from_ratio_i128(1, 12).unwrap(),
                radius,
            )
            .unwrap();
            for row in 0..6 {
                assert_eq!(&mat.entries[row][..3], &zero.entries[row][..3]);
            }
            for start in [0, 3] {
                let mut fast = FastCol3ProdTable::new(&fast_circle, &mat, start);
                fast.ensure_depth(4);
                let reference = Col3ProdTable::new(&circle, &mat, start);
                for col in 0..3 {
                    let z = fast.overlap_z(&bx, col);
                    let expected = reference.unnormalized_overlap_z(&bx, col);
                    for (enclosure, exact) in [(z.re, expected.re), (z.im, expected.im)] {
                        assert!(rat_i64(enclosure.lo, FAST_SCALE_I64) <= exact.lo_rational());
                        assert!(rat_i64(enclosure.hi, FAST_SCALE_I64) >= exact.hi_rational());
                    }
                }
            }
        }
    }

    #[test]
    fn active_search_refuses_unrepresentable_collars() {
        let too_large = ExactRat::from_i64(i64::MAX, 1).unwrap();
        assert!(generate_dita_torus_global_cover(&too_large).is_err());
        let cert =
            ExactCoverTreeV1::from_json(include_str!("../tests/fixtures/dita_fourier_tile.json"))
                .unwrap();
        assert!(verify_dita_torus_tile_slice(&cert, &too_large).is_err());
        assert!(active_collar_interval(&ExactRat::from_i64(2, 1).unwrap()).is_ok());
    }

    #[test]
    fn dense_clique_refinement_finds_all_participating_labels() {
        // A dense component and an isolated vertex. Every one of the 48
        // component vertices can be part of a pair of disjoint six-cliques.
        let dense: Vec<Vec<_>> = (0..49)
            .map(|u| (0..49).map(|v| u < 48 && v < 48 && u != v).collect())
            .collect();
        assert_eq!(
            find_bipartite_6_clique_conflicts(49, &dense, &dense),
            Some((0..48).collect())
        );
        // Both cliques exist, but deleting just one of 36 necessary cross edges
        // rules out their pair.
        let ortho: Vec<Vec<_>> = (0..12)
            .map(|u| (0..12).map(|v| u != v && u / 6 == v / 6).collect())
            .collect();
        let mut cross: Vec<Vec<_>> = (0..12)
            .map(|u| (0..12).map(|v| u / 6 != v / 6).collect())
            .collect();
        assert_eq!(
            find_bipartite_6_clique_conflicts(12, &ortho, &cross),
            Some((0..12).collect())
        );
        cross[0][6] = false;
        cross[6][0] = false;
        assert_eq!(find_bipartite_6_clique_conflicts(12, &ortho, &cross), None);
    }

    #[test]
    #[ignore = "exploratory search at four collar tiles; use the release profile"]
    fn diag_sample_tiles() {
        let circle = CircleTable::build(10);
        let fast_circle = FastCircleTable::from_circle(&circle);
        let eps_rat = ExactRat::from_i64(3, 2000).unwrap();
        let eps_sr = ScaleR::from_rational(&eps_rat.to_big_rational("eps").unwrap()).unwrap();
        let t012 = build_global_t012(&circle, eps_sr).unwrap();
        let mat0 =
            ComplexMatrix6::fourier_dita_with_collar(ScaleR::ZERO, ScaleR::ZERO, eps_sr).unwrap();
        let mut fast_prod012 = FastCol3ProdTable::new(&fast_circle, &mat0, 0);
        for d in 0..=9 {
            fast_prod012.ensure_depth(d);
        }
        let shared = TileShared {
            fast_circle: &fast_circle,
            fast_prod012: &fast_prod012,
            t012: &t012,
            eps_sr,
            show_progress: false,
            certified_tiles: AtomicUsize::new(0),
            exterior_tiles: AtomicUsize::new(0),
        };

        for (name, a0, a1, b0, b1) in [
            (
                "D_1_768",
                rat_i64(-1, 768),
                rat_i64(0, 1),
                rat_i64(127, 768),
                rat_i64(1, 6),
            ),
            (
                "D_1_1536",
                rat_i64(-1, 1536),
                rat_i64(0, 1),
                rat_i64(255, 1536),
                rat_i64(1, 6),
            ),
            (
                "D_1_3072",
                rat_i64(-1, 3072),
                rat_i64(0, 1),
                rat_i64(511, 3072),
                rat_i64(1, 6),
            ),
            (
                "L_1_384",
                rat_i64(-1, 12),
                rat_i64(-31, 384),
                rat_i64(1, 12),
                rat_i64(33, 384),
            ),
        ] {
            let tt = std::time::Instant::now();
            let res = try_certify_tile(&shared, &a0, &a1, &b0, &b1).unwrap();
            eprintln!(
                "{name}: {:?} labels in {} ms",
                res.map(|v| v.labels.len()),
                tt.elapsed().as_millis()
            );
        }
    }
}
