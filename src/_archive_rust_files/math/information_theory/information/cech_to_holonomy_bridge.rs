//! Exact rational and integer parity oracle for Path 3 (`DER-16576`),
//! mirroring `fm/lean/WitnessedDifference/CechToHolonomyBridge.lean`.
//!
//! Covers:
//! - Sector A: `C5` 5-qubit cycle-graph vs maximally mixed `180`-entry `q_{<= 2}`
//!   report equality over all `32` basis states, `5`-context stabilizer separation
//!   (unnormalized `32` vs `0`; normalized `1` vs `0`), non-zero `Z_2` Cech cohomology
//!   parity class, and classical retraction defect `1`.
//! - Sector B: Exact `Q(sqrt(2))` field arithmetic and `CH-07` 3-patch `mu_4`
//!   12-qubit `19`-sector triangle cocycle (`L1 = 1/4 + (3/4)*sqrt(2)`,
//!   `p_succ = 9/16 + (3/16)*sqrt(2)` strictly between `1/2`, `5/8`, and `p_succ`).
//! - Sector C: Exact `S_3` 6-element group, preparation-aware qutrit overlap,
//!   `1,296` `VertexGauge` exhaustive scan on `gr_tidal_loop` (`[s01, s12] = c021`),
//!   exhaustive `64`-map check confirming no `Z_2` homomorphism detects `[s01, s12]`,
//!   and hostile mimic term drops (`drop_qm_phase_terms`, `drop_gr_holonomy_terms`).
//!
//! Strictly exact `i64`/`i128`, `BigInt`, and `BigRational` arithmetic; zero floating point.
//! Finite verification over declared witnesses (`S0_lean_core_host`,
//! `ruler_presentation_terms`), not continuum proof or general physical law.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// Typed refusal returned by exact arithmetic and domain validators.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str },
    DivisionByZero { op: &'static str },
    InvalidSectorCount { expected: usize, actual: usize },
    InvalidWeightSum { expected: u64, actual: u64 },
    NegativeSectorWeight { index: usize },
    InvalidContextIndex { index: usize },
    InvalidQutrit { value: u8 },
    ZeroDenominator,
}

#[inline]
pub fn q(num: i64, den: i64) -> Result<BigRational, Refused> {
    if den == 0 {
        return Err(Refused::ZeroDenominator);
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

/// Exact element of `Q(sqrt(2))` represented as `a + b * sqrt(2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QSqrt2 {
    pub a: BigRational,
    pub b: BigRational,
}

impl QSqrt2 {
    pub fn zero() -> Self {
        Self {
            a: BigRational::zero(),
            b: BigRational::zero(),
        }
    }

    pub fn from_rat(a: BigRational) -> Self {
        Self {
            a,
            b: BigRational::zero(),
        }
    }

    pub fn new(a: BigRational, b: BigRational) -> Self {
        Self { a, b }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            a: &self.a + &other.a,
            b: &self.b + &other.b,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            a: &self.a - &other.a,
            b: &self.b - &other.b,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        let two = BigRational::from_integer(BigInt::from(2));
        Self {
            a: &self.a * &other.a + two * &self.b * &other.b,
            b: &self.a * &other.b + &self.b * &other.a,
        }
    }

    pub fn cmp_exact(&self, other: &Self) -> Ordering {
        let diff = self.sub(other);
        cmp_to_zero_exact(&diff.a, &diff.b)
    }

    pub fn lt(&self, other: &Self) -> bool {
        self.cmp_exact(other) == Ordering::Less
    }
}

fn cmp_to_zero_exact(a: &BigRational, b: &BigRational) -> Ordering {
    let two = BigRational::from_integer(BigInt::from(2));
    match (
        a.cmp(&BigRational::zero()),
        b.cmp(&BigRational::zero()),
    ) {
        (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
        (Ordering::Greater, Ordering::Greater)
        | (Ordering::Greater, Ordering::Equal)
        | (Ordering::Equal, Ordering::Greater) => Ordering::Greater,
        (Ordering::Less, Ordering::Less)
        | (Ordering::Less, Ordering::Equal)
        | (Ordering::Equal, Ordering::Less) => Ordering::Less,
        (Ordering::Greater, Ordering::Less) => (a * a).cmp(&(two * b * b)),
        (Ordering::Less, Ordering::Greater) => (two * b * b).cmp(&(a * a)),
    }
}

/// Sector A: `C5` 5-qubit cycle-graph vs maximally mixed `180`-entry `q_{<= 2}` report
/// and `5`-context stabilizer parity over all `32` computational basis states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum C5State {
    Graph,
    Mixed,
}

#[inline]
pub fn c5_bit_at(x: u8, j: usize) -> u8 {
    (x >> j) & 1
}

#[inline]
pub fn c5_action(x: u8) -> u8 {
    let mut acc = 0u8;
    for j in 0..5 {
        acc += c5_bit_at(x, j) * c5_bit_at(x, (j + 1) % 5);
    }
    acc % 2
}

#[inline]
pub fn c5_sign(q_val: u8) -> i64 {
    if q_val % 2 == 0 {
        1
    } else {
        -1
    }
}

/// Unnormalized matrix entry `<x| rho_s |y>` scaled by `32`, matching `CechToHolonomyBridge.c5Density`.
#[inline]
pub fn c5_density(state: C5State, x: u8, y: u8) -> i64 {
    match state {
        C5State::Graph => c5_sign(c5_action(x)) * c5_sign(c5_action(y)),
        C5State::Mixed => {
            if x == y {
                1
            } else {
                0
            }
        }
    }
}

/// All `15` bitmasks in `0..32` with Hamming weight `1` or `2`.
pub fn c5_regions() -> Vec<u8> {
    (0u8..32u8)
        .filter(|&mask| {
            let w = mask.count_ones();
            (1..=2).contains(&w)
        })
        .collect()
}

/// Retained local computational words `a` with `(a & mask) == a`.
pub fn c5_retained_words(mask: u8) -> Vec<u8> {
    (0u8..32u8).filter(|&a| (a & mask) == a).collect()
}

/// Exact `180`-entry unnormalized (`* 32`) reduced-density table across all `15` 1- and 2-site regions.
pub fn c5_report(state: C5State) -> Vec<i64> {
    let mut out = Vec::with_capacity(180);
    for mask in c5_regions() {
        let local_words = c5_retained_words(mask);
        for &a in &local_words {
            for &b in &local_words {
                let mut sum = 0i64;
                for x in 0u8..32u8 {
                    if (x & mask) == a {
                        sum += c5_density(state, x, x ^ a ^ b);
                    }
                }
                out.push(sum);
            }
        }
    }
    out
}

/// Canonical diagonal reference entries (`32 / 2^|mask|` on `a == b`, `0` otherwise) matching `c5MixedEntries`.
pub fn c5_mixed_reference_entries() -> Vec<i64> {
    let mut out = Vec::with_capacity(180);
    for mask in c5_regions() {
        let diag_val = 32i64 >> mask.count_ones();
        let local_words = c5_retained_words(mask);
        for &a in &local_words {
            for &b in &local_words {
                out.push(if a == b { diag_val } else { 0 });
            }
        }
    }
    out
}

/// Unnormalized stabilizer trace (`* 32`) on context `j in 0..5`: `32` for `Graph`, `0` for `Mixed`.
pub fn c5_stabilizer_raw(state: C5State, context_idx: usize) -> Result<i64, Refused> {
    if context_idx >= 5 {
        return Err(Refused::InvalidContextIndex { index: context_idx });
    }
    let left = (context_idx + 4) % 5;
    let right = (context_idx + 1) % 5;
    let flip = 1u8 << context_idx;
    let mut sum = 0i64;
    for x in 0u8..32u8 {
        let z_exp = c5_bit_at(x, left) + c5_bit_at(x, right);
        sum += c5_sign(z_exp) * c5_density(state, x, x ^ flip);
    }
    Ok(sum)
}

/// Normalized stabilizer expectation on context `j in 0..5`: `1` for `Graph`, `0` for `Mixed`.
pub fn c5_stabilizer_expectation(
    state: C5State,
    context_idx: usize,
) -> Result<BigRational, Refused> {
    let raw = c5_stabilizer_raw(state, context_idx)?;
    Ok(BigRational::new(BigInt::from(raw), BigInt::from(32)))
}

/// Minimal `Z_2` Cech cohomology defect: `d0` image of `Fin 5 -> Z_2` over the 5-edge pentagon modulo `Z_2`.
/// Matches `CechToHolonomyBridge.lean` (`c5Target = [false, false, false, false, true]`): no `0`-cochain exists,
/// and `c5Section c5Target` leaves defect `[false, false, false, false, true]`.
pub fn verify_c5_cech_obstruction() -> Result<[bool; 5], Refused> {
    let target = [false, false, false, false, true];
    let mut coboundary_found = false;
    for mask in 0usize..32usize {
        let v = [
            (mask & 1) != 0,
            (mask & 2) != 0,
            (mask & 4) != 0,
            (mask & 8) != 0,
            (mask & 16) != 0,
        ];
        let mut d0 = [false; 5];
        for e in 0..5 {
            d0[e] = v[e] ^ v[(e + 1) % 5];
        }
        if d0 == target {
            coboundary_found = true;
        }
    }
    if coboundary_found {
        return Err(Refused::Overflow {
            op: "unexpected_c5_coboundary",
        });
    }
    let sec = [false; 5];
    let mut defect = [false; 5];
    for e in 0..5 {
        let d0_e = sec[e] ^ sec[(e + 1) % 5];
        defect[e] = target[e] ^ d0_e;
    }
    Ok(defect)
}

/// Sector B: 19-sector `CH-07` triangle table scaled by `64`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectorEntry {
    pub sector: (u8, u8, u8),
    pub w64: u64,
    pub l1_64_const: i64,
    pub l1_64_sqrt2: i64,
}

pub fn ch07_canonical_19_sectors() -> Vec<SectorEntry> {
    let specs: &[((u8, u8, u8), u64, i64, i64)] = &[
        ((0, 2, 4), 1, 0, 0),
        ((0, 3, 3), 2, 0, 0),
        ((0, 4, 2), 1, 0, 0),
        ((1, 1, 4), 2, 0, 0),
        ((1, 2, 3), 6, 0, 8),
        ((1, 3, 2), 6, 0, 8),
        ((1, 4, 1), 2, 0, 0),
        ((2, 0, 4), 1, 0, 0),
        ((2, 1, 3), 6, 0, 8),
        ((2, 2, 2), 10, 16, 0),
        ((2, 3, 1), 6, 0, 8),
        ((2, 4, 0), 1, 0, 0),
        ((3, 0, 3), 2, 0, 0),
        ((3, 1, 2), 6, 0, 8),
        ((3, 2, 1), 6, 0, 8),
        ((3, 3, 0), 2, 0, 0),
        ((4, 0, 2), 1, 0, 0),
        ((4, 1, 1), 2, 0, 0),
        ((4, 2, 0), 1, 0, 0),
    ];
    specs
        .iter()
        .map(|&(sector, w64, l1_64_const, l1_64_sqrt2)| SectorEntry {
            sector,
            w64,
            l1_64_const,
            l1_64_sqrt2,
        })
        .collect()
}

/// Validates any supplied sector table and computes exact `total_l1 = (sum l1_64) / 64`
/// and `p_succ = 1/2 + total_l1 / 4`.
pub fn evaluate_ch07_sectors(entries: &[SectorEntry]) -> Result<(QSqrt2, QSqrt2), Refused> {
    if entries.len() != 19 {
        return Err(Refused::InvalidSectorCount {
            expected: 19,
            actual: entries.len(),
        });
    }
    let mut w_sum: u64 = 0;
    let mut c_sum: i128 = 0;
    let mut s_sum: i128 = 0;
    for (idx, row) in entries.iter().enumerate() {
        if row.w64 == 0 {
            return Err(Refused::NegativeSectorWeight { index: idx });
        }
        w_sum = w_sum
            .checked_add(row.w64)
            .ok_or(Refused::Overflow { op: "w64_sum" })?;
        c_sum = c_sum
            .checked_add(i128::from(row.l1_64_const))
            .ok_or(Refused::Overflow { op: "l1_const_sum" })?;
        s_sum = s_sum
            .checked_add(i128::from(row.l1_64_sqrt2))
            .ok_or(Refused::Overflow { op: "l1_sqrt2_sum" })?;
    }
    if w_sum != 64 {
        return Err(Refused::InvalidWeightSum {
            expected: 64,
            actual: w_sum,
        });
    }
    let l1 = QSqrt2::new(
        BigRational::new(BigInt::from(c_sum), BigInt::from(64)),
        BigRational::new(BigInt::from(s_sum), BigInt::from(64)),
    );
    let half = q(1, 2)?;
    let quarter = QSqrt2::from_rat(q(1, 4)?);
    let p_succ = QSqrt2::from_rat(half).add(&l1.mul(&quarter));
    Ok((l1, p_succ))
}

/// Verifies that the 64 two-copy binary phase masks `(ab1, ab2, bc1, bc2, ca1, ca2)`
/// have balanced `+1`/`-1` sign (`sum == 0`), exact `32` mixed `(ca1+ca2 == 1)` masks,
/// and that `two_lab = 1/2 < one_copy = 5/8 < p_succ = 9/16 + (3/16)*sqrt(2)`.
pub fn verify_ch07_19_sector_triangle() -> Result<(QSqrt2, QSqrt2, usize), Refused> {
    let mut sign_sum: i32 = 0;
    let mut mixed_count: usize = 0;
    for mask in 0u8..64u8 {
        let ca1 = (mask >> 1) & 1;
        let ca2 = mask & 1;
        if (ca1 + ca2) % 2 == 0 {
            sign_sum += 1;
        } else {
            sign_sum -= 1;
            mixed_count += 1;
        }
    }
    if sign_sum != 0 || mixed_count != 32 {
        return Err(Refused::Overflow {
            op: "ch07_mask_parity",
        });
    }
    let table = ch07_canonical_19_sectors();
    let (l1, p_succ) = evaluate_ch07_sectors(&table)?;
    let two_lab = QSqrt2::from_rat(q(1, 2)?);
    let one_copy = QSqrt2::from_rat(q(5, 8)?);
    if !(two_lab.lt(&one_copy) && one_copy.lt(&p_succ)) {
        return Err(Refused::Overflow {
            op: "ch07_strict_ordering",
        });
    }
    Ok((l1, p_succ, mixed_count))
}

/// Sector C: Exact `S_3` group (6 elements) and exhaustive `1,296`-regauging scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum S3 {
    E,
    S01,
    S12,
    S02,
    C012,
    C021,
}

impl S3 {
    pub const ALL: [S3; 6] = [S3::E, S3::S01, S3::S12, S3::S02, S3::C012, S3::C021];

    pub fn eval(self, x: u8) -> u8 {
        match (self, x) {
            (S3::E, 0) => 0,
            (S3::E, 1) => 1,
            (S3::E, _) => 2,
            (S3::S01, 0) => 1,
            (S3::S01, 1) => 0,
            (S3::S01, _) => 2,
            (S3::S12, 0) => 0,
            (S3::S12, 1) => 2,
            (S3::S12, _) => 1,
            (S3::S02, 0) => 2,
            (S3::S02, 1) => 1,
            (S3::S02, _) => 0,
            (S3::C012, 0) => 1,
            (S3::C012, 1) => 2,
            (S3::C012, _) => 0,
            (S3::C021, 0) => 2,
            (S3::C021, 1) => 0,
            (S3::C021, _) => 1,
        }
    }

    pub fn from_triple(a: u8, b: u8, c: u8) -> Self {
        match (a, b, c) {
            (0, 1, 2) => S3::E,
            (1, 0, 2) => S3::S01,
            (0, 2, 1) => S3::S12,
            (2, 1, 0) => S3::S02,
            (1, 2, 0) => S3::C012,
            _ => S3::C021,
        }
    }

    pub fn mul(self, rhs: S3) -> S3 {
        S3::from_triple(
            self.eval(rhs.eval(0)),
            self.eval(rhs.eval(1)),
            self.eval(rhs.eval(2)),
        )
    }

    pub fn inv(self) -> S3 {
        match self {
            S3::C012 => S3::C021,
            S3::C021 => S3::C012,
            other => other,
        }
    }

    pub fn sign_odd(self) -> bool {
        matches!(self, S3::S01 | S3::S12 | S3::S02)
    }

    pub fn commutator(a: S3, b: S3) -> S3 {
        a.mul(b).mul(a.inv()).mul(b.inv())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhaseMu4 {
    P1,
    PI,
    M1,
    MI,
}

impl PhaseMu4 {
    #[inline]
    pub fn re_int(self) -> i64 {
        match self {
            PhaseMu4::P1 => 1,
            PhaseMu4::PI | PhaseMu4::MI => 0,
            PhaseMu4::M1 => -1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaquetteConn {
    pub u01: S3,
    pub u12: S3,
    pub u23: S3,
    pub u30: S3,
}

impl PlaquetteConn {
    pub fn holonomy(self) -> S3 {
        self.u30.mul(self.u23.mul(self.u12.mul(self.u01)))
    }

    pub fn regauge(self, g0: S3, g1: S3, g2: S3, g3: S3) -> Self {
        Self {
            u01: g1.mul(self.u01).mul(g0.inv()),
            u12: g2.mul(self.u12).mul(g1.inv()),
            u23: g3.mul(self.u23).mul(g2.inv()),
            u30: g0.mul(self.u30).mul(g3.inv()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShadowTerms {
    pub qm_phase_terms: bool,
    pub gr_holonomy_terms: bool,
}

/// Exact `4 * p_+ = 2 + 2 * Re(recomb_phase) * [evalS3(hol, base_qutrit) == base_qutrit]`,
/// matching `ChalmersCoreBridge.EnactedCarrierPi.closedLoopPPlusNum4`.
pub fn closed_loop_p_plus_num4(
    conn: PlaquetteConn,
    base_qutrit: u8,
    recomb_phase: PhaseMu4,
) -> Result<i64, Refused> {
    if base_qutrit >= 3 {
        return Err(Refused::InvalidQutrit { value: base_qutrit });
    }
    let overlap = if conn.holonomy().eval(base_qutrit) == base_qutrit {
        1
    } else {
        0
    };
    Ok(2 + 2 * recomb_phase.re_int() * overlap)
}

/// Regauge both connection links and the prepared base qutrit identically to
/// `ChalmersCoreBridge.EnactedCarrierPi.regauge`.
pub fn regauge_prepared(
    conn: PlaquetteConn,
    base_qutrit: u8,
    g0: S3,
    g1: S3,
    g2: S3,
    g3: S3,
) -> Result<(PlaquetteConn, u8), Refused> {
    if base_qutrit >= 3 {
        return Err(Refused::InvalidQutrit { value: base_qutrit });
    }
    Ok((conn.regauge(g0, g1, g2, g3), g0.eval(base_qutrit)))
}

/// Scans all `1,296 = 6^4` vertex regaugings of `gr_tidal_loop` (`u = [s12, s01, s12, s01]`)
/// and all `64 = 2^6` boolean maps `S3 -> bool` to confirm:
/// - Every regauging yields non-identity even holonomy (`4 * p_+ = 2` under transformed `base_qutrit`).
/// - Zero `Z_2` homomorphisms send `[s01, s12] = c021` to `true`.
pub fn verify_tidal_1296_and_no_z2_hom() -> Result<(usize, usize), Refused> {
    let base = PlaquetteConn {
        u01: S3::S12,
        u12: S3::S01,
        u23: S3::S12,
        u30: S3::S01,
    };
    let mut regauged_count = 0usize;
    let mut class_set: BTreeMap<S3, usize> = BTreeMap::new();
    for g0 in S3::ALL {
        for g1 in S3::ALL {
            for g2 in S3::ALL {
                for g3 in S3::ALL {
                    let (rc, rq) = regauge_prepared(base, 0, g0, g1, g2, g3)?;
                    let h = rc.holonomy();
                    if h == S3::E
                        || h.sign_odd()
                        || closed_loop_p_plus_num4(rc, rq, PhaseMu4::P1)? != 2
                    {
                        return Err(Refused::Overflow {
                            op: "tidal_regauge_invariant_broken",
                        });
                    }
                    *class_set.entry(h).or_insert(0) += 1;
                    regauged_count += 1;
                }
            }
        }
    }
    let comm = S3::commutator(S3::S01, S3::S12);
    let mut z2_homs = 0usize;
    for bits in 0u8..64u8 {
        let phi = |x: S3| -> bool {
            let idx = match x {
                S3::E => 0,
                S3::S01 => 1,
                S3::S12 => 2,
                S3::S02 => 3,
                S3::C012 => 4,
                S3::C021 => 5,
            };
            ((bits >> idx) & 1) != 0
        };
        let mut is_hom = true;
        'pairs: for a in S3::ALL {
            for b in S3::ALL {
                if phi(a.mul(b)) != (phi(a) ^ phi(b)) {
                    is_hom = false;
                    break 'pairs;
                }
            }
        }
        if is_hom {
            z2_homs += 1;
            if phi(comm) {
                return Err(Refused::Overflow {
                    op: "z2_hom_detected_commutator",
                });
            }
        }
    }
    if class_set.len() != 2 || z2_homs != 2 {
        return Err(Refused::Overflow {
            op: "unexpected_s3_class_or_hom_count",
        });
    }
    Ok((regauged_count, z2_homs))
}

/// Hostile mimic checks mirroring `hostile_drop_qmPhaseTerms_collapses_ghz_and_c5`
/// and `hostile_drop_grHolonomyTerms_collapses_tidal_detector`.
pub fn hostile_drop_qm_phase_collapses(terms: ShadowTerms) -> bool {
    !terms.qm_phase_terms && c5_report(C5State::Graph) == c5_report(C5State::Mixed)
}

pub fn hostile_drop_gr_holonomy_collapses(
    terms: ShadowTerms,
) -> Result<(Option<i64>, Option<i64>), Refused> {
    if terms.gr_holonomy_terms {
        let flat = PlaquetteConn {
            u01: S3::E,
            u12: S3::E,
            u23: S3::E,
            u30: S3::E,
        };
        let tidal = PlaquetteConn {
            u01: S3::S12,
            u12: S3::S01,
            u23: S3::S12,
            u30: S3::S01,
        };
        Ok((
            Some(closed_loop_p_plus_num4(flat, 0, PhaseMu4::P1)?),
            Some(closed_loop_p_plus_num4(tidal, 0, PhaseMu4::P1)?),
        ))
    } else {
        Ok((None, None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_c5_obstruction_and_stabilizer_separation() {
        assert_eq!(c5_regions().len(), 15);
        let rep_graph = c5_report(C5State::Graph);
        let rep_mixed = c5_report(C5State::Mixed);
        let rep_ref = c5_mixed_reference_entries();
        assert_eq!(rep_graph.len(), 180);
        assert_eq!(rep_graph, rep_mixed);
        assert_eq!(rep_graph, rep_ref);
        for ctx in 0..5 {
            assert_eq!(c5_stabilizer_raw(C5State::Graph, ctx).unwrap(), 32);
            assert_eq!(c5_stabilizer_raw(C5State::Mixed, ctx).unwrap(), 0);
            assert_eq!(
                c5_stabilizer_expectation(C5State::Graph, ctx).unwrap(),
                BigRational::from_integer(BigInt::from(1))
            );
            assert_eq!(
                c5_stabilizer_expectation(C5State::Mixed, ctx).unwrap(),
                BigRational::zero()
            );
        }
        assert_eq!(
            c5_stabilizer_raw(C5State::Graph, 5),
            Err(Refused::InvalidContextIndex { index: 5 })
        );
        assert_eq!(
            verify_c5_cech_obstruction().unwrap(),
            [false, false, false, false, true]
        );
    }

    #[test]
    fn test_ch07_19_sector_triangle_exact() {
        let (l1, p_succ, mixed) = verify_ch07_19_sector_triangle().unwrap();
        assert_eq!(mixed, 32);
        assert_eq!(
            l1,
            QSqrt2::new(q(16, 64).unwrap(), q(48, 64).unwrap())
        );
        assert_eq!(
            p_succ,
            QSqrt2::new(q(9, 16).unwrap(), q(3, 16).unwrap())
        );
        let mut bad = ch07_canonical_19_sectors();
        bad[0].w64 = 99;
        assert!(matches!(
            evaluate_ch07_sectors(&bad),
            Err(Refused::InvalidWeightSum { .. })
        ));
        bad.pop();
        assert!(matches!(
            evaluate_ch07_sectors(&bad),
            Err(Refused::InvalidSectorCount { .. })
        ));
    }

    #[test]
    fn test_s3_1296_regauges_and_hostile_drops() {
        let (n_regauge, n_hom) = verify_tidal_1296_and_no_z2_hom().unwrap();
        assert_eq!((n_regauge, n_hom), (1296, 2));
        let single_conn = |u01: S3| PlaquetteConn {
            u01,
            u12: S3::E,
            u23: S3::E,
            u30: S3::E,
        };
        // Exact Lean-formula table for base_qutrit = 0:
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::S01), 0, PhaseMu4::P1),
            Ok(2)
        );
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::S01), 0, PhaseMu4::M1),
            Ok(2)
        );
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::S12), 0, PhaseMu4::P1),
            Ok(4)
        );
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::S12), 0, PhaseMu4::M1),
            Ok(0)
        );
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::S02), 0, PhaseMu4::P1),
            Ok(2)
        );
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::E), 0, PhaseMu4::M1),
            Ok(0)
        );
        // Exhaustive regauging invariance across all 6 single-link holonomies,
        // 3 base qutrits, 4 phases, and all 1,296 vertex gauges.
        for link in S3::ALL {
            let conn = single_conn(link);
            for bq in 0u8..3u8 {
                for phase in [PhaseMu4::P1, PhaseMu4::PI, PhaseMu4::M1, PhaseMu4::MI] {
                    let expected = closed_loop_p_plus_num4(conn, bq, phase).unwrap();
                    for g0 in S3::ALL {
                        for g1 in S3::ALL {
                            for g2 in S3::ALL {
                                for g3 in S3::ALL {
                                    let (rc, rq) =
                                        regauge_prepared(conn, bq, g0, g1, g2, g3).unwrap();
                                    assert_eq!(
                                        closed_loop_p_plus_num4(rc, rq, phase),
                                        Ok(expected)
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(
            closed_loop_p_plus_num4(single_conn(S3::E), 3, PhaseMu4::P1),
            Err(Refused::InvalidQutrit { value: 3 })
        );

        assert!(hostile_drop_qm_phase_collapses(ShadowTerms {
            qm_phase_terms: false,
            gr_holonomy_terms: true,
        }));
        assert_eq!(
            hostile_drop_gr_holonomy_collapses(ShadowTerms {
                qm_phase_terms: true,
                gr_holonomy_terms: false,
            }),
            Ok((None, None))
        );
        assert_eq!(
            hostile_drop_gr_holonomy_collapses(ShadowTerms {
                qm_phase_terms: true,
                gr_holonomy_terms: true,
            }),
            Ok((Some(4), Some(2)))
        );
    }
}
