//! Slice 1 near the Fourier–Diţă family. Exact rationals only.
//!
//! Certified on the monomial disjunct: if some transition of two orthonormal
//! bases has one squared modulus `1` in each row and column and zeros
//! elsewhere, every one of those 36 deviations from `1/6` is `1/6` or `5/6`,
//! so the selector's entry exceeds `ε = 1/1_000_000`. Stage 1 is multiplication
//! by a rational unit-modulus phase (`norm_sq = 1`) and conjugation; both
//! preserve `norm_sq`. FOURIER-TRANSPORT is that equality of deviations.
//!
//! Not certified: a transition entrywise within `±1/1000` of `F^T(a,b)`. The
//! squared tube around `1/√6` still contains `1/6`, so proximity does not force
//! a deviation above `ε` on that entry. Collar slack `1/4_000_000` compares
//! radii and is below `ε`. The cover prefix field `"min_margin"` is
//! `15/549755813888` (`15/2^39`). That header field is below `ε`. It is not a
//! walk of every leaf `"margin"`. `1/40_000 > ε` is arithmetic, not a gap read
//! off the cover. One overlap `1/2` clears scale `2^28`. The zero overlap does not.
//! This module does not state a gap for every quartet in `U(6)^4`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

pub const SCALE_EXP: u32 = 28;

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Certified collar radius `eps_cert = 3/2000`.
pub fn eps_cert() -> BigRational {
    rat(3, 2000)
}

/// Transported box radius `eps_target = 1/1000`.
pub fn eps_target() -> BigRational {
    rat(1, 1000)
}

/// Selector threshold on a monomial transition. Not a gap for every quartet.
pub fn eps_fourier() -> BigRational {
    rat(1, 1_000_000)
}

/// `(3/2000)^2 - 2(1/1000)^2`. A comparison of collar radii, not an overlap gap.
pub fn collar_slack() -> BigRational {
    let cert = eps_cert();
    let target = eps_target();
    &cert * &cert - (rat(2, 1) * &target * &target)
}

/// The note's comparison value `1/40_000`. Not derived from the cover JSON.
pub fn note_comparison_one_over_40000() -> BigRational {
    rat(1, 40_000)
}

/// Prefix JSON field `"min_margin":{"num":"15","den":"549755813888"}`, equal to `15/2^39`.
///
/// This is the header field. It is not a walk of every leaf `"margin"`.
pub fn declared_header_min_margin() -> BigRational {
    rat(15, 549_755_813_888)
}

/// Greatest multiple of `2^{-scale}` that does not exceed `value`, in units of that quantum.
pub fn dyadic_lower_units(value: &BigRational, scale_exp: u32) -> BigInt {
    let scaled_num = value.numer() * (BigInt::from(1u32) << scale_exp);
    scaled_num.div_floor(value.denom())
}

/// A positive rational clears zero at this scale when its dyadic lower bound is at least one unit.
pub fn clears_zero_at_scale(value: &BigRational, scale_exp: u32) -> bool {
    value.is_positive() && dyadic_lower_units(value, scale_exp) >= BigInt::from(1u32)
}

/// One overlap `1/2`.
pub fn sample_non_ortho_overlap() -> BigRational {
    rat(1, 2)
}

pub fn sample_non_ortho_clears_zero() -> bool {
    clears_zero_at_scale(&sample_non_ortho_overlap(), SCALE_EXP)
}

/// `(2449/6000)^2 < 1/6 < (2450/6000)^2`. The tube around `1/√6` contains `1/6`.
pub fn near_fourier_square_enclosure_contains_sixth() -> bool {
    let lo = rat(2449, 6000);
    let hi = rat(2450, 6000);
    let sixth = rat(1, 6);
    &lo * &lo < sixth && sixth < &hi * &hi
}

/// `true` only when every rational in `[lo, hi]` misses `1/6` by more than `ε`.
///
/// An interval that contains `1/6` does not force that gap.
pub fn squared_interval_forces_eps(lo: &BigRational, hi: &BigRational) -> bool {
    if lo > hi {
        return false;
    }
    let sixth = rat(1, 6);
    let eps = eps_fourier();
    hi < &(sixth.clone() - &eps) || lo > &(sixth + eps)
}

pub fn fourier_model_tube_forces_eps() -> bool {
    let lo = rat(2449, 6000);
    let hi = rat(2450, 6000);
    squared_interval_forces_eps(&(&lo * &lo), &(&hi * &hi))
}

/// First `"min_margin"` object in a cover prefix. `None` if the prefix has no such object.
pub fn min_margin_in_cover_prefix(prefix: &str) -> Option<BigRational> {
    let key = "\"min_margin\":{\"num\":\"";
    let rest = prefix.get(prefix.find(key)? + key.len()..)?;
    let num_end = rest.find('"')?;
    let num = rest[..num_end].parse::<BigInt>().ok()?;
    let after = rest.get(num_end..)?;
    let den_key = "\",\"den\":\"";
    if !after.starts_with(den_key) {
        return None;
    }
    let den_rest = &after[den_key.len()..];
    let den_end = den_rest.find('"')?;
    if !den_rest[den_end..].starts_with("\"}") {
        return None;
    }
    let den = den_rest[..den_end].parse::<BigInt>().ok()?;
    if den <= BigInt::from(0) {
        return None;
    }
    Some(BigRational::new(num, den))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RatComplex {
    pub re: BigRational,
    pub im: BigRational,
}

impl RatComplex {
    pub fn new(re: BigRational, im: BigRational) -> Self {
        Self { re, im }
    }

    pub fn real(re: BigRational) -> Self {
        Self {
            re,
            im: BigRational::zero(),
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: -self.im.clone(),
        }
    }

    pub fn norm_sq(&self) -> BigRational {
        &self.re * &self.re + &self.im * &self.im
    }
}

/// Column-major basis: `columns[j][k]` is coordinate `k` of column `j`.
pub type Basis6 = [[RatComplex; 6]; 6];

pub fn column_inner(left: &Basis6, right: &Basis6, i: usize, j: usize) -> RatComplex {
    let mut re = BigRational::zero();
    let mut im = BigRational::zero();
    for k in 0..6 {
        let u = left[i][k].conj();
        let v = &right[j][k];
        re += &u.re * &v.re - &u.im * &v.im;
        im += &u.re * &v.im + &u.im * &v.re;
    }
    RatComplex::new(re, im)
}

pub fn squared_overlap_deviation(left: &Basis6, right: &Basis6, i: usize, j: usize) -> BigRational {
    (column_inner(left, right, i, j).norm_sq() - rat(1, 6)).abs()
}

pub fn squared_moduli(left: &Basis6, right: &Basis6) -> [[BigRational; 6]; 6] {
    std::array::from_fn(|i| std::array::from_fn(|j| column_inner(left, right, i, j).norm_sq()))
}

fn line_is_monomial<'a>(get: impl Fn(usize) -> &'a BigRational) -> bool {
    let mut ones = 0u8;
    for k in 0..6 {
        let value = get(k);
        if *value == rat(1, 1) {
            ones += 1;
        } else if !value.is_zero() {
            return false;
        }
    }
    ones == 1
}

/// One `1` and five `0`s in every row and every column of squared moduli.
pub fn transition_is_monomial(moduli: &[[BigRational; 6]; 6]) -> bool {
    (0..6).all(|i| line_is_monomial(|j| &moduli[i][j]))
        && (0..6).all(|j| line_is_monomial(|i| &moduli[i][j]))
}

pub fn basis_is_orthonormal(basis: &Basis6) -> bool {
    (0..6).all(|i| {
        (0..6).all(|j| {
            let got = column_inner(basis, basis, i, j).norm_sq();
            if i == j {
                got == rat(1, 1)
            } else {
                got.is_zero()
            }
        })
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MonomialSelection {
    pub r: u8,
    pub s: u8,
    pub i: u8,
    pub j: u8,
    pub deviation: BigRational,
}

/// Lex-first modulus-`1` entry of the lex-first monomial transition.
///
/// `None` when no pair is an orthonormal monomial transition. A near-Fourier
/// pair is not accepted here: exact Fourier entries square to `1/6`, not `0` or `1`.
pub fn select_monomial_gap(bases: &[Basis6; 4]) -> Option<MonomialSelection> {
    for r in 0..4 {
        if !basis_is_orthonormal(&bases[r]) {
            continue;
        }
        for s in (r + 1)..4 {
            if !basis_is_orthonormal(&bases[s]) {
                continue;
            }
            let moduli = squared_moduli(&bases[r], &bases[s]);
            if !transition_is_monomial(&moduli) {
                continue;
            }
            for (i, row) in moduli.iter().enumerate() {
                for (j, entry) in row.iter().enumerate() {
                    if *entry == rat(1, 1) {
                        return Some(MonomialSelection {
                            r: r as u8,
                            s: s as u8,
                            i: i as u8,
                            j: j as u8,
                            deviation: (entry - rat(1, 6)).abs(),
                        });
                    }
                }
            }
        }
    }
    None
}

pub fn identity_basis() -> Basis6 {
    let zero = RatComplex::real(BigRational::zero());
    let mut columns: Basis6 = std::array::from_fn(|_| std::array::from_fn(|_| zero.clone()));
    for (k, column) in columns.iter_mut().enumerate() {
        column[k] = RatComplex::real(rat(1, 1));
    }
    columns
}

pub fn swap01_basis() -> Basis6 {
    let mut basis = identity_basis();
    basis.swap(0, 1);
    basis
}

/// Rotation in the coordinate plane `(axis0, axis1)` by a rational cosine and sine.
pub fn plane_rotation(
    axis0: usize,
    axis1: usize,
    c_n: i64,
    c_d: i64,
    s_n: i64,
    s_d: i64,
) -> Basis6 {
    let mut basis = identity_basis();
    let c = rat(c_n, c_d);
    let s = rat(s_n, s_d);
    basis[axis0][axis0] = RatComplex::real(c.clone());
    basis[axis0][axis1] = RatComplex::real(s.clone());
    basis[axis1][axis0] = RatComplex::real(-s);
    basis[axis1][axis1] = RatComplex::real(c);
    basis
}

fn rc(re_n: i64, re_d: i64, im_n: i64, im_d: i64) -> RatComplex {
    RatComplex::new(rat(re_n, re_d), rat(im_n, im_d))
}

/// Rational midpoint model of normalized `F^T(0,0)`. Not an exact unitary.
pub fn rational_fourier_dita_00() -> Basis6 {
    let one = rc(4899, 12000, 0, 1);
    let omega = rc(-4899, 24000, 2829, 8000);
    let omega2 = rc(-4899, 24000, -2829, 8000);
    let block = [
        [one.clone(), one.clone(), one.clone()],
        [one.clone(), omega.clone(), omega2.clone()],
        [one, omega2, omega],
    ];
    let zero = RatComplex::real(BigRational::zero());
    let mut columns: Basis6 = std::array::from_fn(|_| std::array::from_fn(|_| zero.clone()));
    for row in 0..3 {
        for col in 0..3 {
            let value = block[row][col].clone();
            columns[col][row] = value.clone();
            columns[col + 3][row] = value.clone();
            columns[col][row + 3] = value.clone();
            columns[col + 3][row + 3] = RatComplex::new(-value.re, -value.im);
        }
    }
    columns
}

/// `1414^2 < 2·1000^2 < 1415^2`, so `1414/1000 < √2 < 1415/1000`.
fn sqrt2_thousandth_bounds_hold() -> bool {
    let two_lo = BigInt::from(1414i32) * BigInt::from(1414i32);
    let two_hi = BigInt::from(1415i32) * BigInt::from(1415i32);
    let two_million = BigInt::from(2i32) * BigInt::from(1_000_000i32);
    two_lo < two_million && two_million < two_hi
}

/// Integer evidence that `2449/1000 < √6 < 2450/1000` and `1414/1000 < √2 < 1415/1000`.
pub fn sqrt_integer_bounds_hold() -> bool {
    let six_lo = BigInt::from(2449i32) * BigInt::from(2449i32);
    let six_hi = BigInt::from(2450i32) * BigInt::from(2450i32);
    let million = BigInt::from(1_000_000i32);
    six_lo < BigInt::from(6i32) * &million
        && six_hi > BigInt::from(6i32) * &million
        && sqrt2_thousandth_bounds_hold()
}

fn in_closed(value: &BigRational, lo: BigRational, hi: BigRational, tol: &BigRational) -> bool {
    lo <= *value && *value <= hi && &hi - &lo <= *tol
}

/// Real parts use the square enclosure of `1/6`. Imaginary parts use `√2` only.
///
/// `(2449/6000)^2 < 1/6 < (2450/6000)^2` gates the real endpoints and the halves
/// of those same endpoints, and it places `1/√6` inside `[2449/6000, 2450/6000]`.
/// The `√6` thousandth bounds are not this gate. They place `1/√6` in
/// `(1000/2450, 1000/2449)`, and `1000/2450 < 2449/6000`, so that interval is
/// not a proof of membership in the enclosure. `sqrt2_thousandth_bounds_hold`
/// gates `√2/4 ∈ [1414/4000, 1415/4000]`.
pub fn fourier_model_within_target(model: &Basis6) -> bool {
    if !near_fourier_square_enclosure_contains_sixth() {
        return false;
    }
    if !sqrt2_thousandth_bounds_hold() {
        return false;
    }
    let tol = eps_target();
    let one_lo = rat(2449, 6000);
    let one_hi = rat(2450, 6000);
    let half_mag_lo = one_lo.clone() / rat(2, 1);
    let half_mag_hi = one_hi.clone() / rat(2, 1);
    let half_lo = -half_mag_hi;
    let half_hi = -half_mag_lo;
    let imag_lo = rat(1414, 4000);
    let imag_hi = rat(1415, 4000);
    let zero = BigRational::zero();
    for (col, column) in model.iter().enumerate() {
        for (row, entry) in column.iter().enumerate() {
            let br = row % 3;
            let bc = col % 3;
            let neg = row >= 3 && col >= 3;
            let (re_lo, re_hi, im_lo, im_hi) = match (br, bc, neg) {
                (1, 1, false) | (2, 2, false) => (
                    half_lo.clone(),
                    half_hi.clone(),
                    imag_lo.clone(),
                    imag_hi.clone(),
                ),
                (1, 2, false) | (2, 1, false) => (
                    half_lo.clone(),
                    half_hi.clone(),
                    -imag_hi.clone(),
                    -imag_lo.clone(),
                ),
                (1, 1, true) | (2, 2, true) => (
                    -half_hi.clone(),
                    -half_lo.clone(),
                    -imag_hi.clone(),
                    -imag_lo.clone(),
                ),
                (1, 2, true) | (2, 1, true) => (
                    -half_hi.clone(),
                    -half_lo.clone(),
                    imag_lo.clone(),
                    imag_hi.clone(),
                ),
                (_, _, false) => (one_lo.clone(), one_hi.clone(), zero.clone(), zero.clone()),
                (_, _, true) => (-one_hi.clone(), -one_lo.clone(), zero.clone(), zero.clone()),
            };
            if !in_closed(&entry.re, re_lo, re_hi, &tol)
                || !in_closed(&entry.im, im_lo, im_hi, &tol)
            {
                return false;
            }
        }
    }
    true
}

/// Right and left signs in `{±1}`. Any other sign is rejected because it is not unit modulus.
pub fn apply_unit_phases(basis: &Basis6, row_sign: &[i8; 6], col_sign: &[i8; 6]) -> Option<Basis6> {
    if row_sign.iter().any(|s| *s != 1 && *s != -1) || col_sign.iter().any(|s| *s != 1 && *s != -1)
    {
        return None;
    }
    let phased = std::array::from_fn(|col| {
        std::array::from_fn(|row| {
            let sign = i64::from(row_sign[row]) * i64::from(col_sign[col]);
            let entry = &basis[col][row];
            RatComplex::new(
                &entry.re * BigRational::from_integer(BigInt::from(sign)),
                &entry.im * BigRational::from_integer(BigInt::from(sign)),
            )
        })
    });
    Some(phased)
}

/// Multiply by a rational complex phase. `None` unless `phase.norm_sq() = 1`.
pub fn mul_rational_unit(phase: &RatComplex, z: &RatComplex) -> Option<RatComplex> {
    if phase.norm_sq() != rat(1, 1) {
        return None;
    }
    Some(RatComplex::new(
        &phase.re * &z.re - &phase.im * &z.im,
        &phase.re * &z.im + &phase.im * &z.re,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Read;

    fn monomial_quartet() -> [Basis6; 4] {
        [
            identity_basis(),
            swap01_basis(),
            plane_rotation(2, 3, 3, 5, 4, 5),
            plane_rotation(4, 5, 5, 13, 12, 13),
        ]
    }

    fn nonmonomial_quartet() -> [Basis6; 4] {
        [
            plane_rotation(0, 1, 3, 5, 4, 5),
            plane_rotation(2, 3, 3, 5, 4, 5),
            plane_rotation(4, 5, 5, 13, 12, 13),
            plane_rotation(0, 1, 5, 13, 12, 13),
        ]
    }

    #[test]
    fn stage0_radius_arithmetic_is_not_an_overlap_gap() {
        let slack = collar_slack();
        assert_eq!(slack, rat(1, 4_000_000));
        assert!(slack.is_positive());
        assert!(slack < eps_fourier());
        assert!(rat(2, 1) * eps_target() * eps_target() < eps_cert() * eps_cert());
        let comparison = note_comparison_one_over_40000();
        assert_eq!(comparison, rat(25, 1_000_000));
        assert!(comparison > eps_fourier());
        assert!(comparison != slack);
        assert!(sqrt_integer_bounds_hold());
        assert!(near_fourier_square_enclosure_contains_sixth());
        assert!(!fourier_model_tube_forces_eps());
        assert!(squared_interval_forces_eps(&rat(0, 1), &rat(0, 1)));
        assert!(!squared_interval_forces_eps(&rat(1, 6), &rat(1, 6)));
    }

    #[test]
    fn declared_header_min_margin_is_below_eps() {
        let path = lean_mub_dir().join("dita_torus_global_cover.json");
        let mut file = std::fs::File::open(&path)
            .unwrap_or_else(|err| panic!("open {}: {err}", path.display()));
        let file_len = file.metadata().expect("cover metadata").len();
        assert!(file_len > 800, "cover length {file_len}");
        let mut prefix = [0u8; 800];
        let n = file.read(&mut prefix).expect("read prefix");
        assert_eq!(n, 800);
        let text = std::str::from_utf8(&prefix[..n]).expect("utf8 prefix");
        let parsed = min_margin_in_cover_prefix(text).expect("min_margin in prefix");
        assert_eq!(parsed, declared_header_min_margin());
        assert_eq!(*parsed.denom(), BigInt::from(1u32) << 39);
        assert!(parsed.is_positive());
        assert!(parsed < eps_fourier());
        assert!(min_margin_in_cover_prefix("no key").is_none());
        assert!(min_margin_in_cover_prefix(r#""min_margin":{"num":"15","den":"2""#).is_none());
        assert!(min_margin_in_cover_prefix(r#""min_margin":{"num":"15","den":"0"}"#).is_none());
        assert!(min_margin_in_cover_prefix(r#""min_margin":{"num":"15","den":"-2"}"#).is_none());
    }

    #[test]
    fn one_half_sample_clears_scale_and_zero_does_not() {
        let mut dot = 0i64;
        let mut left_norm = 0i64;
        let mut right_norm = 0i64;
        let left = [1i64, 0, 0, 0, 0, 0];
        let right_vec = [1i64, 1, 0, 0, 0, 0];
        for k in 0..6 {
            dot += left[k] * right_vec[k];
            left_norm += left[k] * left[k];
            right_norm += right_vec[k] * right_vec[k];
        }
        let sample = rat(dot * dot, left_norm * right_norm);
        assert_eq!(sample, sample_non_ortho_overlap());
        assert_eq!(SCALE_EXP, 28);
        assert!(sample_non_ortho_clears_zero());
        assert_eq!(dyadic_lower_units(&sample, 28), BigInt::from(1u32) << 27);
        assert!(!clears_zero_at_scale(&rat(0, 1), SCALE_EXP));
    }

    #[test]
    fn monomial_transition_gap_and_nonmonomial_quartet_has_none() {
        let mono = monomial_quartet();
        for basis in &mono {
            assert!(basis_is_orthonormal(basis));
        }
        let moduli = squared_moduli(&mono[0], &mono[1]);
        assert!(transition_is_monomial(&moduli));
        for row in &moduli {
            for entry in row {
                let deviation = (entry - rat(1, 6)).abs();
                assert!(deviation == rat(1, 6) || deviation == rat(5, 6));
                assert!(deviation > eps_fourier());
            }
        }
        let picked = select_monomial_gap(&mono).expect("identity/swap is monomial");
        assert_eq!((picked.r, picked.s, picked.i, picked.j), (0, 1, 0, 1));
        let recomputed = squared_overlap_deviation(
            &mono[picked.r as usize],
            &mono[picked.s as usize],
            picked.i as usize,
            picked.j as usize,
        );
        assert_eq!(picked.deviation, recomputed);
        assert_eq!(picked.deviation, rat(5, 6));
        assert!(picked.deviation > eps_fourier());

        // swap01 column 1 is supported at row 0. A row sign of -1 there flips that entry.
        let source = &mono[1];
        let entry = &source[1][0];
        assert_eq!(entry.re, rat(1, 1));
        let phased = apply_unit_phases(source, &[-1, 1, 1, 1, 1, 1], &[1, 1, 1, 1, 1, 1])
            .expect("unit signs");
        let flipped = &phased[1][0];
        assert_eq!(flipped.re, -entry.re.clone());
        assert_eq!(flipped.im, -entry.im.clone());
        assert_ne!(flipped.re, entry.re);
        assert_eq!(flipped.norm_sq(), entry.norm_sq());
        assert!(apply_unit_phases(source, &[2, 1, 1, 1, 1, 1], &[1, 1, 1, 1, 1, 1]).is_none());
        assert_eq!(
            column_inner(&mono[0], source, 0, 1).norm_sq(),
            column_inner(&mono[0], &phased, 0, 1).norm_sq()
        );
        let mut phased_quartet = mono.clone();
        phased_quartet[1] = phased;
        let phased_pick = select_monomial_gap(&phased_quartet).expect("signs preserve monomial");
        assert_eq!(phased_pick.deviation, picked.deviation);

        let plain = nonmonomial_quartet();
        for basis in &plain {
            assert!(basis_is_orthonormal(basis));
        }
        assert!(select_monomial_gap(&plain).is_none());
        assert!(!transition_is_monomial(&squared_moduli(
            &plain[0], &plain[1]
        )));
    }

    #[test]
    fn phase_flatten_and_fourier_tube_do_not_invent_a_gap() {
        let phase = rc(3, 5, 4, 5);
        assert_eq!(phase.norm_sq(), rat(1, 1));
        let entry = rc(4899, 12000, 0, 1);
        let flattened = mul_rational_unit(&phase, &entry).expect("unit phase");
        assert_eq!(flattened.re, rat(14_697, 60_000));
        assert_eq!(flattened.im, rat(19_596, 60_000));
        assert_eq!(flattened.norm_sq(), &phase.norm_sq() * &entry.norm_sq());
        assert_eq!(flattened.norm_sq(), entry.norm_sq());
        assert_eq!(entry.norm_sq(), entry.conj().norm_sq());
        assert!(mul_rational_unit(&rc(1, 2, 0, 1), &entry).is_none());

        let model = rational_fourier_dita_00();
        assert!(fourier_model_within_target(&model));
        assert!(!basis_is_orthonormal(&model));
        let residue = (model[0][0].norm_sq() - rat(1, 6)).abs();
        assert_eq!(residue, rat(1206, 12_000 * 12_000 * 6));
        assert!(residue > eps_fourier());
        assert!(near_fourier_square_enclosure_contains_sixth());
        assert!(!fourier_model_tube_forces_eps());
        let not_bases = [model.clone(), model.clone(), model.clone(), model];
        assert!(select_monomial_gap(&not_bases).is_none());
    }
}

#[cfg(test)]
fn lean_mub_dir() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        let standalone_lean = parent.join("lean4");
        if standalone_lean.is_dir() {
            if standalone_lean.join("MUB/v_eq_iu_compact_cover.json").is_file()
                && !standalone_lean.join("v_eq_iu_compact_cover.json").is_file()
            {
                return standalone_lean.join("MUB");
            }
            return standalone_lean;
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("fm/lean/Math/MUB");
        if candidate.is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
