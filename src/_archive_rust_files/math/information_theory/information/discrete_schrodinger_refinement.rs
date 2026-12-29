//! Exact rational and cyclotomic-quotient oracle for Test 1a (`DER-15000`, `DER-15001`, `DER-15002`,
//! `OWE-120`), mirroring `fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean`.
//!
//! Contents:
//! - **`DER-15000`**: Constructive Gauss-Jordan resolvent `(I + i tau H_N / 2)^{-1}` and Cayley
//!   propagator `U_{N,M}` on periodic grids over `Q(i)` (`BigRational` pairs), exact norm keeping
//!   `E_N(U psi) = E_N(psi)`, fixed-chord midpoint stationarity, one-step Taylor squared remainder
//!   `<= tau^6 E_N(H_N^3 psi) / 16`, time-doubling bound `<= T^6 B_3 / (256 M^4)`, spatial stencil
//!   identity `H_N R - R H_{2N} = -(L/N)^2 R H_{2N}^2 / 8` and `E_N(R f) <= 2 E_{2N}(f)` giving
//!   spatial doubling `<= T^2 L^4 B_2 / (32 N^4)`, and 1-mode substep bound.
//! - **`DER-15001`**: `N = 4, a = 1, z = i` degeneracy; exact cyclotomic quotient carrier
//!   `Q[w] / Phi_{4p}(w)` (`i = w^p`, `z = w^4`, `conj w = -w^{2p-1}`) for odd primes
//!   `p in {5, 7, 11, 13, 17}` with `G * conj G = p`, `V = K * conj G / p`, `V chi_k = z^{-(4a)^{-1} k^2} chi_k`,
//!   `V^p = I`; rough site-mass negative on `delta_0` (`>= 113 / 160`); certified exact-Sturm rational
//!   isolating intervals (width `<= 2^{-20}`) for the first-positive-turn embedding separating
//!   smooth one-slice (`<= 18432 / (625 p^2)`) from fixed-time `M = p^2` (`0` vs `>= 9 / 640000`);
//!   and odd-grid out-of-band sampling negative (`1/50` vs `49/50`, error `>= 12/25`).
//! - **`DER-15002`**: Explicit-gap action cancellation `|D / K|^2 <= 4 / (g K^2)` under certified
//!   rational gap `0 < g <= |z^d - 1|^2`, paired with the `N = 4K, d = 1` first-quadrant countermodel
//!   (`|D / K|^2 >= 1/2` and `|z - 1|^2 <= 4 / K^2`).
//!
//! Strictly exact `BigInt` / `BigRational` and checked integer arithmetic; zero floating point.
//! Read-only reference provenance: `theory_of_finite_quantum_mechanics@8938928218`
//! (`PathSumCayleyEulerStep.lean`, `U1QuadraticTowerAndCayleyStone.lean`,
//! `code/rust/src/classical_action_wave/lib.rs`).

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::fmt;

/// Typed refusal returned by all fallible arithmetic, carrier, solver, and root-isolation operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    Overflow { op: &'static str, context: &'static str },
    DivisionByZero { context: &'static str },
    NonPositiveParameter { name: &'static str },
    InvalidGridSize { n: usize, min_required: usize },
    InvalidPrime { p: usize },
    InvalidParameter { detail: &'static str },
    DimensionMismatch { expected: usize, actual: usize },
    IndexOutOfBounds { index: usize, len: usize },
    SingularMatrix { col: usize },
    NonPositiveGap,
    InvalidInterval,
    RootIsolationFailed { detail: &'static str },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Refused::Overflow { op, context } => write!(f, "overflow in {op} ({context})"),
            Refused::DivisionByZero { context } => write!(f, "division by zero ({context})"),
            Refused::NonPositiveParameter { name } => write!(f, "non-positive parameter `{name}`"),
            Refused::InvalidGridSize { n, min_required } => {
                write!(f, "grid size {n} below required minimum {min_required}")
            }
            Refused::InvalidPrime { p } => write!(f, "expected odd prime >= 5, got {p}"),
            Refused::InvalidParameter { detail } => write!(f, "invalid parameter: {detail}"),
            Refused::DimensionMismatch { expected, actual } => {
                write!(f, "dimension mismatch: expected {expected}, got {actual}")
            }
            Refused::IndexOutOfBounds { index, len } => {
                write!(f, "index {index} out of bounds for length {len}")
            }
            Refused::SingularMatrix { col } => write!(f, "singular matrix at column {col}"),
            Refused::NonPositiveGap => write!(f, "cancellation gap g must satisfy g > 0"),
            Refused::InvalidInterval => write!(f, "interval requires lo <= hi"),
            Refused::RootIsolationFailed { detail } => {
                write!(f, "root isolation failed: {detail}")
            }
        }
    }
}

pub fn ck_add_usize(a: usize, b: usize, ctx: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow {
        op: "checked_add",
        context: ctx,
    })
}

pub fn ck_sub_usize(a: usize, b: usize, ctx: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow {
        op: "checked_sub",
        context: ctx,
    })
}

pub fn ck_mul_usize(a: usize, b: usize, ctx: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow {
        op: "checked_mul",
        context: ctx,
    })
}

pub fn ck_rem_usize(a: usize, b: usize, ctx: &'static str) -> Result<usize, Refused> {
    if b == 0 {
        return Err(Refused::DivisionByZero { context: ctx });
    }
    a.checked_rem(b).ok_or(Refused::Overflow {
        op: "checked_rem",
        context: ctx,
    })
}

pub fn ck_u32_from_usize(v: usize, ctx: &'static str) -> Result<u32, Refused> {
    u32::try_from(v).map_err(|_| Refused::Overflow {
        op: "try_from_u32",
        context: ctx,
    })
}

pub fn ck_i64_from_usize(v: usize, ctx: &'static str) -> Result<i64, Refused> {
    i64::try_from(v).map_err(|_| Refused::Overflow {
        op: "try_from_i64",
        context: ctx,
    })
}

pub fn rat_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_usize(n: usize) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i64, den: i64) -> Result<BigRational, Refused> {
    if den == 0 {
        return Err(Refused::DivisionByZero {
            context: "rat_frac",
        });
    }
    Ok(BigRational::new(BigInt::from(num), BigInt::from(den)))
}

pub fn rat_div(a: &BigRational, b: &BigRational, ctx: &'static str) -> Result<BigRational, Refused> {
    if b.is_zero() {
        return Err(Refused::DivisionByZero { context: ctx });
    }
    Ok(a / b)
}

pub fn rat_pow(base: &BigRational, exp: usize) -> BigRational {
    let mut acc = BigRational::one();
    let mut cur = base.clone();
    let mut e = exp;
    while e > 0 {
        if (e & 1) == 1 {
            acc *= &cur;
        }
        e >>= 1;
        if e > 0 {
            cur = &cur * &cur;
        }
    }
    acc
}

pub fn pow2_bigint(exp: u32) -> BigInt {
    BigInt::one() << exp
}

fn slice_get<'a, T>(s: &'a [T], idx: usize) -> Result<&'a T, Refused> {
    s.get(idx).ok_or(Refused::IndexOutOfBounds {
        index: idx,
        len: s.len(),
    })
}

fn slice_get_mut<'a, T>(s: &'a mut [T], idx: usize) -> Result<&'a mut T, Refused> {
    let len = s.len();
    s.get_mut(idx)
        .ok_or(Refused::IndexOutOfBounds { index: idx, len })
}

/// Exact Gaussian rational `re + i * im` over `BigRational`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaussRat {
    pub re: BigRational,
    pub im: BigRational,
}

impl GaussRat {
    pub fn zero() -> Self {
        Self {
            re: BigRational::zero(),
            im: BigRational::zero(),
        }
    }

    pub fn one() -> Self {
        Self {
            re: BigRational::one(),
            im: BigRational::zero(),
        }
    }

    pub fn i_unit() -> Self {
        Self {
            re: BigRational::zero(),
            im: BigRational::one(),
        }
    }

    pub fn of_rat(r: BigRational) -> Self {
        Self {
            re: r,
            im: BigRational::zero(),
        }
    }

    pub fn new(re: BigRational, im: BigRational) -> Self {
        Self { re, im }
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: &self.re + &other.re,
            im: &self.im + &other.im,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: &self.re - &other.re,
            im: &self.im - &other.im,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            re: -&self.re,
            im: -&self.im,
        }
    }

    pub fn scale_rat(&self, q: &BigRational) -> Self {
        Self {
            re: q * &self.re,
            im: q * &self.im,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: &self.re * &other.re - &self.im * &other.im,
            im: &self.re * &other.im + &self.im * &other.re,
        }
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: -&self.im,
        }
    }

    pub fn norm_sq(&self) -> BigRational {
        &self.re * &self.re + &self.im * &self.im
    }

    pub fn inv(&self) -> Result<Self, Refused> {
        let n = self.norm_sq();
        if n.is_zero() {
            return Err(Refused::DivisionByZero {
                context: "GaussRat::inv",
            });
        }
        Ok(Self {
            re: &self.re / &n,
            im: -&self.im / &n,
        })
    }

    pub fn div(&self, other: &Self) -> Result<Self, Refused> {
        Ok(self.mul(&other.inv()?))
    }

    pub fn pow(&self, exp: usize) -> Self {
        let mut acc = Self::one();
        let mut cur = self.clone();
        let mut e = exp;
        while e > 0 {
            if (e & 1) == 1 {
                acc = acc.mul(&cur);
            }
            e >>= 1;
            if e > 0 {
                cur = cur.mul(&cur);
            }
        }
        acc
    }
}

pub fn vec_add(a: &[GaussRat], b: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
    if a.len() != b.len() {
        return Err(Refused::DimensionMismatch {
            expected: a.len(),
            actual: b.len(),
        });
    }
    Ok(a.iter().zip(b.iter()).map(|(x, y)| x.add(y)).collect())
}

pub fn vec_sub(a: &[GaussRat], b: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
    if a.len() != b.len() {
        return Err(Refused::DimensionMismatch {
            expected: a.len(),
            actual: b.len(),
        });
    }
    Ok(a.iter().zip(b.iter()).map(|(x, y)| x.sub(y)).collect())
}

pub fn vec_scale_rat(q: &BigRational, a: &[GaussRat]) -> Vec<GaussRat> {
    a.iter().map(|x| x.scale_rat(q)).collect()
}

pub fn vec_scale_g(c: &GaussRat, a: &[GaussRat]) -> Vec<GaussRat> {
    a.iter().map(|x| c.mul(x)).collect()
}

pub fn count_inner_r(a: &[GaussRat], b: &[GaussRat]) -> Result<BigRational, Refused> {
    if a.len() != b.len() {
        return Err(Refused::DimensionMismatch {
            expected: a.len(),
            actual: b.len(),
        });
    }
    let mut acc = BigRational::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        acc += &x.re * &y.re + &x.im * &y.im;
    }
    Ok(acc)
}

pub fn real_inner_n(a: &[GaussRat], b: &[GaussRat]) -> Result<BigRational, Refused> {
    if a.is_empty() {
        return Err(Refused::InvalidGridSize {
            n: 0,
            min_required: 1,
        });
    }
    let s = count_inner_r(a, b)?;
    rat_div(&s, &rat_usize(a.len()), "real_inner_n")
}

pub fn count_norm_sq(a: &[GaussRat]) -> BigRational {
    let mut acc = BigRational::zero();
    for x in a {
        acc += x.norm_sq();
    }
    acc
}

pub fn mean_norm_sq(a: &[GaussRat]) -> Result<BigRational, Refused> {
    if a.is_empty() {
        return Err(Refused::InvalidGridSize {
            n: 0,
            min_required: 1,
        });
    }
    rat_div(&count_norm_sq(a), &rat_usize(a.len()), "mean_norm_sq")
}

/// Square matrix over `GaussRat` (row-major `n x n`, private validated representation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaussMat {
    n: usize,
    rows: Vec<Vec<GaussRat>>,
}

impl GaussMat {
    /// Construct a validated non-empty square `n x n` matrix.
    pub fn new(n: usize, rows: Vec<Vec<GaussRat>>) -> Result<Self, Refused> {
        let mat = Self { n, rows };
        mat.validate()?;
        Ok(mat)
    }

    pub fn n(&self) -> usize {
        self.n
    }

    pub fn rows(&self) -> &[Vec<GaussRat>] {
        &self.rows
    }

    /// Enforce `n > 0`, `rows.len() == n`, and `row.len() == n` for every row.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.n == 0 {
            return Err(Refused::NonPositiveParameter { name: "GaussMat::n" });
        }
        if self.rows.len() != self.n {
            return Err(Refused::DimensionMismatch {
                expected: self.n,
                actual: self.rows.len(),
            });
        }
        for row in &self.rows {
            if row.len() != self.n {
                return Err(Refused::DimensionMismatch {
                    expected: self.n,
                    actual: row.len(),
                });
            }
        }
        Ok(())
    }

    pub fn identity(n: usize) -> Self {
        let mut rows = Vec::with_capacity(n);
        for i in 0..n {
            let mut row = vec![GaussRat::zero(); n];
            if let Some(slot) = row.get_mut(i) {
                *slot = GaussRat::one();
            }
            rows.push(row);
        }
        Self { n, rows }
    }

    pub fn mul_vec(&self, v: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
        self.validate()?;
        if v.len() != self.n {
            return Err(Refused::DimensionMismatch {
                expected: self.n,
                actual: v.len(),
            });
        }
        let mut out = Vec::with_capacity(self.n);
        for row in &self.rows {
            let mut acc = GaussRat::zero();
            for (a, b) in row.iter().zip(v.iter()) {
                acc = acc.add(&a.mul(b));
            }
            out.push(acc);
        }
        Ok(out)
    }

    pub fn mul_mat(&self, rhs: &Self) -> Result<Self, Refused> {
        self.validate()?;
        rhs.validate()?;
        if self.n != rhs.n {
            return Err(Refused::DimensionMismatch {
                expected: self.n,
                actual: rhs.n,
            });
        }
        let n = self.n;
        let mut rows = Vec::with_capacity(n);
        for i in 0..n {
            let mut row = Vec::with_capacity(n);
            let r_i = slice_get(&self.rows, i)?;
            for j in 0..n {
                let mut acc = GaussRat::zero();
                for k in 0..n {
                    let a = slice_get(r_i, k)?;
                    let b = slice_get(slice_get(&rhs.rows, k)?, j)?;
                    acc = acc.add(&a.mul(b));
                }
                row.push(acc);
            }
            rows.push(row);
        }
        Ok(Self { n, rows })
    }

    /// Constructive Gauss-Jordan inversion over `GaussRat`.
    pub fn invert(&self) -> Result<Self, Refused> {
        self.validate()?;
        let n = self.n;
        let mut a = self.rows.clone();
        let mut b = Self::identity(n).rows;
        for col in 0..n {
            let mut pivot_row = None;
            for r in col..n {
                let entry = slice_get(slice_get(&a, r)?, col)?;
                if !entry.is_zero() {
                    pivot_row = Some(r);
                    break;
                }
            }
            let piv = pivot_row.ok_or(Refused::SingularMatrix { col })?;
            if piv != col {
                a.swap(col, piv);
                b.swap(col, piv);
            }
            let piv_val = slice_get(slice_get(&a, col)?, col)?.clone();
            let piv_inv = piv_val.inv()?;
            for j in 0..n {
                let ea = slice_get_mut(slice_get_mut(&mut a, col)?, j)?;
                *ea = ea.mul(&piv_inv);
                let eb = slice_get_mut(slice_get_mut(&mut b, col)?, j)?;
                *eb = eb.mul(&piv_inv);
            }
            let a_col_row = slice_get(&a, col)?.clone();
            let b_col_row = slice_get(&b, col)?.clone();
            for r in 0..n {
                if r == col {
                    continue;
                }
                let factor = slice_get(slice_get(&a, r)?, col)?.clone();
                if factor.is_zero() {
                    continue;
                }
                for j in 0..n {
                    let sub_a = factor.mul(slice_get(&a_col_row, j)?);
                    let ea = slice_get_mut(slice_get_mut(&mut a, r)?, j)?;
                    *ea = ea.sub(&sub_a);
                    let sub_b = factor.mul(slice_get(&b_col_row, j)?);
                    let eb = slice_get_mut(slice_get_mut(&mut b, r)?, j)?;
                    *eb = eb.sub(&sub_b);
                }
            }
        }
        Ok(Self { n, rows: b })
    }
}

/* =========================================================================
 * Section 1: DER-15000 (Periodic Laplacian, Cayley Time & Spatial Doubling)
 * ========================================================================= */

pub fn lap_coeff(n: usize, box_len: &BigRational) -> Result<BigRational, Refused> {
    if n == 0 {
        return Err(Refused::InvalidGridSize {
            n,
            min_required: 1,
        });
    }
    if !box_len.is_positive() {
        return Err(Refused::NonPositiveParameter { name: "L" });
    }
    let h = rat_div(box_len, &rat_usize(n), "lap_coeff: h = L/N")?;
    let denom = rat_i64(2) * &h * &h;
    rat_div(&BigRational::one(), &denom, "lap_coeff: 1/(2 h^2)")
}

pub fn lap_op(box_len: &BigRational, f: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
    let n = f.len();
    if n == 0 {
        return Err(Refused::InvalidGridSize {
            n: 0,
            min_required: 1,
        });
    }
    let coeff = lap_coeff(n, box_len)?;
    let two = rat_i64(2);
    let mut out = Vec::with_capacity(n);
    for x in 0..n {
        let xr = ck_rem_usize(ck_add_usize(x, 1, "lap_op xr")?, n, "lap_op xr")?;
        let xl = ck_rem_usize(
            ck_sub_usize(ck_add_usize(x, n, "lap_op xl")?, 1, "lap_op xl")?,
            n,
            "lap_op xl",
        )?;
        let fx = slice_get(f, x)?;
        let fr = slice_get(f, xr)?;
        let fl = slice_get(f, xl)?;
        let diff = fx.scale_rat(&two).sub(&fr.add(fl));
        out.push(diff.scale_rat(&coeff));
    }
    Ok(out)
}

pub fn lap_pow(box_len: &BigRational, k: usize, f: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
    let mut cur = f.to_vec();
    for _ in 0..k {
        cur = lap_op(box_len, &cur)?;
    }
    Ok(cur)
}

pub fn lap_mat(n: usize, box_len: &BigRational) -> Result<GaussMat, Refused> {
    let coeff = lap_coeff(n, box_len)?;
    let two_c = GaussRat::of_rat(rat_i64(2) * &coeff);
    let neg_c = GaussRat::of_rat(-coeff);
    let mut rows = vec![vec![GaussRat::zero(); n]; n];
    for x in 0..n {
        let xr = ck_rem_usize(ck_add_usize(x, 1, "lap_mat xr")?, n, "lap_mat xr")?;
        let xl = ck_rem_usize(
            ck_sub_usize(ck_add_usize(x, n, "lap_mat xl")?, 1, "lap_mat xl")?,
            n,
            "lap_mat xl",
        )?;
        let row = slice_get_mut(&mut rows, x)?;
        let diag = slice_get_mut(row, x)?;
        *diag = diag.add(&two_c);
        let right = slice_get_mut(row, xr)?;
        *right = right.add(&neg_c);
        let left = slice_get_mut(row, xl)?;
        *left = left.add(&neg_c);
    }
    Ok(GaussMat { n, rows })
}

pub fn cayley_resolvent_mat(
    n: usize,
    box_len: &BigRational,
    tau: &BigRational,
) -> Result<GaussMat, Refused> {
    let h = lap_mat(n, box_len)?;
    let half_i_tau = GaussRat::new(BigRational::zero(), tau / rat_i64(2));
    let mut id_plus_a = GaussMat::identity(n);
    for i in 0..n {
        for j in 0..n {
            let hij = slice_get(slice_get(&h.rows, i)?, j)?;
            let slot = slice_get_mut(slice_get_mut(&mut id_plus_a.rows, i)?, j)?;
            *slot = slot.add(&half_i_tau.mul(hij));
        }
    }
    id_plus_a.invert()
}

pub fn cayley_mat(
    n: usize,
    box_len: &BigRational,
    tau: &BigRational,
) -> Result<GaussMat, Refused> {
    let h = lap_mat(n, box_len)?;
    let half_i_tau = GaussRat::new(BigRational::zero(), tau / rat_i64(2));
    let mut id_minus_a = GaussMat::identity(n);
    for i in 0..n {
        for j in 0..n {
            let hij = slice_get(slice_get(&h.rows, i)?, j)?;
            let slot = slice_get_mut(slice_get_mut(&mut id_minus_a.rows, i)?, j)?;
            *slot = slot.sub(&half_i_tau.mul(hij));
        }
    }
    let res = cayley_resolvent_mat(n, box_len, tau)?;
    id_minus_a.mul_mat(&res)
}

pub fn cayley_iter(
    box_len: &BigRational,
    tau: &BigRational,
    steps: usize,
    psi: &[GaussRat],
) -> Result<Vec<GaussRat>, Refused> {
    let u = cayley_mat(psi.len(), box_len, tau)?;
    let mut cur = psi.to_vec();
    for _ in 0..steps {
        cur = u.mul_vec(&cur)?;
    }
    Ok(cur)
}

pub fn midpoint_functional(
    box_len: &BigRational,
    tau: &BigRational,
    d: &[GaussRat],
    s: &[GaussRat],
) -> Result<BigRational, Refused> {
    let hs = lap_op(box_len, s)?;
    let term1 = (tau / rat_i64(2)) * real_inner_n(s, &hs)?;
    let id = vec_scale_g(&GaussRat::i_unit(), d);
    let term2 = real_inner_n(s, &id)?;
    Ok(term1 - term2)
}

pub fn taylor2_step(
    box_len: &BigRational,
    tau: &BigRational,
    psi: &[GaussRat],
) -> Result<Vec<GaussRat>, Refused> {
    let h1 = lap_op(box_len, psi)?;
    let h2 = lap_op(box_len, &h1)?;
    let i_tau = GaussRat::new(BigRational::zero(), tau.clone());
    let t1 = vec_scale_g(&i_tau, &h1);
    let t2 = vec_scale_rat(&(tau * tau / rat_i64(2)), &h2);
    vec_sub(&vec_sub(psi, &t1)?, &t2)
}

/// Even-site restriction `(R f)(j) = f(2 j)` from length `2 N` to length `N`.
pub fn restrict_even(f: &[GaussRat]) -> Result<Vec<GaussRat>, Refused> {
    if f.len() < 2 || f.len() % 2 != 0 {
        return Err(Refused::InvalidParameter {
            detail: "restrict_even requires positive even length",
        });
    }
    let half = f.len() / 2;
    let mut out = Vec::with_capacity(half);
    for j in 0..half {
        let idx = ck_mul_usize(2, j, "restrict_even 2j")?;
        out.push(slice_get(f, idx)?.clone());
    }
    Ok(out)
}

/// 1-mode Cayley multiplier `c(a) = (2 - i a) / (2 + i a)`.
pub fn cayley1(a: &BigRational) -> Result<GaussRat, Refused> {
    let num = GaussRat::new(rat_i64(2), -a);
    let den = GaussRat::new(rat_i64(2), a.clone());
    num.div(&den)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Der15000Report {
    pub norm_before: BigRational,
    pub norm_after: BigRational,
    pub midpoint_variation_zero: bool,
    pub taylor_err: BigRational,
    pub taylor_bound: BigRational,
    pub time_double_err: BigRational,
    pub time_double_bound: BigRational,
    pub stencil_identity_exact: bool,
    pub restriction_norm_ratio_le_two: bool,
    pub spatial_double_err: BigRational,
    pub spatial_double_bound: BigRational,
}

pub fn audit_der15000_case(
    n_coarse: usize,
    steps: usize,
    box_len: &BigRational,
    elapsed_t: &BigRational,
    f_fine: &[GaussRat],
    v_probe: &[GaussRat],
) -> Result<Der15000Report, Refused> {
    if n_coarse < 4 {
        return Err(Refused::InvalidGridSize {
            n: n_coarse,
            min_required: 4,
        });
    }
    if steps < 1 {
        return Err(Refused::NonPositiveParameter { name: "M" });
    }
    if !box_len.is_positive() {
        return Err(Refused::NonPositiveParameter { name: "L" });
    }
    if elapsed_t.is_negative() {
        return Err(Refused::InvalidParameter {
            detail: "T must be non-negative",
        });
    }
    let n_fine = ck_mul_usize(2, n_coarse, "audit_der15000 n_fine")?;
    if f_fine.len() != n_fine {
        return Err(Refused::DimensionMismatch {
            expected: n_fine,
            actual: f_fine.len(),
        });
    }
    if v_probe.len() != n_coarse {
        return Err(Refused::DimensionMismatch {
            expected: n_coarse,
            actual: v_probe.len(),
        });
    }

    let tau = rat_div(elapsed_t, &rat_usize(steps), "tau = T/M")?;
    let two_steps = ck_mul_usize(2, steps, "2M")?;
    let tau_half = rat_div(elapsed_t, &rat_usize(two_steps), "tau/2 = T/(2M)")?;

    let psi = restrict_even(f_fine)?;
    let u_coarse = cayley_mat(n_coarse, box_len, &tau)?;
    let psi_next = u_coarse.mul_vec(&psi)?;
    let norm_before = mean_norm_sq(&psi)?;
    let norm_after = mean_norm_sq(&psi_next)?;

    // Fixed-chord midpoint stationarity on (psi, psi_next) probed by v_probe.
    let chord = vec_sub(&psi_next, &psi)?;
    let mid = vec_scale_rat(&rat_frac(1, 2)?, &vec_add(&psi, &psi_next)?);
    let f_plus = midpoint_functional(box_len, &tau, &chord, &vec_add(&mid, v_probe)?)?;
    let f_minus = midpoint_functional(box_len, &tau, &chord, &vec_sub(&mid, v_probe)?)?;
    let midpoint_variation_zero = f_plus == f_minus;

    // One-step Taylor squared remainder <= tau^6 E_N(H_N^3 psi) / 16.
    let t2 = taylor2_step(box_len, &tau, &psi)?;
    let taylor_err = mean_norm_sq(&vec_sub(&psi_next, &t2)?)?;
    let h3_psi = lap_pow(box_len, 3, &psi)?;
    let b3 = mean_norm_sq(&h3_psi)?;
    let taylor_bound = rat_pow(&tau, 6) * &b3 / rat_i64(16);

    // Time doubling <= T^6 B_3 / (256 M^4).
    let psi_m = cayley_iter(box_len, &tau, steps, &psi)?;
    let psi_2m = cayley_iter(box_len, &tau_half, two_steps, &psi)?;
    let time_double_err = mean_norm_sq(&vec_sub(&psi_m, &psi_2m)?)?;
    let time_double_bound =
        rat_pow(elapsed_t, 6) * &b3 / (rat_i64(256) * rat_pow(&rat_usize(steps), 4));

    // Spatial stencil identity H_N R f - R H_{2N} f = -((L/N)^2 / 8) R H_{2N}^2 f.
    let h_coarse_r = lap_op(box_len, &psi)?;
    let h_fine_f = lap_op(box_len, f_fine)?;
    let r_h_fine = restrict_even(&h_fine_f)?;
    let h2_fine_f = lap_pow(box_len, 2, f_fine)?;
    let r_h2_fine = restrict_even(&h2_fine_f)?;
    let h_n = rat_div(box_len, &rat_usize(n_coarse), "h_N = L/N")?;
    let stencil_lhs = vec_sub(&h_coarse_r, &r_h_fine)?;
    let stencil_rhs = vec_scale_rat(&(-(&h_n * &h_n) / rat_i64(8)), &r_h2_fine);
    let stencil_identity_exact = stencil_lhs == stencil_rhs;

    // Restriction norm bound E_N(R f) <= 2 E_{2N}(f).
    let norm_fine = mean_norm_sq(f_fine)?;
    let restriction_norm_ratio_le_two = norm_before <= rat_i64(2) * &norm_fine;

    // Spatial doubling <= T^2 L^4 B_2 / (32 N^4).
    let b2 = mean_norm_sq(&h2_fine_f)?;
    let fine_m = cayley_iter(box_len, &tau, steps, f_fine)?;
    let r_fine_m = restrict_even(&fine_m)?;
    let spatial_double_err = mean_norm_sq(&vec_sub(&psi_m, &r_fine_m)?)?;
    let spatial_double_bound = (elapsed_t * elapsed_t) * rat_pow(box_len, 4) * &b2
        / (rat_i64(32) * rat_pow(&rat_usize(n_coarse), 4));

    Ok(Der15000Report {
        norm_before,
        norm_after,
        midpoint_variation_zero,
        taylor_err,
        taylor_bound,
        time_double_err,
        time_double_bound,
        stencil_identity_exact,
        restriction_norm_ratio_le_two,
        spatial_double_err,
        spatial_double_bound,
    })
}

/* =========================================================================
 * Section 2: Exact Cyclotomic Quotient Q[w] / Phi_{4p}(w) (DER-15001)
 * ========================================================================= */

pub fn is_odd_prime_ge5(p: usize) -> bool {
    if p < 5 || p % 2 == 0 {
        return false;
    }
    let mut d: usize = 3;
    while d.checked_mul(d).map_or(false, |sq| sq <= p) {
        if p % d == 0 {
            return false;
        }
        d += 2;
    }
    true
}

pub fn mod_inv_prime(a: usize, p: usize) -> Result<usize, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let a_mod = ck_rem_usize(a, p, "mod_inv_prime")?;
    if a_mod == 0 {
        return Err(Refused::DivisionByZero {
            context: "mod_inv_prime",
        });
    }
    for x in 1..p {
        if ck_rem_usize(ck_mul_usize(a_mod, x, "mod_inv_prime")?, p, "mod_inv_prime")? == 1 {
            return Ok(x);
        }
    }
    Err(Refused::InvalidPrime { p })
}

/// Element of the exact cyclotomic quotient `Q[w] / Phi_{4p}(w)` for odd prime `p >= 5`,
/// stored canonically as a private validated coefficient vector of length `deg = 2 * (p - 1)`.
/// Here `Phi_{4p}(w) = sum_{j=0}^{p-1} (-1)^j w^{2j}`, `i = w^p`, `z = w^4`, `conj(w) = -w^{2p-1}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cyclo4p {
    p: usize,
    coeffs: Vec<BigRational>,
}

impl Cyclo4p {
    pub fn p(&self) -> usize {
        self.p
    }

    pub fn coeffs(&self) -> &[BigRational] {
        &self.coeffs
    }

    pub fn deg_for(p: usize) -> Result<usize, Refused> {
        if !is_odd_prime_ge5(p) {
            return Err(Refused::InvalidPrime { p });
        }
        ck_mul_usize(2, ck_sub_usize(p, 1, "cyclo deg")?, "cyclo deg")
    }

    /// Enforce odd prime `p >= 5` and canonical coefficient length `2 * (p - 1)`.
    pub fn validate(&self) -> Result<usize, Refused> {
        let deg = Self::deg_for(self.p)?;
        if self.coeffs.len() != deg {
            return Err(Refused::DimensionMismatch {
                expected: deg,
                actual: self.coeffs.len(),
            });
        }
        Ok(deg)
    }

    /// Construct a `Cyclo4p` directly from a coefficient vector, checking exact canonical length.
    pub fn from_coeffs_checked(p: usize, coeffs: Vec<BigRational>) -> Result<Self, Refused> {
        let out = Self { p, coeffs };
        let _ = out.validate()?;
        Ok(out)
    }

    pub fn reduce(p: usize, mut poly: Vec<BigRational>) -> Result<Self, Refused> {
        let deg = Self::deg_for(p)?;
        // Phi_{4p}(w) = w^{2(p-1)} + sum_{j=0}^{p-2} (-1)^j w^{2j} (monic since p-1 is even).
        while poly.len() > deg {
            let lead_idx = ck_sub_usize(poly.len(), 1, "reduce lead_idx")?;
            let lead = poly.pop().unwrap_or_else(BigRational::zero);
            if lead.is_zero() {
                continue;
            }
            let shift = ck_sub_usize(lead_idx, deg, "reduce shift")?;
            for j in 0..(p - 1) {
                let target_idx = ck_add_usize(shift, ck_mul_usize(2, j, "reduce 2j")?, "reduce idx")?;
                let slot = slice_get_mut(&mut poly, target_idx)?;
                if j % 2 == 0 {
                    *slot -= &lead;
                } else {
                    *slot += &lead;
                }
            }
        }
        poly.resize(deg, BigRational::zero());
        Ok(Self { p, coeffs: poly })
    }

    pub fn zero(p: usize) -> Result<Self, Refused> {
        let deg = Self::deg_for(p)?;
        Ok(Self {
            p,
            coeffs: vec![BigRational::zero(); deg],
        })
    }

    pub fn of_rat(p: usize, q: BigRational) -> Result<Self, Refused> {
        let mut out = Self::zero(p)?;
        *slice_get_mut(&mut out.coeffs, 0)? = q;
        Ok(out)
    }

    pub fn one(p: usize) -> Result<Self, Refused> {
        Self::of_rat(p, BigRational::one())
    }

    pub fn w_pow(p: usize, k: usize) -> Result<Self, Refused> {
        let _ = Self::deg_for(p)?;
        let four_p = ck_mul_usize(4, p, "w_pow 4p")?;
        let r = ck_rem_usize(k, four_p, "w_pow rem")?;
        let len = ck_add_usize(r, 1, "w_pow len")?;
        let mut poly = vec![BigRational::zero(); len];
        *slice_get_mut(&mut poly, r)? = BigRational::one();
        Self::reduce(p, poly)
    }

    pub fn gen_w(p: usize) -> Result<Self, Refused> {
        Self::w_pow(p, 1)
    }

    /// `i = w^p` satisfying `i^2 = -1` and `conj(i) = -i`.
    pub fn gen_i(p: usize) -> Result<Self, Refused> {
        Self::w_pow(p, p)
    }

    /// `z = w^4` satisfying `z^p = 1` and `sum_{r < p} z^r = 0`.
    pub fn gen_z(p: usize) -> Result<Self, Refused> {
        Self::w_pow(p, 4)
    }

    pub fn z_pow(p: usize, exp: usize) -> Result<Self, Refused> {
        let r = ck_rem_usize(exp, p, "z_pow rem")?;
        Self::w_pow(p, ck_mul_usize(4, r, "z_pow 4r")?)
    }

    fn check_same_p(&self, other: &Self) -> Result<(), Refused> {
        let _ = self.validate()?;
        let _ = other.validate()?;
        if self.p != other.p {
            return Err(Refused::DimensionMismatch {
                expected: self.p,
                actual: other.p,
            });
        }
        Ok(())
    }

    pub fn add(&self, other: &Self) -> Result<Self, Refused> {
        self.check_same_p(other)?;
        let coeffs = self
            .coeffs
            .iter()
            .zip(other.coeffs.iter())
            .map(|(a, b)| a + b)
            .collect();
        Ok(Self { p: self.p, coeffs })
    }

    pub fn sub(&self, other: &Self) -> Result<Self, Refused> {
        self.check_same_p(other)?;
        let coeffs = self
            .coeffs
            .iter()
            .zip(other.coeffs.iter())
            .map(|(a, b)| a - b)
            .collect();
        Ok(Self { p: self.p, coeffs })
    }

    pub fn neg(&self) -> Self {
        Self {
            p: self.p,
            coeffs: self.coeffs.iter().map(|a| -a).collect(),
        }
    }

    pub fn scale_rat(&self, q: &BigRational) -> Self {
        Self {
            p: self.p,
            coeffs: self.coeffs.iter().map(|a| a * q).collect(),
        }
    }

    pub fn mul(&self, other: &Self) -> Result<Self, Refused> {
        self.check_same_p(other)?;
        let deg = self.coeffs.len();
        let prod_len = ck_mul_usize(2, deg, "cyclo mul prod_len")?;
        let mut raw = vec![BigRational::zero(); prod_len];
        for (i, ai) in self.coeffs.iter().enumerate() {
            if ai.is_zero() {
                continue;
            }
            for (j, bj) in other.coeffs.iter().enumerate() {
                if bj.is_zero() {
                    continue;
                }
                let idx = ck_add_usize(i, j, "cyclo mul idx")?;
                let slot = slice_get_mut(&mut raw, idx)?;
                *slot += ai * bj;
            }
        }
        Self::reduce(self.p, raw)
    }

    pub fn pow(&self, exp: usize) -> Result<Self, Refused> {
        let _ = self.validate()?;
        let mut acc = Self::one(self.p)?;
        let mut cur = self.clone();
        let mut e = exp;
        while e > 0 {
            if (e & 1) == 1 {
                acc = acc.mul(&cur)?;
            }
            e >>= 1;
            if e > 0 {
                cur = cur.mul(&cur)?;
            }
        }
        Ok(acc)
    }

    /// Complex conjugation `w -> w^{-1} = -w^{2p-1}` (equivalently `w^k -> w^{(4p - k) mod 4p}`).
    pub fn conj(&self) -> Result<Self, Refused> {
        let _ = self.validate()?;
        let four_p = ck_mul_usize(4, self.p, "conj 4p")?;
        let mut acc = Self::zero(self.p)?;
        for (k, ck) in self.coeffs.iter().enumerate() {
            if ck.is_zero() {
                continue;
            }
            let rk = ck_rem_usize(k, four_p, "conj rk")?;
            let inv_k = if rk == 0 {
                0
            } else {
                ck_sub_usize(four_p, rk, "conj 4p-rk")?
            };
            let term = Self::w_pow(self.p, inv_k)?.scale_rat(ck);
            acc = acc.add(&term)?;
        }
        Ok(acc)
    }

    pub fn as_rat(&self) -> Option<BigRational> {
        if self.coeffs.iter().skip(1).all(|c| c.is_zero()) {
            self.coeffs.first().cloned()
        } else {
            None
        }
    }
}

/// Quadratic Gauss sum `G(p, a) = sum_{t=0}^{p-1} z^{a t^2}` in `Q[w] / Phi_{4p}(w)`.
pub fn gauss_sum_cyclo(p: usize, a: usize) -> Result<Cyclo4p, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let a_mod = ck_rem_usize(a, p, "gauss_sum a")?;
    if a_mod == 0 {
        return Err(Refused::InvalidParameter {
            detail: "a must be nonzero mod p",
        });
    }
    let mut acc = Cyclo4p::zero(p)?;
    for t in 0..p {
        let t2 = ck_rem_usize(ck_mul_usize(t, t, "t^2")?, p, "t^2 mod p")?;
        let exp = ck_rem_usize(ck_mul_usize(a_mod, t2, "a t^2")?, p, "a t^2 mod p")?;
        acc = acc.add(&Cyclo4p::z_pow(p, exp)?)?;
    }
    Ok(acc)
}

/// Unnormalized dense modular action kernel `(K psi)(x) = sum_y z^{a (x - y)^2} psi(y)`.
pub fn dense_k_apply(p: usize, a: usize, psi: &[Cyclo4p]) -> Result<Vec<Cyclo4p>, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    if psi.len() != p {
        return Err(Refused::DimensionMismatch {
            expected: p,
            actual: psi.len(),
        });
    }
    let a_mod = ck_rem_usize(a, p, "dense_k a")?;
    if a_mod == 0 {
        return Err(Refused::InvalidParameter {
            detail: "a must be nonzero mod p",
        });
    }
    let mut out = Vec::with_capacity(p);
    for x in 0..p {
        let mut acc = Cyclo4p::zero(p)?;
        for y in 0..p {
            let diff = ck_rem_usize(
                ck_sub_usize(ck_add_usize(x, p, "x+p")?, y, "x+p-y")?,
                p,
                "diff mod p",
            )?;
            let d2 = ck_rem_usize(ck_mul_usize(diff, diff, "d^2")?, p, "d^2 mod p")?;
            let exp = ck_rem_usize(ck_mul_usize(a_mod, d2, "a d^2")?, p, "a d^2 mod p")?;
            let ker = Cyclo4p::z_pow(p, exp)?;
            let term = ker.mul(slice_get(psi, y)?)?;
            acc = acc.add(&term)?;
        }
        out.push(acc);
    }
    Ok(out)
}

/// Normalized dense modular step `V = K * conj(G) / p` in `Q[w] / Phi_{4p}(w)` (zero square roots).
pub fn dense_v_apply(p: usize, a: usize, psi: &[Cyclo4p]) -> Result<Vec<Cyclo4p>, Refused> {
    let g = gauss_sum_cyclo(p, a)?;
    let g_bar = g.conj()?;
    let inv_p = rat_div(&BigRational::one(), &rat_usize(p), "1/p")?;
    let scale = g_bar.scale_rat(&inv_p);
    let k_psi = dense_k_apply(p, a, psi)?;
    let mut out = Vec::with_capacity(p);
    for entry in &k_psi {
        out.push(entry.mul(&scale)?);
    }
    Ok(out)
}

pub fn fourier_mode_cyclo(p: usize, k: usize) -> Result<Vec<Cyclo4p>, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let mut out = Vec::with_capacity(p);
    for x in 0..p {
        let exp = ck_rem_usize(ck_mul_usize(k, x, "k*x")?, p, "k*x mod p")?;
        out.push(Cyclo4p::z_pow(p, exp)?);
    }
    Ok(out)
}

pub fn delta0_cyclo(p: usize) -> Result<Vec<Cyclo4p>, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let mut out = Vec::with_capacity(p);
    out.push(Cyclo4p::one(p)?);
    for _ in 1..p {
        out.push(Cyclo4p::zero(p)?);
    }
    Ok(out)
}

/// Degenerate `N = 4, a = 1, z = i` dense kernel over `GaussRat`.
pub fn dense_k_n4_mat() -> GaussMat {
    let i_u = GaussRat::i_unit();
    let mut rows = Vec::with_capacity(4);
    for x in 0..4usize {
        let mut row = Vec::with_capacity(4);
        for y in 0..4usize {
            let d = (x + 4 - y) % 4;
            let exp = (d * d) % 4;
            row.push(i_u.pow(exp));
        }
        rows.push(row);
    }
    GaussMat { n: 4, rows }
}

pub fn fourier_mode_n4(k: usize) -> Vec<GaussRat> {
    let i_u = GaussRat::i_unit();
    let k_mod = k % 4;
    (0..4usize).map(|x| i_u.pow((k_mod * x) % 4)).collect()
}

/* =========================================================================
 * Section 3: Exact Rational Interval Arithmetic & Sturm Root Isolation
 * ========================================================================= */

/// Exact closed rational interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RatInterval {
    lo: BigRational,
    hi: BigRational,
}

impl RatInterval {
    pub fn new(lo: BigRational, hi: BigRational) -> Result<Self, Refused> {
        if lo > hi {
            return Err(Refused::InvalidInterval);
        }
        Ok(Self { lo, hi })
    }

    pub fn lo(&self) -> &BigRational {
        &self.lo
    }

    pub fn hi(&self) -> &BigRational {
        &self.hi
    }

    pub fn validate(&self) -> Result<(), Refused> {
        if self.lo > self.hi {
            return Err(Refused::InvalidInterval);
        }
        Ok(())
    }

    pub fn point(x: BigRational) -> Self {
        Self {
            lo: x.clone(),
            hi: x,
        }
    }

    pub fn width(&self) -> BigRational {
        &self.hi - &self.lo
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo + &rhs.lo,
            hi: &self.hi + &rhs.hi,
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            lo: &self.lo - &rhs.hi,
            hi: &self.hi - &rhs.lo,
        }
    }

    pub fn neg(&self) -> Self {
        Self {
            lo: -&self.hi,
            hi: -&self.lo,
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        let p1 = &self.lo * &rhs.lo;
        let p2 = &self.lo * &rhs.hi;
        let p3 = &self.hi * &rhs.lo;
        let p4 = &self.hi * &rhs.hi;
        let lo = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi = p1.max(p2).max(p3).max(p4);
        Self { lo, hi }
    }

    pub fn sq(&self) -> Self {
        let a2 = &self.lo * &self.lo;
        let b2 = &self.hi * &self.hi;
        if !self.lo.is_negative() {
            Self { lo: a2, hi: b2 }
        } else if !self.hi.is_positive() {
            Self { lo: b2, hi: a2 }
        } else {
            Self {
                lo: BigRational::zero(),
                hi: a2.max(b2),
            }
        }
    }

    pub fn scale_rat(&self, q: &BigRational) -> Self {
        if q.is_negative() {
            Self {
                lo: q * &self.hi,
                hi: q * &self.lo,
            }
        } else {
            Self {
                lo: q * &self.lo,
                hi: q * &self.hi,
            }
        }
    }

    pub fn inv(&self) -> Result<Self, Refused> {
        self.validate()?;
        if !self.lo.is_positive() && !self.hi.is_negative() {
            return Err(Refused::DivisionByZero {
                context: "RatInterval::inv contains zero",
            });
        }
        Ok(Self {
            lo: rat_div(&BigRational::one(), &self.hi, "RatInterval::inv hi")?,
            hi: rat_div(&BigRational::one(), &self.lo, "RatInterval::inv lo")?,
        })
    }

    pub fn div(&self, rhs: &Self) -> Result<Self, Refused> {
        Ok(self.mul(&rhs.inv()?))
    }

    pub fn overlaps(&self, rhs: &Self) -> bool {
        self.lo <= rhs.hi && rhs.lo <= self.hi
    }

    pub fn contains(&self, q: &BigRational) -> bool {
        &self.lo <= q && q <= &self.hi
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ComplexInterval {
    pub re: RatInterval,
    pub im: RatInterval,
}

impl ComplexInterval {
    pub fn one() -> Self {
        Self {
            re: RatInterval::point(BigRational::one()),
            im: RatInterval::point(BigRational::zero()),
        }
    }

    pub fn zero() -> Self {
        Self {
            re: RatInterval::point(BigRational::zero()),
            im: RatInterval::point(BigRational::zero()),
        }
    }

    pub fn add(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.add(&rhs.re),
            im: self.im.add(&rhs.im),
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.sub(&rhs.re),
            im: self.im.sub(&rhs.im),
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        Self {
            re: self.re.mul(&rhs.re).sub(&self.im.mul(&rhs.im)),
            im: self.re.mul(&rhs.im).add(&self.im.mul(&rhs.re)),
        }
    }

    pub fn norm_sq(&self) -> RatInterval {
        self.re.sq().add(&self.im.sq())
    }

    pub fn pow(&self, exp: usize) -> Self {
        let mut acc = Self::one();
        for _ in 0..exp {
            acc = acc.mul(self);
        }
        acc
    }

    pub fn overlaps(&self, rhs: &Self) -> bool {
        self.re.overlaps(&rhs.re) && self.im.overlaps(&rhs.im)
    }

    pub fn contains_point(&self, re: &BigRational, im: &BigRational) -> bool {
        self.re.contains(re) && self.im.contains(im)
    }
}

/// Exact univariate rational polynomial for Chebyshev + Sturm root isolation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RatPoly {
    coeffs: Vec<BigRational>,
}

impl RatPoly {
    pub fn coeffs(&self) -> &[BigRational] {
        &self.coeffs
    }

    pub fn normalize(mut coeffs: Vec<BigRational>) -> Self {
        while coeffs.last().map_or(false, |c| c.is_zero()) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    pub fn degree(&self) -> Option<usize> {
        if self.coeffs.is_empty() {
            None
        } else {
            Some(self.coeffs.len() - 1)
        }
    }

    pub fn eval(&self, x: &BigRational) -> BigRational {
        let mut acc = BigRational::zero();
        for c in self.coeffs.iter().rev() {
            acc = &acc * x + c;
        }
        acc
    }

    pub fn add(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            out.push(a + b);
        }
        Self::normalize(out)
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        let len = self.coeffs.len().max(rhs.coeffs.len());
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            let a = self.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            let b = rhs.coeffs.get(i).cloned().unwrap_or_else(BigRational::zero);
            out.push(a - b);
        }
        Self::normalize(out)
    }

    pub fn neg(&self) -> Self {
        Self::normalize(self.coeffs.iter().map(|c| -c).collect())
    }

    pub fn mul_x_scale(&self, scale: &BigRational) -> Self {
        if self.coeffs.is_empty() || scale.is_zero() {
            return Self { coeffs: Vec::new() };
        }
        let mut out = Vec::with_capacity(self.coeffs.len() + 1);
        out.push(BigRational::zero());
        for c in &self.coeffs {
            out.push(c * scale);
        }
        Self::normalize(out)
    }

    pub fn derivative(&self) -> Self {
        if self.coeffs.len() <= 1 {
            return Self { coeffs: Vec::new() };
        }
        let mut out = Vec::with_capacity(self.coeffs.len() - 1);
        for (i, c) in self.coeffs.iter().enumerate().skip(1) {
            out.push(c * rat_usize(i));
        }
        Self::normalize(out)
    }

    pub fn rem(&self, divisor: &Self) -> Result<Self, Refused> {
        let Some(d_deg) = divisor.degree() else {
            return Err(Refused::DivisionByZero {
                context: "RatPoly::rem",
            });
        };
        let d_lead = slice_get(&divisor.coeffs, d_deg)?;
        let mut r = self.coeffs.clone();
        while r.len() > d_deg {
            let r_deg = r.len() - 1;
            let r_lead = slice_get(&r, r_deg)?.clone();
            if r_lead.is_zero() {
                r.pop();
                continue;
            }
            let factor = rat_div(&r_lead, d_lead, "RatPoly::rem lead")?;
            let shift = ck_sub_usize(r_deg, d_deg, "RatPoly::rem shift")?;
            for j in 0..=d_deg {
                let target = ck_add_usize(shift, j, "RatPoly::rem target")?;
                let d_j = slice_get(&divisor.coeffs, j)?;
                let slot = slice_get_mut(&mut r, target)?;
                *slot -= &factor * d_j;
            }
            while r.last().map_or(false, |c| c.is_zero()) {
                r.pop();
            }
        }
        Ok(Self::normalize(r))
    }
}

/// Chebyshev polynomial of the first kind `T_n(x)` (`T_n(cos theta) = cos(n theta)`).
pub fn chebyshev_t(n: usize) -> RatPoly {
    if n == 0 {
        return RatPoly::normalize(vec![BigRational::one()]);
    }
    if n == 1 {
        return RatPoly::normalize(vec![BigRational::zero(), BigRational::one()]);
    }
    let mut prev2 = RatPoly::normalize(vec![BigRational::one()]);
    let mut prev1 = RatPoly::normalize(vec![BigRational::zero(), BigRational::one()]);
    let two = rat_i64(2);
    for _ in 2..=n {
        let next = prev1.mul_x_scale(&two).sub(&prev2);
        prev2 = prev1;
        prev1 = next;
    }
    prev1
}

/// Chebyshev polynomial of the second kind `U_n(x)`.
pub fn chebyshev_u(n: usize) -> RatPoly {
    if n == 0 {
        return RatPoly::normalize(vec![BigRational::one()]);
    }
    if n == 1 {
        return RatPoly::normalize(vec![BigRational::zero(), rat_i64(2)]);
    }
    let mut prev2 = RatPoly::normalize(vec![BigRational::one()]);
    let mut prev1 = RatPoly::normalize(vec![BigRational::zero(), rat_i64(2)]);
    let two = rat_i64(2);
    for _ in 2..=n {
        let next = prev1.mul_x_scale(&two).sub(&prev2);
        prev2 = prev1;
        prev1 = next;
    }
    prev1
}

/// Square-free degree-`(p-1)/2` polynomial `U_{(p-1)/2}(x) + U_{(p-3)/2}(x)` whose roots
/// are `cos(2 pi r / p)` for `r = 1 .. (p-1)/2` (largest root = `cos(2 pi / p)`).
pub fn cos_2pi_over_p_poly(p: usize) -> Result<RatPoly, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let m = (p - 1) / 2;
    Ok(chebyshev_u(m).add(&chebyshev_u(m - 1)))
}

fn sturm_sequence(poly: &RatPoly) -> Result<Vec<RatPoly>, Refused> {
    if poly.degree().unwrap_or(0) == 0 {
        return Err(Refused::RootIsolationFailed {
            detail: "constant polynomial has no Sturm sequence",
        });
    }
    let mut seq = vec![poly.clone(), poly.derivative()];
    loop {
        let len = seq.len();
        let prev2 = slice_get(&seq, len - 2)?;
        let prev1 = slice_get(&seq, len - 1)?;
        if prev1.degree().is_none() {
            break;
        }
        let rem = prev2.rem(prev1)?.neg();
        if rem.degree().is_none() {
            break;
        }
        seq.push(rem);
        if seq.len() > 128 {
            return Err(Refused::RootIsolationFailed {
                detail: "Sturm sequence length bound exceeded",
            });
        }
    }
    Ok(seq)
}

fn sturm_sign_changes(seq: &[RatPoly], x: &BigRational) -> usize {
    let mut prev_sign: i8 = 0;
    let mut changes: usize = 0;
    for p in seq {
        let v = p.eval(x);
        let s: i8 = if v.is_positive() {
            1
        } else if v.is_negative() {
            -1
        } else {
            0
        };
        if s != 0 {
            if prev_sign != 0 && s != prev_sign {
                changes += 1;
            }
            prev_sign = s;
        }
    }
    changes
}

/// Certified isolation of the LARGEST real root of a square-free polynomial `poly` in `(-1, 1)`
/// to rational interval width `<= 2^{-target_bits}` using an exact Sturm sequence + bisection.
pub fn isolate_largest_root_in_unit_interval(
    poly: &RatPoly,
    target_bits: u32,
) -> Result<RatInterval, Refused> {
    let deg = poly.degree().ok_or(Refused::RootIsolationFailed {
        detail: "zero polynomial",
    })?;
    let seq = sturm_sequence(poly)?;
    let neg_one = rat_i64(-1);
    let pos_one = rat_i64(1);
    let total_roots = sturm_sign_changes(&seq, &neg_one)
        .checked_sub(sturm_sign_changes(&seq, &pos_one))
        .ok_or(Refused::RootIsolationFailed {
            detail: "invalid Sturm variation order",
        })?;
    if total_roots != deg {
        return Err(Refused::RootIsolationFailed {
            detail: "expected all roots distinct in (-1, 1)",
        });
    }
    let v_one = sturm_sign_changes(&seq, &pos_one);
    let mut lo = neg_one;
    let mut hi = pos_one;
    let two = rat_i64(2);
    let max_width = BigRational::new(BigInt::one(), pow2_bigint(target_bits));

    // Bisect maintaining: (hi, 1] has 0 roots, and (lo, hi] has >= 1 root (shrinking to 1 root).
    let mut iter_count: usize = 0;
    while (&hi - &lo) > max_width {
        iter_count = ck_add_usize(iter_count, 1, "sturm bisect iter")?;
        if iter_count > 256 {
            return Err(Refused::RootIsolationFailed {
                detail: "bisection iteration cap exceeded",
            });
        }
        let mid = (&lo + &hi) / &two;
        let val_mid = poly.eval(&mid);
        if val_mid.is_zero() {
            // Check whether any root lies strictly above `mid`.
            let v_mid = sturm_sign_changes(&seq, &mid);
            if v_mid > v_one {
                lo = mid;
            } else {
                return Ok(RatInterval::point(mid));
            }
        } else {
            let v_mid = sturm_sign_changes(&seq, &mid);
            let roots_above_mid = v_mid.checked_sub(v_one).unwrap_or(0);
            if roots_above_mid >= 1 {
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
    // Verify unique root isolation in (lo, hi] and zero roots in (hi, 1].
    let v_lo = sturm_sign_changes(&seq, &lo);
    let v_hi = sturm_sign_changes(&seq, &hi);
    if v_hi != v_one || v_lo != v_hi + 1 {
        return Err(Refused::RootIsolationFailed {
            detail: "post-bisection Sturm isolation invariant failed",
        });
    }
    if !(poly.eval(&lo) * poly.eval(&hi)).is_negative() {
        return Err(Refused::RootIsolationFailed {
            detail: "missing strict sign change on isolated interval",
        });
    }
    RatInterval::new(lo, hi)
}

/// Certified rational interval for `sqrt(y)` on `[0, 1]` when `y in [y_lo, y_hi] subset (0, 1]`.
pub fn isolate_pos_sqrt_interval(
    y: &RatInterval,
    target_bits: u32,
) -> Result<RatInterval, Refused> {
    y.validate()?;
    if !y.lo.is_positive() || y.hi > BigRational::one() {
        return Err(Refused::RootIsolationFailed {
            detail: "sqrt radicand interval must lie in (0, 1]",
        });
    }
    let two = rat_i64(2);
    let max_width = BigRational::new(BigInt::one(), pow2_bigint(target_bits));
    // Lower bound: largest s_lo with s_lo^2 <= y.lo.
    let mut a = BigRational::zero();
    let mut b = BigRational::one();
    while (&b - &a) > max_width {
        let m = (&a + &b) / &two;
        if &m * &m <= y.lo {
            a = m;
        } else {
            b = m;
        }
    }
    let s_lo = a;
    // Upper bound: smallest s_hi with s_hi^2 >= y.hi.
    let mut c = BigRational::zero();
    let mut d = BigRational::one();
    while (&d - &c) > max_width {
        let m = (&c + &d) / &two;
        if &m * &m >= y.hi {
            d = m;
        } else {
            c = m;
        }
    }
    let s_hi = d;
    if &s_lo * &s_lo > y.lo || &s_hi * &s_hi < y.hi {
        return Err(Refused::RootIsolationFailed {
            detail: "sqrt enclosure postcondition failed",
        });
    }
    RatInterval::new(s_lo, s_hi)
}

/// Certified rational isolating box for the first-positive-turn root `w = exp(i pi / (2p))`
/// and `z = w^4 = exp(2 pi i / p)`, both of width `<= 2^{-target_bits}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiedSmallAngleRoot {
    pub p: usize,
    pub w_box: ComplexInterval,
    pub z_box: ComplexInterval,
    pub lambda_box: RatInterval,
}

pub fn certify_small_angle_root_p(
    p: usize,
    target_bits: u32,
) -> Result<CertifiedSmallAngleRoot, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let p_u32 = u32::try_from(p).map_err(|_| Refused::Overflow {
        op: "u32::try_from",
        context: "certify_small_angle_root_p p",
    })?;
    let p_bits = (u32::BITS - p_u32.leading_zeros()).max(4);
    let base_guard = p_bits.checked_add(4).ok_or(Refused::Overflow {
        op: "checked_add",
        context: "certify_small_angle_root_p guard",
    })?;
    let tp = chebyshev_t(p);
    let mp = cos_2pi_over_p_poly(p)?;
    let one_iv = RatInterval::point(BigRational::one());
    let max_width = BigRational::new(BigInt::one(), pow2_bigint(target_bits));

    for attempt in 0u32..=4u32 {
        let extra = attempt.checked_mul(4).ok_or(Refused::Overflow {
            op: "checked_mul",
            context: "certify_small_angle_root_p retry",
        })?;
        let inner_bits = target_bits
            .checked_add(base_guard)
            .and_then(|v| v.checked_add(extra))
            .ok_or(Refused::Overflow {
                op: "checked_add",
                context: "certify_small_angle_root_p bits",
            })?;

        // 1. Isolate cos(pi / (2p)) as largest root of T_p(x).
        let w_re = isolate_largest_root_in_unit_interval(&tp, inner_bits)?;
        let w_im = isolate_pos_sqrt_interval(&one_iv.sub(&w_re.sq()), inner_bits)?;
        let w_box = ComplexInterval { re: w_re, im: w_im };

        // 2. Isolate cos(2 pi / p) as largest root of U_{(p-1)/2} + U_{(p-3)/2}.
        let z_re = isolate_largest_root_in_unit_interval(&mp, inner_bits)?;
        let z_im = isolate_pos_sqrt_interval(&one_iv.sub(&z_re.sq()), inner_bits)?;
        let z_box = ComplexInterval { re: z_re, im: z_im };

        if w_box.re.width() <= max_width
            && w_box.im.width() <= max_width
            && z_box.re.width() <= max_width
            && z_box.im.width() <= max_width
        {
            // 3. Cross-check algebraic compatibility: w^4 overlaps z, and w^p contains i = (0, 1).
            let w4 = w_box.pow(4);
            if !w4.overlaps(&z_box) {
                return Err(Refused::RootIsolationFailed {
                    detail: "w^4 box does not overlap z box",
                });
            }
            let wp = w_box.pow(p);
            if !wp.contains_point(&BigRational::zero(), &BigRational::one()) {
                return Err(Refused::RootIsolationFailed {
                    detail: "w^p box does not contain i = (0, 1)",
                });
            }

            let p2 = rat_usize(ck_mul_usize(p, p, "p^2")?);
            let lambda_box = one_iv.sub(&z_box.re).scale_rat(&p2);
            return Ok(CertifiedSmallAngleRoot {
                p,
                w_box,
                z_box,
                lambda_box,
            });
        }
    }

    Err(Refused::RootIsolationFailed {
        detail: "certified root box width exceeds target precision",
    })
}

/// 1-mode Cayley multiplier evaluated on a rational interval `a` via
/// `re = (4 - a^2) / (4 + a^2)` and `im = (-4 a) / (4 + a^2)`.
pub fn cayley1_interval(a: &RatInterval) -> Result<ComplexInterval, Refused> {
    let four = RatInterval::point(rat_i64(4));
    let a2 = a.sq();
    let den = four.add(&a2);
    let re = four.sub(&a2).div(&den)?;
    let im = a.scale_rat(&rat_i64(-4)).div(&den)?;
    Ok(ComplexInterval { re, im })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Der15001PrimeReport {
    pub p: usize,
    pub i_sq_eq_neg_one: bool,
    pub z_pow_p_eq_one: bool,
    pub z_sum_eq_zero: bool,
    pub gauss_norm_all_a_eq_p: bool,
    pub dense_v_eigenvalues_exact: bool,
    pub dense_v_pow_p_eq_id: bool,
    pub rough_cayley_diff_norm_sq: BigRational,
    pub rough_cayley_site0_mass: BigRational,
    pub rough_dense_site0_mass: BigRational,
    pub rough_discrepancy: BigRational,
    pub root_cert: CertifiedSmallAngleRoot,
    pub smooth_regularity_box: RatInterval,
    pub smooth_one_slice_diff_box: RatInterval,
    pub smooth_one_slice_bound: BigRational,
    pub smooth_fixed_time_dense_prob: BigRational,
    pub smooth_fixed_time_cayley_prob_box: RatInterval,
}

pub fn audit_der15001_prime(p: usize) -> Result<Der15001PrimeReport, Refused> {
    if !is_odd_prime_ge5(p) {
        return Err(Refused::InvalidPrime { p });
    }
    let one = Cyclo4p::one(p)?;
    let zero = Cyclo4p::zero(p)?;
    let neg_one = one.neg();
    let ci = Cyclo4p::gen_i(p)?;
    let cz = Cyclo4p::gen_z(p)?;

    let i_sq_eq_neg_one = ci.mul(&ci)? == neg_one && ci.conj()? == ci.neg();
    let z_pow_p_eq_one = cz.pow(p)? == one && cz.mul(&cz.conj()?)? == one;
    let mut z_sum = zero.clone();
    for r in 0..p {
        z_sum = z_sum.add(&Cyclo4p::z_pow(p, r)?)?;
    }
    let z_sum_eq_zero = z_sum == zero;

    let p_cyclo = Cyclo4p::of_rat(p, rat_usize(p))?;
    let mut gauss_norm_all_a_eq_p = true;
    for a in 1..p {
        let g = gauss_sum_cyclo(p, a)?;
        if g.mul(&g.conj()?)? != p_cyclo {
            gauss_norm_all_a_eq_p = false;
        }
    }

    // Check `V chi_k = z^{-(4a)^{-1} k^2} chi_k` at `a = 4^{-1} mod p` (so `(4a)^{-1} = 1`)
    // and at `a = 1`, plus `V^p = I` on all Fourier modes (and delta_0).
    let a_cal = mod_inv_prime(4, p)?;
    let mut dense_v_eigenvalues_exact = true;
    for &a in &[a_cal, 1usize] {
        let inv4a = mod_inv_prime(ck_mul_usize(4, a, "4a")?, p)?;
        for k in 0..p {
            let chi_k = fourier_mode_cyclo(p, k)?;
            let v_chi = dense_v_apply(p, a, &chi_k)?;
            let k2 = ck_rem_usize(ck_mul_usize(k, k, "k^2")?, p, "k^2 mod p")?;
            let pos_exp = ck_rem_usize(ck_mul_usize(inv4a, k2, "inv4a k^2")?, p, "exp")?;
            let neg_exp = if pos_exp == 0 {
                0
            } else {
                ck_sub_usize(p, pos_exp, "p - pos_exp")?
            };
            let eig = Cyclo4p::z_pow(p, neg_exp)?;
            let expected: Vec<Cyclo4p> = chi_k
                .iter()
                .map(|c| c.mul(&eig))
                .collect::<Result<Vec<_>, _>>()?;
            if v_chi != expected {
                dense_v_eigenvalues_exact = false;
            }
        }
    }

    let mut dense_v_pow_p_eq_id = true;
    let d0 = delta0_cyclo(p)?;
    let mut cur = d0.clone();
    for _ in 0..p {
        cur = dense_v_apply(p, a_cal, &cur)?;
    }
    if cur != d0 {
        dense_v_pow_p_eq_id = false;
    }
    let v_d0 = dense_v_apply(p, a_cal, &d0)?;
    let v_d0_0 = slice_get(&v_d0, 0)?;
    let dense_site0_cyclo = v_d0_0.mul(&v_d0_0.conj()?)?;
    let rough_dense_site0_mass = dense_site0_cyclo
        .as_rat()
        .ok_or(Refused::InvalidParameter {
            detail: "dense site-zero mass must be rational",
        })?;

    // Rough site-mass negative on delta_0 at L = 1, tau = 1 / (4 p^2).
    let p2 = ck_mul_usize(p, p, "p^2")?;
    let four_p2 = ck_mul_usize(4, p2, "4 p^2")?;
    let tau_rough = rat_div(&BigRational::one(), &rat_usize(four_p2), "tau_rough")?;
    let box_len = BigRational::one();
    let mut delta0_g = vec![GaussRat::zero(); p];
    *slice_get_mut(&mut delta0_g, 0)? = GaussRat::one();
    let u_rough = cayley_mat(p, &box_len, &tau_rough)?;
    let u_delta0 = u_rough.mul_vec(&delta0_g)?;
    let rough_cayley_diff_norm_sq = count_norm_sq(&vec_sub(&u_delta0, &delta0_g)?);
    let rough_cayley_site0_mass = slice_get(&u_delta0, 0)?.norm_sq();
    let rough_discrepancy = &rough_cayley_site0_mass - &rough_dense_site0_mass;

    // Smooth two-mode comparison in certified first-positive-turn embedding (width <= 2^{-20}).
    let root_cert = certify_small_angle_root_p(p, 20)?;
    let lam = &root_cert.lambda_box;
    let lam2 = lam.sq();
    let lam6 = lam2.mul(&lam2).mul(&lam2);
    let smooth_regularity_box = lam6.scale_rat(&rat_frac(16, 25)?);

    // T = 1/64, M = p^2, tau = 1 / (64 p^2).
    let sixty_four_p2 = ck_mul_usize(64, p2, "64 p^2")?;
    let tau_smooth = rat_div(&BigRational::one(), &rat_usize(sixty_four_p2), "tau_smooth")?;

    // One-slice: P(V psi) = (288 / (625 p^2)) * lambda, P(U psi) = (144/625) |1 - c(tau lambda)|^2.
    let coeff_v = rat_div(
        &rat_i64(288),
        &rat_usize(ck_mul_usize(625, p2, "625 p^2")?),
        "288/(625 p^2)",
    )?;
    let p_v_one = lam.scale_rat(&coeff_v);
    let a_one = lam.scale_rat(&tau_smooth);
    let c_one = cayley1_interval(&a_one)?;
    let one_c = ComplexInterval::one();
    let p_u_one = one_c.sub(&c_one).norm_sq().scale_rat(&rat_frac(144, 625)?);
    let smooth_one_slice_diff_box = p_v_one.sub(&p_u_one);
    let smooth_one_slice_bound = rat_div(
        &rat_i64(18432),
        &rat_usize(ck_mul_usize(625, p2, "625 p^2")?),
        "18432/(625 p^2)",
    )?;

    // Fixed time M = p^2: V^{p^2} = (V^p)^p = I => P(V^{p^2} psi) = 0;
    // compute exact U^{p^2} mode multiplier c(tau * lambda)^{p^2} via binary interval squaring!
    // Better yet: compute exact endpoint evaluation on `s = lambda / 64 in [lam.lo/64, lam.hi/64]`
    // AND direct rational powering on the isolated interval (using refined 32-bit interval so
    // interval wrapping over p^2 <= 289 steps remains tiny!).
    let root_fine = certify_small_angle_root_p(p, 36)?;
    let a_fine = root_fine.lambda_box.scale_rat(&tau_smooth);
    let c_fine = cayley1_interval(&a_fine)?;
    let mut c_pow = ComplexInterval::one();
    let mut base = c_fine;
    let mut e = p2;
    while e > 0 {
        if (e & 1) == 1 {
            c_pow = c_pow.mul(&base);
        }
        e >>= 1;
        if e > 0 {
            base = base.mul(&base);
        }
    }
    let smooth_fixed_time_cayley_prob_box =
        one_c.sub(&c_pow).norm_sq().scale_rat(&rat_frac(144, 625)?);

    Ok(Der15001PrimeReport {
        p,
        i_sq_eq_neg_one,
        z_pow_p_eq_one,
        z_sum_eq_zero,
        gauss_norm_all_a_eq_p,
        dense_v_eigenvalues_exact,
        dense_v_pow_p_eq_id,
        rough_cayley_diff_norm_sq,
        rough_cayley_site0_mass,
        rough_dense_site0_mass,
        rough_discrepancy,
        root_cert,
        smooth_regularity_box,
        smooth_one_slice_diff_box,
        smooth_one_slice_bound,
        smooth_fixed_time_dense_prob: BigRational::zero(),
        smooth_fixed_time_cayley_prob_box,
    })
}

/// Odd-grid out-of-band sampling negative (`N = 2k + 1 >= 3`):
/// `f(z) = (3 + 4 z)/5` and `g(z) = (3 z^N + 4 z)/5` agree on all `N`-th roots of unity,
/// yet after half-turn mode step `(-1)^j` yield `(1 + z)` projection probabilities `1/50` vs `49/50`.
pub fn audit_out_of_band_sampling(n: usize) -> Result<(BigRational, BigRational, BigRational), Refused> {
    if n < 3 || n % 2 == 0 {
        return Err(Refused::InvalidParameter {
            detail: "out-of-band negative requires odd N >= 3",
        });
    }
    let c3 = rat_frac(3, 5)?;
    let c4 = rat_frac(4, 5)?;
    let sign_n = rat_i64(-1); // (-1)^N = -1 because N is odd
    let sign_0 = BigRational::one();
    let sign_1 = rat_i64(-1);

    // After half-turn step on grid (where z^N = 1):
    // f_after = (3/5 * 1) chi_0 + (4/5 * (-1)) chi_1
    // g_after = (3/5 * (-1)) chi_0 + (4/5 * (-1)) chi_1
    let inner_f = &c3 * &sign_0 + &c4 * &sign_1;
    let inner_g = &c3 * &sign_n + &c4 * &sign_1;
    let prob_f = (&inner_f * &inner_f) / rat_i64(2);
    let prob_g = (&inner_g * &inner_g) / rat_i64(2);
    let min_worst_case_err = (&prob_g - &prob_f).abs() / rat_i64(2);
    Ok((prob_f, prob_g, min_worst_case_err))
}

/* =========================================================================
 * Section 4: DER-15002 (Explicit-Gap Action Cancellation vs N = 4K, d = 1)
 * ========================================================================= */

/// Explicit-gap cancellation bound `4 / (g * K^2)` with mandatory positive gap check `g > 0`.
pub fn cancellation_gap_bound(g: &BigRational, k: usize) -> Result<BigRational, Refused> {
    if !g.is_positive() {
        return Err(Refused::NonPositiveGap);
    }
    if k == 0 {
        return Err(Refused::NonPositiveParameter { name: "K" });
    }
    let k2 = rat_usize(ck_mul_usize(k, k, "K^2")?);
    rat_div(&rat_i64(4), &(g * &k2), "4 / (g K^2)")
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Der15002GapReport {
    pub k: usize,
    pub d: usize,
    pub telescoping_exact: bool,
    pub parallelogram_eq_four: bool,
    pub norm_d_over_k_sq: BigRational,
    pub gap_g: BigRational,
    pub gap_bound: BigRational,
}

/// Checks `(q - 1) D = z^{s0} (q^K - 1)`, `|(q - 1) D|^2 + |q^K + 1|^2 = 4`, and
/// `|D / K|^2 <= 4 / (g K^2)` on an exact rational unit-circle point `z` (`|z|^2 = 1`).
pub fn audit_der15002_rational_gap(
    z: &GaussRat,
    s0: usize,
    d: usize,
    k: usize,
    gap_g: &BigRational,
) -> Result<Der15002GapReport, Refused> {
    if z.norm_sq() != BigRational::one() {
        return Err(Refused::InvalidParameter {
            detail: "z must lie on the unit circle |z|^2 = 1",
        });
    }
    if k == 0 {
        return Err(Refused::NonPositiveParameter { name: "K" });
    }
    let q = z.pow(d);
    let q_minus_1 = q.sub(&GaussRat::one());
    let actual_gap = q_minus_1.norm_sq();
    if !gap_g.is_positive() {
        return Err(Refused::NonPositiveGap);
    }
    if gap_g > &actual_gap {
        return Err(Refused::InvalidParameter {
            detail: "declared gap g exceeds |z^d - 1|^2",
        });
    }
    let z_s0 = z.pow(s0);
    let mut sum_d = GaussRat::zero();
    for j in 0..k {
        let jd = ck_mul_usize(j, d, "j*d")?;
        let exp = ck_add_usize(s0, jd, "s0 + j*d")?;
        sum_d = sum_d.add(&z.pow(exp));
    }
    let lhs = q_minus_1.mul(&sum_d);
    let q_k = q.pow(k);
    let rhs = z_s0.mul(&q_k.sub(&GaussRat::one()));
    let telescoping_exact = lhs == rhs;
    let para = lhs.norm_sq() + q_k.add(&GaussRat::one()).norm_sq();
    let parallelogram_eq_four = para == rat_i64(4);
    let k_rat = rat_usize(k);
    let norm_d_over_k_sq = sum_d.norm_sq() / (&k_rat * &k_rat);
    let gap_bound = cancellation_gap_bound(gap_g, k)?;
    Ok(Der15002GapReport {
        k,
        d,
        telescoping_exact,
        parallelogram_eq_four,
        norm_d_over_k_sq,
        gap_g: gap_g.clone(),
        gap_bound,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Der15002CountermodelReport {
    pub k: usize,
    pub n: usize,
    pub z_box: ComplexInterval,
    pub all_first_quadrant: bool,
    pub norm_d_over_k_sq_box: RatInterval,
    pub gap_z_minus_1_sq_box: RatInterval,
}

/// Certified first-quadrant countermodel `N = 4K, d = 1` (`z = exp(i pi / (2K))`) via exact Sturm
/// root isolation on `T_K(x)` (width `<= 2^{-24}`), certifying `|D / K|^2 >= 1/2` and `|z - 1|^2 <= 4/K^2`.
pub fn audit_der15002_first_quadrant(k: usize) -> Result<Der15002CountermodelReport, Refused> {
    if k == 0 {
        return Err(Refused::NonPositiveParameter { name: "K" });
    }
    let n = ck_mul_usize(4, k, "N = 4K")?;
    let z_box = if k == 1 {
        ComplexInterval {
            re: RatInterval::point(BigRational::zero()),
            im: RatInterval::point(BigRational::one()),
        }
    } else {
        let tk = chebyshev_t(k);
        let z_re = isolate_largest_root_in_unit_interval(&tk, 28)?;
        let one_iv = RatInterval::point(BigRational::one());
        let z_im = isolate_pos_sqrt_interval(&one_iv.sub(&z_re.sq()), 28)?;
        ComplexInterval { re: z_re, im: z_im }
    };
    let mut sum_d = ComplexInterval::zero();
    let mut cur = ComplexInterval::one();
    let mut all_first_quadrant = true;
    for _ in 0..k {
        if cur.re.lo.is_negative() || cur.im.lo.is_negative() {
            all_first_quadrant = false;
        }
        sum_d = sum_d.add(&cur);
        cur = cur.mul(&z_box);
    }
    let k2 = rat_usize(ck_mul_usize(k, k, "K^2")?);
    let inv_k2 = rat_div(&BigRational::one(), &k2, "1/K^2")?;
    let norm_d_over_k_sq_box = sum_d.norm_sq().scale_rat(&inv_k2);
    let gap_z_minus_1_sq_box = z_box.sub(&ComplexInterval::one()).norm_sq();
    Ok(Der15002CountermodelReport {
        k,
        n,
        z_box,
        all_first_quadrant,
        norm_d_over_k_sq_box,
        gap_z_minus_1_sq_box,
    })
}

/// Positive control with a shrinking gap `g_m = 4 / (m^2 + 1) -> 0` purely inside `Q(i)`:
/// for `K = m^2` and `q_m = (m^2 - 1)/(m^2 + 1) + i (2m)/(m^2 + 1)`, `|q_m|^2 = 1` and
/// `|D_{m^2} / m^2|^2 <= 4 / (g_m m^4) = (m^2 + 1) / m^4 <= 2 / m^2 -> 0`, demonstrating
/// that removing a uniform positive gap permits shrinking-gap cancellation (`DER-15002` scope).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShrinkingGapAudit {
    pub m: usize,
    pub k: usize,
    pub q: GaussRat,
    pub q_unit_norm: bool,
    pub gap_gm: BigRational,
    pub expected_gap_gm: BigRational,
    pub k_sq_gap_gm: BigRational,
    pub telescoping_exact: bool,
    pub parallelogram_eq_four: bool,
    pub norm_d_over_k_sq: BigRational,
    pub certified_bound_m2_plus_1_over_m4: BigRational,
    pub upper_bound_two_over_m2: BigRational,
    pub decay_bounds_hold: bool,
}

pub fn audit_shrinking_gap_rational_family(m: usize) -> Result<ShrinkingGapAudit, Refused> {
    if m == 0 {
        return Err(Refused::NonPositiveParameter { name: "m" });
    }
    let m2 = ck_mul_usize(m, m, "shrinking_gap m^2")?;
    let m4 = ck_mul_usize(m2, m2, "shrinking_gap m^4")?;
    let m2_plus_1 = ck_add_usize(m2, 1, "shrinking_gap m^2+1")?;

    let m_q = rat_usize(m);
    let m2_q = rat_usize(m2);
    let den_q = rat_usize(m2_plus_1);
    let re = rat_div(&(&m2_q - BigRational::one()), &den_q, "q_m.re")?;
    let im = rat_div(&(rat_i64(2) * &m_q), &den_q, "q_m.im")?;
    let q = GaussRat::new(re, im);

    let q_unit_norm = q.norm_sq() == BigRational::one();
    let gap_gm = q.sub(&GaussRat::one()).norm_sq();
    let expected_gap_gm = rat_div(&rat_i64(4), &den_q, "4/(m^2+1)")?;
    let report = audit_der15002_rational_gap(&q, 0, 1, m2, &expected_gap_gm)?;

    let m4_q = rat_usize(m4);
    let k_sq_gap_gm = &m4_q * &gap_gm;
    let certified_bound_m2_plus_1_over_m4 = rat_div(&den_q, &m4_q, "(m^2+1)/m^4")?;
    let upper_bound_two_over_m2 = rat_div(&rat_i64(2), &m2_q, "2/m^2")?;
    let decay_bounds_hold = q_unit_norm
        && gap_gm == expected_gap_gm
        && report.telescoping_exact
        && report.parallelogram_eq_four
        && report.gap_bound == certified_bound_m2_plus_1_over_m4
        && report.norm_d_over_k_sq <= certified_bound_m2_plus_1_over_m4
        && certified_bound_m2_plus_1_over_m4 <= upper_bound_two_over_m2;

    Ok(ShrinkingGapAudit {
        m,
        k: m2,
        q,
        q_unit_norm,
        gap_gm,
        expected_gap_gm,
        k_sq_gap_gm,
        telescoping_exact: report.telescoping_exact,
        parallelogram_eq_four: report.parallelogram_eq_four,
        norm_d_over_k_sq: report.norm_d_over_k_sq,
        certified_bound_m2_plus_1_over_m4,
        upper_bound_two_over_m2,
        decay_bounds_hold,
    })
}

/* =========================================================================
 * Section 5: Explicit Mutated-Oracle Controls (4 Killed Rust Mutations)
 * ========================================================================= */

/// Mutation M1 control: unnormalized `K` in place of `V = K * conj(G) / p`.
pub fn mutant_unnormalized_k_violates_unitarity(p: usize, a: usize) -> Result<bool, Refused> {
    let d0 = delta0_cyclo(p)?;
    let k_d0 = dense_k_apply(p, a, &d0)?;
    let entry0 = slice_get(&k_d0, 0)?;
    let mass0 = entry0.mul(&entry0.conj()?)?;
    let expected = Cyclo4p::of_rat(p, rat_div(&BigRational::one(), &rat_usize(p), "1/p")?)?;
    Ok(mass0 != expected)
}

/// Mutation M2 control: reversed Fourier multiplier sign `z^{+(4a)^{-1} k^2}` on `V chi_1`.
pub fn mutant_reversed_fourier_sign_fails(p: usize, a: usize) -> Result<bool, Refused> {
    let inv4a = mod_inv_prime(ck_mul_usize(4, a, "4a")?, p)?;
    let chi1 = fourier_mode_cyclo(p, 1)?;
    let v_chi1 = dense_v_apply(p, a, &chi1)?;
    let wrong_eig = Cyclo4p::z_pow(p, inv4a)?;
    let wrong_vec: Vec<Cyclo4p> = chi1
        .iter()
        .map(|c| c.mul(&wrong_eig))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(v_chi1 != wrong_vec)
}

/// Mutation M3 control: omitting factor `2` in `E_N(R f) <= 2 E_{2N}(f)` fails on even-supported state.
pub fn mutant_omitted_factor_two_fails(n_coarse: usize) -> Result<bool, Refused> {
    if n_coarse < 1 {
        return Err(Refused::InvalidGridSize {
            n: n_coarse,
            min_required: 1,
        });
    }
    let n_fine = ck_mul_usize(2, n_coarse, "2N")?;
    let mut f = vec![GaussRat::zero(); n_fine];
    for j in 0..n_coarse {
        let idx = ck_mul_usize(2, j, "2j")?;
        *slice_get_mut(&mut f, idx)? = GaussRat::one();
    }
    let rf = restrict_even(&f)?;
    let e_coarse = mean_norm_sq(&rf)?;
    let e_fine = mean_norm_sq(&f)?;
    // Claim `E_N(R f) <= E_{2N}(f)` is false because `1 > 1/2`!
    Ok(e_coarse > e_fine && e_coarse == rat_i64(2) * &e_fine)
}

/// Mutation M4 control: gapless cancellation (`g <= 0` or `d = 0`) is refused / violates decay.
pub fn mutant_gapless_cancellation_refused(k: usize) -> Result<bool, Refused> {
    if k == 0 {
        return Err(Refused::NonPositiveParameter { name: "K" });
    }
    let refused_zero = cancellation_gap_bound(&BigRational::zero(), k) == Err(Refused::NonPositiveGap);
    let refused_neg = cancellation_gap_bound(&rat_i64(-1), k) == Err(Refused::NonPositiveGap);
    // At d = 0 (zero gap), D = K * z^{s0} so |D / K|^2 = 1 for all K >= 1.
    let z = GaussRat::i_unit();
    let mut sum_d = GaussRat::zero();
    for _ in 0..k {
        sum_d = sum_d.add(&GaussRat::one());
    }
    let k_rat = rat_usize(k);
    let d_over_k_sq = rat_div(
        &sum_d.norm_sq(),
        &(&k_rat * &k_rat),
        "mutant_gapless_cancellation_refused",
    )?;
    let _ = z;
    Ok(refused_zero && refused_neg && d_over_k_sq == BigRational::one())
}

#[cfg(test)]
mod unit_tests {
    use super::*;

    #[test]
    fn unit_basic_arithmetic_and_refusals() {
        assert_eq!(
            GaussRat::zero().inv(),
            Err(Refused::DivisionByZero {
                context: "GaussRat::inv"
            })
        );
        assert_eq!(
            cancellation_gap_bound(&BigRational::zero(), 5),
            Err(Refused::NonPositiveGap)
        );
        assert_eq!(
            is_odd_prime_ge5(4),
            false
        );
        assert!(is_odd_prime_ge5(5));
        assert!(is_odd_prime_ge5(17));
        let bad_iv = RatInterval {
            lo: rat_i64(1),
            hi: rat_i64(0),
        };
        assert_eq!(bad_iv.inv(), Err(Refused::InvalidInterval));
    }
}
