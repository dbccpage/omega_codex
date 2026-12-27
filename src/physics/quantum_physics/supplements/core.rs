//! Exact scalars, refusals and shape checks shared by the quantum supplements.
//!
//! Port of the parts of `code/python/src/wdp/core.py` that the quantum supplements use:
//! `GaussianRational` (here [`Gq`]), `RefusalCode`, `Accepted`/`Refused` (here
//! [`Outcome`], a `Result`), and the rectangular-matrix check of
//! `require_gaussian_matrix`. Python's float and bool firewall is enforced here by the
//! types: every scalar is a [`BigRational`] or a pair of them, and no API takes `f64`.
//!
//! The rational square root follows `rational_sqrt` in anomalon
//! `omega_engine/crates_rs/omega_wdp/src/amplitude_bridge.rs` at revision `cdbd787a9f`
//! (adapted: same test, free function over `BigRational`).

use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// An exact rational.
pub type Q = BigRational;

/// `n / d` as an exact rational. Panics if `d == 0`; meant for literals and tests.
pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// The integer `n` as an exact rational.
pub fn qi(n: i64) -> Q {
    BigRational::from_integer(BigInt::from(n))
}

/// The rational square root of a nonnegative rational, when it has one.
pub fn rational_sqrt(x: &Q) -> Option<Q> {
    if x.is_negative() {
        return None;
    }
    let root = |n: &BigInt| {
        let r = n.sqrt();
        (&r * &r == *n).then_some(r)
    };
    Some(BigRational::new(root(x.numer())?, root(x.denom())?))
}

/// A Gaussian rational `re + i im` in `Q(i)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Gq {
    pub re: Q,
    pub im: Q,
}

impl Gq {
    pub fn new(re: Q, im: Q) -> Self {
        Self { re, im }
    }
    /// A real Gaussian rational.
    pub fn real(re: Q) -> Self {
        Self { re, im: Q::zero() }
    }
    /// `re_n/re_d + i im_n/im_d` from machine integers. Panics on a zero denominator.
    pub fn from_parts(re_n: i64, re_d: i64, im_n: i64, im_d: i64) -> Self {
        Self::new(q(re_n, re_d), q(im_n, im_d))
    }
    /// The integer `n` as a Gaussian rational.
    pub fn int(n: i64) -> Self {
        Self::real(qi(n))
    }
    pub fn zero() -> Self {
        Self::real(Q::zero())
    }
    pub fn one() -> Self {
        Self::real(Q::one())
    }
    pub fn i() -> Self {
        Self::new(Q::zero(), Q::one())
    }
    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }
    pub fn is_real(&self) -> bool {
        self.im.is_zero()
    }
    /// The field norm `re^2 + im^2`.
    pub fn norm_sq(&self) -> Q {
        &self.re * &self.re + &self.im * &self.im
    }
    pub fn conj(&self) -> Self {
        Self::new(self.re.clone(), -&self.im)
    }
    /// `conj(z) / N(z)`, or `None` for zero.
    pub fn inverse(&self) -> Option<Self> {
        let n = self.norm_sq();
        if n.is_zero() {
            return None;
        }
        Some(Self::new(&self.re / &n, -&self.im / &n))
    }
    /// Multiplication by a rational.
    pub fn scale(&self, s: &Q) -> Self {
        Self::new(&self.re * s, &self.im * s)
    }
}

impl fmt::Display for Gq {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({} + {}i)", self.re, self.im)
    }
}

impl<'a> Add<&'a Gq> for &'a Gq {
    type Output = Gq;
    fn add(self, o: &Gq) -> Gq {
        Gq::new(&self.re + &o.re, &self.im + &o.im)
    }
}
impl<'a> Sub<&'a Gq> for &'a Gq {
    type Output = Gq;
    fn sub(self, o: &Gq) -> Gq {
        Gq::new(&self.re - &o.re, &self.im - &o.im)
    }
}
impl<'a> Mul<&'a Gq> for &'a Gq {
    type Output = Gq;
    fn mul(self, o: &Gq) -> Gq {
        Gq::new(
            &self.re * &o.re - &self.im * &o.im,
            &self.re * &o.im + &self.im * &o.re,
        )
    }
}
impl Neg for &Gq {
    type Output = Gq;
    fn neg(self) -> Gq {
        Gq::new(-&self.re, -&self.im)
    }
}
impl Add for Gq {
    type Output = Gq;
    fn add(self, o: Gq) -> Gq {
        &self + &o
    }
}
impl Sub for Gq {
    type Output = Gq;
    fn sub(self, o: Gq) -> Gq {
        &self - &o
    }
}
impl Mul for Gq {
    type Output = Gq;
    fn mul(self, o: Gq) -> Gq {
        &self * &o
    }
}
impl Neg for Gq {
    type Output = Gq;
    fn neg(self) -> Gq {
        -&self
    }
}

/// A matrix over `Q(i)` as rows. Inputs are checked to be rectangular where used.
pub type GMatrix = Vec<Vec<Gq>>;

/// Categorical refusal codes (the subset of Python's `RefusalCode` used here).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefusalCode {
    InvalidInput,
    CertificateMismatch,
    BudgetExhausted,
    Unbounded,
    NotRetained,
}

/// A typed refusal with a human-readable reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    pub code: RefusalCode,
    pub message: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {}", self.code, self.message)
    }
}

/// `Ok` is Python's `Accepted`, `Err` its `Refused`.
pub type Outcome<T> = Result<T, Refusal>;

/// Build a refusal.
pub fn refusal(code: RefusalCode, message: impl Into<String>) -> Refusal {
    Refusal {
        code,
        message: message.into(),
    }
}

/// `Err(refusal(code, message))`.
pub fn refuse<T>(code: RefusalCode, message: impl Into<String>) -> Outcome<T> {
    Err(refusal(code, message))
}

/// The shape `(rows, cols)` of a rectangular matrix; the empty matrix is `(0, 0)`.
/// A ragged matrix is refused with `InvalidInput`, as `require_gaussian_matrix` does.
pub fn shape<T>(m: &[Vec<T>], role: &str) -> Outcome<(usize, usize)> {
    let Some(first) = m.first() else {
        return Ok((0, 0));
    };
    let cols = first.len();
    for (r, row) in m.iter().enumerate() {
        if row.len() != cols {
            return refuse(
                RefusalCode::InvalidInput,
                format!(
                    "Non-uniform row length in '{role}': expected {cols}, got {} at row {r}",
                    row.len()
                ),
            );
        }
    }
    Ok((m.len(), cols))
}

/// The side of a square matrix; a ragged or non-square matrix is refused.
pub fn square(m: &[Vec<Gq>], role: &str) -> Outcome<usize> {
    let (r, c) = shape(m, role)?;
    if r != c {
        return refuse(
            RefusalCode::InvalidInput,
            format!("'{role}' must be square, got {r}x{c}"),
        );
    }
    Ok(r)
}
