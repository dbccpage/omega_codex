//! Core types for the WDP port: refusal codes, the Accepted/Refused railway,
//! exact rationals, Gaussian rationals over Q(i), and a small JSON-like value.
//!
//! Port of `code/python/src/wdp/core.py` (reconstructed from the Python; no legacy
//! Rust reused). The Python "float firewall" (`require_fraction`, `require_int`,
//! `require_vector`, `require_matrix`, `require_gaussian`, `require_gaussian_matrix`)
//! rejected floats and booleans at run time. Here the API takes [`Rat`], integer, and
//! [`GaussianRational`] types, so a float or a boolean cannot reach a numeric role;
//! those run-time validators are not ported. Rectangularity checks that the Python
//! made inside `require_matrix` are done where a matrix is consumed.
//!
//! `Accepted(value)` is `Ok(value)` and `Refused(code, message)` is `Err(Refused)`.
//! Python `ValueError`/`TypeError`/`KeyError`/`IndexError` raised on bad input become
//! `Refused` with [`RefusalCode::InvalidInput`] unless the Python used another code.
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

/// Exact rational number (Python `fractions.Fraction`).
pub type Rat = BigRational;

/// Dense rational matrix as a list of rows.
pub type Matrix = Vec<Vec<Rat>>;

/// The rational `n/d`. Panics if `d == 0`; intended for literal fixtures.
pub fn rat(n: i64, d: i64) -> Rat {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// The integer `n` as a rational.
pub fn rint(n: i64) -> Rat {
    BigRational::from_integer(BigInt::from(n))
}

/// Authority effect annotation. Every accepted outcome in this module carries `None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AuthorityEffect {
    None,
}

impl AuthorityEffect {
    pub fn as_str(&self) -> &'static str {
        "None"
    }
}

/// The authority effect of every `Ok` outcome in this module (Python `Accepted.authority_effect`).
pub const ACCEPTED_AUTHORITY_EFFECT: AuthorityEffect = AuthorityEffect::None;

/// Categorical refusal codes (Python `RefusalCode`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RefusalCode {
    InvalidInput,
    CertificateMismatch,
    BudgetExhausted,
    Unbounded,
    NoRule,
    NotRetained,
    ScopeViolation,
}

impl RefusalCode {
    pub fn as_str(&self) -> &'static str {
        match self {
            RefusalCode::InvalidInput => "INVALID_INPUT",
            RefusalCode::CertificateMismatch => "CERTIFICATE_MISMATCH",
            RefusalCode::BudgetExhausted => "BUDGET_EXHAUSTED",
            RefusalCode::Unbounded => "UNBOUNDED",
            RefusalCode::NoRule => "NO_RULE",
            RefusalCode::NotRetained => "NOT_RETAINED",
            RefusalCode::ScopeViolation => "SCOPE_VIOLATION",
        }
    }
}

/// A refused computation with its code and a message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub code: RefusalCode,
    pub message: String,
}

impl Refused {
    pub fn new(code: RefusalCode, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code.as_str(), self.message)
    }
}

impl std::error::Error for Refused {}

/// Railway outcome: `Ok` is Python `Accepted`, `Err` is Python `Refused`.
pub type Outcome<T> = Result<T, Refused>;

pub(crate) fn refuse<T>(code: RefusalCode, message: impl Into<String>) -> Outcome<T> {
    Err(Refused::new(code, message))
}

pub(crate) fn invalid(message: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::InvalidInput, message)
}

pub(crate) fn mismatch(message: impl Into<String>) -> Refused {
    Refused::new(RefusalCode::CertificateMismatch, message)
}

/// Refuses unless every row has the same length; returns the column count (0 for no rows).
pub(crate) fn require_rectangular(rows: &[Vec<Rat>], role: &str) -> Outcome<usize> {
    let cols = rows.first().map_or(0, |r| r.len());
    for (i, row) in rows.iter().enumerate() {
        if row.len() != cols {
            return Err(invalid(format!(
                "Non-uniform row length in '{role}': expected {cols}, got {} at row {i}",
                row.len()
            )));
        }
    }
    Ok(cols)
}

/// Refuses unless the matrix is square with at least one row; returns its size.
pub(crate) fn require_square(rows: &[Vec<Rat>], role: &str) -> Outcome<usize> {
    let n = rows.len();
    if n == 0 {
        return Err(invalid(format!("Matrix '{role}' must be non-empty")));
    }
    for (i, row) in rows.iter().enumerate() {
        if row.len() != n {
            return Err(invalid(format!(
                "Matrix '{role}' row {i} length {} != {n}",
                row.len()
            )));
        }
    }
    Ok(n)
}

/// Exact Gaussian rational `re + i im` in Q(i).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GaussianRational {
    pub re: Rat,
    pub im: Rat,
}

impl GaussianRational {
    pub fn new(re: Rat, im: Rat) -> Self {
        Self { re, im }
    }

    /// `re + i im` from integers (Python `from_parts` with int arguments).
    pub fn from_ints(re: i64, im: i64) -> Self {
        Self::new(rint(re), rint(im))
    }

    pub fn from_rat(re: Rat) -> Self {
        Self::new(re, Rat::zero())
    }

    pub fn zero() -> Self {
        Self::from_ints(0, 0)
    }

    pub fn one() -> Self {
        Self::from_ints(1, 0)
    }

    pub fn is_zero(&self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    /// Field norm `re^2 + im^2`.
    pub fn norm_sq(&self) -> Rat {
        &self.re * &self.re + &self.im * &self.im
    }

    pub fn conj(&self) -> Self {
        Self::new(self.re.clone(), -self.im.clone())
    }

    /// `z^{-1} = conj(z) / N(z)`; refuses zero (Python raised `ZeroDivisionError`).
    pub fn inverse(&self) -> Outcome<Self> {
        let n = self.norm_sq();
        if n.is_zero() {
            return Err(invalid("Cannot invert zero in Q(i)"));
        }
        Ok(Self::new(&self.re / &n, -(&self.im / &n)))
    }

    pub fn checked_div(&self, other: &Self) -> Outcome<Self> {
        Ok(self * &other.inverse()?)
    }

    pub fn scale(&self, r: &Rat) -> Self {
        Self::new(&self.re * r, &self.im * r)
    }

    /// Equality with a rational (Python `z == Fraction`).
    pub fn eq_rat(&self, r: &Rat) -> bool {
        self.im.is_zero() && &self.re == r
    }
}

impl<'a> Add<&'a GaussianRational> for &'a GaussianRational {
    type Output = GaussianRational;
    fn add(self, o: &GaussianRational) -> GaussianRational {
        GaussianRational::new(&self.re + &o.re, &self.im + &o.im)
    }
}

impl<'a> Sub<&'a GaussianRational> for &'a GaussianRational {
    type Output = GaussianRational;
    fn sub(self, o: &GaussianRational) -> GaussianRational {
        GaussianRational::new(&self.re - &o.re, &self.im - &o.im)
    }
}

impl<'a> Mul<&'a GaussianRational> for &'a GaussianRational {
    type Output = GaussianRational;
    fn mul(self, o: &GaussianRational) -> GaussianRational {
        GaussianRational::new(
            &self.re * &o.re - &self.im * &o.im,
            &self.re * &o.im + &self.im * &o.re,
        )
    }
}

impl Add for GaussianRational {
    type Output = GaussianRational;
    fn add(self, o: GaussianRational) -> GaussianRational {
        &self + &o
    }
}

impl Sub for GaussianRational {
    type Output = GaussianRational;
    fn sub(self, o: GaussianRational) -> GaussianRational {
        &self - &o
    }
}

impl Mul for GaussianRational {
    type Output = GaussianRational;
    fn mul(self, o: GaussianRational) -> GaussianRational {
        &self * &o
    }
}

impl Neg for GaussianRational {
    type Output = GaussianRational;
    fn neg(self) -> GaussianRational {
        GaussianRational::new(-self.re, -self.im)
    }
}

/// Dense matrix over Q(i).
pub type GMatrix = Vec<Vec<GaussianRational>>;

/// A JSON-like value for payloads, receipts, and chapter reports.
///
/// Python passed `dict[str, Any]` here. `Rat` has no JSON form: Python's
/// `payload_digest` fell back to `repr` for it, while [`crate::wdp::digest`] refuses it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Null,
    Bool(bool),
    Int(BigInt),
    Rat(Rat),
    Str(String),
    List(Vec<Value>),
    Map(BTreeMap<String, Value>),
}

impl Value {
    /// Python truthiness: `None`, `False`, `0`, `""`, `[]`, `{}` are false.
    pub fn is_truthy(&self) -> bool {
        match self {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Int(i) => !i.is_zero(),
            Value::Rat(r) => !r.is_zero(),
            Value::Str(s) => !s.is_empty(),
            Value::List(l) => !l.is_empty(),
            Value::Map(m) => !m.is_empty(),
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_rat(&self) -> Option<&Rat> {
        match self {
            Value::Rat(r) => Some(r),
            _ => None,
        }
    }

    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            Value::Int(i) => Some(i),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn map<const N: usize>(entries: [(&str, Value); N]) -> Value {
        Value::Map(entries.into_iter().map(|(k, v)| (k.to_owned(), v)).collect())
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Self {
        Value::Bool(b)
    }
}
impl From<i64> for Value {
    fn from(i: i64) -> Self {
        Value::Int(BigInt::from(i))
    }
}
impl From<usize> for Value {
    fn from(i: usize) -> Self {
        Value::Int(BigInt::from(i))
    }
}
impl From<BigInt> for Value {
    fn from(i: BigInt) -> Self {
        Value::Int(i)
    }
}
impl From<Rat> for Value {
    fn from(r: Rat) -> Self {
        Value::Rat(r)
    }
}
impl From<&str> for Value {
    fn from(s: &str) -> Self {
        Value::Str(s.to_owned())
    }
}
impl From<String> for Value {
    fn from(s: String) -> Self {
        Value::Str(s)
    }
}
impl From<Vec<Value>> for Value {
    fn from(v: Vec<Value>) -> Self {
        Value::List(v)
    }
}
impl From<Vec<Rat>> for Value {
    fn from(v: Vec<Rat>) -> Self {
        Value::List(v.into_iter().map(Value::Rat).collect())
    }
}

