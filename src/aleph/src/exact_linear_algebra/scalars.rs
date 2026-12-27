//! Exact Scalar Traits and Protocols (`Semiring`, `Ring`, `Field`, `ExactRing`,
//! and re-exported `CheckedExactField`).
//!
//! AuthorityEffect: None.

pub use crate::exact_rational::CheckedExactField;
use crate::error::AlephError;
use crate::exact_rational::{BigRational, ExactRational};
use std::fmt;

pub trait Semiring: Clone + PartialEq + fmt::Debug {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, rhs: &Self) -> Result<Self, AlephError>;
    fn mul(&self, rhs: &Self) -> Result<Self, AlephError>;
    fn is_zero(&self) -> bool;
}

pub trait Ring: Semiring {
    fn neg(&self) -> Result<Self, AlephError>;

    fn sub(&self, other: &Self) -> Result<Self, AlephError> {
        let neg_other = other.neg()?;
        self.add(&neg_other)
    }
}

pub trait Field: Ring {
    fn try_inv(&self) -> Result<Self, AlephError>;

    fn try_div(&self, other: &Self) -> Result<Self, AlephError> {
        let inv = other.try_inv()?;
        self.mul(&inv)
    }
}

pub trait ExactRing: Ring {}

impl Semiring for BigRational {
    fn zero() -> Self {
        Self::zero()
    }
    fn one() -> Self {
        Self::one()
    }
    fn add(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_add(rhs)
    }
    fn mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_mul(rhs)
    }
    fn is_zero(&self) -> bool {
        self.is_zero()
    }
}

impl Ring for BigRational {
    fn neg(&self) -> Result<Self, AlephError> {
        self.checked_neg()
    }
}

impl Field for BigRational {
    fn try_inv(&self) -> Result<Self, AlephError> {
        self.recip()
    }
}

impl ExactRing for BigRational {}

impl Semiring for ExactRational {
    fn zero() -> Self {
        Self::ZERO
    }
    fn one() -> Self {
        Self::ONE
    }
    fn add(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_add(*rhs)
    }
    fn mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        (*self).checked_mul(*rhs)
    }
    fn is_zero(&self) -> bool {
        (*self).is_zero()
    }
}

impl Ring for ExactRational {
    fn neg(&self) -> Result<Self, AlephError> {
        (*self).checked_neg()
    }
}

impl Field for ExactRational {
    fn try_inv(&self) -> Result<Self, AlephError> {
        self.recip()
    }
}

impl ExactRing for ExactRational {}

impl Semiring for i64 {
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
    fn add(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_add(*rhs)
            .ok_or_else(|| AlephError::ArithmeticOverflow("i64 add overflow".to_string()))
    }
    fn mul(&self, rhs: &Self) -> Result<Self, AlephError> {
        self.checked_mul(*rhs)
            .ok_or_else(|| AlephError::ArithmeticOverflow("i64 mul overflow".to_string()))
    }
    fn is_zero(&self) -> bool {
        *self == 0
    }
}

impl Ring for i64 {
    fn neg(&self) -> Result<Self, AlephError> {
        self.checked_neg()
            .ok_or_else(|| AlephError::ArithmeticOverflow("i64 neg overflow".to_string()))
    }
}

impl ExactRing for i64 {}
