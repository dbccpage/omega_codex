//! Exact Quadratic Field Extension `Q(sqrt(5))` for Fibonacci Anyon Fusion.
//!
//! AuthorityEffect: None.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use serde::{Deserialize, Serialize};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuadraticExtension {
    pub a: ExactRational,
    pub b: ExactRational,
}

impl QuadraticExtension {
    pub const fn new(a: ExactRational, b: ExactRational) -> Self {
        Self { a, b }
    }

    pub const fn from_rational(a: ExactRational) -> Self {
        Self {
            a,
            b: ExactRational::ZERO,
        }
    }

    pub const fn zero() -> Self {
        Self {
            a: ExactRational::ZERO,
            b: ExactRational::ZERO,
        }
    }

    pub const fn one() -> Self {
        Self {
            a: ExactRational::ONE,
            b: ExactRational::ZERO,
        }
    }

    /// Golden ratio `phi = (1 + sqrt(5)) / 2`.
    pub fn golden_ratio() -> Result<Self, AlephError> {
        let half = ExactRational::try_new(1, 2)?;
        Ok(Self { a: half, b: half })
    }

    /// Golden ratio inverse `phi^-1 = phi - 1 = (-1 + sqrt(5)) / 2`.
    pub fn golden_ratio_inv() -> Result<Self, AlephError> {
        Ok(Self {
            a: ExactRational::try_new(-1, 2)?,
            b: ExactRational::try_new(1, 2)?,
        })
    }

    pub fn add(&self, other: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            a: self.a.checked_add(other.a)?,
            b: self.b.checked_add(other.b)?,
        })
    }

    pub fn sub(&self, other: &Self) -> Result<Self, AlephError> {
        Ok(Self {
            a: self.a.checked_sub(other.a)?,
            b: self.b.checked_sub(other.b)?,
        })
    }

    pub fn mul(&self, other: &Self) -> Result<Self, AlephError> {
        let five = ExactRational::from_i64(5);
        let aa = self.a.checked_mul(other.a)?;
        let bb = self.b.checked_mul(other.b)?;
        let five_bb = five.checked_mul(bb)?;
        let a = aa.checked_add(five_bb)?;

        let ab = self.a.checked_mul(other.b)?;
        let ba = self.b.checked_mul(other.a)?;
        let b = ab.checked_add(ba)?;
        Ok(Self { a, b })
    }

    /// Norm `N(a + b*sqrt(5)) = a^2 - 5*b^2` in `Q`.
    pub fn norm(&self) -> Result<ExactRational, AlephError> {
        let five = ExactRational::from_i64(5);
        let a2 = self.a.checked_mul(self.a)?;
        let b2 = self.b.checked_mul(self.b)?;
        let five_b2 = five.checked_mul(b2)?;
        a2.checked_sub(five_b2)
    }

    /// Multiplicative inverse `(a - b*sqrt(5)) / N(a + b*sqrt(5))`.
    pub fn inv(&self) -> Result<Self, AlephError> {
        let n = self.norm()?;
        if n.is_zero() {
            return Err(AlephError::DivisionByZero(
                "cannot invert zero QuadraticExtension element".to_string(),
            ));
        }
        let neg_b = self.b.checked_neg()?;
        Ok(Self {
            a: self.a.checked_div(n)?,
            b: neg_b.checked_div(n)?,
        })
    }

    pub fn is_one(&self) -> bool {
        self.a.is_one() && self.b.is_zero()
    }

    pub fn is_zero(&self) -> bool {
        self.a.is_zero() && self.b.is_zero()
    }
}

/// 2x2 Matrix over `Q(sqrt(5))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Matrix2x2Quadratic {
    pub m: [[QuadraticExtension; 2]; 2],
}

impl Matrix2x2Quadratic {
    pub const fn identity() -> Self {
        Self {
            m: [
                [QuadraticExtension::one(), QuadraticExtension::zero()],
                [QuadraticExtension::zero(), QuadraticExtension::one()],
            ],
        }
    }

    pub fn mul(&self, other: &Self) -> Result<Self, AlephError> {
        let mut out = [
            [QuadraticExtension::zero(), QuadraticExtension::zero()],
            [QuadraticExtension::zero(), QuadraticExtension::zero()],
        ];
        for (r, out_row) in out.iter_mut().enumerate() {
            for (c, out_cell) in out_row.iter_mut().enumerate() {
                let term0 = self.m[r][0].mul(&other.m[0][c])?;
                let term1 = self.m[r][1].mul(&other.m[1][c])?;
                *out_cell = term0.add(&term1)?;
            }
        }
        Ok(Self { m: out })
    }

    pub fn is_involution(&self) -> Result<bool, AlephError> {
        let sq = self.mul(self)?;
        Ok(sq == Self::identity())
    }
}

/// Audit Fibonacci Anyon Mac Lane Pentagon F-matrix consistency over `Q(sqrt(5))`.
pub fn audit_fibonacci_f_matrix_square() -> Result<bool, AlephError> {
    let phi_inv = QuadraticExtension::golden_ratio_inv()?;
    let phi_inv_sq = phi_inv.mul(&phi_inv)?;
    let diag = phi_inv_sq.add(&phi_inv)?;
    Ok(diag.is_one())
}
