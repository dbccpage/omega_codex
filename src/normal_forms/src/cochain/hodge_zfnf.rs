//! C4 coboundary/harmonic orthogonality (`NF-22`) and Zero-Float Rational
//! Normal Form (`NF-24`).
//!
//! Mirrors `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4372`, `OWE-4375`).
//! Contains zero floating-point types.
//!
//! AuthorityEffect: None.

use std::error::Error;
use std::fmt;

/// Typed errors for C4 arithmetic and exact rational operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RatError {
    Overflow,
    DivisionByZero,
    OutOfDomainMin,
}

impl fmt::Display for RatError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => write!(f, "checked integer overflow"),
            Self::DivisionByZero => write!(f, "division by zero"),
            Self::OutOfDomainMin => write!(f, "i128::MIN is outside the symmetric ExactRat domain"),
        }
    }
}

impl Error for RatError {}

/// Discrete 1-cochain over 4 edges of a directed cycle `C_4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiscreteCycle4Cochain {
    pub e0: i128,
    pub e1: i128,
    pub e2: i128,
    pub e3: i128,
}

/// Checked inner product of two `C_4` 1-cochains.
pub fn dot_product_4(
    a: DiscreteCycle4Cochain,
    b: DiscreteCycle4Cochain,
) -> Result<i128, RatError> {
    let p0 = a.e0.checked_mul(b.e0).ok_or(RatError::Overflow)?;
    let p1 = a.e1.checked_mul(b.e1).ok_or(RatError::Overflow)?;
    let p2 = a.e2.checked_mul(b.e2).ok_or(RatError::Overflow)?;
    let p3 = a.e3.checked_mul(b.e3).ok_or(RatError::Overflow)?;
    p0.checked_add(p1)
        .and_then(|s| s.checked_add(p2))
        .and_then(|s| s.checked_add(p3))
        .ok_or(RatError::Overflow)
}

/// Coboundary `d0` on `C_4` from vertex potentials `(a0, a1, a2, a3)`.
pub fn d0_cycle4(
    a0: i128,
    a1: i128,
    a2: i128,
    a3: i128,
) -> Result<DiscreteCycle4Cochain, RatError> {
    Ok(DiscreteCycle4Cochain {
        e0: a1.checked_sub(a0).ok_or(RatError::Overflow)?,
        e1: a2.checked_sub(a1).ok_or(RatError::Overflow)?,
        e2: a3.checked_sub(a2).ok_or(RatError::Overflow)?,
        e3: a0.checked_sub(a3).ok_or(RatError::Overflow)?,
    })
}

/// Constant harmonic cochain on `C_4`.
pub const fn harmonic_cycle4(k: i128) -> DiscreteCycle4Cochain {
    DiscreteCycle4Cochain {
        e0: k,
        e1: k,
        e2: k,
        e3: k,
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Canonical reduced exact rational `num / den` with `den > 0`.
///
/// Enforces one symmetric representable domain across every constructor and
/// operation: `i128::MIN` is refused consistently (`RatError::OutOfDomainMin`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExactRat {
    num: i128,
    den: u128,
}

impl ExactRat {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn from_int(n: i128) -> Result<Self, RatError> {
        if n == i128::MIN {
            return Err(RatError::OutOfDomainMin);
        }
        Ok(Self { num: n, den: 1 })
    }

    pub fn try_new(num: i128, den: i128) -> Result<Self, RatError> {
        if den == 0 {
            return Err(RatError::DivisionByZero);
        }
        if num == i128::MIN || den == i128::MIN {
            return Err(RatError::OutOfDomainMin);
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let negative = (num < 0) ^ (den < 0);
        let mag_n = num.unsigned_abs();
        let mag_d = den.unsigned_abs();
        let g = gcd_u128(mag_n, mag_d);
        let rn = mag_n / g;
        let rd = mag_d / g;
        let signed_n = i128::try_from(rn).map_err(|_| RatError::Overflow)?;
        let final_n = if negative {
            signed_n.checked_neg().ok_or(RatError::Overflow)?
        } else {
            signed_n
        };
        Ok(Self {
            num: final_n,
            den: rd,
        })
    }

    pub const fn num(self) -> i128 {
        self.num
    }

    pub const fn den(self) -> u128 {
        self.den
    }

    pub fn checked_neg(self) -> Result<Self, RatError> {
        if self.num == i128::MIN {
            return Err(RatError::OutOfDomainMin);
        }
        Ok(Self {
            num: -self.num,
            den: self.den,
        })
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, RatError> {
        let d1 = i128::try_from(self.den).map_err(|_| RatError::Overflow)?;
        let d2 = i128::try_from(rhs.den).map_err(|_| RatError::Overflow)?;
        let lhs_term = self.num.checked_mul(d2).ok_or(RatError::Overflow)?;
        let rhs_term = rhs.num.checked_mul(d1).ok_or(RatError::Overflow)?;
        let num = lhs_term.checked_add(rhs_term).ok_or(RatError::Overflow)?;
        let den = d1.checked_mul(d2).ok_or(RatError::Overflow)?;
        Self::try_new(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, RatError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, RatError> {
        let num = self.num.checked_mul(rhs.num).ok_or(RatError::Overflow)?;
        let d1 = i128::try_from(self.den).map_err(|_| RatError::Overflow)?;
        let d2 = i128::try_from(rhs.den).map_err(|_| RatError::Overflow)?;
        let den = d1.checked_mul(d2).ok_or(RatError::Overflow)?;
        Self::try_new(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, RatError> {
        if rhs.num == 0 {
            return Err(RatError::DivisionByZero);
        }
        let d2 = i128::try_from(rhs.den).map_err(|_| RatError::Overflow)?;
        let inv = Self::try_new(d2, rhs.num)?;
        self.checked_mul(inv)
    }
}

/// Terminal route for ZFNF duality-gap evaluation (`NormalForms.ZFNFTerminalRoute`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZfnfRoute {
    Preserve,
    Escalate,
}

pub const fn zfnf_duality_route(gap: i128) -> ZfnfRoute {
    if gap == 0 {
        ZfnfRoute::Preserve
    } else {
        ZfnfRoute::Escalate
    }
}

