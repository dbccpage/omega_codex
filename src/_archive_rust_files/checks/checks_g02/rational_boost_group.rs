//! Finite mirror of DER-12600 (`WitnessedDifference.RationalBoostGroup`): rational boost
//! coefficients `(a, b)` with `a² - b² = 1`, their composition, and the Doppler factor
//! `k = a + b` that labels them. Exact rationals only.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;

pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// Boost coefficients `(a, b)`: `(t, x) ↦ (a t - b x, a x - b t)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Coeffs {
    pub a: Q,
    pub b: Q,
}

impl Coeffs {
    pub fn new(a: Q, b: Q) -> Self {
        Coeffs { a, b }
    }

    /// `a² - b²`; the supplied normalization asks for 1.
    pub fn norm(&self) -> Q {
        &self.a * &self.a - &self.b * &self.b
    }

    pub fn is_normalized(&self) -> bool {
        self.norm().is_one()
    }

    pub fn apply(&self, t: &Q, x: &Q) -> (Q, Q) {
        (&self.a * t - &self.b * x, &self.a * x - &self.b * t)
    }

    /// Coefficients of "first `other`, then `self`".
    pub fn compose(&self, other: &Coeffs) -> Coeffs {
        Coeffs {
            a: &self.a * &other.a + &self.b * &other.b,
            b: &self.a * &other.b + &self.b * &other.a,
        }
    }

    pub fn inverse(&self) -> Coeffs {
        Coeffs { a: self.a.clone(), b: -self.b.clone() }
    }

    pub fn doppler(&self) -> Q {
        &self.a + &self.b
    }

    /// Speed `b / a`; `None` when `a = 0` (never for a normalized pair).
    pub fn velocity(&self) -> Option<Q> {
        if self.a.is_zero() {
            None
        } else {
            Some(&self.b / &self.a)
        }
    }
}

pub fn identity() -> Coeffs {
    Coeffs::new(Q::one(), Q::zero())
}

/// `((k + k⁻¹)/2, (k - k⁻¹)/2)`; `None` for `k = 0`.
pub fn from_doppler(k: &Q) -> Option<Coeffs> {
    if k.is_zero() {
        return None;
    }
    let inv = k.recip();
    let two = q(2, 1);
    Some(Coeffs::new((k + &inv) / &two, (k - &inv) / two))
}

pub fn squared_interval(t: &Q, x: &Q) -> Q {
    t * t - x * x
}

/// Every normalized pair `(p/n, r/n)` in lowest terms with `1 ≤ n ≤ max_den` and
/// `|p|, |r| ≤ max_num`, found by brute search over integers (independent of `from_doppler`).
pub fn normalized_census(max_den: i64, max_num: i64) -> Vec<Coeffs> {
    let mut out = Vec::new();
    for n in 1..=max_den {
        for p in -max_num..=max_num {
            for r in -max_num..=max_num {
                if p * p - r * r == n * n {
                    // keep only the lowest-terms presentation: gcd(p, r, n) = 1
                    if p.gcd(&r).gcd(&n) == 1 {
                        out.push(Coeffs::new(q(p, n), q(r, n)));
                    }
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

pub fn is_positive(x: &Q) -> bool {
    x.is_positive()
}
