//! Bivectors in `∧² Q^4`.
//!
//! Component order: `e01, e02, e03, e12, e13, e23`.
//!
//! AuthorityEffect: None.

use crate::error::AlephError;
use crate::exact_rational::BigRational;

const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bivector4 {
    pub c: [BigRational; 6],
}

impl Bivector4 {
    pub fn zero() -> Self {
        Self {
            c: std::array::from_fn(|_| BigRational::zero()),
        }
    }

    pub fn from_components(c: [BigRational; 6]) -> Self {
        Self { c }
    }

    pub fn from_wedge_half(
        u: &[BigRational; 4],
        v: &[BigRational; 4],
    ) -> Result<Self, AlephError> {
        let two = BigRational::from_i64(2);
        let mut c = std::array::from_fn(|_| BigRational::zero());
        for (index, &(i, j)) in PAIRS.iter().enumerate() {
            let diff = (&u[i] * &v[j]) - (&u[j] * &v[i]);
            c[index] = diff.checked_div(&two)?;
        }
        Ok(Self { c })
    }

    /// Pfaffian `c01 c23 - c02 c13 + c03 c12`.
    pub fn pfaffian(&self) -> BigRational {
        (&self.c[0] * &self.c[5]) - (&self.c[1] * &self.c[4]) + (&self.c[2] * &self.c[3])
    }

    pub fn is_simple(&self) -> bool {
        self.pfaffian().is_zero()
    }

    pub fn checked_add(&self, other: &Self) -> Self {
        Self {
            c: std::array::from_fn(|index| &self.c[index] + &other.c[index]),
        }
    }

    pub fn checked_scale(&self, scale: &BigRational) -> Self {
        Self {
            c: std::array::from_fn(|index| &self.c[index] * scale),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.c.iter().all(BigRational::is_zero)
    }
}
