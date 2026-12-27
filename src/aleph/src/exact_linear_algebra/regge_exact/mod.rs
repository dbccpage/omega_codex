//! Exact rational primitives for 4-dimensional Regge calculus and Bianchi holonomies.
//!
//! Scalar field: [`crate::exact_rational::BigRational`]. There is no `f32` or `f64`.
//!
//! AuthorityEffect: None.

pub mod bivector;
pub mod cayley_menger;
pub mod gaussian;
pub mod so4;

use crate::error::AlephError;
use crate::exact_rational::{BigInt, BigRational};

pub use bivector::Bivector4;
pub use cayley_menger::{cayley_menger, signed_volume_4, CayleyMengerResult};
pub use so4::So4;

/// Integer as an exact rational.
pub fn q_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

/// `n/d` in lowest terms. `d == 0` is [`AlephError::DivisionByZero`].
pub fn q_frac(n: i64, d: i64) -> Result<BigRational, AlephError> {
    BigRational::try_new(BigInt::from(n), BigInt::from(d))
}
