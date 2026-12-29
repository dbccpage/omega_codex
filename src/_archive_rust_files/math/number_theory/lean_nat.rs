//! Resource-bounded operations for exact natural-number definitions.

use num_bigint::BigUint;
use num_traits::{One, Zero};

#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum NatLimitError {
    #[error("a natural-number intermediate exceeds the supplied bit limit")]
    Bits,
    #[error("a generated call argument exceeds u32")]
    Argument,
}

fn bounded(value: BigUint, max_bits: u64) -> Result<BigUint, NatLimitError> {
    if value.bits() > max_bits {
        return Err(NatLimitError::Bits);
    }
    Ok(value)
}

pub(crate) fn from_index(index: u32, max_bits: u64) -> Result<BigUint, NatLimitError> {
    bounded(BigUint::from(index), max_bits)
}

pub(crate) fn to_index(value: BigUint) -> Result<u32, NatLimitError> {
    u32::try_from(value).map_err(|_| NatLimitError::Argument)
}

pub(crate) fn add(a: BigUint, b: BigUint, max_bits: u64) -> Result<BigUint, NatLimitError> {
    bounded(a + b, max_bits)
}

pub(crate) fn mul(a: BigUint, b: BigUint, max_bits: u64) -> Result<BigUint, NatLimitError> {
    if a.is_zero() || b.is_zero() {
        return Ok(BigUint::zero());
    }
    if a.bits().saturating_add(b.bits() - 1) > max_bits {
        return Err(NatLimitError::Bits);
    }
    bounded(a * b, max_bits)
}

pub(crate) fn pow(
    mut base: BigUint,
    exponent: BigUint,
    max_bits: u64,
) -> Result<BigUint, NatLimitError> {
    if exponent.is_zero() {
        return bounded(BigUint::one(), max_bits);
    }
    if base.bits() <= 1 {
        return bounded(base, max_bits);
    }
    let mut exponent = u64::try_from(exponent).map_err(|_| NatLimitError::Bits)?;
    if (base.bits() - 1).saturating_mul(exponent) >= max_bits {
        return Err(NatLimitError::Bits);
    }
    let mut value = BigUint::one();
    while exponent != 0 {
        if exponent & 1 == 1 {
            value = mul(value, base.clone(), max_bits)?;
        }
        exponent >>= 1;
        if exponent != 0 {
            base = mul(base.clone(), base, max_bits)?;
        }
    }
    Ok(value)
}
