//! Exact finite norm magnitudes over ℚ.
//!
//! L1 and L∞ are exact rationals. L2 is returned exactly as its square, with
//! an exact rational enclosure of the root from
//! [`omega_kernel::elementary::sqrt_enclosure`] when a value is wanted. No
//! float is taken, and a zero denominator is refused by index. These are
//! magnitudes, not quotient distances, certificates or authority.
use num_traits::{Signed, Zero};
use omega_kernel::elementary::sqrt_enclosure;
use omega_kernel::interval::Interval;
use omega_kernel::Exact;
use serde::{Deserialize, Serialize};

fn check_entries(values: &[Exact]) -> Result<(), LpNormError> {
    match values.iter().position(|value| value.denom().is_zero()) {
        Some(index) => Err(LpNormError::NonFiniteInput { index }),
        None => Ok(()),
    }
}

/// Exact squared L2 magnitude `Σ x_i²`.
pub fn l2_squared(values: &[Exact]) -> Result<Exact, LpNormError> {
    check_entries(values)?;
    Ok(values.iter().fold(Exact::zero(), |acc, x| acc + x * x))
}

/// Exact rational enclosure of the L2 magnitude, width at most `2^-bits`
/// (a point when the root is exact at that precision).
pub fn l2_bounds(values: &[Exact], bits: u32) -> Result<Interval, LpNormError> {
    let squared = l2_squared(values)?;
    sqrt_enclosure(&squared, bits).map_err(|_| LpNormError::InvalidPrecision { bits })
}

/// Exact L1 magnitude of cyclotomic coordinates in a declared real embedding.
pub fn cyclotomic_l1<const P: usize>(
    values: &[omega_number_theory::cyclotomic_field::Cyclotomic<P>],
    embedding: i64,
) -> Result<
    omega_number_theory::cyclotomic_field::Cyclotomic<P>,
    omega_number_theory::real_embedding::EmbeddingError,
> {
    use omega_number_theory::cyclotomic_field::Cyclotomic;
    let mut signs = omega_number_theory::real_embedding::RealEmbeddings::new(P)?;
    let mut result = Cyclotomic::<P>::zero();
    for value in values {
        let sign = signs.sign_under_embedding(value.as_number(), embedding)?;
        result = result.add(&if sign == std::cmp::Ordering::Less {
            value.neg()
        } else {
            value.clone()
        });
    }
    Ok(result)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LpKind {
    Norm,
    QuasiNorm,
}

/// The orders whose magnitude is an exact rational for rational input.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum LpOrder {
    One,
    Infinity,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum LpNormError {
    #[error("LP_NONFINITE_INPUT: index {index} has a zero denominator")]
    NonFiniteInput { index: usize },
    #[error("LP_INVALID_PRECISION: {bits} bits")]
    InvalidPrecision { bits: u32 },
}

/// Checked exact magnitude. Not a theorem, quotient distance, normalized
/// quantum state, error-bound certificate or actor authorization.
///
/// No unchecked constructor or wire deserializer is supplied.
///
/// ~~~compile_fail
/// use omega_functional::norms::{LpKind, LpMagnitude, LpOrder};
/// let forged = LpMagnitude { value: omega_kernel::integer(1), order: LpOrder::One, kind: LpKind::Norm };
/// ~~~
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LpMagnitude {
    value: Exact,
    order: LpOrder,
    kind: LpKind,
}

impl LpMagnitude {
    pub fn value(&self) -> &Exact {
        &self.value
    }

    pub fn order(&self) -> LpOrder {
        self.order
    }

    pub fn kind(&self) -> LpKind {
        self.kind
    }
}

/// Exact `Σ |x_i|` (order one) or `max |x_i|` (order infinity); the empty
/// vector has magnitude zero.
pub fn lp_norm(values: &[Exact], order: LpOrder) -> Result<LpMagnitude, LpNormError> {
    check_entries(values)?;
    let value = match order {
        LpOrder::One => values.iter().fold(Exact::zero(), |acc, x| acc + x.abs()),
        LpOrder::Infinity => values
            .iter()
            .map(|x| x.abs())
            .max()
            .unwrap_or_else(Exact::zero),
    };
    Ok(LpMagnitude {
        value,
        order,
        kind: LpKind::Norm,
    })
}

// Origin: omega_engine/crates_rs/omega_functional/src/norms.rs
// Claim: urn:omega:crates_rs:omega-functional:norms:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational; square roots enclosed by omega_kernel::elementary::sqrt_enclosure)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Exact {
        omega_kernel::exact(n, d)
    }

    #[test]
    fn known_lp_values_preserve_sign_symmetry_order_and_empty_convention() {
        let values = [q(-3, 1), q(4, 1)];
        assert_eq!(lp_norm(&values, LpOrder::One).unwrap().value(), &q(7, 1));
        assert_eq!(
            lp_norm(&values, LpOrder::Infinity).unwrap().value(),
            &q(4, 1)
        );
        assert_eq!(l2_squared(&values).unwrap(), q(25, 1));
        assert_eq!(l2_bounds(&values, 64).unwrap(), Interval::point(q(5, 1)));
        for order in [LpOrder::One, LpOrder::Infinity] {
            let empty = lp_norm(&[], order).unwrap();
            assert!(empty.value().is_zero());
            assert_eq!(empty.order(), order);
            assert_eq!(empty.kind(), LpKind::Norm);
        }
    }

    #[test]
    fn l2_bounds_enclose_an_irrational_root() {
        let bounds = l2_bounds(&[q(1, 1), q(1, 1)], 64).unwrap();
        let two = q(2, 1);
        assert!(bounds.lo() * bounds.lo() <= two && two <= bounds.hi() * bounds.hi());
        assert!(bounds.hi() - bounds.lo() <= q(1, 1 << 62));
    }

    #[test]
    fn nonfinite_coordinates_are_refused_including_the_infinity_order() {
        let undefined = Exact::new_raw(1.into(), 0.into());
        let values = [q(1, 1), undefined];
        for order in [LpOrder::One, LpOrder::Infinity] {
            assert_eq!(
                lp_norm(&values, order),
                Err(LpNormError::NonFiniteInput { index: 1 })
            );
        }
        assert_eq!(
            l2_squared(&values),
            Err(LpNormError::NonFiniteInput { index: 1 })
        );
    }

    #[test]
    fn out_of_range_precision_is_refused() {
        assert_eq!(
            l2_bounds(&[q(1, 1)], 0),
            Err(LpNormError::InvalidPrecision { bits: 0 })
        );
    }
}
