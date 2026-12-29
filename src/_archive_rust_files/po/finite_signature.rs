//! TFQ-0003 on the filled triangle and the unfilled four-cycle, with integer
//! edge cochains, integer vertex gauges and unit edge weights.

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Zero};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteSignature {
    /// Minimum L1 mass over vertex gauges.
    pub phi1: BigUint,
    /// L1 mass of the face charges.
    pub gamma2: BigUint,
}

impl FiniteSignature {
    /// Edges in TFQM order (01, 12, 02). Clearing 01 and 12 leaves the
    /// negative face charge on 02. Every gauge preserves the face charge.
    pub fn filled_triangle([w01, w12, w02]: &[BigInt; 3]) -> Self {
        let charge = (w01 + w12 - w02).magnitude().clone();
        Self {
            phi1: charge.clone(),
            gamma2: charge,
        }
    }

    /// Edges follow the cycle (01, 12, 23, 30). A gauge can concentrate
    /// the circulation on the last edge. The face list is empty.
    pub fn unfilled_four_cycle(edges: &[BigInt; 4]) -> Self {
        let circulation: BigInt = edges.iter().sum();
        Self {
            phi1: circulation.magnitude().clone(),
            gamma2: BigUint::zero(),
        }
    }

    /// TFQM's unreduced (numerator, denominator) pair. Both zero gives 0/1.
    /// A positive charge with zero minimum has no ratio.
    pub fn classical_residual(&self) -> Option<(BigUint, BigUint)> {
        if self.phi1.is_zero() {
            return self
                .gamma2
                .is_zero()
                .then(|| (BigUint::zero(), BigUint::one()));
        }
        Some((self.gamma2.clone(), self.phi1.clone()))
    }
}
