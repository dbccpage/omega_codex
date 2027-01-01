//! § 3, Axiom A2: Weighted ℓ¹ Diagnostic Norm
//!
//! A positive weight function $w$ is given on a fixed basis of $C^1$.
//! The norm $\|x\|_{1,w} = \sum_i w_i |x_i|$.
//!
//! This choice is *conditional* on declared observer axioms (A3).

use num_traits::{Signed, Zero};
use omega_kernel::Exact;
use serde::{Deserialize, Serialize};

/// A strictly positive rational weight for the L1 norm.
/// Enforces type-level separation from generic scalars and Hilbert space coordinates.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct L1Weight(pub Exact);

/// A Hilbert space coordinate / lift.
/// Distinct from L1Weight to enforce the Authority Firewall at the type level.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct HilbertLift(pub Exact);

/// The weighted ℓ¹ norm on $C^1$, exact on ℚ.
///
/// Construction validates that all weights are defined and strictly positive.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WeightedL1Norm {
    weights: Vec<L1Weight>,
}

#[derive(Debug, thiserror::Error)]
pub enum WeightedL1NormError {
    #[error("empty weight vector")]
    Empty,
    #[error("weight at index {index} has a zero denominator")]
    NonFinite { index: usize },
    #[error("non-positive weight at index {index}: {value}")]
    NonPositive { index: usize, value: Exact },
    #[error("entry at index {index} has a zero denominator")]
    UndefinedEntry { index: usize },
    #[error("dimension mismatch: norm has {expected} weights but vector has {actual} entries")]
    DimensionMismatch { expected: usize, actual: usize },
}

impl WeightedL1Norm {
    /// Construct a weighted ℓ¹ norm from a rational weight vector.
    ///
    /// Validates: all weights defined (nonzero denominator) and strictly positive.
    pub fn new(weights: Vec<Exact>) -> Result<Self, WeightedL1NormError> {
        if weights.is_empty() {
            return Err(WeightedL1NormError::Empty);
        }
        let mut l1_weights = Vec::with_capacity(weights.len());
        for (index, value) in weights.into_iter().enumerate() {
            if value.denom().is_zero() {
                return Err(WeightedL1NormError::NonFinite { index });
            }
            if !value.is_positive() {
                return Err(WeightedL1NormError::NonPositive { index, value });
            }
            l1_weights.push(L1Weight(value));
        }
        Ok(Self {
            weights: l1_weights,
        })
    }

    /// Uniform weights: all $w_i = 1$.
    pub fn uniform(dim: usize) -> Result<Self, WeightedL1NormError> {
        if dim == 0 {
            return Err(WeightedL1NormError::Empty);
        }
        Ok(Self {
            weights: vec![L1Weight(Exact::from_integer(1.into())); dim],
        })
    }

    /// Compute $\|x\|_{1,w} = \sum_i w_i |x_i|$ exactly.
    pub fn evaluate(&self, x: &[Exact]) -> Result<Exact, WeightedL1NormError> {
        if x.len() != self.weights.len() {
            return Err(WeightedL1NormError::DimensionMismatch {
                expected: self.weights.len(),
                actual: x.len(),
            });
        }
        if let Some(index) = x.iter().position(|xi| xi.denom().is_zero()) {
            return Err(WeightedL1NormError::UndefinedEntry { index });
        }
        Ok(self
            .weights
            .iter()
            .zip(x)
            .fold(Exact::zero(), |acc, (w, xi)| acc + &w.0 * xi.abs()))
    }

    /// Dimension of the norm (= dim $C^1$).
    pub fn dim(&self) -> usize {
        self.weights.len()
    }

    /// Access the weight vector.
    pub fn weights(&self) -> &[L1Weight] {
        &self.weights
    }
}

// Origin: omega_engine/crates_rs/omega_functional/src/weighted_l1_norm.rs
// Claim: urn:omega:crates_rs:omega-functional:weighted-l1-norm:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Exact {
        omega_kernel::exact(n, d)
    }

    #[test]
    fn uniform_norm_evaluates_correctly() {
        let norm = WeightedL1Norm::uniform(3).unwrap();
        assert_eq!(
            norm.evaluate(&[q(1, 1), q(-2, 1), q(3, 1)]).unwrap(),
            q(6, 1)
        );
    }

    #[test]
    fn weighted_norm_evaluates_correctly() {
        let norm = WeightedL1Norm::new(vec![q(2, 1), q(1, 2)]).unwrap();
        // 2*|1| + 1/2*|-4| = 2 + 2 = 4
        assert_eq!(norm.evaluate(&[q(1, 1), q(-4, 1)]).unwrap(), q(4, 1));
    }

    #[test]
    fn rejects_non_positive_weight() {
        assert!(WeightedL1Norm::new(vec![q(1, 1), q(0, 1), q(2, 1)]).is_err());
        assert!(WeightedL1Norm::new(vec![q(1, 1), q(-1, 1)]).is_err());
    }

    #[test]
    fn rejects_non_finite_weight() {
        let undefined = Exact::new_raw(1.into(), 0.into());
        assert!(WeightedL1Norm::new(vec![q(1, 1), undefined.clone()]).is_err());
        let norm = WeightedL1Norm::uniform(1).unwrap();
        assert!(norm.evaluate(&[undefined]).is_err());
    }

    #[test]
    fn rejects_dimension_mismatch() {
        let norm = WeightedL1Norm::uniform(2).unwrap();
        assert!(norm.evaluate(&[q(1, 1), q(2, 1), q(3, 1)]).is_err());
    }
}
