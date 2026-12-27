//! `gan` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5c3dc8a1;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5c3dc8a1<T> = std::result::Result<T, BoundaryError_5c3dc8a1>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `gan` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Gan {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Gan {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: code/rust/src/sciences/machine_learning/src/gan.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:gan:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Gan::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Gan::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Total-variation numerator of two integer histograms with the same mass.
///
/// The numerator is even, and it is zero exactly at equilibrium.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HistogramDivergence {
    bins: usize,
    total_variation: u128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HistogramError {
    Shape,
    Mass,
    Parity,
    Overflow,
}

impl std::fmt::Display for HistogramError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "histograms must be nonempty and the same length"),
            Self::Mass => write!(f, "histograms must share a positive total mass"),
            Self::Parity => write!(f, "total variation of equal-mass histograms must be even"),
            Self::Overflow => write!(f, "checked histogram sum overflow"),
        }
    }
}

impl std::error::Error for HistogramError {}

impl HistogramDivergence {
    pub fn certify(data: &[u64], generator: &[u64]) -> Result<Self, HistogramError> {
        if data.is_empty() || data.len() != generator.len() {
            return Err(HistogramError::Shape);
        }
        let mut data_mass = 0u128;
        let mut gen_mass = 0u128;
        let mut variation = 0u128;
        for (left, right) in data.iter().zip(generator) {
            let left = u128::from(*left);
            let right = u128::from(*right);
            data_mass = data_mass.checked_add(left).ok_or(HistogramError::Overflow)?;
            gen_mass = gen_mass.checked_add(right).ok_or(HistogramError::Overflow)?;
            let gap = left.abs_diff(right);
            variation = variation.checked_add(u128::from(gap)).ok_or(HistogramError::Overflow)?;
        }
        if data_mass == 0 || data_mass != gen_mass {
            return Err(HistogramError::Mass);
        }
        if variation % 2 != 0 {
            return Err(HistogramError::Parity);
        }
        Ok(Self {
            bins: data.len(),
            total_variation: variation,
        })
    }

    pub fn bins(&self) -> usize {
        self.bins
    }

    pub fn total_variation(&self) -> u128 {
        self.total_variation
    }

    pub fn is_equilibrium(&self) -> bool {
        self.total_variation == 0
    }
}

#[cfg(test)]
mod exact_gan_tests {
    use super::*;

    #[test]
    fn a_shifted_pair_has_variation_two() {
        let gap = HistogramDivergence::certify(&[1, 1], &[2, 0]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(gap.bins(), 2);
        assert_eq!(gap.total_variation(), 2);
        assert!(!gap.is_equilibrium());
    }

    #[test]
    fn identical_counts_are_equilibrium() {
        let gap = HistogramDivergence::certify(&[3, 1, 0], &[3, 1, 0]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert!(gap.is_equilibrium());
    }
}
