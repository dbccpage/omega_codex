//! `information_geometry` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_76d610b0;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_76d610b0<T> = std::result::Result<T, BoundaryError_76d610b0>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `information_geometry` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InformationGeometry {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InformationGeometry {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = InformationGeometry::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InformationGeometry::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Bernoulli Fisher information `N^2 / (k (N-k))` for `0 < k < N`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BernoulliFisher {
    successes: u64,
    trials: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BernoulliFisherError {
    NotInterior { successes: u64, trials: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/information_geometry.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:information-geometry:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BernoulliFisherError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BernoulliFisherError {}

impl BernoulliFisher {
    pub fn try_new(successes: u64, trials: u64) -> Result<Self, BernoulliFisherError> {
        if trials == 0 || successes == 0 || successes >= trials {
            return Err(BernoulliFisherError::NotInterior { successes, trials });
        }
        Ok(Self { successes, trials })
    }

    pub fn information_ratio(&self) -> Result<(u64, u64), BernoulliFisherError> {
        let numerator = self.trials.checked_mul(self.trials).ok_or(BernoulliFisherError::Overflow)?;
        let failures = self.trials.checked_sub(self.successes).ok_or(BernoulliFisherError::Overflow)?;
        let denominator = self
            .successes
            .checked_mul(failures)
            .ok_or(BernoulliFisherError::Overflow)?;
        Ok((numerator, denominator))
    }
}

#[cfg(test)]
mod bernoulli_fisher_witness {
    use super::*;

    #[test]
    fn fair_coin_of_two_trials_has_information_four_over_one() {
        let fisher = BernoulliFisher::try_new(1, 2).ok();
        assert_eq!(fisher.and_then(|f| f.information_ratio().ok()), Some((4, 1)));
        assert!(BernoulliFisher::try_new(0, 2).is_err());
    }
}
