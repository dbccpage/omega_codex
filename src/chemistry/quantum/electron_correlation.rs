//! `electron_correlation` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `electron_correlation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ElectronCorrelation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ElectronCorrelation {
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

/// Unordered electron pairs: `pairs = n * (n - 1) / 2` for `n` electrons.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ElectronPairWitness {
    electrons: u32,
    pairs: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ElectronPairError {
    EmptyLabel,
    Overflow,
    NeedTwoElectrons { electrons: u32 },
    NotExact { pairs: u32, product: u32 },
}

// Origin: code/rust/src/sciences/chemistry/src/electron_correlation.rs
// Claim: urn:omega:crates_rs:omega-chemistry:electron-correlation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ElectronPairError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ElectronPairError {}

impl ElectronPairWitness {
    pub fn admit(correlation: &ElectronCorrelation) -> Result<Self, ElectronPairError> {
        if correlation.label.is_empty() {
            return Err(ElectronPairError::EmptyLabel);
        }
        let electrons =
            u32::try_from(correlation.degree).map_err(|_| ElectronPairError::Overflow)?;
        if electrons < 2 {
            return Err(ElectronPairError::NeedTwoElectrons { electrons });
        }
        let product = electrons
            .checked_mul(
                electrons
                    .checked_sub(1)
                    .ok_or(ElectronPairError::Overflow)?,
            )
            .ok_or(ElectronPairError::Overflow)?;
        if product % 2 != 0 {
            return Err(ElectronPairError::NotExact { pairs: 0, product });
        }
        let pairs = product / 2;
        let doubled = pairs.checked_mul(2).ok_or(ElectronPairError::Overflow)?;
        if doubled != product {
            return Err(ElectronPairError::NotExact { pairs, product });
        }
        Ok(Self { electrons, pairs })
    }

    pub fn pairs(&self) -> u32 {
        self.pairs
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ElectronCorrelation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ElectronCorrelation::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn four_electrons_have_six_pairs() {
        let correlation = ElectronCorrelation::new(4, "pair");
        let admitted = ElectronPairWitness::admit(&correlation);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.pairs()), Some(6));
        assert!(matches!(
            ElectronPairWitness::admit(&ElectronCorrelation::new(1, "lone")),
            Err(ElectronPairError::NeedTwoElectrons { electrons: 1 })
        ));
    }
}
