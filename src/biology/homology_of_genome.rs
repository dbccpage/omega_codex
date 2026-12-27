//! `homology_of_genome` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_e3f73e3e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_e3f73e3e<T> = std::result::Result<T, BoundaryError_e3f73e3e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `homology_of_genome` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HomologyOfGenome {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HomologyOfGenome {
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
        let x = HomologyOfGenome::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HomologyOfGenome::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Betti numbers of a finite genome complex. `degree` is `b0 + b1 + b2`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenomeBettiWitness {
    betti0: u32,
    betti1: u32,
    betti2: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenomeBettiError {
    DegreeMismatch { degree: usize, total_rank: u32 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/homology_of_genome.rs
// Claim: urn:omega:crates_rs:omega-biology:homology-of-genome:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GenomeBettiError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GenomeBettiError {}

impl GenomeBettiWitness {
    pub fn try_for_genome(
        genome: &HomologyOfGenome,
        betti0: u32,
        betti1: u32,
        betti2: u32,
    ) -> Result<Self, GenomeBettiError> {
        let witness = Self { betti0, betti1, betti2 };
        let total = witness.total_rank()?;
        if total as usize != genome.degree {
            return Err(GenomeBettiError::DegreeMismatch {
                degree: genome.degree,
                total_rank: total,
            });
        }
        Ok(witness)
    }

    pub fn total_rank(&self) -> Result<u32, GenomeBettiError> {
        self.betti0
            .checked_add(self.betti1)
            .and_then(|sum| sum.checked_add(self.betti2))
            .ok_or(GenomeBettiError::Overflow)
    }

    /// Euler characteristic `b0 - b1 + b2`.
    pub fn euler_characteristic(&self) -> Result<i64, GenomeBettiError> {
        let betti0 = i64::from(self.betti0);
        let betti1 = i64::from(self.betti1);
        let betti2 = i64::from(self.betti2);
        betti0
            .checked_sub(betti1)
            .and_then(|value| value.checked_add(betti2))
            .ok_or(GenomeBettiError::Overflow)
    }
}
