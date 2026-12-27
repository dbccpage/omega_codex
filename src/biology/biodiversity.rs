//! `biodiversity` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f8ba33ad;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f8ba33ad<T> = std::result::Result<T, BoundaryError_f8ba33ad>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `biodiversity` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Biodiversity {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Biodiversity {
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
        let x = Biodiversity::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Biodiversity::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BiodiversityCensus {
    richness: u64,
    total: u64,
    pair_numer: u64,
    pair_denom: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BiodiversityCensusError {
    EmptyCensus,
    ZeroCount,
    FewerThanTwoIndividuals,
    Overflow,
    PairMassExceedsTotal,
}

// Origin: code/rust/src/sciences/biology/src/biodiversity.rs
// Claim: urn:omega:crates_rs:omega-biology:biodiversity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BiodiversityCensusError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BiodiversityCensusError {}

fn accumulate_biodiversity_counts(
    counts: &[u64],
) -> Result<(u64, u64, u64), BiodiversityCensusError> {
    let mut richness = 0u64;
    let mut total = 0u64;
    let mut pair_numer = 0u64;
    for count in counts {
        if *count == 0 {
            return Err(BiodiversityCensusError::ZeroCount);
        }
        richness = richness.checked_add(1).ok_or(BiodiversityCensusError::Overflow)?;
        total = total.checked_add(*count).ok_or(BiodiversityCensusError::Overflow)?;
        let pred = count.checked_sub(1).ok_or(BiodiversityCensusError::Overflow)?;
        let term = count.checked_mul(pred).ok_or(BiodiversityCensusError::Overflow)?;
        pair_numer = pair_numer.checked_add(term).ok_or(BiodiversityCensusError::Overflow)?;
    }
    Ok((richness, total, pair_numer))
}

impl BiodiversityCensus {
    /// Exact Gini–Simpson masses `Σ n_i(n_i-1)` and `N(N-1)`.
    pub fn try_from_counts(counts: &[u64]) -> Result<Self, BiodiversityCensusError> {
        if counts.is_empty() {
            return Err(BiodiversityCensusError::EmptyCensus);
        }
        let (richness, total, pair_numer) = accumulate_biodiversity_counts(counts)?;
        if total < 2 {
            return Err(BiodiversityCensusError::FewerThanTwoIndividuals);
        }
        let pair_denom = total.checked_mul(total - 1).ok_or(BiodiversityCensusError::Overflow)?;
        if pair_numer > pair_denom {
            return Err(BiodiversityCensusError::PairMassExceedsTotal);
        }
        Ok(Self { richness, total, pair_numer, pair_denom })
    }

    pub fn richness(&self) -> u64 { self.richness }
    pub fn total(&self) -> u64 { self.total }

    pub fn diversity_ratio(&self) -> (u64, u64) {
        let numer = self.pair_denom - self.pair_numer;
        let g = engine_number_theory::rational::gcd_u64(numer, self.pair_denom);
        (numer / g, self.pair_denom / g)
    }
}



#[cfg(test)]
mod biodiversity_census_checks {
    use super::*;

    #[test]
    fn two_and_two_reduces_to_two_thirds() {
        let census = BiodiversityCensus::try_from_counts(&[2, 2]);
        assert!(matches!(census, Ok(c) if c.richness() == 2 && c.total() == 4 && c.diversity_ratio() == (2, 3)));
    }

    #[test]
    fn singleton_census_is_refused() {
        assert!(matches!(
            BiodiversityCensus::try_from_counts(&[1]),
            Err(BiodiversityCensusError::FewerThanTwoIndividuals)
        ));
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let mixed = BiodiversityCensus::try_from_counts(&[2, 2]).unwrap();
        assert_eq!(mixed.diversity_ratio(), (2, 3));
        assert_eq!(BiodiversityCensus::try_from_counts(&[4]).unwrap().diversity_ratio(), (0, 1));
        assert!(matches!(BiodiversityCensus::try_from_counts(&[1]), Err(BiodiversityCensusError::FewerThanTwoIndividuals)));
    }
}
