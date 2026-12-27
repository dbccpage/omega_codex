//! `niche` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9c26caf3;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9c26caf3<T> = std::result::Result<T, BoundaryError_9c26caf3>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `niche` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Niche {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Niche {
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
        let x = Niche::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Niche::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Logistic increment on an integer niche. `Niche::degree` is carrying capacity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NicheGrowthWitness {
    population: u64,
    capacity: u64,
    rate_numerator: u64,
    rate_denominator: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NicheGrowthError {
    CapacityMismatch { degree: usize, capacity: u64 },
    PopulationExceedsCapacity { population: u64, capacity: u64 },
    ZeroRateDenominator,
    ZeroCapacity,
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/niche.rs
// Claim: urn:omega:crates_rs:omega-biology:niche:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for NicheGrowthError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for NicheGrowthError {}



impl NicheGrowthWitness {
    pub fn try_for_niche(
        niche: &Niche,
        population: u64,
        rate_numerator: u64,
        rate_denominator: u64,
    ) -> Result<Self, NicheGrowthError> {
        let capacity = u64::try_from(niche.degree).map_err(|_| NicheGrowthError::Overflow)?;
        if capacity == 0 {
            return Err(NicheGrowthError::ZeroCapacity);
        }
        if rate_denominator == 0 {
            return Err(NicheGrowthError::ZeroRateDenominator);
        }
        if population > capacity {
            return Err(NicheGrowthError::PopulationExceedsCapacity { population, capacity });
        }
        Ok(Self { population, capacity, rate_numerator, rate_denominator })
    }

    /// `r * n * (K - n) / (K)` in lowest terms, with `r = rate_numerator / rate_denominator`.
    pub fn increment(&self) -> Result<(u64, u64), NicheGrowthError> {
        let slack = self.capacity.checked_sub(self.population).ok_or(NicheGrowthError::Overflow)?;
        let numerator = self
            .rate_numerator
            .checked_mul(self.population)
            .and_then(|value| value.checked_mul(slack))
            .ok_or(NicheGrowthError::Overflow)?;
        let denominator = self
            .rate_denominator
            .checked_mul(self.capacity)
            .ok_or(NicheGrowthError::Overflow)?;
        let divisor = engine_number_theory::rational::gcd_u64(numerator, denominator).max(1);
        Ok((
            numerator.checked_div(divisor).ok_or(NicheGrowthError::Overflow)?,
            denominator.checked_div(divisor).ok_or(NicheGrowthError::Overflow)?,
        ))
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let niche = Niche::new(10, "growth");
        assert_eq!(NicheGrowthWitness::try_for_niche(&niche, 4, 3, 2).unwrap().increment(), Ok((18, 5)));
        assert_eq!(NicheGrowthWitness::try_for_niche(&niche, 0, 3, 2).unwrap().increment(), Ok((0, 1)));
        assert!(matches!(NicheGrowthWitness::try_for_niche(&niche, 4, 3, 0), Err(NicheGrowthError::ZeroRateDenominator)));
    }
}
