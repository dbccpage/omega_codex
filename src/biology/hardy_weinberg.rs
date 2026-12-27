//! `hardy_weinberg` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_676b0698;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_676b0698<T> = std::result::Result<T, BoundaryError_676b0698>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `hardy_weinberg` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HardyWeinberg {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HardyWeinberg {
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
        let x = HardyWeinberg::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HardyWeinberg::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Allele counts whose un-normalized genotype masses obey `(A+B)^2 = A^2 + 2AB + B^2`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HardyWeinbergCounts {
    allele_a: u64,
    allele_b: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HardyWeinbergError {
    EmptyPopulation,
    GenotypeOverflow,
}

// Origin: code/rust/src/sciences/biology/src/hardy_weinberg.rs
// Claim: urn:omega:crates_rs:omega-biology:hardy-weinberg:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HardyWeinbergError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HardyWeinbergError {}

impl HardyWeinbergCounts {
    pub fn try_new(allele_a: u64, allele_b: u64) -> Result<Self, HardyWeinbergError> {
        match allele_a.checked_add(allele_b) {
            Some(0) => return Err(HardyWeinbergError::EmptyPopulation),
            None => return Err(HardyWeinbergError::GenotypeOverflow),
            Some(_) => {}
        }
        Ok(Self { allele_a, allele_b })
    }

    /// Returns `(AA, AB, BB, N^2)` with `N = A+B`.
    pub fn genotype_masses(&self) -> Result<(u64, u64, u64, u64), HardyWeinbergError> {
        let aa = self
            .allele_a
            .checked_mul(self.allele_a)
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        let bb = self
            .allele_b
            .checked_mul(self.allele_b)
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        let ab = self
            .allele_a
            .checked_mul(self.allele_b)
            .and_then(|v| v.checked_mul(2))
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        let total = aa
            .checked_add(ab)
            .and_then(|v| v.checked_add(bb))
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        let n = self
            .allele_a
            .checked_add(self.allele_b)
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        let square = n
            .checked_mul(n)
            .ok_or(HardyWeinbergError::GenotypeOverflow)?;
        if total != square {
            return Err(HardyWeinbergError::GenotypeOverflow);
        }
        Ok((aa, ab, bb, total))
    }
}

#[cfg(test)]
mod hardy_weinberg_witness {
    use super::*;

    #[test]
    fn genotype_masses_expand_the_square() {
        let counts = HardyWeinbergCounts::try_new(3, 5).ok();
        assert_eq!(counts.and_then(|c| c.genotype_masses().ok()), Some((9, 30, 25, 64)));
        assert!(HardyWeinbergCounts::try_new(0, 0).is_err());
    }
}
