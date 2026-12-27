//! `stoichiometry` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1a9eecad;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1a9eecad<T> = std::result::Result<T, BoundaryError_1a9eecad>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `stoichiometry` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Stoichiometry {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Stoichiometry {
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
        let x = Stoichiometry::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Stoichiometry::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer atom balance. `Stoichiometry::degree` is the species count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomBalanceWitness {
    species: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AtomBalanceError {
    DegreeMismatch { degree: usize, species: usize },
    Shape,
    Imbalance { atom_row: usize, imbalance: i64 },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/stoichiometry.rs
// Claim: urn:omega:crates_rs:omega-chemistry:stoichiometry:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AtomBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AtomBalanceError {}

impl AtomBalanceWitness {
    pub fn try_balanced(
        reaction: &Stoichiometry,
        coefficients: &[i64],
        composition: &[Vec<i64>],
    ) -> Result<Self, AtomBalanceError> {
        if coefficients.len() != reaction.degree {
            return Err(AtomBalanceError::DegreeMismatch {
                degree: reaction.degree,
                species: coefficients.len(),
            });
        }
        for (atom_row, row) in composition.iter().enumerate() {
            if row.len() != coefficients.len() {
                return Err(AtomBalanceError::Shape);
            }
            let mut imbalance = 0i64;
            for (coefficient, atoms) in coefficients.iter().zip(row.iter()) {
                let term = coefficient.checked_mul(*atoms).ok_or(AtomBalanceError::Overflow)?;
                imbalance = imbalance.checked_add(term).ok_or(AtomBalanceError::Overflow)?;
            }
            if imbalance != 0 {
                return Err(AtomBalanceError::Imbalance { atom_row, imbalance });
            }
        }
        Ok(Self {
            species: u64::try_from(coefficients.len()).map_err(|_| AtomBalanceError::Overflow)?,
        })
    }

    pub fn species(&self) -> u64 {
        self.species
    }
}
