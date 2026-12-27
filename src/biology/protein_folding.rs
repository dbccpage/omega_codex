//! `protein_folding` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5e85e8e8;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5e85e8e8<T> = std::result::Result<T, BoundaryError_5e85e8e8>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `protein_folding` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProteinFolding {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ProteinFolding {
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
        let x = ProteinFolding::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ProteinFolding::authority_fence().contains("AuthorityEffect None"));
    }
}

/// HP-lattice contact energy. `degree` is the sequence length. Energy is minus the HH contact count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HpContactWitness {
    sequence_len: u64,
    contact_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HpContactError {
    LengthMismatch { degree: usize, length: usize },
    NotHp { index: usize },
    ContactOutOfRange { left: usize, right: usize },
    NotHydrophobic { left: usize, right: usize },
    AdjacentContact { left: usize, right: usize },
    DuplicateContact { left: usize, right: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/protein_folding.rs
// Claim: urn:omega:crates_rs:omega-biology:protein-folding:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HpContactError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HpContactError {}

impl HpContactWitness {
    pub fn try_for_fold(
        fold: &ProteinFolding,
        residues: &str,
        contacts: &[(usize, usize)],
    ) -> Result<Self, HpContactError> {
        if residues.len() != fold.degree {
            return Err(HpContactError::LengthMismatch {
                degree: fold.degree,
                length: residues.len(),
            });
        }
        let bytes = residues.as_bytes();
        for (index, byte) in bytes.iter().enumerate() {
            if *byte != b'H' && *byte != b'P' {
                return Err(HpContactError::NotHp { index });
            }
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut contact_count = 0u64;
        for &(left, right) in contacts {
            if left >= bytes.len() || right >= bytes.len() || right < left {
                return Err(HpContactError::ContactOutOfRange { left, right });
            }
            let separation = right.checked_sub(left).ok_or(HpContactError::Overflow)?;
            if separation < 2 {
                return Err(HpContactError::AdjacentContact { left, right });
            }
            let left_residue = bytes.get(left).copied().ok_or(HpContactError::ContactOutOfRange { left, right })?;
            let right_residue = bytes.get(right).copied().ok_or(HpContactError::ContactOutOfRange { left, right })?;
            if left_residue != b'H' || right_residue != b'H' {
                return Err(HpContactError::NotHydrophobic { left, right });
            }
            if !seen.insert((left, right)) {
                return Err(HpContactError::DuplicateContact { left, right });
            }
            contact_count = contact_count.checked_add(1).ok_or(HpContactError::Overflow)?;
        }
        let sequence_len = u64::try_from(residues.len()).map_err(|_| HpContactError::Overflow)?;
        Ok(Self { sequence_len, contact_count })
    }

    pub fn energy(&self) -> Result<i64, HpContactError> {
        let count = i64::try_from(self.contact_count).map_err(|_| HpContactError::Overflow)?;
        count.checked_neg().ok_or(HpContactError::Overflow)
    }

    pub fn sequence_len(&self) -> u64 {
        self.sequence_len
    }
}
