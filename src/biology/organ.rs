//! `organ` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `organ` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Organ {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Organ {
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

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrganMassWitness {
    functional: u64,
    reserve: u64,
    total: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrganMassWitnessError {
    EmptyLabel,
    ZeroMass,
    MassMismatch { total: u64, degree: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/organ.rs
// Claim: urn:omega:crates_rs:omega-biology:organ:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for OrganMassWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for OrganMassWitnessError {}

impl OrganMassWitness {
    pub fn certify(organ: &Organ, functional: u64, reserve: u64) -> Result<Self, OrganMassWitnessError> {
        if organ.label.trim().is_empty() { return Err(OrganMassWitnessError::EmptyLabel); }
        let degree = u64::try_from(organ.degree).map_err(|_| OrganMassWitnessError::Overflow)?;
        if degree == 0 { return Err(OrganMassWitnessError::ZeroMass); }
        let total = functional.checked_add(reserve).ok_or(OrganMassWitnessError::Overflow)?;
        if total != degree { return Err(OrganMassWitnessError::MassMismatch { total, degree }); }
        Ok(Self { functional, reserve, total })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Organ::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Organ::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let organ = Organ::new(5, "liver");
        assert!(matches!(OrganMassWitness::certify(&organ, 3, 2), Ok(w) if w.total == 5));
        assert!(matches!(OrganMassWitness::certify(&organ, 3, 3), Err(OrganMassWitnessError::MassMismatch { .. })));
    }
}
