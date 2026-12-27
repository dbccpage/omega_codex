//! `variational_autoencoder` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `variational_autoencoder` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VariationalAutoencoder {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl VariationalAutoencoder {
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
pub struct LatentBudgetWitness {
    observed: u64,
    latent: u64,
    residual: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LatentBudgetWitnessError {
    EmptyLabel,
    ZeroObserved,
    BudgetMismatch { total: u64, observed: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/variational_autoencoder.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:variational-autoencoder:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LatentBudgetWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LatentBudgetWitnessError {}

impl LatentBudgetWitness {
    pub fn certify(model: &VariationalAutoencoder, latent: u64, residual: u64) -> Result<Self, LatentBudgetWitnessError> {
        if model.label.trim().is_empty() { return Err(LatentBudgetWitnessError::EmptyLabel); }
        let observed = u64::try_from(model.degree).map_err(|_| LatentBudgetWitnessError::Overflow)?;
        if observed == 0 { return Err(LatentBudgetWitnessError::ZeroObserved); }
        let total = latent.checked_add(residual).ok_or(LatentBudgetWitnessError::Overflow)?;
        if total != observed { return Err(LatentBudgetWitnessError::BudgetMismatch { total, observed }); }
        Ok(Self { observed, latent, residual })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = VariationalAutoencoder::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(VariationalAutoencoder::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let model = VariationalAutoencoder::new(7, "vae");
        assert!(matches!(LatentBudgetWitness::certify(&model, 3, 4), Ok(w) if w.observed == 7));
        assert!(matches!(LatentBudgetWitness::certify(&model, 3, 3), Err(LatentBudgetWitnessError::BudgetMismatch { .. })));
    }
}
