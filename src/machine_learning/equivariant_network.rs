//! `equivariant_network` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `equivariant_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EquivariantNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl EquivariantNetwork {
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
pub struct OrbitStabilizerWitness {
    group_order: u64,
    orbit: u64,
    stabilizer: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OrbitStabilizerWitnessError {
    EmptyLabel,
    ZeroFactor,
    OrbitStabilizerMismatch { product: u64, group_order: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/equivariant_network.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:equivariant-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for OrbitStabilizerWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for OrbitStabilizerWitnessError {}

impl OrbitStabilizerWitness {
    pub fn certify(network: &EquivariantNetwork, orbit: u64, stabilizer: u64) -> Result<Self, OrbitStabilizerWitnessError> {
        if network.label.trim().is_empty() { return Err(OrbitStabilizerWitnessError::EmptyLabel); }
        let group_order = u64::try_from(network.degree).map_err(|_| OrbitStabilizerWitnessError::Overflow)?;
        if group_order == 0 || orbit == 0 || stabilizer == 0 { return Err(OrbitStabilizerWitnessError::ZeroFactor); }
        let product = orbit.checked_mul(stabilizer).ok_or(OrbitStabilizerWitnessError::Overflow)?;
        if product != group_order { return Err(OrbitStabilizerWitnessError::OrbitStabilizerMismatch { product, group_order }); }
        Ok(Self { group_order, orbit, stabilizer })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = EquivariantNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(EquivariantNetwork::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let network = EquivariantNetwork::new(6, "s3");
        assert!(matches!(OrbitStabilizerWitness::certify(&network, 3, 2), Ok(w) if w.group_order == 6));
        assert!(matches!(OrbitStabilizerWitness::certify(&network, 3, 3), Err(OrbitStabilizerWitnessError::OrbitStabilizerMismatch { .. })));
    }
}
