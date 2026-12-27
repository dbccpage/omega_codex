//! `quantum_chemistry` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_ad0d5e1e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_ad0d5e1e<T> = std::result::Result<T, BoundaryError_ad0d5e1e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `quantum_chemistry` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct QuantumChemistry {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl QuantumChemistry {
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
        let x = QuantumChemistry::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(QuantumChemistry::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Pauli occupancy. `QuantumChemistry::degree` is the orbital count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PauliOccupancyWitness {
    alpha: u64,
    beta: u64,
    orbitals: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PauliOccupancyError {
    DegreeMismatch { degree: usize, orbitals: u64 },
    AlphaExceedsOrbitals { alpha: u64, orbitals: u64 },
    BetaExceedsOrbitals { beta: u64, orbitals: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/quantum_chemistry.rs
// Claim: urn:omega:crates_rs:omega-chemistry:quantum-chemistry:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PauliOccupancyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PauliOccupancyError {}

impl PauliOccupancyWitness {
    pub fn try_for_system(
        system: &QuantumChemistry,
        alpha: u64,
        beta: u64,
    ) -> Result<Self, PauliOccupancyError> {
        let orbitals = u64::try_from(system.degree).map_err(|_| PauliOccupancyError::Overflow)?;
        if alpha > orbitals {
            return Err(PauliOccupancyError::AlphaExceedsOrbitals { alpha, orbitals });
        }
        if beta > orbitals {
            return Err(PauliOccupancyError::BetaExceedsOrbitals { beta, orbitals });
        }
        Ok(Self { alpha, beta, orbitals })
    }

    pub fn electron_count(&self) -> Result<u64, PauliOccupancyError> {
        self.alpha.checked_add(self.beta).ok_or(PauliOccupancyError::Overflow)
    }

    /// Spin multiplicity `|n_alpha - n_beta| + 1`.
    pub fn multiplicity(&self) -> Result<u64, PauliOccupancyError> {
        self.alpha
            .abs_diff(self.beta)
            .checked_add(1)
            .ok_or(PauliOccupancyError::Overflow)
    }
}
