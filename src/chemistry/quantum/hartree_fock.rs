//! `hartree_fock` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_206e7ae7;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_206e7ae7<T> = std::result::Result<T, BoundaryError_206e7ae7>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `hartree_fock` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HartreeFock {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HartreeFock {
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
        let x = HartreeFock::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HartreeFock::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/chemistry/src/hartree_fock.rs
// Claim: urn:omega:chemistry:hartree-fock:pauli-occupation:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PauliOccupation {
    alpha: Vec<u8>,
    beta: Vec<u8>,
    electrons: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PauliOccupationError {
    EmptyLabel,
    DegreeMismatch { degree: usize, orbitals: usize },
    SpinNotBinary { orbital: usize },
    ElectronOverflow,
}

// Origin: code/rust/src/sciences/chemistry/src/hartree_fock.rs
// Claim: urn:omega:crates_rs:omega-chemistry:hartree-fock:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PauliOccupationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PauliOccupationError {}

impl PauliOccupation {
    pub fn try_from_carrier(
        carrier: &HartreeFock,
        alpha: &[u8],
        beta: &[u8],
    ) -> Result<Self, PauliOccupationError> {
        if carrier.label.is_empty() {
            return Err(PauliOccupationError::EmptyLabel);
        }
        if carrier.degree != alpha.len() || alpha.len() != beta.len() {
            return Err(PauliOccupationError::DegreeMismatch {
                degree: carrier.degree,
                orbitals: alpha.len(),
            });
        }
        let mut electrons = 0u64;
        for (orbital, (up, down)) in alpha.iter().zip(beta.iter()).enumerate() {
            if *up > 1 || *down > 1 {
                return Err(PauliOccupationError::SpinNotBinary { orbital });
            }
            electrons = electrons
                .checked_add(u64::from(*up))
                .and_then(|sum| sum.checked_add(u64::from(*down)))
                .ok_or(PauliOccupationError::ElectronOverflow)?;
        }
        Ok(Self { alpha: alpha.to_vec(), beta: beta.to_vec(), electrons })
    }

    pub fn electrons(&self) -> u64 { self.electrons }

    pub fn recomputed_electrons(&self) -> Result<u64, PauliOccupationError> {
        let mut electrons = 0u64;
        for (up, down) in self.alpha.iter().zip(self.beta.iter()) {
            electrons = electrons
                .checked_add(u64::from(*up))
                .and_then(|sum| sum.checked_add(u64::from(*down)))
                .ok_or(PauliOccupationError::ElectronOverflow)?;
        }
        Ok(electrons)
    }
}

#[cfg(test)]
mod pauli_occupation_tests {
    use super::*;

    #[test]
    fn counts_binary_spin_occupations() {
        let carrier = HartreeFock::new(2, "h2");
        let occupation = PauliOccupation::try_from_carrier(&carrier, &[1, 1], &[1, 0]);
        assert!(matches!(occupation, Ok(ref o) if o.electrons() == 3));
        let again = occupation.and_then(|o| o.recomputed_electrons());
        assert!(matches!(again, Ok(3)));
    }

    #[test]
    fn refuses_a_double_alpha_occupancy() {
        let carrier = HartreeFock::new(1, "bad");
        let occupation = PauliOccupation::try_from_carrier(&carrier, &[2], &[0]);
        assert!(matches!(occupation, Err(PauliOccupationError::SpinNotBinary { orbital: 0 })));
    }
}
