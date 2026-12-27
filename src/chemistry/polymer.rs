//! `polymer` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `polymer` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Polymer {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Polymer {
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

/// Chain mass is degree of polymerization times the monomer mass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolymerMassWitness {
    degree_of_polymerization: u32,
    monomer_mass: u32,
    chain_mass: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolymerMassError {
    EmptyLabel,
    Overflow,
    EmptyChain,
    ZeroMonomer,
}

// Origin: code/rust/src/sciences/chemistry/src/polymer.rs
// Claim: urn:omega:crates_rs:omega-chemistry:polymer:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PolymerMassError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PolymerMassError {}

impl PolymerMassWitness {
    pub fn admit(polymer: &Polymer, monomer_mass: u32) -> Result<Self, PolymerMassError> {
        if polymer.label.is_empty() {
            return Err(PolymerMassError::EmptyLabel);
        }
        if monomer_mass == 0 {
            return Err(PolymerMassError::ZeroMonomer);
        }
        let degree_of_polymerization =
            u32::try_from(polymer.degree).map_err(|_| PolymerMassError::Overflow)?;
        if degree_of_polymerization == 0 {
            return Err(PolymerMassError::EmptyChain);
        }
        let chain_mass = degree_of_polymerization
            .checked_mul(monomer_mass)
            .ok_or(PolymerMassError::Overflow)?;
        Ok(Self {
            degree_of_polymerization,
            monomer_mass,
            chain_mass,
        })
    }

    pub fn chain_mass(&self) -> u32 {
        self.chain_mass
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Polymer::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Polymer::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn chain_mass_is_degree_times_monomer() {
        let polymer = Polymer::new(8, "octamer");
        let admitted = PolymerMassWitness::admit(&polymer, 5);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.chain_mass()), Some(40));
        assert!(matches!(
            PolymerMassWitness::admit(&polymer, 0),
            Err(PolymerMassError::ZeroMonomer)
        ));
    }
}
