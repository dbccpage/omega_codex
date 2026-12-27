//! `reaction_network` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f32a9c8b;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f32a9c8b<T> = std::result::Result<T, BoundaryError_f32a9c8b>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reaction_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReactionNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ReactionNetwork {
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

// Origin: code/rust/src/sciences/chemistry/src/reaction_network.rs
// Claim: urn:omega:crates_rs:omega-chemistry:reaction-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ReactionNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ReactionNetwork::authority_fence().contains("AuthorityEffect None"));
    }
}

/// One integer reaction is atom-balanced when the composition matrix annihilates its stoichiometry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomBalancedReaction {
    atoms: usize,
    species: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReactionBalanceError {
    Shape,
    Imbalance { atom: usize, residual: i128 },
    Overflow,
}

impl std::fmt::Display for ReactionBalanceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "composition matrix and stoichiometry disagree"),
            Self::Imbalance { atom, residual } => {
                write!(f, "atom {atom} residual is {residual}")
            }
            Self::Overflow => write!(f, "checked atom-count overflow"),
        }
    }
}

impl std::error::Error for ReactionBalanceError {}

fn verify_atom_row_balance(
    atom: usize,
    species: usize,
    composition: &[i64],
    stoichiometry: &[i64],
) -> Result<(), ReactionBalanceError> {
    let mut residual = 0i128;
    for species_index in 0..species {
        let count = i128::from(*composition.get(atom * species + species_index).ok_or(ReactionBalanceError::Shape)?);
        let coeff = i128::from(*stoichiometry.get(species_index).ok_or(ReactionBalanceError::Shape)?);
        residual = residual
            .checked_add(count.checked_mul(coeff).ok_or(ReactionBalanceError::Overflow)?)
            .ok_or(ReactionBalanceError::Overflow)?;
    }
    if residual != 0 {
        return Err(ReactionBalanceError::Imbalance { atom, residual });
    }
    Ok(())
}

impl AtomBalancedReaction {
    pub fn certify(atoms: usize, species: usize, composition: &[i64], stoichiometry: &[i64]) -> Result<Self, ReactionBalanceError> {
        let cells = atoms.checked_mul(species).ok_or(ReactionBalanceError::Overflow)?;
        if atoms == 0 || species == 0 || composition.len() != cells || stoichiometry.len() != species {
            return Err(ReactionBalanceError::Shape);
        }
        for atom in 0..atoms {
            verify_atom_row_balance(atom, species, composition, stoichiometry)?;
        }
        Ok(Self { atoms, species })
    }

    pub fn atoms(&self) -> usize {
        self.atoms
    }

    pub fn species(&self) -> usize {
        self.species
    }
}

#[cfg(test)]
mod exact_reaction_tests {
    use super::*;

    #[test]
    fn water_formation_conserves_hydrogen_and_oxygen() {
        let balanced = AtomBalancedReaction::certify(2, 3, &[2, 0, 2, 0, 1, 1], &[-1, -1, 1]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(balanced.atoms(), 2);
        assert_eq!(balanced.species(), 3);
    }

    #[test]
    fn dropping_an_oxygen_is_refused() {
        assert!(matches!(
            AtomBalancedReaction::certify(2, 3, &[2, 0, 2, 0, 1, 1], &[-1, 0, 1]),
            Err(ReactionBalanceError::Imbalance { atom: 1, .. })
        ));
    }
}
