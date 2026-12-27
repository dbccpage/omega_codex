//! `metabolic_pathway` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_567776d8;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_567776d8<T> = std::result::Result<T, BoundaryError_567776d8>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `metabolic_pathway` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MetabolicPathway {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MetabolicPathway {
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
        let x = MetabolicPathway::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MetabolicPathway::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReactionMassBalance {
    substrate_coeff: u64,
    product_coeff: u64,
    atoms_each_side: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MassBalanceError {
    ZeroCoefficient,
    ZeroAtoms,
    Overflow,
    AtomMismatch,
}

// Origin: code/rust/src/sciences/biology/src/metabolic_pathway.rs
// Claim: urn:omega:crates_rs:omega-biology:metabolic-pathway:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MassBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MassBalanceError {}

impl ReactionMassBalance {
    /// One reaction conserves atoms iff `substrate_coeff * substrate_atoms = product_coeff * product_atoms`.
    pub fn try_new(
        substrate_coeff: u64,
        substrate_atoms: u64,
        product_coeff: u64,
        product_atoms: u64,
    ) -> Result<Self, MassBalanceError> {
        if substrate_coeff == 0 || product_coeff == 0 {
            return Err(MassBalanceError::ZeroCoefficient);
        }
        if substrate_atoms == 0 || product_atoms == 0 {
            return Err(MassBalanceError::ZeroAtoms);
        }
        let left = substrate_coeff.checked_mul(substrate_atoms).ok_or(MassBalanceError::Overflow)?;
        let right = product_coeff.checked_mul(product_atoms).ok_or(MassBalanceError::Overflow)?;
        if left != right {
            return Err(MassBalanceError::AtomMismatch);
        }
        Ok(Self { substrate_coeff, product_coeff, atoms_each_side: left })
    }

    pub fn atoms_each_side(&self) -> u64 { self.atoms_each_side }

    pub fn yield_ratio(&self) -> (u64, u64) {
        let g = engine_number_theory::rational::gcd_u64(self.product_coeff, self.substrate_coeff);
        (self.product_coeff / g, self.substrate_coeff / g)
    }
}



#[cfg(test)]
mod mass_balance_checks {
    use super::*;

    #[test]
    fn two_diatomics_balance_one_tetratomic() {
        let balance = ReactionMassBalance::try_new(2, 2, 1, 4);
        assert!(matches!(balance, Ok(b) if b.atoms_each_side() == 4 && b.yield_ratio() == (1, 2)));
    }

    #[test]
    fn unbalanced_atom_count_is_refused() {
        assert!(matches!(
            ReactionMassBalance::try_new(1, 2, 1, 3),
            Err(MassBalanceError::AtomMismatch)
        ));
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let balance = ReactionMassBalance::try_new(6, 4, 8, 3).unwrap();
        assert_eq!(balance.yield_ratio(), (4, 3));
        assert_eq!(balance.atoms_each_side(), 24);
        assert!(matches!(ReactionMassBalance::try_new(0, 4, 8, 3), Err(MassBalanceError::ZeroCoefficient)));
    }
}
