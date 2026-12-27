//! `bond` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_80d780f8;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_80d780f8<T> = std::result::Result<T, BoundaryError_80d780f8>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `bond` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Bond {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Bond {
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
        let x = Bond::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Bond::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BondOrderError {
    EmptyBond,
    ZeroValence,
    ZeroDenominator,
    Unreduced { numer: u64, denom: u64 },
    ExceedsValence { side: &'static str },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/bond.rs
// Claim: urn:omega:crates_rs:omega-chemistry:bond:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BondOrderError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BondOrderError {}

/// Reduced bond order `degree/denom` that fits both residual valences.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BondOrderWitness {
    numer: u64,
    denom: u64,
    left_valence: u64,
    right_valence: u64,
}



impl BondOrderWitness {
    pub fn try_from_carrier(carrier: &Bond, left_valence: u64, right_valence: u64, denom: u64) -> Result<Self, BondOrderError> {
        if carrier.degree == 0 {
            return Err(BondOrderError::EmptyBond);
        }
        if left_valence == 0 || right_valence == 0 {
            return Err(BondOrderError::ZeroValence);
        }
        if denom == 0 {
            return Err(BondOrderError::ZeroDenominator);
        }
        let numer = u64::try_from(carrier.degree).map_err(|_| BondOrderError::Overflow)?;
        if engine_number_theory::rational::gcd_u64(numer, denom) != 1 {
            return Err(BondOrderError::Unreduced { numer, denom });
        }
        for (side, valence) in [("left", left_valence), ("right", right_valence)] {
            let capacity = u128::from(valence).checked_mul(u128::from(denom)).ok_or(BondOrderError::Overflow)?;
            if u128::from(numer) > capacity {
                return Err(BondOrderError::ExceedsValence { side });
            }
        }
        Ok(Self { numer, denom, left_valence, right_valence })
    }

    pub fn numer(&self) -> u64 { self.numer }
    pub fn denom(&self) -> u64 { self.denom }
    pub fn left_residual_numer(&self) -> Result<u128, BondOrderError> {
        u128::from(self.left_valence).checked_mul(u128::from(self.denom)).ok_or(BondOrderError::Overflow)?.checked_sub(u128::from(self.numer)).ok_or(BondOrderError::Overflow)
    }
    pub fn right_residual_numer(&self) -> Result<u128, BondOrderError> {
        u128::from(self.right_valence).checked_mul(u128::from(self.denom)).ok_or(BondOrderError::Overflow)?.checked_sub(u128::from(self.numer)).ok_or(BondOrderError::Overflow)
    }
}

#[cfg(test)]
mod bond_order_tests {
    use super::*;

    #[test]
    fn double_bond_fits_both_valences() {
        let carrier = Bond::new(2, "c=c");
        let witness = BondOrderWitness::try_from_carrier(&carrier, 4, 3, 1);
        assert!(matches!(witness, Ok(ref w) if w.numer() == 2 && w.left_residual_numer() == Ok(2)));
    }

    #[test]
    fn order_above_valence_is_refused() {
        let carrier = Bond::new(4, "over");
        let witness = BondOrderWitness::try_from_carrier(&carrier, 3, 3, 1);
        assert!(matches!(witness, Err(BondOrderError::ExceedsValence { side: "left" })));
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let witness = BondOrderWitness::try_from_carrier(&Bond::new(3, "bond"), 2, 2, 2).unwrap();
        assert_eq!((witness.numer(), witness.denom()), (3, 2));
        assert!(matches!(BondOrderWitness::try_from_carrier(&Bond::new(2, "bond"), 2, 2, 4), Err(BondOrderError::Unreduced { numer: 2, denom: 4 })));
        assert!(matches!(BondOrderWitness::try_from_carrier(&Bond::new(3, "bond"), 2, 2, 0), Err(BondOrderError::ZeroDenominator)));
    }
}
