//! `force_field` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_d402f682;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_d402f682<T> = std::result::Result<T, BoundaryError_d402f682>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `force_field` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ForceField {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ForceField {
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
        let x = ForceField::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ForceField::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Harmonic bond energy `k (r - r0)^2 / 2` as a reduced rational.
/// `ForceField::degree` is the bond count that must match the supplied bonds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HarmonicBondWitness {
    energy_numerator: u64,
    energy_denominator: u64,
    bond_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HarmonicBondError {
    DegreeMismatch { degree: usize, bond_count: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/force_field.rs
// Claim: urn:omega:crates_rs:omega-chemistry:force-field:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for HarmonicBondError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for HarmonicBondError {}



impl HarmonicBondWitness {
    pub fn try_for_field(
        field: &ForceField,
        bonds: &[(u64, u64, u64)],
    ) -> Result<Self, HarmonicBondError> {
        if bonds.len() != field.degree {
            return Err(HarmonicBondError::DegreeMismatch {
                degree: field.degree,
                bond_count: bonds.len(),
            });
        }
        let mut numerator = 0u64;
        for &(stiffness, length, rest) in bonds {
            let delta = length.abs_diff(rest);
            let squared = delta.checked_mul(delta).ok_or(HarmonicBondError::Overflow)?;
            let term = stiffness.checked_mul(squared).ok_or(HarmonicBondError::Overflow)?;
            numerator = numerator.checked_add(term).ok_or(HarmonicBondError::Overflow)?;
        }
        let divisor = engine_number_theory::rational::gcd_u64(numerator, 2).max(1);
        let bond_count = u64::try_from(bonds.len()).map_err(|_| HarmonicBondError::Overflow)?;
        Ok(Self {
            energy_numerator: numerator.checked_div(divisor).ok_or(HarmonicBondError::Overflow)?,
            energy_denominator: 2u64.checked_div(divisor).ok_or(HarmonicBondError::Overflow)?,
            bond_count,
        })
    }

    pub fn energy(&self) -> (u64, u64) {
        (self.energy_numerator, self.energy_denominator)
    }

    pub fn bond_count(&self) -> u64 {
        self.bond_count
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let field = ForceField::new(1, "harmonic");
        assert_eq!(HarmonicBondWitness::try_for_field(&field, &[(3, 5, 2)]).unwrap().energy(), (27, 2));
        assert_eq!(HarmonicBondWitness::try_for_field(&field, &[(3, 2, 2)]).unwrap().energy(), (0, 1));
        assert!(matches!(HarmonicBondWitness::try_for_field(&field, &[(u64::MAX, 2, 0)]), Err(HarmonicBondError::Overflow)));
    }
}
