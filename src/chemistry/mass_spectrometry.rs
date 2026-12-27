//! `mass_spectrometry` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_24793abb;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_24793abb<T> = std::result::Result<T, BoundaryError_24793abb>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `mass_spectrometry` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MassSpectrometry {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MassSpectrometry {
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
        let x = MassSpectrometry::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MassSpectrometry::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Nominal m/z in lowest terms: numerator/denominator equals mass/charge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NominalPeak {
    mass_number: u64,
    charge: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NominalPeakError {
    ZeroCharge,
}

// Origin: code/rust/src/sciences/chemistry/src/mass_spectrometry.rs
// Claim: urn:omega:crates_rs:omega-chemistry:mass-spectrometry:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for NominalPeakError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for NominalPeakError {}



impl NominalPeak {
    pub fn try_new(mass_number: u64, charge: u64) -> Result<Self, NominalPeakError> {
        if charge == 0 {
            return Err(NominalPeakError::ZeroCharge);
        }
        Ok(Self { mass_number, charge })
    }

    pub fn reduced_mass_over_charge(&self) -> (u64, u64) {
        let divisor = engine_number_theory::rational::gcd_u64(self.mass_number, self.charge).max(1);
        (self.mass_number / divisor, self.charge / divisor)
    }

    pub fn clears_denominator(&self) -> bool {
        let (numerator, denominator) = self.reduced_mass_over_charge();
        numerator.checked_mul(self.charge) == self.mass_number.checked_mul(denominator)
    }
}

#[cfg(test)]
mod nominal_peak_witness {
    use super::*;

    #[test]
    fn doubly_charged_mass_twelve_reduces_to_six_over_one() {
        let peak = NominalPeak::try_new(12, 2).ok();
        assert_eq!(peak.map(|p| p.reduced_mass_over_charge()), Some((6, 1)));
        assert_eq!(peak.map(|p| p.clears_denominator()), Some(true));
        assert!(NominalPeak::try_new(12, 0).is_err());
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        assert_eq!(NominalPeak::try_new(u64::MAX, u64::MAX).unwrap().reduced_mass_over_charge(), (1, 1));
        assert_eq!(NominalPeak::try_new(0, u64::MAX).unwrap().reduced_mass_over_charge(), (0, 1));
        assert!(matches!(NominalPeak::try_new(1, 0), Err(NominalPeakError::ZeroCharge)));
    }
}
