//! `diffusion_model` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5be044d5;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5be044d5<T> = std::result::Result<T, BoundaryError_5be044d5>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `diffusion_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DiffusionModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DiffusionModel {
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
        let x = DiffusionModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DiffusionModel::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Discrete variance schedule `beta_t = t / T` in lowest terms.
/// `DiffusionModel::degree` is the horizon `T`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VarianceScheduleWitness {
    step: u64,
    horizon: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VarianceScheduleError {
    DegreeMismatch { degree: usize, horizon: u64 },
    StepOutOfRange { step: u64, horizon: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/diffusion_model.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:diffusion-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for VarianceScheduleError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for VarianceScheduleError {}



impl VarianceScheduleWitness {
    pub fn try_for_model(model: &DiffusionModel, step: u64) -> Result<Self, VarianceScheduleError> {
        let horizon = u64::try_from(model.degree).map_err(|_| VarianceScheduleError::Overflow)?;
        if horizon == 0 || step == 0 || step >= horizon {
            return Err(VarianceScheduleError::StepOutOfRange { step, horizon });
        }
        Ok(Self { step, horizon })
    }

    pub fn beta(&self) -> Result<(u64, u64), VarianceScheduleError> {
        let divisor = engine_number_theory::rational::gcd_u64(self.step, self.horizon).max(1);
        Ok((
            self.step.checked_div(divisor).ok_or(VarianceScheduleError::Overflow)?,
            self.horizon.checked_div(divisor).ok_or(VarianceScheduleError::Overflow)?,
        ))
    }

    /// Remaining mass `(T - t) / T`.
    pub fn retained(&self) -> Result<(u64, u64), VarianceScheduleError> {
        let slack = self.horizon.checked_sub(self.step).ok_or(VarianceScheduleError::Overflow)?;
        let divisor = engine_number_theory::rational::gcd_u64(slack, self.horizon).max(1);
        Ok((
            slack.checked_div(divisor).ok_or(VarianceScheduleError::Overflow)?,
            self.horizon.checked_div(divisor).ok_or(VarianceScheduleError::Overflow)?,
        ))
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let model = DiffusionModel::new(10, "schedule");
        let witness = VarianceScheduleWitness::try_for_model(&model, 4).unwrap();
        assert_eq!(witness.beta(), Ok((2, 5)));
        assert_eq!(witness.retained(), Ok((3, 5)));
        assert!(matches!(VarianceScheduleWitness::try_for_model(&model, 0), Err(VarianceScheduleError::StepOutOfRange { step: 0, horizon: 10 })));
    }
}
