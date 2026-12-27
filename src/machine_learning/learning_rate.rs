//! `learning_rate` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `learning_rate` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LearningRate {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl LearningRate {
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
pub struct ExactStepWitness {
    step_index: u64,
    numerator: u64,
    denominator: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExactStepWitnessError {
    EmptyLabel,
    ZeroStep,
    NotUnitInterval { numerator: u64, denominator: u64 },
    NotReduced { gcd: u64 },
}

// Origin: code/rust/src/sciences/machine_learning/src/learning_rate.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:learning-rate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ExactStepWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ExactStepWitnessError {}

impl ExactStepWitness {
    pub fn certify(rate: &LearningRate, numerator: u64, denominator: u64) -> Result<Self, ExactStepWitnessError> {
        if rate.label.trim().is_empty() { return Err(ExactStepWitnessError::EmptyLabel); }
        let step_index = u64::try_from(rate.degree).map_err(|_| ExactStepWitnessError::NotUnitInterval { numerator, denominator })?;
        if step_index == 0 { return Err(ExactStepWitnessError::ZeroStep); }
        if denominator == 0 || numerator == 0 || numerator > denominator {
            return Err(ExactStepWitnessError::NotUnitInterval { numerator, denominator });
        }
        let a = engine_number_theory::rational::gcd_u64(numerator, denominator);
        if a != 1 { return Err(ExactStepWitnessError::NotReduced { gcd: a }); }
        Ok(Self { step_index, numerator, denominator })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = LearningRate::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(LearningRate::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let rate = LearningRate::new(1, "eta");
        assert!(matches!(ExactStepWitness::certify(&rate, 1, 4), Ok(w) if w.denominator == 4));
        assert!(matches!(ExactStepWitness::certify(&rate, 2, 4), Err(ExactStepWitnessError::NotReduced { .. })));
    }
}

#[cfg(test)]
mod gcd_math_ownership {
    use super::*;
    #[test]
    fn full_width_step_and_not_reduced_payload_are_preserved() {
        let rate = LearningRate::new(1, "eta");
        let witness = ExactStepWitness::certify(&rate, u64::MAX - 1, u64::MAX).unwrap();
        assert_eq!(
            (witness.step_index, witness.numerator, witness.denominator),
            (1, u64::MAX - 1, u64::MAX)
        );
        assert_eq!(
            ExactStepWitness::certify(&rate, u64::MAX, u64::MAX),
            Err(ExactStepWitnessError::NotReduced { gcd: u64::MAX })
        );
        assert_eq!(
            ExactStepWitness::certify(&rate, 2, 4),
            Err(ExactStepWitnessError::NotReduced { gcd: 2 })
        );
        assert_eq!(
            ExactStepWitness::certify(&rate, 1, 1).unwrap().denominator,
            1
        );
    }
    #[test]
    fn label_step_and_unit_interval_refusals_keep_order() {
        assert_eq!(
            ExactStepWitness::certify(&LearningRate::new(0, " "), 0, 0),
            Err(ExactStepWitnessError::EmptyLabel)
        );
        assert_eq!(
            ExactStepWitness::certify(&LearningRate::new(0, "eta"), 0, 0),
            Err(ExactStepWitnessError::ZeroStep)
        );
        let rate = LearningRate::new(1, "eta");
        for (n, d) in [(0, 1), (1, 0), (2, 1)] {
            assert_eq!(
                ExactStepWitness::certify(&rate, n, d),
                Err(ExactStepWitnessError::NotUnitInterval {
                    numerator: n,
                    denominator: d
                })
            );
        }
    }
}
