//! Independent epistemic and execution status fields.
//!
//! Ported from `experiments/nvidia/omega_engine/verifiers.py` (R01-R12 discipline).
//! No status field implies another: a synthetic VERIFIED terminal never implies
//! live research or mathematical proof. AuthorityEffect is always None.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecutionOrigin {
    Synthetic,
    Live,
    Host,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    IdentityProved,
    IdentityRefuted,
    CounterexampleChecked,
    InstanceChecked,
    InstanceRefuted,
    ClaimChecked,
    SyntheticAssertion,
    Unsupported,
    Inconclusive,
}

impl Outcome {
    pub fn is_refutation(self) -> bool {
        matches!(
            self,
            Outcome::IdentityRefuted | Outcome::CounterexampleChecked
        )
    }

    pub fn is_checked_pass_outcome(self) -> bool {
        matches!(
            self,
            Outcome::IdentityProved | Outcome::ClaimChecked | Outcome::InstanceChecked
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MathematicalStatus {
    Proved,
    Checked,
    InstanceChecked,
    Refuted,
    InstanceRefuted,
    NotEstablished,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayLevel {
    NotReplayed,
    ReceiptConsistent,
    TransitionReplayed,
    CheckerReexecuted,
    Unverified,
}

/// Research status is never auto-promoted by engine runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResearchStatus {
    NotEstablished,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RejectionClass {
    AssertionOnly,
    MalformedWitness,
    InvalidWitness,
    CheckerFailure,
    ValidCounterexample,
}

impl RejectionClass {
    pub fn obstructs(self) -> bool {
        matches!(self, RejectionClass::ValidCounterexample)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatusRefusal {
    SyntheticCannotCarryMathOutcome,
}

impl fmt::Display for StatusRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StatusRefusal::SyntheticCannotCarryMathOutcome => {
                write!(
                    f,
                    "OUTCOME: synthetic result cannot carry a mathematical outcome"
                )
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatusFields {
    pub outcome: Outcome,
    pub mathematical_status: MathematicalStatus,
    pub execution_origin: ExecutionOrigin,
    pub replay_level: ReplayLevel,
    pub research_status: ResearchStatus,
    pub authority_effect: Option<()>,
}

impl StatusFields {
    /// Strict constructor for individual verification results:
    /// refuses a synthetic checker claiming a mathematical outcome.
    pub fn for_verification(
        outcome: Outcome,
        origin: ExecutionOrigin,
        replay_level: ReplayLevel,
    ) -> Result<Self, StatusRefusal> {
        if origin == ExecutionOrigin::Synthetic
            && !matches!(
                outcome,
                Outcome::SyntheticAssertion | Outcome::Inconclusive | Outcome::Unsupported
            )
        {
            return Err(StatusRefusal::SyntheticCannotCarryMathOutcome);
        }
        Ok(Self::for_run(outcome, origin, replay_level))
    }

    /// Summary status for controller/replay/ablation receipts.
    /// Synthetic origin always clamps `mathematical_status` to `NotEstablished`.
    pub fn for_run(outcome: Outcome, origin: ExecutionOrigin, replay_level: ReplayLevel) -> Self {
        let mathematical_status = if origin == ExecutionOrigin::Synthetic {
            MathematicalStatus::NotEstablished
        } else {
            match outcome {
                Outcome::IdentityProved => MathematicalStatus::Proved,
                Outcome::ClaimChecked => MathematicalStatus::Checked,
                Outcome::InstanceChecked => MathematicalStatus::InstanceChecked,
                Outcome::IdentityRefuted | Outcome::CounterexampleChecked => {
                    MathematicalStatus::Refuted
                }
                Outcome::InstanceRefuted => MathematicalStatus::InstanceRefuted,
                Outcome::SyntheticAssertion | Outcome::Unsupported | Outcome::Inconclusive => {
                    MathematicalStatus::NotEstablished
                }
            }
        };
        Self {
            outcome,
            mathematical_status,
            execution_origin: origin,
            replay_level,
            research_status: ResearchStatus::NotEstablished,
            authority_effect: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthetic_never_claims_math_or_research_status() {
        assert_eq!(
            StatusFields::for_verification(
                Outcome::IdentityProved,
                ExecutionOrigin::Synthetic,
                ReplayLevel::NotReplayed,
            ),
            Err(StatusRefusal::SyntheticCannotCarryMathOutcome)
        );
        let run = StatusFields::for_run(
            Outcome::IdentityProved,
            ExecutionOrigin::Synthetic,
            ReplayLevel::CheckerReexecuted,
        );
        assert_eq!(run.mathematical_status, MathematicalStatus::NotEstablished);
        assert_eq!(run.research_status, ResearchStatus::NotEstablished);
        assert_eq!(run.authority_effect, None);
    }

    #[test]
    fn host_outcome_maps_cleanly_without_promoting_research() {
        let fields = StatusFields::for_verification(
            Outcome::IdentityProved,
            ExecutionOrigin::Host,
            ReplayLevel::CheckerReexecuted,
        )
        .unwrap();
        assert_eq!(fields.mathematical_status, MathematicalStatus::Proved);
        assert_eq!(fields.research_status, ResearchStatus::NotEstablished);
        assert_eq!(fields.authority_effect, None);
        assert!(Outcome::IdentityRefuted.is_refutation());
        assert!(Outcome::CounterexampleChecked.is_refutation());
        assert!(!Outcome::InstanceRefuted.is_refutation());
        assert!(RejectionClass::ValidCounterexample.obstructs());
        assert!(!RejectionClass::AssertionOnly.obstructs());
    }
}
