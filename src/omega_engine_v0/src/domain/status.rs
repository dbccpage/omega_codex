//! Status classification fields (reported vs established).
//!
//! Ported from `experiments/nvidia/omega_engine/verifiers.py` (R01-R12
//! discipline); the Python module remains the owner for the Python shell
//! during migration, this module for `_v0` consumers. Retirement of the
//! duplicate is owed when the shell thins; no single-owner claim is made.
//!
//! Scope of the guarantee (narrowed deliberately): this module classifies
//! a *reported* outcome into an *established* mathematical status. It does
//! not verify anything. A reported `IdentityProved` from a host/live
//! checker classifies as `Proved` because the classification trusts the
//! caller's report that a checker ran; whether a checker actually ran on
//! the exact payload is a separate binding question owned by the checker
//! layer. What classification does guarantee: a synthetic origin can
//! never establish a mathematical status, research status is never
//! promoted, and authority effect is always None. Fields are private so
//! contradictory combinations are unconstructible outside the two
//! constructors, which share one canonical validation function.

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExecutionOrigin {
    Synthetic,
    Live,
    Host,
}

/// Outcome as *reported* by a checker or run. Reporting is not
/// establishing: see [`StatusFields::mathematical_status`].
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

    /// Outcomes that assert a mathematical fact and therefore require a
    /// non-synthetic origin to establish anything.
    fn is_mathematical(self) -> bool {
        !matches!(
            self,
            Outcome::SyntheticAssertion | Outcome::Unsupported | Outcome::Inconclusive
        )
    }
}

/// Mathematical status *established* by classification of a reported
/// outcome under an execution origin. Synthetic origin always yields
/// `NotEstablished`, whatever was reported.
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

/// Classified status record. Invariant-bearing fields are private;
/// construction goes through [`StatusFields::for_verification`] (strict)
/// or [`StatusFields::for_run`] (summary), both of which call the one
/// canonical validation function [`classify`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatusFields {
    reported_outcome: Outcome,
    mathematical_status: MathematicalStatus,
    execution_origin: ExecutionOrigin,
    replay_level: ReplayLevel,
    research_status: ResearchStatus,
    authority_effect: Option<()>,
}

/// The one canonical validation/classification function.
///
/// In strict mode a synthetic origin reporting a mathematical outcome is
/// refused outright. In summary mode the report is retained as reported
/// but establishes nothing (`NotEstablished`).
fn classify(
    reported: Outcome,
    origin: ExecutionOrigin,
    strict: bool,
) -> Result<MathematicalStatus, StatusRefusal> {
    if origin == ExecutionOrigin::Synthetic {
        if strict && reported.is_mathematical() {
            return Err(StatusRefusal::SyntheticCannotCarryMathOutcome);
        }
        return Ok(MathematicalStatus::NotEstablished);
    }
    Ok(match reported {
        Outcome::IdentityProved => MathematicalStatus::Proved,
        Outcome::ClaimChecked => MathematicalStatus::Checked,
        Outcome::InstanceChecked => MathematicalStatus::InstanceChecked,
        Outcome::IdentityRefuted | Outcome::CounterexampleChecked => MathematicalStatus::Refuted,
        Outcome::InstanceRefuted => MathematicalStatus::InstanceRefuted,
        Outcome::SyntheticAssertion | Outcome::Unsupported | Outcome::Inconclusive => {
            MathematicalStatus::NotEstablished
        }
    })
}

impl StatusFields {
    /// Strict constructor for individual verification results: refuses a
    /// synthetic checker reporting a mathematical outcome.
    pub fn for_verification(
        reported_outcome: Outcome,
        origin: ExecutionOrigin,
        replay_level: ReplayLevel,
    ) -> Result<Self, StatusRefusal> {
        Ok(Self {
            reported_outcome,
            mathematical_status: classify(reported_outcome, origin, true)?,
            execution_origin: origin,
            replay_level,
            research_status: ResearchStatus::NotEstablished,
            authority_effect: None,
        })
    }

    /// Summary status for controller/replay/ablation receipts. A synthetic
    /// reported mathematical outcome is retained as *reported* but
    /// establishes `NotEstablished`.
    pub fn for_run(
        reported_outcome: Outcome,
        origin: ExecutionOrigin,
        replay_level: ReplayLevel,
    ) -> Self {
        Self {
            reported_outcome,
            mathematical_status: classify(reported_outcome, origin, false)
                .expect("summary classification never refuses"),
            execution_origin: origin,
            replay_level,
            research_status: ResearchStatus::NotEstablished,
            authority_effect: None,
        }
    }

    /// The outcome as reported. Not, by itself, an established fact.
    pub fn reported_outcome(&self) -> Outcome {
        self.reported_outcome
    }

    /// The mathematical status established by classification.
    pub fn mathematical_status(&self) -> MathematicalStatus {
        self.mathematical_status
    }

    pub fn execution_origin(&self) -> ExecutionOrigin {
        self.execution_origin
    }

    pub fn replay_level(&self) -> ReplayLevel {
        self.replay_level
    }

    pub fn research_status(&self) -> ResearchStatus {
        self.research_status
    }

    pub fn authority_effect(&self) -> Option<()> {
        self.authority_effect
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OUTCOMES: [Outcome; 9] = [
        Outcome::IdentityProved,
        Outcome::IdentityRefuted,
        Outcome::CounterexampleChecked,
        Outcome::InstanceChecked,
        Outcome::InstanceRefuted,
        Outcome::ClaimChecked,
        Outcome::SyntheticAssertion,
        Outcome::Unsupported,
        Outcome::Inconclusive,
    ];
    const ORIGINS: [ExecutionOrigin; 3] = [
        ExecutionOrigin::Synthetic,
        ExecutionOrigin::Live,
        ExecutionOrigin::Host,
    ];
    const REPLAYS: [ReplayLevel; 5] = [
        ReplayLevel::NotReplayed,
        ReplayLevel::ReceiptConsistent,
        ReplayLevel::TransitionReplayed,
        ReplayLevel::CheckerReexecuted,
        ReplayLevel::Unverified,
    ];

    /// Independently stated expected established status for a
    /// non-synthetic origin, per reported outcome (same order as
    /// OUTCOMES). This table is the specification; it is not derived
    /// from the implementation's match.
    const ESTABLISHED_NON_SYNTHETIC: [MathematicalStatus; 9] = [
        MathematicalStatus::Proved,          // IdentityProved
        MathematicalStatus::Refuted,         // IdentityRefuted
        MathematicalStatus::Refuted,         // CounterexampleChecked
        MathematicalStatus::InstanceChecked, // InstanceChecked
        MathematicalStatus::InstanceRefuted, // InstanceRefuted
        MathematicalStatus::Checked,         // ClaimChecked
        MathematicalStatus::NotEstablished,  // SyntheticAssertion
        MathematicalStatus::NotEstablished,  // Unsupported
        MathematicalStatus::NotEstablished,  // Inconclusive
    ];

    #[test]
    fn exhaustive_135_combinations_preserve_invariants() {
        // Classification table check only: this establishes that the
        // enum mapping obeys its stated invariants over the finite
        // domain. It does not establish any mathematical claim.
        let mut n = 0;
        for (i, outcome) in OUTCOMES.iter().enumerate() {
            for origin in ORIGINS {
                for replay in REPLAYS {
                    let run = StatusFields::for_run(*outcome, origin, replay);
                    assert_eq!(run.reported_outcome(), *outcome);
                    assert_eq!(run.execution_origin(), origin);
                    assert_eq!(run.replay_level(), replay);
                    assert_eq!(run.research_status(), ResearchStatus::NotEstablished);
                    assert_eq!(run.authority_effect(), None);
                    let strict = StatusFields::for_verification(*outcome, origin, replay);
                    if origin == ExecutionOrigin::Synthetic {
                        assert_eq!(
                            run.mathematical_status(),
                            MathematicalStatus::NotEstablished,
                            "synthetic must never establish: {outcome:?}"
                        );
                        if outcome.is_mathematical() {
                            assert_eq!(strict, Err(StatusRefusal::SyntheticCannotCarryMathOutcome));
                        } else {
                            assert_eq!(strict.unwrap(), run);
                        }
                    } else {
                        assert_eq!(
                            run.mathematical_status(),
                            ESTABLISHED_NON_SYNTHETIC[i],
                            "outcome {outcome:?} origin {origin:?}"
                        );
                        assert_eq!(strict.unwrap(), run);
                    }
                    n += 1;
                }
            }
        }
        assert_eq!(n, 135);
    }

    #[test]
    fn synthetic_reported_identity_proved_establishes_nothing() {
        let run = StatusFields::for_run(
            Outcome::IdentityProved,
            ExecutionOrigin::Synthetic,
            ReplayLevel::CheckerReexecuted,
        );
        assert_eq!(run.reported_outcome(), Outcome::IdentityProved);
        assert_eq!(
            run.mathematical_status(),
            MathematicalStatus::NotEstablished
        );
        assert_eq!(
            StatusFields::for_verification(
                Outcome::IdentityProved,
                ExecutionOrigin::Synthetic,
                ReplayLevel::CheckerReexecuted,
            ),
            Err(StatusRefusal::SyntheticCannotCarryMathOutcome)
        );
    }

    #[test]
    fn rejection_class_obstruction_is_witness_only() {
        assert!(RejectionClass::ValidCounterexample.obstructs());
        assert!(!RejectionClass::AssertionOnly.obstructs());
        assert!(!RejectionClass::MalformedWitness.obstructs());
        assert!(!RejectionClass::InvalidWitness.obstructs());
        assert!(!RejectionClass::CheckerFailure.obstructs());
    }
}
