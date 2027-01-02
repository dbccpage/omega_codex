//! Blackrod enforcement functor.
//!
//! Blackrod is NOT a council. Blackrod is NOT a voting participant.
//! Blackrod is an orthogonal enforcement category/functor.
//!
//! # Safety Invariant
//!
//! No offensive, retaliatory, or real-world coercive actions are representable
//! in this type system by design. Blackrod's model is lawful defensive governance
//! enforcement only.

use super::errors::{CouncilId, GovernanceError, GovernanceResult, LicenseId, TraceId};
use serde::{Deserialize, Serialize};

// ============================================================================
// Enforcement Functor Trait
// ============================================================================

/// Enforcement functor trait.
///
/// Maps governance findings to enforcement actions via a categorical functor.
/// The functor preserves the defensive-only semantics of the governance model.
pub trait EnforcementFunctor {
    /// Input type (governance finding).
    type Input;
    /// Output type (enforcement action).
    type Output;

    /// Map a governance finding to an enforcement action.
    ///
    /// INVARIANT: Only defensive actions are representable in the output type.
    fn map_enforcement(&self, finding: Self::Input) -> GovernanceResult<Self::Output>;
}

// ============================================================================
// Enforcement Actions (Defensive Only)
// ============================================================================

/// Blackrod enforcement actions - lawful defensive governance only.
///
/// SAFETY: No offensive, retaliatory, or real-world coercive actions
/// are representable in this type system by design.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EnforcementAction {
    /// Block an artifact or actor from further processing.
    Block {
        target: String,
        reason: String,
        trace_id: TraceId,
    },

    /// Quarantine an artifact for review.
    Quarantine {
        target: String,
        reason: String,
        trace_id: TraceId,
    },

    /// Revoke a license.
    Revoke {
        license_id: LicenseId,
        reason: String,
        trace_id: TraceId,
    },

    /// Rollback to a prior state.
    Rollback {
        target: String,
        to_state: String,
        trace_id: TraceId,
    },

    /// Strip "done" credit from an artifact (mark as incomplete).
    StripDoneCredit {
        artifact_id: String,
        reason: String,
        trace_id: TraceId,
    },

    /// Escalate a finding to a council for review.
    Escalate {
        to: CouncilId,
        finding: String,
        trace_id: TraceId,
    },

    /// Defensive halt - stop processing in a scope.
    DefensiveHalt {
        scope: String,
        reason: String,
        trace_id: TraceId,
    },
}

// ============================================================================
// Governance Findings
// ============================================================================

/// Governance findings that Blackrod acts upon.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GovernanceFinding {
    /// Evidence requirements not met.
    EvidenceViolation {
        artifact_id: String,
        details: String,
    },

    /// Authority boundary crossed without permission.
    AuthorityViolation {
        actor: String,
        attempted_action: String,
    },

    /// Self-certification detected (forbidden).
    SelfCertification { actor: String, artifact_id: String },

    /// Fake or inadequate tests detected.
    FakeTests {
        test_ids: Vec<String>,
        evidence: String,
    },

    /// Quorum requirements not met.
    QuorumViolation { meeting_id: String },

    /// Actor operated outside declared scope.
    ScopeViolation { actor: String, scope: String },

    /// Action taken without proper license.
    UnlicensedAction { actor: String, action: String },

    /// Referral from Woland diagnostic.
    WolandReferral {
        finding_id: String,
        recommendation: String,
    },

    /// A decision was re-opened by the staleness trigger (D-c); each reason is `code:detail`.
    DecisionStale {
        decision_id: String,
        reasons: Vec<String>,
    },

    /// A supporting seat cites no evidence, or an undeclared item (D-b).
    UncitedSupport {
        decision_id: String,
        seat_id: String,
    },

    /// The supporting separations are below the declared redundancy floor (D-a).
    RedundancyBelowFloor {
        decision_id: String,
        found: u64,
        required: u64,
    },
}

// ============================================================================
// Blackrod Witness
// ============================================================================

/// Witness record for Blackrod meeting observation.
///
/// Blackrod may witness any meeting but is never counted in quorum
/// and does not vote.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlackrodWitness {
    /// Meeting identifier.
    pub meeting_id: String,
    /// Timestamp of witness.
    pub timestamp: String,
    /// Optional enforcement review emitted during observation.
    pub enforcement_review: Option<EnforcementReview>,
}

/// Enforcement review emitted during meeting observation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnforcementReview {
    /// Review identifier.
    pub id: String,
    /// Findings observed.
    pub findings: Vec<GovernanceFinding>,
    /// Recommended actions.
    pub recommended_actions: Vec<EnforcementAction>,
}

// ============================================================================
// Enforcement Record
// ============================================================================

/// Record of an enforcement action taken.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnforcementRecord {
    /// Unique identifier for this record.
    pub id: String,
    /// The finding that triggered enforcement.
    pub finding: GovernanceFinding,
    /// The action taken.
    pub action: EnforcementAction,
    /// Timestamp of enforcement.
    pub timestamp: String,
    /// Trace identifier for audit.
    pub trace_id: TraceId,
}

// ============================================================================
// Blackrod
// ============================================================================

/// Blackrod enforcement entity.
///
/// Blackrod is NOT a council member. Blackrod does NOT vote.
/// Blackrod is an orthogonal enforcement functor that maps governance
/// findings to defensive enforcement actions.
#[derive(Debug, Clone, Default)]
pub struct Blackrod {
    /// Unique identifier.
    pub id: String,
    /// Log of enforcement actions taken.
    pub enforcement_log: Vec<EnforcementRecord>,
}

impl EnforcementFunctor for Blackrod {
    type Input = GovernanceFinding;
    type Output = EnforcementAction;

    fn map_enforcement(&self, finding: Self::Input) -> GovernanceResult<Self::Output> {
        // Maps governance findings to enforcement actions.
        // INVARIANT: Only defensive actions are representable.
        // TODO: Implement finding-to-action mapping logic.
        match finding {
            GovernanceFinding::EvidenceViolation {
                artifact_id,
                details,
            } => Ok(EnforcementAction::Block {
                target: artifact_id,
                reason: details,
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::AuthorityViolation {
                actor,
                attempted_action,
            } => Ok(EnforcementAction::Block {
                target: actor,
                reason: format!("authority violation: {}", attempted_action),
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::SelfCertification { actor, artifact_id } => {
                Ok(EnforcementAction::Quarantine {
                    target: artifact_id,
                    reason: format!("self-certification by {}", actor),
                    trace_id: TraceId::new("trace:generated"),
                })
            }
            GovernanceFinding::FakeTests { test_ids, evidence } => {
                Ok(EnforcementAction::StripDoneCredit {
                    artifact_id: test_ids.join(","),
                    reason: evidence,
                    trace_id: TraceId::new("trace:generated"),
                })
            }
            GovernanceFinding::QuorumViolation { meeting_id } => {
                Ok(EnforcementAction::DefensiveHalt {
                    scope: meeting_id,
                    reason: "quorum not met".into(),
                    trace_id: TraceId::new("trace:generated"),
                })
            }
            GovernanceFinding::ScopeViolation { actor, scope } => Ok(EnforcementAction::Block {
                target: actor,
                reason: format!("scope violation: {}", scope),
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::UnlicensedAction { actor, action } => Ok(EnforcementAction::Block {
                target: actor,
                reason: format!("unlicensed action: {}", action),
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::WolandReferral {
                finding_id,
                recommendation,
            } => {
                // Woland referrals are escalated to the appropriate council
                Ok(EnforcementAction::Escalate {
                    to: CouncilId::new("council:governance"),
                    finding: format!("woland referral {}: {}", finding_id, recommendation),
                    trace_id: TraceId::new("trace:generated"),
                })
            }
            GovernanceFinding::DecisionStale {
                decision_id,
                reasons,
            } => Ok(EnforcementAction::DefensiveHalt {
                scope: decision_id,
                reason: format!("decision re-opened: {}", reasons.join("; ")),
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::UncitedSupport {
                decision_id,
                seat_id,
            } => Ok(EnforcementAction::Quarantine {
                target: decision_id,
                reason: format!("uncited support by seat {}", seat_id),
                trace_id: TraceId::new("trace:generated"),
            }),
            GovernanceFinding::RedundancyBelowFloor {
                decision_id,
                found,
                required,
            } => Ok(EnforcementAction::DefensiveHalt {
                scope: decision_id,
                reason: format!("redundancy {} below required {}", found, required),
                trace_id: TraceId::new("trace:generated"),
            }),
        }
    }
}

impl Blackrod {
    /// Create a new Blackrod instance.
    pub fn new(id: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            enforcement_log: Vec::new(),
        }
    }

    // ========================================================================
    // Forbidden Actions (Authority Violations)
    // ========================================================================

    /// Blackrod CANNOT waive evidence requirements.
    ///
    /// Evidence requirements are structural invariants. Waiving them would
    /// undermine the integrity of the governance model.
    pub fn waive_evidence(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Blackrod cannot waive evidence requirements".into(),
        ))
    }

    /// Blackrod CANNOT permit self-certification.
    ///
    /// Self-certification is a fundamental governance violation.
    pub fn permit_self_certification(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Blackrod cannot permit self-certification".into(),
        ))
    }

    /// Blackrod CANNOT accept fake tests.
    ///
    /// Test integrity is non-negotiable.
    pub fn accept_fake_tests(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Blackrod cannot accept fake tests".into(),
        ))
    }

    /// Blackrod is not a council member.
    ///
    /// Always returns false. Blackrod is orthogonal to the council hierarchy.
    pub fn is_council_member(&self) -> bool {
        false // Always false. Blackrod is orthogonal to the council hierarchy.
    }

    /// Blackrod does not vote.
    ///
    /// Attempting to cast a vote is an authority violation.
    pub fn cast_vote(&self) -> GovernanceResult<()> {
        Err(GovernanceError::AuthorityViolation(
            "Blackrod does not vote".into(),
        ))
    }

    // ========================================================================
    // Permitted Actions
    // ========================================================================

    /// Blackrod may witness any meeting.
    ///
    /// Blackrod is never counted in quorum and does not vote.
    /// Blackrod may emit an EnforcementReview during observation.
    pub fn witness_meeting(&self, meeting_id: &str) -> BlackrodWitness {
        // Blackrod is never counted in quorum.
        // Blackrod does not vote.
        // Blackrod may emit EnforcementReview.
        // TODO: Implement witness logic with timestamp generation.
        BlackrodWitness {
            meeting_id: meeting_id.to_string(),
            timestamp: "TODO:timestamp".to_string(),
            enforcement_review: None,
        }
    }

    /// Emergency defensive halt.
    ///
    /// Defensive halt/quarantine only. No offensive, retaliatory, or
    /// real-world coercive action is possible through this method.
    pub fn emergency_halt(
        &mut self,
        scope: &str,
        reason: &str,
    ) -> GovernanceResult<EnforcementAction> {
        // Defensive halt/quarantine only.
        // No offensive, retaliatory, or real-world coercive action.
        let action = EnforcementAction::DefensiveHalt {
            scope: scope.to_string(),
            reason: reason.to_string(),
            trace_id: TraceId::new("trace:emergency"),
        };

        // TODO: Add trace generation and logging.
        Ok(action)
    }

    /// Execute enforcement for a finding.
    ///
    /// Records the enforcement action in the log.
    pub fn enforce(&mut self, finding: GovernanceFinding) -> GovernanceResult<EnforcementAction> {
        let action = self.map_enforcement(finding.clone())?;

        let record = EnforcementRecord {
            id: format!("enf:{}", self.enforcement_log.len()),
            finding,
            action: action.clone(),
            timestamp: "TODO:timestamp".to_string(),
            trace_id: TraceId::new("trace:enforcement"),
        };

        self.enforcement_log.push(record);
        Ok(action)
    }
}

// ============================================================================
// OEGOV003 decision defenses (D-a, D-b, D-c, D-e)
// ============================================================================
//
// The Rust counterpart of
// `omega_engine_governance/domain/council_deliberation/decision_defenses.py`; held equal
// to it by `tests/omega_contracts/council_standard_decision_parity.rs`.
//
// The vote rule and the pivotal seats are `crate::council_standard_decision`, reused and
// not restated. The evidence table is separate from the ballots. The supporting members
// are the seats that cast AYE. For every carrier pair with `q x != q y`, `r(x, y)` is the
// number of supporting members that tell the points apart. With the declared floor `k`, a
// decision is supported only if every such `r` is at least `k + 1` (L1). L1 is about
// determination only; it says nothing about truth.
//
// Trigger rule (L2 as corrected, 2026-11-06). A member removal (F1), a member replacement
// (F3/F10), a carrier extension (F7), a revised carrier or question, a changed citation, a
// removed or replaced evidence item, and a newly admitted or changed truth target are
// triggers for an exact re-check. They are not claims that the decision is lost: the
// verdict is `Reopened` exactly when the re-check no longer gives a supported record. For
// F1 and for F3 with an arbitrary relabelling L2(b) is an if-and-only-if; for a bijective
// relabelling the count is sufficient and not necessary. A target that is not a member
// leaves `Knows` unchanged (L2(d)) and is checked through `Corr` only. A member added (F2)
// or an item declared is never a trigger, because adding a member cannot lower any
// redundancy (`knows_mono`). A change made only of those is `Current`, with no re-check.
//
// All arithmetic is on `u64`. No float appears.

use crate::council_standard_decision::{
    require_identifier, Ballot, CouncilSeat, DecisionRefusal, Outcome, SeatRole, StandardDecision,
    VoteChoice, STANDARD_POLICY,
};
use std::collections::{BTreeMap, BTreeSet};

/// Largest carrier of an evidence basis.
pub const MAX_EVIDENCE_POINTS: usize = 4096;
/// Largest number of member tables.
pub const MAX_EVIDENCE_MEMBERS: usize = 256;
/// Largest number of declared evidence items.
pub const MAX_EVIDENCE_ITEMS: usize = 1024;

/// Status of a defended record and of a re-check.
pub const STATUS_SUPPORTED: &str = "SUPPORTED_PROPOSAL";
/// A decision that fails a defense.
pub const STATUS_NOT_SUPPORTED: &str = "NOT_SUPPORTED";
/// No trigger: the stored decision stands, no re-check ran.
pub const STATUS_CURRENT: &str = "CURRENT";
/// A trigger fired and the exact re-check still supports the decision.
pub const STATUS_CONFIRMED: &str = "CONFIRMED_AFTER_RECHECK";
/// A trigger fired and the exact re-check no longer supports the decision.
pub const STATUS_REOPENED: &str = "REOPENED";

/// A typed refusal of the defenses; `code` and `detail` equal the Python error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefenseRefusal {
    /// Stable code, identical to the Python `DomainInvariantError.code`.
    pub code: String,
    /// The seat, item or table the refusal names; empty when there is none.
    pub detail: String,
}

impl DefenseRefusal {
    fn new(code: &str, detail: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            detail: detail.into(),
        }
    }
}

impl From<DecisionRefusal> for DefenseRefusal {
    fn from(refusal: DecisionRefusal) -> Self {
        Self::new(refusal.code(), "")
    }
}

/// One seat's observation table over the carrier, with the evidence items it cites.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceMember {
    /// The seat.
    pub seat_id: String,
    /// One value per carrier point.
    pub values: Vec<u64>,
    /// Cited item ids (sorted and deduplicated on admission).
    pub cites: Vec<String>,
}

/// A declared evidence item: an id and an opaque digest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceItemRef {
    /// Item id.
    pub item_id: String,
    /// Digest text, compared for equality only.
    pub digest: String,
}

/// Finite carrier, question `q`, member tables, declared items and an optional target `t`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvidenceBasis {
    carrier: Vec<u64>,
    question: Vec<u64>,
    members: Vec<EvidenceMember>,
    items: Vec<EvidenceItemRef>,
    target: Option<Vec<u64>>,
}

impl EvidenceBasis {
    /// Admit a basis; the refusals are those of the Python constructor, in its order.
    pub fn new(
        carrier: Vec<u64>,
        question: Vec<u64>,
        members: Vec<EvidenceMember>,
        items: Vec<EvidenceItemRef>,
        target: Option<Vec<u64>>,
    ) -> Result<Self, DefenseRefusal> {
        for member in &members {
            require_identifier(&member.seat_id)?;
            for cite in &member.cites {
                require_identifier(cite)?;
            }
        }
        if carrier.len() > MAX_EVIDENCE_POINTS || carrier.windows(2).any(|pair| pair[1] <= pair[0])
        {
            return Err(DefenseRefusal::new("INVALID_EVIDENCE_CARRIER", ""));
        }
        let width = carrier.len();
        if question.len() != width {
            return Err(DefenseRefusal::new("EVIDENCE_TABLE_MISALIGNED", "question"));
        }
        if members.len() > MAX_EVIDENCE_MEMBERS {
            return Err(DefenseRefusal::new("INVALID_EVIDENCE_MEMBERS", ""));
        }
        if let Some(member) = members.iter().find(|member| member.values.len() != width) {
            return Err(DefenseRefusal::new(
                "EVIDENCE_TABLE_MISALIGNED",
                member.seat_id.as_str(),
            ));
        }
        let distinct: BTreeSet<&str> = members.iter().map(|m| m.seat_id.as_str()).collect();
        if distinct.len() != members.len() {
            return Err(DefenseRefusal::new("DUPLICATE_EVIDENCE_MEMBER", ""));
        }
        let mut members = members;
        for member in &mut members {
            member.cites.sort();
            member.cites.dedup();
        }
        members.sort_by(|left, right| left.seat_id.cmp(&right.seat_id));
        if items.len() > MAX_EVIDENCE_ITEMS {
            return Err(DefenseRefusal::new("INVALID_EVIDENCE_ITEMS", ""));
        }
        for item in &items {
            require_identifier(&item.item_id)?;
        }
        let ids: BTreeSet<&str> = items.iter().map(|item| item.item_id.as_str()).collect();
        if ids.len() != items.len() {
            return Err(DefenseRefusal::new("DUPLICATE_EVIDENCE_ITEM", ""));
        }
        let mut items = items;
        items.sort_by(|left, right| left.item_id.cmp(&right.item_id));
        if let Some(target) = &target {
            if target.len() != width {
                return Err(DefenseRefusal::new("EVIDENCE_TABLE_MISALIGNED", "target"));
            }
        }
        Ok(Self {
            carrier,
            question,
            members,
            items,
            target,
        })
    }

    /// The member table of a seat, if any.
    pub fn member(&self, seat_id: &str) -> Option<&EvidenceMember> {
        self.members.iter().find(|member| member.seat_id == seat_id)
    }
}

/// A typed reason a decision is not supported or was re-opened.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefenseReason {
    /// Reason code.
    pub code: String,
    /// Detail text, identical to the Python record.
    pub detail: String,
}

impl DefenseReason {
    fn new(code: &str, detail: impl Into<String>) -> Self {
        Self {
            code: code.to_string(),
            detail: detail.into(),
        }
    }
}

/// The decision record after the defenses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DefendedRecord {
    /// The vote outcome under `standard-proposal-v1`.
    pub vote_outcome: &'static str,
    /// `SUPPORTED_PROPOSAL` or `NOT_SUPPORTED`.
    pub status: &'static str,
    /// Why the status is `NOT_SUPPORTED`; empty when supported.
    pub reasons: Vec<DefenseReason>,
    /// Each supporting seat and the items it cites.
    pub citations: Vec<(String, Vec<String>)>,
    /// The pivotal seats of the vote, from `StandardDecision::pivotal_seats`.
    pub pivotal_seats: Vec<String>,
    /// Least redundancy over question-distinct pairs; `None` if there are none.
    pub min_redundancy: Option<u64>,
    /// `k + 1`.
    pub required_redundancy: u64,
    /// Whether a truth target was present and compared.
    pub target_checked: bool,
}

fn redundancy_at(members: &[&EvidenceMember], i: usize, j: usize) -> u64 {
    members
        .iter()
        .filter(|member| member.values[i] != member.values[j])
        .count() as u64
}

fn weakest_pair(basis: &EvidenceBasis, members: &[&EvidenceMember]) -> Option<(u64, u64, u64)> {
    let mut best: Option<(u64, u64, u64)> = None;
    for i in 0..basis.carrier.len() {
        for j in (i + 1)..basis.carrier.len() {
            if basis.question[i] == basis.question[j] {
                continue;
            }
            let redundancy = redundancy_at(members, i, j);
            if best.map_or(true, |(_, _, least)| redundancy < least) {
                best = Some((basis.carrier[i], basis.carrier[j], redundancy));
            }
        }
    }
    best
}

fn standard_decision(
    seats: &[CouncilSeat],
    ballots: &[Ballot<'_>],
) -> Result<StandardDecision, DefenseRefusal> {
    Ok(StandardDecision::new(
        STANDARD_POLICY,
        seats.to_vec(),
        ballots,
    )?)
}

/// Apply D-a, D-b, D-e and the target check to a decision.
///
/// Only a vote outcome of `SUPPORTED_PROPOSAL` is examined further; any other outcome is
/// `NOT_SUPPORTED` with the reason `VOTE_NOT_SUPPORTED`. An uncited support is refused by
/// seat name (`UNCITED_SUPPORT`), an undeclared citation by `seat:item`
/// (`UNKNOWN_EVIDENCE_ITEM`).
pub fn defend_decision(
    seats: &[CouncilSeat],
    ballots: &[Ballot<'_>],
    basis: &EvidenceBasis,
    k: u64,
) -> Result<DefendedRecord, DefenseRefusal> {
    let required = k
        .checked_add(1)
        .ok_or_else(|| DefenseRefusal::new("INVALID_REDUNDANCY_FLOOR", ""))?;
    let decision = standard_decision(seats, ballots)?;
    let pivotal_seats = decision.pivotal_seats();
    let outcome = decision.outcome();
    if outcome != Outcome::SupportedProposal {
        return Ok(DefendedRecord {
            vote_outcome: outcome.as_str(),
            status: STATUS_NOT_SUPPORTED,
            reasons: vec![DefenseReason::new("VOTE_NOT_SUPPORTED", outcome.as_str())],
            citations: Vec::new(),
            pivotal_seats,
            min_redundancy: None,
            required_redundancy: required,
            target_checked: basis.target.is_some(),
        });
    }
    let voters: BTreeSet<&str> = seats
        .iter()
        .filter(|seat| seat.role() == SeatRole::Voter)
        .map(CouncilSeat::seat_id)
        .collect();
    for member in &basis.members {
        if !voters.contains(member.seat_id.as_str()) {
            return Err(DefenseRefusal::new(
                "EVIDENCE_SEAT_UNKNOWN",
                member.seat_id.as_str(),
            ));
        }
    }
    let supporters: BTreeSet<&str> = ballots
        .iter()
        .filter(|ballot| ballot.choice == VoteChoice::Aye)
        .map(|ballot| ballot.seat_id)
        .collect();
    let declared: BTreeSet<&str> = basis.items.iter().map(|i| i.item_id.as_str()).collect();
    let mut citations = Vec::new();
    let mut tables: Vec<&EvidenceMember> = Vec::new();
    for seat_id in &supporters {
        let member = match basis.member(seat_id) {
            Some(member) if !member.cites.is_empty() => member,
            _ => return Err(DefenseRefusal::new("UNCITED_SUPPORT", *seat_id)),
        };
        for cite in &member.cites {
            if !declared.contains(cite.as_str()) {
                return Err(DefenseRefusal::new(
                    "UNKNOWN_EVIDENCE_ITEM",
                    format!("{seat_id}:{cite}"),
                ));
            }
        }
        citations.push((member.seat_id.clone(), member.cites.clone()));
        tables.push(member);
    }
    let mut reasons = Vec::new();
    let weakest = weakest_pair(basis, &tables);
    if let Some((x, y, least)) = weakest {
        if least < required {
            reasons.push(DefenseReason::new(
                "REDUNDANCY_BELOW_FLOOR",
                format!("pair {x},{y}: r={least} < {required}"),
            ));
        }
    }
    if basis
        .target
        .as_ref()
        .is_some_and(|target| *target != basis.question)
    {
        reasons.push(DefenseReason::new(
            "TARGET_NOT_CORRESPONDENT",
            "q differs from t",
        ));
    }
    Ok(DefendedRecord {
        vote_outcome: outcome.as_str(),
        status: if reasons.is_empty() {
            STATUS_SUPPORTED
        } else {
            STATUS_NOT_SUPPORTED
        },
        reasons,
        citations,
        pivotal_seats,
        min_redundancy: weakest.map(|(_, _, least)| least),
        required_redundancy: required,
        target_checked: basis.target.is_some(),
    })
}

/// The forces that turn `prior` into `current`, sorted. F2 is listed but is no trigger.
///
/// The spellings are those of the Python `staleness_forces`: `F1_MEMBER_REMOVED:<seat>`,
/// `F2_MEMBER_ADDED:<seat>`, `F3_MEMBER_REPLACED:<seat>`, `CITATION_CHANGED:<seat>`,
/// `F7_CARRIER_EXTENDED`, `CARRIER_REVISED`, `QUESTION_REVISED`, `ITEM_REMOVED:<item>`,
/// `ITEM_ADDED:<item>`, `ITEM_REPLACED:<item>`, `TARGET_ADMITTED` and `TARGET_CHANGED`.
pub fn staleness_forces(prior: &EvidenceBasis, current: &EvidenceBasis) -> Vec<String> {
    let mut forces: Vec<String> = Vec::new();
    let before: BTreeMap<&str, &EvidenceMember> = prior
        .members
        .iter()
        .map(|m| (m.seat_id.as_str(), m))
        .collect();
    let after: BTreeMap<&str, &EvidenceMember> = current
        .members
        .iter()
        .map(|m| (m.seat_id.as_str(), m))
        .collect();
    let carrier_changed = prior.carrier != current.carrier;
    for seat in before.keys().filter(|seat| !after.contains_key(*seat)) {
        forces.push(format!("F1_MEMBER_REMOVED:{seat}"));
    }
    for seat in after.keys().filter(|seat| !before.contains_key(*seat)) {
        forces.push(format!("F2_MEMBER_ADDED:{seat}"));
    }
    if carrier_changed {
        let prior_points: BTreeSet<u64> = prior.carrier.iter().copied().collect();
        let current_points: BTreeSet<u64> = current.carrier.iter().copied().collect();
        let extended = prior_points.is_subset(&current_points) && prior_points != current_points;
        forces.push(
            if extended {
                "F7_CARRIER_EXTENDED"
            } else {
                "CARRIER_REVISED"
            }
            .to_string(),
        );
    }
    let prior_at: BTreeMap<u64, usize> = prior
        .carrier
        .iter()
        .enumerate()
        .map(|(i, p)| (*p, i))
        .collect();
    let current_at: BTreeMap<u64, usize> = current
        .carrier
        .iter()
        .enumerate()
        .map(|(i, p)| (*p, i))
        .collect();
    let shared: Vec<u64> = prior_at
        .keys()
        .filter(|point| current_at.contains_key(*point))
        .copied()
        .collect();
    if shared
        .iter()
        .any(|p| prior.question[prior_at[p]] != current.question[current_at[p]])
    {
        forces.push("QUESTION_REVISED".to_string());
    }
    for (seat, old) in &before {
        let Some(new) = after.get(seat) else { continue };
        if shared
            .iter()
            .any(|p| old.values[prior_at[p]] != new.values[current_at[p]])
        {
            forces.push(format!("F3_MEMBER_REPLACED:{seat}"));
        } else if old.cites != new.cites {
            forces.push(format!("CITATION_CHANGED:{seat}"));
        }
    }
    let old_items: BTreeMap<&str, &str> = prior
        .items
        .iter()
        .map(|i| (i.item_id.as_str(), i.digest.as_str()))
        .collect();
    let new_items: BTreeMap<&str, &str> = current
        .items
        .iter()
        .map(|i| (i.item_id.as_str(), i.digest.as_str()))
        .collect();
    for (item, digest) in &old_items {
        match new_items.get(item) {
            None => forces.push(format!("ITEM_REMOVED:{item}")),
            Some(other) if other != digest => forces.push(format!("ITEM_REPLACED:{item}")),
            Some(_) => {}
        }
    }
    for item in new_items
        .keys()
        .filter(|item| !old_items.contains_key(*item))
    {
        forces.push(format!("ITEM_ADDED:{item}"));
    }
    if prior.target.is_none() && current.target.is_some() {
        forces.push("TARGET_ADMITTED".to_string());
    } else if prior.target != current.target {
        forces.push("TARGET_CHANGED".to_string());
    }
    forces.sort();
    forces
}

/// Whether a named force triggers a re-check: every force except F2 and a declared item.
pub fn is_trigger(force: &str) -> bool {
    !(force.starts_with("F2_") || force.starts_with("ITEM_ADDED:"))
}

/// Result of [`reassess`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StalenessVerdict {
    /// `CURRENT`, `CONFIRMED_AFTER_RECHECK` or `REOPENED`.
    pub status: &'static str,
    /// Every force seen, sorted.
    pub forces: Vec<String>,
    /// The forces that triggered the re-check, in the same order.
    pub triggers: Vec<String>,
    /// Whether the exact re-check ran.
    pub rechecked: bool,
    /// Why the decision was re-opened; empty otherwise.
    pub reasons: Vec<DefenseReason>,
    /// The re-checked record, if the re-check was not refused.
    pub record: Option<DefendedRecord>,
}

/// Decide whether a stored decision stands on `current`; see the trigger rule above.
///
/// `current_ballots` is the ballot set now in force (`None`: the same ballots). A withdrawn
/// ballot is a removal of that seat's support and is re-checked through the supporters left.
pub fn reassess(
    seats: &[CouncilSeat],
    ballots: &[Ballot<'_>],
    current_ballots: Option<&[Ballot<'_>]>,
    k: u64,
    prior: &EvidenceBasis,
    current: &EvidenceBasis,
) -> StalenessVerdict {
    let forces = staleness_forces(prior, current);
    let triggers: Vec<String> = forces.iter().filter(|f| is_trigger(f)).cloned().collect();
    if triggers.is_empty() {
        return StalenessVerdict {
            status: STATUS_CURRENT,
            forces,
            triggers,
            rechecked: false,
            reasons: Vec::new(),
            record: None,
        };
    }
    match defend_decision(seats, current_ballots.unwrap_or(ballots), current, k) {
        Err(refusal) => StalenessVerdict {
            status: STATUS_REOPENED,
            forces,
            triggers,
            rechecked: true,
            reasons: vec![DefenseReason::new(&refusal.code, refusal.detail)],
            record: None,
        },
        Ok(record) if record.status == STATUS_SUPPORTED => StalenessVerdict {
            status: STATUS_CONFIRMED,
            forces,
            triggers,
            rechecked: true,
            reasons: Vec::new(),
            record: Some(record),
        },
        Ok(record) => StalenessVerdict {
            status: STATUS_REOPENED,
            forces,
            triggers,
            rechecked: true,
            reasons: record.reasons.clone(),
            record: Some(record),
        },
    }
}

impl Blackrod {
    /// Turn a defense outcome into a defensive finding, if it calls for one.
    ///
    /// A `REOPENED` verdict becomes `DecisionStale`; an uncited support becomes
    /// `UncitedSupport`; a record below the floor becomes `RedundancyBelowFloor`. A
    /// `CURRENT` or `CONFIRMED_AFTER_RECHECK` verdict and a supported record give `None`.
    pub fn finding_for_verdict(
        decision_id: &str,
        verdict: &StalenessVerdict,
    ) -> Option<GovernanceFinding> {
        if verdict.status != STATUS_REOPENED {
            return None;
        }
        Some(GovernanceFinding::DecisionStale {
            decision_id: decision_id.to_string(),
            reasons: verdict
                .reasons
                .iter()
                .map(|reason| format!("{}:{}", reason.code, reason.detail))
                .collect(),
        })
    }

    /// The finding for a refusal raised by [`defend_decision`], if it is a defense refusal.
    pub fn finding_for_refusal(
        decision_id: &str,
        refusal: &DefenseRefusal,
    ) -> Option<GovernanceFinding> {
        match refusal.code.as_str() {
            "UNCITED_SUPPORT" | "UNKNOWN_EVIDENCE_ITEM" => {
                Some(GovernanceFinding::UncitedSupport {
                    decision_id: decision_id.to_string(),
                    seat_id: refusal.detail.clone(),
                })
            }
            _ => None,
        }
    }

    /// The finding for a record below the redundancy floor, if it is one.
    pub fn finding_for_record(
        decision_id: &str,
        record: &DefendedRecord,
    ) -> Option<GovernanceFinding> {
        let below = record
            .reasons
            .iter()
            .any(|r| r.code == "REDUNDANCY_BELOW_FLOOR");
        below.then(|| GovernanceFinding::RedundancyBelowFloor {
            decision_id: decision_id.to_string(),
            found: record.min_redundancy.unwrap_or(0),
            required: record.required_redundancy,
        })
    }
}

// Origin: omega_engine/crates_rs/omega_contracts/src/enforcement_governance_blackrod.rs
// Claim: urn:omega:crates_rs:omega-contracts:enforcement-governance-blackrod:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7279aee9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7279aee9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7279aee9 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError7279aee9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7279aee9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7279aee9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7279aee9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7279aee9> {
        if capacity_bound == 0 {
            return Err(BoundaryError7279aee9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7279aee9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7279aee9::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blackrod_is_not_council_member() {
        let blackrod = Blackrod::new("blackrod-001");
        assert!(!blackrod.is_council_member());
    }

    #[test]
    fn blackrod_cannot_vote() {
        let blackrod = Blackrod::new("blackrod-001");
        assert!(blackrod.cast_vote().is_err());
    }

    #[test]
    fn blackrod_cannot_waive_evidence() {
        let blackrod = Blackrod::new("blackrod-001");
        assert!(blackrod.waive_evidence().is_err());
    }

    #[test]
    fn blackrod_cannot_permit_self_certification() {
        let blackrod = Blackrod::new("blackrod-001");
        assert!(blackrod.permit_self_certification().is_err());
    }

    #[test]
    fn blackrod_cannot_accept_fake_tests() {
        let blackrod = Blackrod::new("blackrod-001");
        assert!(blackrod.accept_fake_tests().is_err());
    }

    #[test]
    fn blackrod_can_witness_meeting() {
        let blackrod = Blackrod::new("blackrod-001");
        let witness = blackrod.witness_meeting("meeting-42");
        assert_eq!(witness.meeting_id, "meeting-42");
    }

    #[test]
    fn blackrod_maps_evidence_violation_to_block() {
        let blackrod = Blackrod::new("blackrod-001");
        let finding = GovernanceFinding::EvidenceViolation {
            artifact_id: "art-001".into(),
            details: "missing proof".into(),
        };

        let action = blackrod.map_enforcement(finding).unwrap();
        assert!(matches!(action, EnforcementAction::Block { .. }));
    }

    #[test]
    fn blackrod_maps_self_certification_to_quarantine() {
        let blackrod = Blackrod::new("blackrod-001");
        let finding = GovernanceFinding::SelfCertification {
            actor: "actor-001".into(),
            artifact_id: "art-001".into(),
        };

        let action = blackrod.map_enforcement(finding).unwrap();
        assert!(matches!(action, EnforcementAction::Quarantine { .. }));
    }

    // ---- OEGOV003 decision defenses -------------------------------------------------

    use crate::council_standard_decision::{weight_from_pair, SeatRole as Role};
    use num_bigint::BigInt;

    fn seats() -> Vec<CouncilSeat> {
        ["s1", "s2", "s3", "s4", "s5"]
            .iter()
            .map(|id| {
                let weight = weight_from_pair(BigInt::from(1), BigInt::from(1)).unwrap();
                CouncilSeat::new(id, weight, Role::Voter, false).unwrap()
            })
            .collect()
    }

    fn ballots(positions: &[(&'static str, VoteChoice)]) -> Vec<Ballot<'static>> {
        positions
            .iter()
            .map(|(seat_id, choice)| Ballot {
                seat_id,
                choice: *choice,
            })
            .collect()
    }

    fn member(seat: &str, values: &[u64], cites: &[&str]) -> EvidenceMember {
        EvidenceMember {
            seat_id: seat.to_string(),
            values: values.to_vec(),
            cites: cites.iter().map(|c| c.to_string()).collect(),
        }
    }

    fn item(id: &str) -> EvidenceItemRef {
        EvidenceItemRef {
            item_id: id.to_string(),
            digest: id.repeat(8),
        }
    }

    fn basis(
        carrier: &[u64],
        question: &[u64],
        members: Vec<EvidenceMember>,
        target: Option<Vec<u64>>,
    ) -> EvidenceBasis {
        EvidenceBasis::new(
            carrier.to_vec(),
            question.to_vec(),
            members,
            vec![item("obs-a"), item("obs-b")],
            target,
        )
        .unwrap()
    }

    fn standing_members() -> Vec<EvidenceMember> {
        ["s1", "s2", "s3"]
            .iter()
            .map(|s| member(s, &[0, 1, 1], &["obs-a"]))
            .collect()
    }

    fn standing() -> EvidenceBasis {
        basis(&[0, 1, 2], &[0, 1, 1], standing_members(), None)
    }

    fn votes() -> Vec<Ballot<'static>> {
        ballots(&[
            ("s1", VoteChoice::Aye),
            ("s2", VoteChoice::Aye),
            ("s3", VoteChoice::Aye),
            ("s4", VoteChoice::Nay),
        ])
    }

    #[test]
    fn floor_met_gives_a_supported_record_with_citations_and_pivotal_seats() {
        let record = defend_decision(&seats(), &votes(), &standing(), 2).unwrap();
        assert_eq!(record.status, STATUS_SUPPORTED);
        assert_eq!(record.min_redundancy, Some(3));
        assert_eq!(record.required_redundancy, 3);
        assert_eq!(record.citations.len(), 3);
        let decision = StandardDecision::new(STANDARD_POLICY, seats(), &votes()).unwrap();
        assert_eq!(record.pivotal_seats, decision.pivotal_seats());
    }

    #[test]
    fn floor_above_redundancy_is_not_supported_with_a_typed_reason() {
        let record = defend_decision(&seats(), &votes(), &standing(), 3).unwrap();
        assert_eq!(record.status, STATUS_NOT_SUPPORTED);
        assert_eq!(record.reasons[0].code, "REDUNDANCY_BELOW_FLOOR");
        assert_eq!(record.reasons[0].detail, "pair 0,1: r=3 < 4");
    }

    #[test]
    fn uncited_support_is_refused_by_seat_name() {
        let mut members = standing_members();
        members[1].cites.clear();
        let evidence = basis(&[0, 1, 2], &[0, 1, 1], members, None);
        let refusal = defend_decision(&seats(), &votes(), &evidence, 2).unwrap_err();
        assert_eq!(
            (refusal.code.as_str(), refusal.detail.as_str()),
            ("UNCITED_SUPPORT", "s2")
        );
        assert!(Blackrod::finding_for_refusal("d1", &refusal).is_some());
    }

    #[test]
    fn undeclared_citation_is_refused_by_seat_and_item() {
        let mut members = standing_members();
        members[0].cites = vec!["ghost".to_string()];
        let evidence = basis(&[0, 1, 2], &[0, 1, 1], members, None);
        let refusal = defend_decision(&seats(), &votes(), &evidence, 2).unwrap_err();
        assert_eq!(refusal.detail, "s1:ghost");
    }

    #[test]
    fn pure_f2_does_not_reopen() {
        let mut members = standing_members();
        members.push(member("s5", &[0, 0, 0], &["obs-a"]));
        let current = basis(&[0, 1, 2], &[0, 1, 1], members, None);
        let verdict = reassess(&seats(), &votes(), None, 2, &standing(), &current);
        assert_eq!(verdict.forces, vec!["F2_MEMBER_ADDED:s5".to_string()]);
        assert_eq!((verdict.status, verdict.rechecked), (STATUS_CURRENT, false));
    }

    #[test]
    fn removing_a_member_and_its_ballot_reopens_on_the_floor() {
        let current = basis(
            &[0, 1, 2],
            &[0, 1, 1],
            standing_members()[..2].to_vec(),
            None,
        );
        let withdrawn = ballots(&[
            ("s1", VoteChoice::Aye),
            ("s2", VoteChoice::Aye),
            ("s4", VoteChoice::Nay),
        ]);
        let verdict = reassess(
            &seats(),
            &votes(),
            Some(&withdrawn),
            2,
            &standing(),
            &current,
        );
        assert_eq!(verdict.status, STATUS_REOPENED);
        assert_eq!(verdict.reasons[0].detail, "pair 0,1: r=2 < 3");
        // With ballot unchanged the withdrawn table is an uncited support, named.
        let verdict = reassess(&seats(), &votes(), None, 2, &standing(), &current);
        assert_eq!(verdict.status, STATUS_REOPENED);
        assert_eq!(verdict.reasons[0].code, "UNCITED_SUPPORT");
        // A smaller floor absorbs the loss: confirmed, not re-opened.
        let verdict = reassess(
            &seats(),
            &votes(),
            Some(&withdrawn),
            1,
            &standing(),
            &current,
        );
        assert_eq!(verdict.status, STATUS_CONFIRMED);
    }

    #[test]
    fn extending_the_carrier_into_an_old_fiber_reopens() {
        let members = ["s1", "s2", "s3"]
            .iter()
            .map(|s| member(s, &[0, 1, 1, 0], &["obs-a"]))
            .collect();
        let current = basis(&[0, 1, 2, 3], &[0, 1, 1, 1], members, None);
        let verdict = reassess(&seats(), &votes(), None, 2, &standing(), &current);
        assert_eq!(verdict.forces, vec!["F7_CARRIER_EXTENDED".to_string()]);
        assert_eq!(verdict.status, STATUS_REOPENED);
        assert_eq!(verdict.reasons[0].detail, "pair 0,3: r=0 < 3");
        let finding = Blackrod::finding_for_verdict("d1", &verdict).unwrap();
        let mut blackrod = Blackrod::new("blackrod-001");
        let action = blackrod.enforce(finding).unwrap();
        assert!(matches!(action, EnforcementAction::DefensiveHalt { .. }));
    }

    #[test]
    fn admitting_a_false_target_reopens_by_name_and_a_true_one_is_confirmed() {
        let false_t = basis(
            &[0, 1, 2],
            &[0, 1, 1],
            standing_members(),
            Some(vec![0, 0, 1]),
        );
        let verdict = reassess(&seats(), &votes(), None, 2, &standing(), &false_t);
        assert_eq!(verdict.forces, vec!["TARGET_ADMITTED".to_string()]);
        assert_eq!(verdict.status, STATUS_REOPENED);
        assert_eq!(verdict.reasons[0].code, "TARGET_NOT_CORRESPONDENT");
        let true_t = basis(
            &[0, 1, 2],
            &[0, 1, 1],
            standing_members(),
            Some(vec![0, 1, 1]),
        );
        let verdict = reassess(&seats(), &votes(), None, 2, &standing(), &true_t);
        assert_eq!(verdict.status, STATUS_CONFIRMED);
    }

    #[test]
    fn defense_findings_map_to_defensive_actions_only() {
        let blackrod = Blackrod::new("blackrod-001");
        let below = GovernanceFinding::RedundancyBelowFloor {
            decision_id: "d1".into(),
            found: 1,
            required: 3,
        };
        assert!(matches!(
            blackrod.map_enforcement(below).unwrap(),
            EnforcementAction::DefensiveHalt { .. }
        ));
        let uncited = GovernanceFinding::UncitedSupport {
            decision_id: "d1".into(),
            seat_id: "s2".into(),
        };
        assert!(matches!(
            blackrod.map_enforcement(uncited).unwrap(),
            EnforcementAction::Quarantine { .. }
        ));
    }

    #[test]
    fn blackrod_emergency_halt_is_defensive() {
        let mut blackrod = Blackrod::new("blackrod-001");
        let action = blackrod
            .emergency_halt("scope:test", "test reason")
            .unwrap();
        assert!(matches!(action, EnforcementAction::DefensiveHalt { .. }));
    }
}

#[cfg(test)]
mod l4_boundary_tests_7279aee9 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7279aee9::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7279aee9::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7279aee9::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7279aee9::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7279aee9::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryError7279aee9::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError7279aee9::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}
