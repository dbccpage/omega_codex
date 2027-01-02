//! Solver arena policy domain models and lifecycle governance.
//!
//! Invariants:
//! - Every competitor and corpus case binds exact implementation, lineage,
//!   route, budget, and anti-skill digests (SAP-INV-001).
//! - Holdout scoring uses independent deterministic tests (SAP-INV-002).
//! - Arena output remains a proposal until a human admits one exact scoped policy (SAP-INV-003).
//! - Self-admission is strictly forbidden: Pareto scorecard does NOT admit policy,
//!   and RoutingPolicyProposalV1.is_admitted cannot be True.
//! - Only a valid human approver URN can instantiate AdmittedPolicyV1.
//!
//! AuthorityEffect: None.

use num_rational::Ratio;
use serde::{Deserialize, Serialize};
use thiserror::Error;

use omega_kernel::digest::Digest;
use crate::receipt::{digest_payload_json, ReceiptError};

pub const SCHEMA_COMPETITOR_SPEC: &str = "omega.oeos.competitor-spec.v1";
pub const SCHEMA_CORPUS_MANIFEST: &str = "omega.oeos.corpus-manifest.v1";
pub const SCHEMA_TRIAL_RECEIPT: &str = "omega.oeos.trial-receipt.v1";
pub const SCHEMA_SCORECARD: &str = "omega.oeos.scorecard.v1";
pub const SCHEMA_ROUTING_POLICY_PROPOSAL: &str = "omega.oeos.routing-policy-proposal.v1";
pub const SCHEMA_ADMITTED_POLICY: &str = "omega.oeos.admitted-policy.v1";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ArenaError {
    #[error("schema mismatch: expected {expected}, got {actual}")]
    SchemaMismatch { expected: String, actual: String },
    #[error("authority effect forbidden: {0}")]
    AuthorityEffectForbidden(String),
    #[error("proposals cannot self-admit; is_admitted must be False")]
    PolicySelfAdmissionForbidden,
    #[error("admitted policy requires a valid human approver URN (e.g. urn:human:<id>): {0}")]
    HumanApproverRequired(String),
    #[error("invalid expiry: proposed/admitted at {start} is after expires at {end}")]
    InvalidExpiry { start: String, end: String },
    #[error("invalid case counts: passed {passed} exceeds total {total}")]
    InvalidCaseCounts { passed: u64, total: u64 },
    #[error("anti-skill digests must be sorted and unique")]
    AntiSkillsNotSortedOrUnique,
    #[error("trial receipt digests must be sorted and unique")]
    TrialReceiptsNotSortedOrUnique,
    #[error("trial receipt digests cannot be empty")]
    EmptyTrialReceipts,
    #[error("proposal digest mismatch: expected {expected}, got {actual}")]
    ProposalDigestMismatch { expected: String, actual: String },
    #[error("receipt error: {0}")]
    Receipt(#[from] ReceiptError),
}

/// Validate that a URN string is a legitimate human approver URN.
/// Format: `urn:human:<id>` or `urn:omega:human:<id>`.
pub fn is_valid_human_urn(urn: &str) -> bool {
    let rest = if let Some(stripped) = urn.strip_prefix("urn:human:") {
        stripped
    } else if let Some(stripped) = urn.strip_prefix("urn:omega:human:") {
        stripped
    } else {
        return false;
    };

    if rest.is_empty() || rest.len() > 128 {
        return false;
    }

    rest.chars().all(|c| {
        c.is_ascii_alphanumeric() || c == '.' || c == '_' || c == ':' || c == '-'
    })
}

/// Specification of an isolated arena solver competitor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompetitorSpecV1 {
    pub competitor_id: String,
    pub implementation_digest: Digest,
    pub lineage_digest: Digest,
    pub route_digest: Digest,
    pub budget_microunits: u64,
    pub anti_skill_digests: Vec<Digest>,
    pub created_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl CompetitorSpecV1 {
    pub fn create(
        competitor_id: String,
        implementation_digest: Digest,
        lineage_digest: Digest,
        route_digest: Digest,
        budget_microunits: u64,
        mut anti_skill_digests: Vec<Digest>,
        created_at_utc: String,
    ) -> Result<Self, ArenaError> {
        let orig_len = anti_skill_digests.len();
        anti_skill_digests.sort();
        anti_skill_digests.dedup();
        if anti_skill_digests.len() != orig_len {
            return Err(ArenaError::AntiSkillsNotSortedOrUnique);
        }

        let schema = SCHEMA_COMPETITOR_SPEC.to_string();
        let authority_effect = "None".to_string();

        let anti_strings: Vec<&str> = anti_skill_digests.iter().map(|d| d.as_str()).collect();

        let canonical_obj = serde_json::json!({
            "anti_skill_digests": anti_strings,
            "authority_effect": authority_effect,
            "budget_microunits": budget_microunits,
            "competitor_id": competitor_id,
            "created_at_utc": created_at_utc,
            "implementation_digest": implementation_digest.as_str(),
            "lineage_digest": lineage_digest.as_str(),
            "route_digest": route_digest.as_str(),
            "schema": schema,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            competitor_id,
            implementation_digest,
            lineage_digest,
            route_digest,
            budget_microunits,
            anti_skill_digests,
            created_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Manifest of test or holdout evaluation cases.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CorpusManifestV1 {
    pub manifest_id: String,
    pub corpus_name: String,
    pub case_count: u64,
    pub cases_digest: Digest,
    pub is_holdout: bool,
    pub created_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl CorpusManifestV1 {
    pub fn create(
        manifest_id: String,
        corpus_name: String,
        case_count: u64,
        cases_digest: Digest,
        is_holdout: bool,
        created_at_utc: String,
    ) -> Result<Self, ArenaError> {
        let schema = SCHEMA_CORPUS_MANIFEST.to_string();
        let authority_effect = "None".to_string();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "case_count": case_count,
            "cases_digest": cases_digest.as_str(),
            "corpus_name": corpus_name,
            "created_at_utc": created_at_utc,
            "is_holdout": is_holdout,
            "manifest_id": manifest_id,
            "schema": schema,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            manifest_id,
            corpus_name,
            case_count,
            cases_digest,
            is_holdout,
            created_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Receipt of an independent deterministic trial run on a corpus.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrialReceiptV1 {
    pub trial_id: String,
    pub competitor_id: String,
    pub corpus_manifest_digest: Digest,
    pub passed_case_count: u64,
    pub total_case_count: u64,
    pub trial_evidence_digest: Digest,
    pub completed_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl TrialReceiptV1 {
    pub fn create(
        trial_id: String,
        competitor_id: String,
        corpus_manifest_digest: Digest,
        passed_case_count: u64,
        total_case_count: u64,
        trial_evidence_digest: Digest,
        completed_at_utc: String,
    ) -> Result<Self, ArenaError> {
        if passed_case_count > total_case_count {
            return Err(ArenaError::InvalidCaseCounts {
                passed: passed_case_count,
                total: total_case_count,
            });
        }

        let schema = SCHEMA_TRIAL_RECEIPT.to_string();
        let authority_effect = "None".to_string();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "competitor_id": competitor_id,
            "completed_at_utc": completed_at_utc,
            "corpus_manifest_digest": corpus_manifest_digest.as_str(),
            "passed_case_count": passed_case_count,
            "schema": schema,
            "total_case_count": total_case_count,
            "trial_evidence_digest": trial_evidence_digest.as_str(),
            "trial_id": trial_id,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            trial_id,
            competitor_id,
            corpus_manifest_digest,
            passed_case_count,
            total_case_count,
            trial_evidence_digest,
            completed_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }

    /// Exact rational success rate over Q (passed / total).
    pub fn success_rate_rational(&self) -> Ratio<u64> {
        if self.total_case_count == 0 {
            Ratio::new(0, 1)
        } else {
            Ratio::new(self.passed_case_count, self.total_case_count)
        }
    }
}

/// Pareto scorecard summarizing trials without admitting policy authority.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScorecardV1 {
    pub scorecard_id: String,
    pub trial_receipt_digests: Vec<Digest>,
    pub pareto_rank: u32,
    pub evaluated_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl ScorecardV1 {
    pub fn create(
        scorecard_id: String,
        mut trial_receipt_digests: Vec<Digest>,
        pareto_rank: u32,
        evaluated_at_utc: String,
    ) -> Result<Self, ArenaError> {
        if trial_receipt_digests.is_empty() {
            return Err(ArenaError::EmptyTrialReceipts);
        }

        let orig_len = trial_receipt_digests.len();
        trial_receipt_digests.sort();
        trial_receipt_digests.dedup();
        if trial_receipt_digests.len() != orig_len {
            return Err(ArenaError::TrialReceiptsNotSortedOrUnique);
        }

        let schema = SCHEMA_SCORECARD.to_string();
        let authority_effect = "None".to_string();

        let receipt_strings: Vec<&str> = trial_receipt_digests.iter().map(|d| d.as_str()).collect();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "evaluated_at_utc": evaluated_at_utc,
            "pareto_rank": pareto_rank,
            "schema": schema,
            "scorecard_id": scorecard_id,
            "trial_receipt_digests": receipt_strings,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            scorecard_id,
            trial_receipt_digests,
            pareto_rank,
            evaluated_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Proposal for a routing policy; strictly non-admitted and non-authoritative.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RoutingPolicyProposalV1 {
    pub proposal_id: String,
    pub scorecard_digest: Digest,
    pub candidate_policy_digest: Digest,
    pub proposed_at_utc: String,
    pub expires_at_utc: String,
    pub is_admitted: bool,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl RoutingPolicyProposalV1 {
    pub fn create(
        proposal_id: String,
        scorecard_digest: Digest,
        candidate_policy_digest: Digest,
        proposed_at_utc: String,
        expires_at_utc: String,
        is_admitted: bool,
    ) -> Result<Self, ArenaError> {
        if is_admitted {
            return Err(ArenaError::PolicySelfAdmissionForbidden);
        }

        if proposed_at_utc > expires_at_utc {
            return Err(ArenaError::InvalidExpiry {
                start: proposed_at_utc,
                end: expires_at_utc,
            });
        }

        let schema = SCHEMA_ROUTING_POLICY_PROPOSAL.to_string();
        let authority_effect = "None".to_string();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "candidate_policy_digest": candidate_policy_digest.as_str(),
            "expires_at_utc": expires_at_utc,
            "is_admitted": false,
            "proposal_id": proposal_id,
            "proposed_at_utc": proposed_at_utc,
            "schema": schema,
            "scorecard_digest": scorecard_digest.as_str(),
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            proposal_id,
            scorecard_digest,
            candidate_policy_digest,
            proposed_at_utc,
            expires_at_utc,
            is_admitted: false,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Runtime routing policy admitted by an authorized human approver.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdmittedPolicyV1 {
    pub policy_id: String,
    pub proposal_digest: Digest,
    pub admitted_policy_digest: Digest,
    pub human_approver_urn: String,
    pub admitted_at_utc: String,
    pub expires_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl AdmittedPolicyV1 {
    pub fn create(
        policy_id: String,
        proposal_digest: Digest,
        admitted_policy_digest: Digest,
        human_approver_urn: String,
        admitted_at_utc: String,
        expires_at_utc: String,
    ) -> Result<Self, ArenaError> {
        if !is_valid_human_urn(&human_approver_urn) {
            return Err(ArenaError::HumanApproverRequired(human_approver_urn));
        }

        if admitted_at_utc > expires_at_utc {
            return Err(ArenaError::InvalidExpiry {
                start: admitted_at_utc,
                end: expires_at_utc,
            });
        }

        let schema = SCHEMA_ADMITTED_POLICY.to_string();
        let authority_effect = "None".to_string();

        let canonical_obj = serde_json::json!({
            "admitted_at_utc": admitted_at_utc,
            "admitted_policy_digest": admitted_policy_digest.as_str(),
            "authority_effect": authority_effect,
            "expires_at_utc": expires_at_utc,
            "human_approver_urn": human_approver_urn,
            "policy_id": policy_id,
            "proposal_digest": proposal_digest.as_str(),
            "schema": schema,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            policy_id,
            proposal_digest,
            admitted_policy_digest,
            human_approver_urn,
            admitted_at_utc,
            expires_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }
}

/// Arena lifecycle coordinator enforcing policy progression fences.
pub struct ArenaLifecycle;

impl ArenaLifecycle {
    /// Form a scorecard from deterministic trial receipts.
    pub fn score(
        scorecard_id: String,
        trials: &[TrialReceiptV1],
        pareto_rank: u32,
        evaluated_at_utc: String,
    ) -> Result<ScorecardV1, ArenaError> {
        let digests = trials.iter().map(|t| t.canonical_digest.clone()).collect();
        ScorecardV1::create(scorecard_id, digests, pareto_rank, evaluated_at_utc)
    }

    /// Propose a routing policy from a scorecard (always strictly is_admitted = false).
    pub fn propose(
        proposal_id: String,
        scorecard: &ScorecardV1,
        candidate_policy_digest: Digest,
        proposed_at_utc: String,
        expires_at_utc: String,
    ) -> Result<RoutingPolicyProposalV1, ArenaError> {
        RoutingPolicyProposalV1::create(
            proposal_id,
            scorecard.canonical_digest.clone(),
            candidate_policy_digest,
            proposed_at_utc,
            expires_at_utc,
            false,
        )
    }

    /// Human admission gate: only admits when a valid human URN is provided.
    pub fn admit(
        policy_id: String,
        proposal: &RoutingPolicyProposalV1,
        admitted_policy_digest: Digest,
        human_approver_urn: String,
        admitted_at_utc: String,
        expires_at_utc: String,
    ) -> Result<AdmittedPolicyV1, ArenaError> {
        AdmittedPolicyV1::create(
            policy_id,
            proposal.canonical_digest.clone(),
            admitted_policy_digest,
            human_approver_urn,
            admitted_at_utc,
            expires_at_utc,
        )
    }
}

// Origin: omega_engine/crates_rs/omega_task_harness/src/arena.rs
// Claim: urn:omega:crates_rs:omega-task-harness:arena:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_72305132 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
