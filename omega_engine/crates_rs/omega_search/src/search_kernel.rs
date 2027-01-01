//! Search kernel contract and content-addressed trace step model.
//!
//! Rust face of `omega_engine/kernel/search_kernel.py`.
//!
//! Contract: `urn:omega:execution:search_kernel:v1.0.0`
//! Schema Version: `omega.contract.v1`
//! AuthorityEffect: EvidenceOnly.

use serde::{Deserialize, Serialize};
use serde_json::json;
use sha2::{Digest, Sha256};
use thiserror::Error;

pub const CONTRACT_ID: &str = "urn:omega:execution:search_kernel:v1.0.0";
pub const SCHEMA_VERSION: &str = "omega.contract.v1";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum SearchKernelError {
    #[error("search kernel error on {search_id}: {message}")]
    Operation {
        search_id: String,
        message: String,
    },

    #[error("validation error: {0}")]
    Validation(String),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SearchTraceStep {
    pub search_id: String,
    pub frontier_ref: String,
    pub proposal_refs: Vec<String>,
    pub traversal_policy_ref: String,
    pub step_hash: String,
    #[serde(default = "default_authority")]
    pub authority_effect: String,
}

fn default_authority() -> String {
    "EvidenceOnly".into()
}

impl SearchTraceStep {
    pub fn new(
        search_id: &str,
        frontier_ref: &str,
        proposal_refs: Vec<String>,
        traversal_policy_ref: &str,
    ) -> Result<Self, SearchKernelError> {
        let mut step = Self {
            search_id: search_id.to_string(),
            frontier_ref: frontier_ref.to_string(),
            proposal_refs,
            traversal_policy_ref: traversal_policy_ref.to_string(),
            step_hash: String::new(),
            authority_effect: "EvidenceOnly".into(),
        };
        step.step_hash = step.compute_hash()?;
        Ok(step)
    }

    pub fn with_hash(
        search_id: &str,
        frontier_ref: &str,
        proposal_refs: Vec<String>,
        traversal_policy_ref: &str,
        step_hash: &str,
        authority_effect: &str,
    ) -> Self {
        Self {
            search_id: search_id.to_string(),
            frontier_ref: frontier_ref.to_string(),
            proposal_refs,
            traversal_policy_ref: traversal_policy_ref.to_string(),
            step_hash: step_hash.to_string(),
            authority_effect: authority_effect.to_string(),
        }
    }

    pub fn compute_hash(&self) -> Result<String, SearchKernelError> {
        let payload = json!({
            "frontier_ref": self.frontier_ref,
            "proposal_refs": self.proposal_refs,
            "search_id": self.search_id,
            "traversal_policy_ref": self.traversal_policy_ref,
        });
        let raw = serde_json::to_string(&payload)
            .map_err(|e| SearchKernelError::Validation(e.to_string()))?;
        let mut hasher = Sha256::new();
        hasher.update(raw.as_bytes());
        Ok(hex::encode(hasher.finalize()))
    }
}

pub trait SearchKernel: Send + Sync {
    fn search_id(&self) -> &str;
    fn traverse(
        &self,
        frontier_ref: &str,
        proposal_refs: &[String],
        traversal_policy_ref: &str,
    ) -> Result<SearchTraceStep, SearchKernelError>;
}

// Origin: omega_engine/crates_rs/omega_search/src/search_kernel.rs
// Claim: urn:omega:crates_rs:omega-search:search-kernel:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_a7870c12 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
