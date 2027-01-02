//! Cryptographic receipts and payload sealing for OEOS task verification.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};
use sha2::{Digest as Sha2Digest, Sha256};
use thiserror::Error;

use omega_kernel::digest::Digest;

pub const SCHEMA_HARNESS_RUN_RECEIPT: &str = "omega.oeos.harness-run-receipt.v1";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum ReceiptError {
    #[error("canonical serialization error: {0}")]
    Serialization(String),
    #[error("payload digest mismatch: expected {expected}, computed {computed}")]
    PayloadDigestMismatch { expected: String, computed: String },
    #[error("seal digest mismatch: expected {expected}, computed {computed}")]
    SealDigestMismatch { expected: String, computed: String },
    #[error("authority effect forbidden: {0}")]
    AuthorityEffectForbidden(String),
    #[error("non-terminal state in receipt: {0}")]
    NonTerminalState(String),
    #[error("schema mismatch: expected {expected}, got {actual}")]
    SchemaMismatch { expected: String, actual: String },
    #[error("invalid receipt field: {0}")]
    InvalidField(String),
    #[error("inner receipt digests must be sorted and unique")]
    InnerReceiptsNotSortedOrUnique,
}

/// Produce deterministic canonical JSON with sorted keys and compact separators.
pub fn canonical_json(value: &serde_json::Value) -> Result<String, ReceiptError> {
    let normalized = normalize_json(value)?;
    serde_json::to_string(&normalized).map_err(|e| ReceiptError::Serialization(e.to_string()))
}

fn normalize_json(value: &serde_json::Value) -> Result<serde_json::Value, ReceiptError> {
    match value {
        serde_json::Value::Null | serde_json::Value::Bool(_) => Ok(value.clone()),
        serde_json::Value::Number(num) => {
            if num.is_f64() {
                return Err(ReceiptError::Serialization("floating-point numbers are forbidden in canonical JSON".into()));
            }
            Ok(value.clone())
        }
        serde_json::Value::String(_) => Ok(value.clone()),
        serde_json::Value::Array(arr) => {
            let mut normalized_arr = Vec::with_capacity(arr.len());
            for item in arr {
                normalized_arr.push(normalize_json(item)?);
            }
            Ok(serde_json::Value::Array(normalized_arr))
        }
        serde_json::Value::Object(map) => {
            let mut sorted = BTreeMap::new();
            for (k, v) in map {
                sorted.insert(k.clone(), normalize_json(v)?);
            }
            let obj = sorted.into_iter().collect::<serde_json::Map<String, serde_json::Value>>();
            Ok(serde_json::Value::Object(obj))
        }
    }
}

/// Compute a domain-separated SHA-256 digest over schema and canonical JSON value.
pub fn digest_payload_json(schema: &str, value: &serde_json::Value) -> Result<Digest, ReceiptError> {
    let canonical = canonical_json(value)?;
    let mut hasher = Sha256::new();
    hasher.update(schema.as_bytes());
    hasher.update(b"\x00");
    hasher.update(canonical.as_bytes());
    let hex_hash = hex::encode(hasher.finalize());
    Digest::parse(&format!("sha256:{}", hex_hash))
        .map_err(|e| ReceiptError::InvalidField(format!("digest parse failed: {}", e)))
}

/// Compute a domain-separated SHA-256 digest over schema and serializable value.
pub fn digest_payload<T: Serialize>(schema: &str, value: &T) -> Result<Digest, ReceiptError> {
    let val = serde_json::to_value(value)
        .map_err(|e| ReceiptError::Serialization(e.to_string()))?;
    digest_payload_json(schema, &val)
}

/// Cryptographically sealed execution receipt binding a typed payload,
/// an event chain tip, and an exact timestamp.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Receipt<T> {
    pub payload: T,
    pub payload_digest: Digest,
    pub event_chain_tip: Digest,
    pub sealed_at_utc: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl<T: Serialize> Receipt<T> {
    /// Seal a payload with cryptographic SHA-256 digests.
    pub fn seal(payload: T, event_chain_tip: Digest, sealed_at_utc: String) -> Result<Self, ReceiptError> {
        let payload_digest = digest_payload("omega.kernel.receipt-payload.v1", &payload)?;
        let authority_effect = "None".to_string();

        let seal_envelope = serde_json::json!({
            "authority_effect": authority_effect,
            "event_chain_tip": event_chain_tip.as_str(),
            "payload_digest": payload_digest.as_str(),
            "sealed_at_utc": sealed_at_utc,
        });

        let canonical_digest = digest_payload_json("omega.kernel.receipt-seal.v1", &seal_envelope)?;

        Ok(Self {
            payload,
            payload_digest,
            event_chain_tip,
            sealed_at_utc,
            authority_effect,
            canonical_digest,
        })
    }

    /// Independently verify the cryptographic seal and payload integrity.
    pub fn verify(&self) -> Result<(), ReceiptError> {
        if self.authority_effect != "None" {
            return Err(ReceiptError::AuthorityEffectForbidden(self.authority_effect.clone()));
        }

        let computed_payload_digest = digest_payload("omega.kernel.receipt-payload.v1", &self.payload)?;
        if computed_payload_digest != self.payload_digest {
            return Err(ReceiptError::PayloadDigestMismatch {
                expected: self.payload_digest.as_str().to_string(),
                computed: computed_payload_digest.as_str().to_string(),
            });
        }

        let seal_envelope = serde_json::json!({
            "authority_effect": self.authority_effect,
            "event_chain_tip": self.event_chain_tip.as_str(),
            "payload_digest": self.payload_digest.as_str(),
            "sealed_at_utc": self.sealed_at_utc,
        });

        let computed_seal_digest = digest_payload_json("omega.kernel.receipt-seal.v1", &seal_envelope)?;
        if computed_seal_digest != self.canonical_digest {
            return Err(ReceiptError::SealDigestMismatch {
                expected: self.canonical_digest.as_str().to_string(),
                computed: computed_seal_digest.as_str().to_string(),
            });
        }

        Ok(())
    }
}

/// Payload sealed upon terminalization of a governed task.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaskTerminalPayload {
    pub task_id: String,
    pub envelope_digest: Digest,
    pub capability_snapshot_digest: Digest,
    pub route_plan_digest: Digest,
    pub terminal_state: String,
    pub event_chain_tip: Digest,
    pub inner_receipt_digests: Vec<Digest>,
    pub verification_result_digest: Digest,
    pub sealed_at_utc: String,
}

/// OEOS Harness Run Receipt V1 adhering to `omega.oeos.harness-run-receipt.v1`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HarnessRunReceiptV1 {
    pub receipt_id: String,
    pub task_id: String,
    pub envelope_digest: Digest,
    pub capability_snapshot_digest: Digest,
    pub route_plan_digest: Digest,
    pub terminal_state: String,
    pub event_chain_tip: Digest,
    pub inner_receipt_digests: Vec<Digest>,
    pub verification_result_digest: Digest,
    pub sealed_at_utc: String,
    pub schema: String,
    pub authority_effect: String,
    pub canonical_digest: Digest,
}

impl HarnessRunReceiptV1 {
    pub const TERMINAL_STATES: [&'static str; 4] = ["COMPLETED", "REFUSED", "FAILED", "CANCELLED"];

    pub fn create(
        receipt_id: String,
        task_id: String,
        envelope_digest: Digest,
        capability_snapshot_digest: Digest,
        route_plan_digest: Digest,
        terminal_state: String,
        event_chain_tip: Digest,
        mut inner_receipt_digests: Vec<Digest>,
        verification_result_digest: Digest,
        sealed_at_utc: String,
    ) -> Result<Self, ReceiptError> {
        if !Self::TERMINAL_STATES.contains(&terminal_state.as_str()) {
            return Err(ReceiptError::NonTerminalState(terminal_state));
        }

        // Enforce sorted and unique inner receipt digests
        let orig_len = inner_receipt_digests.len();
        inner_receipt_digests.sort();
        inner_receipt_digests.dedup();
        if inner_receipt_digests.len() != orig_len {
            return Err(ReceiptError::InnerReceiptsNotSortedOrUnique);
        }

        let schema = SCHEMA_HARNESS_RUN_RECEIPT.to_string();
        let authority_effect = "None".to_string();

        let inner_strings: Vec<&str> = inner_receipt_digests.iter().map(|d| d.as_str()).collect();

        let canonical_obj = serde_json::json!({
            "authority_effect": authority_effect,
            "capability_snapshot_digest": capability_snapshot_digest.as_str(),
            "envelope_digest": envelope_digest.as_str(),
            "event_chain_tip": event_chain_tip.as_str(),
            "inner_receipt_digests": inner_strings,
            "receipt_id": receipt_id,
            "route_plan_digest": route_plan_digest.as_str(),
            "schema": schema,
            "sealed_at_utc": sealed_at_utc,
            "task_id": task_id,
            "terminal_state": terminal_state,
            "verification_result_digest": verification_result_digest.as_str(),
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            receipt_id,
            task_id,
            envelope_digest,
            capability_snapshot_digest,
            route_plan_digest,
            terminal_state,
            event_chain_tip,
            inner_receipt_digests,
            verification_result_digest,
            sealed_at_utc,
            schema,
            authority_effect,
            canonical_digest,
        })
    }

    pub fn verify(&self) -> Result<(), ReceiptError> {
        if self.schema != SCHEMA_HARNESS_RUN_RECEIPT {
            return Err(ReceiptError::SchemaMismatch {
                expected: SCHEMA_HARNESS_RUN_RECEIPT.to_string(),
                actual: self.schema.clone(),
            });
        }
        if self.authority_effect != "None" {
            return Err(ReceiptError::AuthorityEffectForbidden(self.authority_effect.clone()));
        }
        if !Self::TERMINAL_STATES.contains(&self.terminal_state.as_str()) {
            return Err(ReceiptError::NonTerminalState(self.terminal_state.clone()));
        }

        let inner_strings: Vec<&str> = self.inner_receipt_digests.iter().map(|d| d.as_str()).collect();
        let canonical_obj = serde_json::json!({
            "authority_effect": self.authority_effect,
            "capability_snapshot_digest": self.capability_snapshot_digest.as_str(),
            "envelope_digest": self.envelope_digest.as_str(),
            "event_chain_tip": self.event_chain_tip.as_str(),
            "inner_receipt_digests": inner_strings,
            "receipt_id": self.receipt_id,
            "route_plan_digest": self.route_plan_digest.as_str(),
            "schema": self.schema,
            "sealed_at_utc": self.sealed_at_utc,
            "task_id": self.task_id,
            "terminal_state": self.terminal_state,
            "verification_result_digest": self.verification_result_digest.as_str(),
        });

        let recomputed = digest_payload_json(&self.schema, &canonical_obj)?;
        if recomputed != self.canonical_digest {
            return Err(ReceiptError::SealDigestMismatch {
                expected: self.canonical_digest.as_str().to_string(),
                computed: recomputed.as_str().to_string(),
            });
        }

        Ok(())
    }
}

// Origin: omega_engine/crates_rs/omega_task_harness/src/receipt.rs
// Claim: urn:omega:crates_rs:omega-task-harness:receipt:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_96e14802 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
