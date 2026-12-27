//! Sealed CODA_MUR `LossLedger` custody and tamper refusal (`NF-26`).
//!
//! Consolidates `code/rust/checks/normal_forms/composition/ledger.rs` with
//! typed `LossLedgerError` refusals (enforcing `RULE_NORMAL_FORMS_CHASE_001`).
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use serde::{Deserialize, Serialize};
use serde_json::{json, Map, Value};

use super::sha256::sha256_hex;

/// Default trigger identifier recorded on CODA_MUR loss-ledger entries.
pub const CODA_MUR_TRIGGER_ID: &str = "coda_mur.unmapped_field_drop";

/// Source row representation.
pub type Row = Map<String, Value>;

/// Typed refusal modes for `LossLedger` sealing and verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LossLedgerError {
    UnsealedLedger,
    RecordCountMismatch { declared: usize, actual: usize },
    DigestTampered { expected: String, actual: String },
    AuthorityEscalation { actual: String },
    SerializationError { message: String },
}

impl fmt::Display for LossLedgerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsealedLedger => write!(f, "loss ledger is not sealed"),
            Self::RecordCountMismatch { declared, actual } => {
                write!(f, "loss ledger record_count mismatch: declared {declared}, actual {actual}")
            }
            Self::DigestTampered { expected, actual } => {
                write!(f, "LossLedgerTampered: expected digest {expected}, computed {actual}")
            }
            Self::AuthorityEscalation { actual } => {
                write!(f, "loss ledger authority_effect must be \"None\", got {actual:?}")
            }
            Self::SerializationError { message } => {
                write!(f, "canonical json serialization error: {message}")
            }
        }
    }
}

impl Error for LossLedgerError {}

/// Single row entry recorded in a sealed `LossLedger`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LossLedgerEntry {
    pub row_key: String,
    pub trigger_id: String,
    pub erased_fields: BTreeMap<String, Value>,
}

/// Sealed loss ledger recording dropped fields across representation transport.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LossLedger {
    pub trigger_id: String,
    pub erased_attributes: Vec<String>,
    pub record_count: usize,
    pub entries: Vec<LossLedgerEntry>,
    pub sealed: bool,
    pub merkle_digest: String,
    pub authority_effect: String,
}

fn write_canonical_json(value: &Value, out: &mut String) -> Result<(), LossLedgerError> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => {
            let s = serde_json::to_string(n).map_err(|e| LossLedgerError::SerializationError {
                message: e.to_string(),
            })?;
            out.push_str(&s);
        }
        Value::String(s) => {
            let enc = serde_json::to_string(s).map_err(|e| LossLedgerError::SerializationError {
                message: e.to_string(),
            })?;
            out.push_str(&enc);
        }
        Value::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_canonical_json(item, out)?;
            }
            out.push(']');
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (i, k) in keys.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let enc_k =
                    serde_json::to_string(k).map_err(|e| LossLedgerError::SerializationError {
                        message: e.to_string(),
                    })?;
                out.push_str(&enc_k);
                out.push(':');
                if let Some(v) = map.get(*k) {
                    write_canonical_json(v, out)?;
                }
            }
            out.push('}');
        }
    }
    Ok(())
}

/// Canonical sorted-key compact JSON encoding matching `json.dumps(v, sort_keys=True, separators=(",", ":"))`.
pub fn canonical_json(value: &Value) -> Result<String, LossLedgerError> {
    let mut out = String::new();
    write_canonical_json(value, &mut out)?;
    Ok(out)
}

fn value_row_key(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// Computes the canonical SHA-256 digest over the preimage of `ledger`.
pub fn compute_loss_ledger_digest(ledger: &LossLedger) -> Result<String, LossLedgerError> {
    let preimage = json!({
        "entries": ledger.entries,
        "erased_attributes": ledger.erased_attributes,
        "record_count": ledger.record_count,
        "trigger_id": ledger.trigger_id,
    });
    let encoded = canonical_json(&preimage)?;
    Ok(sha256_hex(encoded.as_bytes()))
}

/// Builds a sealed SHA-256 `LossLedger` recording dropped attributes for each source row.
pub fn build_sealed_loss_ledger<S: AsRef<str>>(
    erased_attributes: &[S],
    source_rows: &[Row],
    key_attribute: &str,
    trigger_id: &str,
) -> Result<LossLedger, LossLedgerError> {
    let sorted_erased: Vec<String> = erased_attributes
        .iter()
        .map(|a| a.as_ref().to_string())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();

    let entries: Vec<LossLedgerEntry> = source_rows
        .iter()
        .enumerate()
        .map(|(idx, row)| {
            let mut erased_fields = BTreeMap::new();
            for attr in &sorted_erased {
                if let Some(val) = row.get(attr) {
                    erased_fields.insert(attr.clone(), val.clone());
                }
            }
            let row_key = row
                .get(key_attribute)
                .map(value_row_key)
                .unwrap_or_else(|| idx.to_string());
            LossLedgerEntry {
                row_key,
                trigger_id: trigger_id.to_string(),
                erased_fields,
            }
        })
        .collect();

    let mut ledger = LossLedger {
        trigger_id: trigger_id.to_string(),
        erased_attributes: sorted_erased,
        record_count: entries.len(),
        entries,
        sealed: true,
        merkle_digest: String::new(),
        authority_effect: "None".to_string(),
    };
    ledger.merkle_digest = compute_loss_ledger_digest(&ledger)?;
    Ok(ledger)
}

/// Verifies sealing, authority fence, entry count (catching tail truncation), and SHA-256 digest.
pub fn verify_loss_ledger_integrity(ledger: &LossLedger) -> Result<(), LossLedgerError> {
    if !ledger.sealed {
        return Err(LossLedgerError::UnsealedLedger);
    }
    if ledger.authority_effect != "None" {
        return Err(LossLedgerError::AuthorityEscalation {
            actual: ledger.authority_effect.clone(),
        });
    }
    if ledger.record_count != ledger.entries.len() {
        return Err(LossLedgerError::RecordCountMismatch {
            declared: ledger.record_count,
            actual: ledger.entries.len(),
        });
    }
    let actual = compute_loss_ledger_digest(ledger)?;
    if ledger.merkle_digest != actual {
        return Err(LossLedgerError::DigestTampered {
            expected: ledger.merkle_digest.clone(),
            actual,
        });
    }
    Ok(())
}

