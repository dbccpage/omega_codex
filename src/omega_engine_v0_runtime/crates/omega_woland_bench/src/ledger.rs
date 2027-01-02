//! The bench ledger: a hash-chained append-only log with closed record kinds.
//!
//! AuthorityEffect: None. Writing a record mints nothing. The chain root binds
//! the run id and the manifest digest, so a record spliced from another run or
//! another manifest fails at line 1 when the ledger is reopened.
use crate::BenchError;
use omega_replay::append_log::{run_genesis_sha256, AppendLogError, AppendLogV1};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::path::Path;

pub const LEDGER_FILE: &str = "ledger.jsonl";
pub const LEDGER_DOMAIN: &[u8] = b"omega.woland-bench.ledger.v1";

/// Every record kind the ledger accepts. Anything else is refused on read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LedgerKind {
    Genesis,
    Intent,
    ReplyBytes,
    SettledCall,
    DdcRow,
    HostOutcome,
    Settled,
    KeyReveal,
    Grade,
    Candidate,
    Screen,
    Admission,
    PromptFamilyStep,
    PromptNode,
    ReuseHit,
    ReuseMiss,
    AmbiguousHold,
    DryRun,
    RunEnd,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerEntry {
    pub sequence: u64,
    pub kind: LedgerKind,
    pub body: Value,
    pub record_sha256: String,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Payload {
    kind: LedgerKind,
    body: Value,
}

fn log_error(error: AppendLogError) -> BenchError {
    match error {
        AppendLogError::Io { .. } => BenchError::new("LEDGER_IO", error.to_string()),
        AppendLogError::NonIntegerNumber { .. } => BenchError::new("LEDGER_NON_INTEGER", error.to_string()),
        other => BenchError::new("LEDGER_CHAIN_INVALID", other.to_string()),
    }
}

pub struct BenchLedger {
    log: AppendLogV1,
    entries: Vec<LedgerEntry>,
}

impl BenchLedger {
    /// Open or create the ledger of one run over one manifest. The whole chain
    /// is verified; record 0 must be this run's genesis.
    pub fn open(path: &Path, run_id: &str, manifest_sha256: &str) -> Result<Self, BenchError> {
        let root = run_genesis_sha256(LEDGER_DOMAIN, run_id.as_bytes(), manifest_sha256.as_bytes())
            .map_err(log_error)?;
        let (log, records) = AppendLogV1::open_with_genesis(path.to_path_buf(), root).map_err(log_error)?;
        let mut entries = Vec::with_capacity(records.len());
        for record in records {
            let payload: Payload = serde_json::from_value(record.payload).map_err(|e| {
                BenchError::new("LEDGER_KIND_UNKNOWN", format!("record {}: {e}", record.sequence))
            })?;
            entries.push(LedgerEntry {
                sequence: record.sequence,
                kind: payload.kind,
                body: payload.body,
                record_sha256: record.record_sha256,
            });
        }
        let genesis = json!({"run_id": run_id, "manifest_sha256": manifest_sha256, "authority_effect": "None"});
        for (i, entry) in entries.iter().enumerate() {
            if (i == 0) != (entry.kind == LedgerKind::Genesis) {
                return Err(BenchError::new("LEDGER_GENESIS_MISMATCH", format!("record {i} misplaces genesis")));
            }
        }
        if let Some(first) = entries.first() {
            if first.body != genesis {
                return Err(BenchError::new("LEDGER_GENESIS_MISMATCH", "genesis names another run or manifest"));
            }
        }
        let mut ledger = Self { log, entries };
        if ledger.entries.is_empty() {
            ledger.push(LedgerKind::Genesis, genesis)?;
        }
        Ok(ledger)
    }

    fn push(&mut self, kind: LedgerKind, body: Value) -> Result<&LedgerEntry, BenchError> {
        let record = self
            .log
            .append(serde_json::to_value(Payload { kind, body: body.clone() }).map_err(|e| BenchError::new("LEDGER_IO", e.to_string()))?)
            .map_err(log_error)?;
        self.entries.push(LedgerEntry {
            sequence: record.sequence,
            kind,
            body,
            record_sha256: record.record_sha256,
        });
        self.entries.last().ok_or_else(|| BenchError::new("LEDGER_IO", "append lost"))
    }

    /// Append one record. A second genesis is refused.
    pub fn append(&mut self, kind: LedgerKind, body: Value) -> Result<&LedgerEntry, BenchError> {
        if kind == LedgerKind::Genesis {
            return Err(BenchError::new("LEDGER_GENESIS_MISMATCH", "genesis is written once, by open"));
        }
        self.push(kind, body)
    }

    pub fn entries(&self) -> &[LedgerEntry] {
        &self.entries
    }

    pub fn of_kind(&self, kind: LedgerKind) -> impl Iterator<Item = &LedgerEntry> {
        self.entries.iter().filter(move |e| e.kind == kind)
    }

    pub fn head_sha256(&self) -> Option<&str> {
        self.log.head_sha256()
    }

    pub fn len(&self) -> u64 {
        self.log.len()
    }

    pub fn is_empty(&self) -> bool {
        self.log.is_empty()
    }
}
