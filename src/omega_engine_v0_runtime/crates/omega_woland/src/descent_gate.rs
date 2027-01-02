//! Authoritative Stage A / Stage B report-descent and F_2 parity obstruction gate.
//!
//! Live collapse sites governed by this module:
//! - `omega_woland::check_output_gate`: verifier stdout confirmation before accepting
//!   a summary collapse receipt.
//! - `omega_woland::complete_bout`: Act VII summary collapse before persisting and
//!   publishing `summary.json` / `receipt.json`.
//! - `omega_engine_woland/domain/debate/hella.py`: Hella cold-gate summary screening
//!   consuming the authoritative Rust decision through `woland_support`.
//!
//! Projection hygiene:
//! - `BoundRecord.report` carries the existing coarse report projection `q(i)` only.
//!   It never appends `record_id`, hashes, receipts, or target readouts (which would
//!   artificially destroy collisions).
//! - `BoundRecord.readout` carries the independently extracted target readout `a(i)`
//!   from raw records (never read back from a collapsed summary cache).
//!
//! Decision precedence (strict Stage A before Stage B):
//! - Stage A validates scope, pinned `derivation_dag.json` digest, capacity bounds,
//!   pinned run-inventory slot bindings (catching transplanted Claim A `(payload, sha256)`
//!   placed into Claim B's slot), unconditional raw-byte re-read from disk/reader even
//!   when `cache_hit == true`, `claim_terms::check_claim` (where `IMAGINED` waives only
//!   `supplies_terms` / owed-provider-bucket rules), and semantic input shape. Any Stage A
//!   failure emits `AbstentionReceiptV1` (`ClaimOrBindingError` or `OperationalRefused`)
//!   and NEVER fabricates a semantic residue pair.
//! - Stage B computes separate positive and negative certificates for:
//!   1. Report descent (`DER-13002` / `DER-13004`): image-scoped `FactorWitnessV1`
//!      (`rows` in first-occurrence order, `[]` on validated `n = 0`, `None` outside
//!      observed image) vs lexicographically first `MinResidueWitness` `(i, j)`.
//!   2. F_2 parity consistency (`DER-14603`): checked lex-first `ParitySolutionWitnessV1`
//!      (`A x = b`) vs checked lex-first `ParityDualMaskWitness` (`w^T A = 0, w^T b = 1`).
//!   3. Declared conjunction: requires both positive certificates; otherwise reports the
//!      checked failing component.
//!
//! Zero floating-point types or operations are used. All integer arithmetic uses checked
//! operations (`checked_*` / `try_from`) and bounds-checked indexing (`.get(...)`).
//! AuthorityEffect: None.

// Origin: omega_engine/crates_rs/omega_woland/src/descent_gate.rs
// Claim: urn:omega:crates_rs:omega-woland:descent-gate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Authoritative finite gate for report descent and F_2 parity; grants no authority.

use crate::abstention_receipt::{
    domain_separated_envelope_sha256, encode_usize_decimal, is_lowercase_sha256_hex,
    parse_strict_jcs_bytes, parse_usize_decimal, raw_payload_sha256, AbstentionReason,
    AbstentionReceiptV1, ConjunctionWitnessV1, FactorRow, FactorWitnessV1, GateDecision,
    MinResidueWitness, ParityDualMaskWitness, ParitySolutionWitnessV1, PositiveCertificate,
    RepairProgressInputs, RepairProgressReceiptV1, SemanticObstruction, SlotDigestRecord,
    StrictJcsError, StrictJcsValue, ALLOWED_CHANNEL_TAG, PARITY_SYSTEM_INPUT_TAG,
    PINNED_DERIVATION_DAG_SHA256, REPORT_DESCENT_INPUT_TAG, REQUEST_COMMITMENT_TAG,
    SEMANTIC_TASK_INPUT_TAG, UNPARSED_REQUEST_SHA256,
};
use crate::claim_terms::{check_claim, Bucket, Claim, ClaimReceipt, Link, Terms, TermsBook};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use std::sync::OnceLock;

const PINNED_DAG_17DAB78B_BYTES: &[u8] = include_bytes!("pinned_derivation_dag_17dab78b.json");
static DEFAULT_PINNED_SNAPSHOT: OnceLock<Result<PinnedTermsSnapshot, AbstentionReason>> =
    OnceLock::new();

pub const MAX_RECORDS: usize = 4_096;
pub const MAX_SLOTS: usize = 256;
pub const MAX_PARITY_ROWS: usize = 64;
pub const MAX_PARITY_COLS: usize = 64;
pub const MAX_ALLOWED_CHANNELS: usize = 64;

/// Pinned pre-link DAG digest and `TermsBook` snapshot (never mutably resolved at runtime).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedTermsSnapshot {
    pub expected_dag_sha256: String,
    pub book: TermsBook,
}

impl PinnedTermsSnapshot {
    pub fn new(expected_dag_sha256: impl Into<String>, book: TermsBook) -> Self {
        Self {
            expected_dag_sha256: expected_dag_sha256.into(),
            book,
        }
    }

    /// Loads a `TermsBook` from raw `derivation_dag.json` bytes only if their SHA-256
    /// matches `expected_dag_sha256`.
    pub fn from_dag_bytes(
        dag_bytes: &[u8],
        expected_dag_sha256: &str,
    ) -> Result<Self, AbstentionReason> {
        let actual = raw_payload_sha256(dag_bytes);
        if actual != expected_dag_sha256 {
            return Err(AbstentionReason::OperationalRefused {
                code: "PINNED_DAG_DIGEST_MISMATCH".into(),
                detail: format!(
                    "expected pinned derivation_dag.json digest {expected_dag_sha256}, observed {actual}"
                ),
            });
        }
        let parsed: Value = serde_json::from_slice(dag_bytes).map_err(|err| {
            AbstentionReason::OperationalRefused {
                code: "PINNED_DAG_PARSE_FAILED".into(),
                detail: err.to_string(),
            }
        })?;
        let book = TermsBook::from_dag_json(&parsed).map_err(|err| {
            AbstentionReason::OperationalRefused {
                code: err.code.into(),
                detail: err.detail,
            }
        })?;
        Ok(Self::new(expected_dag_sha256, book))
    }

    /// Loads and caches the real pinned `omega_codex@17dab78b:dag/derivation_dag.json`
    /// snapshot (`8,154,215` bytes, SHA-256 `ad9b0b08...640`).
    pub fn load_default_pinned_snapshot() -> Result<Self, AbstentionReason> {
        DEFAULT_PINNED_SNAPSHOT
            .get_or_init(|| {
                Self::from_dag_bytes(PINNED_DAG_17DAB78B_BYTES, PINNED_DERIVATION_DAG_SHA256)
            })
            .clone()
    }

    /// Default pinned snapshot anchored at the real `omega_codex@17dab78b:dag/derivation_dag.json`
    /// (`PINNED_DERIVATION_DAG_SHA256`). Fails closed with a mismatching empty snapshot if loading
    /// ever erred (never panics).
    pub fn default_pinned_snapshot() -> Self {
        Self::load_default_pinned_snapshot().unwrap_or_else(|_| {
            Self::new(
                "0000000000000000000000000000000000000000000000000000000000000000",
                TermsBook::new(),
            )
        })
    }
}

#[cfg(test)]
pub(crate) const SYNTHETIC_FIXTURE_DAG_SHA256: &str =
    "1111111111111111111111111111111111111111111111111111111111111111";

#[cfg(test)]
pub(crate) fn synthetic_test_fixture_snapshot() -> PinnedTermsSnapshot {
    let mut book = TermsBook::new();
    let _ = book.add_node("OWE-S0", Bucket::Owed);
    let _ = book.add_node("OWE-S1", Bucket::Owed);
    let _ = book.add_node("IMG-01", Bucket::Imagined);
    let _ = book.add_node("DER-BASE", Bucket::Derived);
    let _ = book.add_term("S0_lean_core_host", "OWE-S0");
    let _ = book.add_term("S1_finite_carrier", "OWE-S1");
    let _ = book.add_term("T_imagined_model", "IMG-01");
    let _ = book.add_term("T_absent_provider", "OWE-ABSENT");
    PinnedTermsSnapshot::new(SYNTHETIC_FIXTURE_DAG_SHA256, book)
}

/// Pinned run-inventory slot binding `(claim_id, receipt_role, task_scope, check_path, expected_payload_sha256)`.
///
/// Resolving expected receipt digests from this pinned inventory prevents a
/// self-consistent `(payload_A, sha256_A)` pair from Claim A being transplanted
/// into Claim B's slot.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunInventorySlot {
    pub claim_id: String,
    pub receipt_role: String,
    pub task_scope: String,
    pub check_path: Option<String>,
    pub expected_payload_sha256: Option<String>,
}

/// One submitted claim bound to a `(receipt_role, task_scope)` slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimSlotSubmission {
    pub claim: Claim,
    pub receipt_role: String,
    pub task_scope: String,
}

/// One record in the bound report-descent inventory.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundRecord {
    pub record_id: String,
    pub report: String,
    pub readout: String,
}

/// Finite report table `(q, a)` in deterministic bound-inventory order.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReportTable {
    pub records: Vec<BoundRecord>,
}

/// Finite F_2 linear parity system `A x = b` (`rows[r][c] in {0, 1}`, `rhs[r] in {0, 1}`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParitySystem {
    pub num_cols: usize,
    pub rows: Vec<Vec<u8>>,
    pub rhs: Vec<u8>,
}

/// Stage B mathematical task selector.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SemanticTask {
    ReportDescent(ReportTable),
    ParityConsistency(ParitySystem),
    Conjunction {
        report_table: ReportTable,
        parity_system: ParitySystem,
    },
}

/// Complete gate input for Stage A + Stage B evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DescentGateRequest {
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    /// Advisory cache flag: Stage A MUST re-read raw receipt bytes even when `true`.
    pub cache_hit: bool,
    pub pinned_inventory: Vec<RunInventorySlot>,
    pub claims: Vec<ClaimSlotSubmission>,
    pub links: Vec<Link>,
    pub task: SemanticTask,
    /// Report records of the protected output being published or persisted (host-supplied
    /// from the actual bout/scene/receipt artifacts). When present, Stage A requires the
    /// task's report table to equal these records exactly (`DESCENT_TASK_OUTPUT_MISMATCH`).
    pub protected_report_table: Option<ReportTable>,
}

/// Allowed supplementary separating channel for the live obstruction-to-repair cycle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AllowedChannel {
    pub channel_id: String,
    pub rule_name: String,
    /// Map from `record_id` to finite channel symbol.
    pub values: BTreeMap<String, String>,
}

impl AllowedChannel {
    /// Encode the channel as `{channel_id, rule_name, values}`.
    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let values_jcs = StrictJcsValue::Object(
            self.values
                .iter()
                .map(|(k, v)| (k.clone(), StrictJcsValue::string(v)))
                .collect(),
        );
        StrictJcsValue::Object(vec![
            (
                "channel_id".into(),
                StrictJcsValue::string(&self.channel_id),
            ),
            ("rule_name".into(), StrictJcsValue::string(&self.rule_name)),
            ("values".into(), values_jcs),
        ])
    }
}

/// Decoded `allowed_channels` policy for the repair cycle.
///
/// - field absent -> [`AllowedChannelsPolicy::Automatic`] (constructive alternating-bit channel);
/// - `[]` -> `Explicit(vec![])`, which refuses with `NO_ALLOWED_SEPARATING_CHANNEL`;
/// - any non-array value (`{}`, `null`, string, ...) is refused during wire decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AllowedChannelsPolicy {
    Automatic,
    Explicit(Vec<AllowedChannel>),
}

/// Live raw-byte reader for `ClaimReceipt` payloads.
pub trait ReceiptByteReader {
    fn read_receipt_bytes(&self, check_path: &str) -> Result<Vec<u8>, String>;
}

/// In-memory byte store for deterministic tests and wire invocations.
#[derive(Clone, Debug, Default)]
pub struct MemoryReceiptReader {
    files: BTreeMap<String, Vec<u8>>,
}

impl MemoryReceiptReader {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, path: impl Into<String>, bytes: impl Into<Vec<u8>>) {
        self.files.insert(path.into(), bytes.into());
    }

    pub fn remove(&mut self, path: &str) -> Option<Vec<u8>> {
        self.files.remove(path)
    }
}

impl ReceiptByteReader for MemoryReceiptReader {
    fn read_receipt_bytes(&self, check_path: &str) -> Result<Vec<u8>, String> {
        self.files
            .get(check_path)
            .cloned()
            .ok_or_else(|| format!("receipt file not found: {check_path}"))
    }
}

/// Disk-backed byte reader confined strictly within a declared root directory.
#[derive(Clone, Debug)]
pub struct DiskReceiptReader {
    root: PathBuf,
}

impl DiskReceiptReader {
    pub fn new(root: impl Into<PathBuf>) -> Self {
        Self { root: root.into() }
    }

    fn resolve_confined(&self, rel: &str) -> Result<PathBuf, String> {
        if rel.is_empty() || rel.starts_with('/') || rel.starts_with('\\') || rel.contains(':') {
            return Err(format!("receipt path is not safe relative path: {rel}"));
        }
        let root_meta = std::fs::symlink_metadata(&self.root)
            .map_err(|_| format!("receipt root unreadable: {rel}"))?;
        if root_meta.file_type().is_symlink() || !root_meta.is_dir() {
            return Err(format!("receipt root is symlink or not directory: {rel}"));
        }
        let canonical_root = std::fs::canonicalize(&self.root)
            .map_err(|_| format!("receipt root unreadable: {rel}"))?;

        let mut components: Vec<&std::ffi::OsStr> = Vec::new();
        for comp in Path::new(rel).components() {
            match comp {
                Component::Normal(part) => components.push(part),
                _ => return Err(format!("receipt path contains forbidden component: {rel}")),
            }
        }
        if components.is_empty() {
            return Err(format!("receipt path is not safe relative path: {rel}"));
        }

        let mut candidate = self.root.clone();
        let last_idx = components.len().saturating_sub(1);
        for (idx, part) in components.iter().enumerate() {
            candidate.push(part);
            let meta = std::fs::symlink_metadata(&candidate).map_err(|err| {
                if err.kind() == std::io::ErrorKind::NotFound {
                    format!("receipt file not found: {rel}")
                } else {
                    format!("receipt file unreadable: {rel}")
                }
            })?;
            if meta.file_type().is_symlink() {
                return Err(format!("receipt path traverses symlink: {rel}"));
            }
            if idx < last_idx {
                if !meta.is_dir() {
                    return Err(format!("receipt ancestor is not a directory: {rel}"));
                }
            } else if !meta.is_file() {
                return Err(format!("receipt path is not a regular file: {rel}"));
            }
        }
        let canonical_candidate = std::fs::canonicalize(&candidate).map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                format!("receipt file not found: {rel}")
            } else {
                format!("receipt file unreadable: {rel}")
            }
        })?;
        if !canonical_candidate.starts_with(&canonical_root) {
            return Err(format!("receipt path escapes confined root: {rel}"));
        }
        Ok(canonical_candidate)
    }
}

impl ReceiptByteReader for DiskReceiptReader {
    fn read_receipt_bytes(&self, check_path: &str) -> Result<Vec<u8>, String> {
        let resolved = self.resolve_confined(check_path)?;
        std::fs::read(&resolved).map_err(|err| {
            if err.kind() == std::io::ErrorKind::NotFound {
                format!("receipt file not found: {check_path}")
            } else {
                format!("receipt file unreadable: {check_path}")
            }
        })
    }
}

fn refuse_decision(
    request: &DescentGateRequest,
    reason: AbstentionReason,
    observed_payload_sha256: Option<String>,
) -> GateDecision {
    let request_sha256 =
        compute_request_sha256(request).unwrap_or_else(|_| UNPARSED_REQUEST_SHA256.to_owned());
    match AbstentionReceiptV1::build(
        request.run_id.clone(),
        request.task_scope.clone(),
        request.pinned_dag_sha256.clone(),
        request_sha256,
        reason,
        observed_payload_sha256,
    ) {
        Ok(receipt) => GateDecision::Refused { receipt },
        Err(err) => {
            let fallback_reason = AbstentionReason::OperationalRefused {
                code: err.code().into(),
                detail: err.to_string(),
            };
            let fallback = AbstentionReceiptV1::build(
                "invalid-run".into(),
                "invalid-scope".into(),
                PINNED_DERIVATION_DAG_SHA256.into(),
                UNPARSED_REQUEST_SHA256.into(),
                fallback_reason.clone(),
                None,
            )
            .unwrap_or_else(|_| AbstentionReceiptV1 {
                schema_version: crate::abstention_receipt::ABSTENTION_RECEIPT_TAG.into(),
                authority_effect: crate::abstention_receipt::AuthorityEffect::None,
                stage: "STAGE_A".into(),
                run_id: "invalid-run".into(),
                task_scope: "invalid-scope".into(),
                pinned_dag_sha256: PINNED_DERIVATION_DAG_SHA256.into(),
                request_sha256: UNPARSED_REQUEST_SHA256.into(),
                reason_variant: "OperationalRefused".into(),
                reason: fallback_reason,
                observed_payload_sha256: None,
                envelope_sha256: "0".repeat(64),
            });
            GateDecision::Refused { receipt: fallback }
        }
    }
}

// ---------------------------------------------------------------------------
// Stage A: Input, Slot-Binding, Receipt-Replay, and Claim-Terms Validation
// ---------------------------------------------------------------------------

struct StageAValidated {
    slot_digests: Vec<SlotDigestRecord>,
}

fn validate_stage_a(
    request: &DescentGateRequest,
    snapshot: &PinnedTermsSnapshot,
    reader: &dyn ReceiptByteReader,
) -> Result<StageAValidated, (AbstentionReason, Option<String>)> {
    // A1: Run identifier and task scope required before anything else.
    if request.run_id.trim().is_empty() {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "MISSING_RUN_ID".into(),
                detail: "run_id must be non-empty".into(),
                claim_id: None,
                receipt_role: None,
            },
            None,
        ));
    }
    if request.task_scope.trim().is_empty() {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "MISSING_TASK_SCOPE".into(),
                detail: "task_scope must be non-empty".into(),
                claim_id: None,
                receipt_role: None,
            },
            None,
        ));
    }

    // A2: Pinned pre-link derivation_dag.json digest check.
    if !is_lowercase_sha256_hex(&request.pinned_dag_sha256)
        || request.pinned_dag_sha256 != snapshot.expected_dag_sha256
    {
        return Err((
            AbstentionReason::OperationalRefused {
                code: "PINNED_DAG_DIGEST_MISMATCH".into(),
                detail: format!(
                    "request pinned_dag_sha256 ({}) does not match pinned snapshot ({})",
                    request.pinned_dag_sha256, snapshot.expected_dag_sha256
                ),
            },
            None,
        ));
    }

    // A3: Capacity & checked integer bounds.
    if request.pinned_inventory.len() > MAX_SLOTS || request.claims.len() > MAX_SLOTS {
        return Err((
            AbstentionReason::OperationalRefused {
                code: "CAPACITY_EXCEEDED".into(),
                detail: format!("slot or claim count exceeds MAX_SLOTS ({MAX_SLOTS})"),
            },
            None,
        ));
    }
    validate_task_capacities(&request.task)?;

    // A4: Pinned run inventory indexing and slot-binding validation.
    if request.claims.is_empty() {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "NO_CLAIMS_SUBMITTED".into(),
                detail: "at least one claim submission is required".into(),
                claim_id: None,
                receipt_role: None,
            },
            None,
        ));
    }
    let mut slot_index: BTreeMap<(&str, &str), &RunInventorySlot> = BTreeMap::new();
    for slot in &request.pinned_inventory {
        if slot.claim_id.trim().is_empty()
            || slot.receipt_role.trim().is_empty()
            || slot.task_scope.trim().is_empty()
        {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "INVENTORY_SLOT_MALFORMED".into(),
                    detail: "pinned inventory slot has empty claim_id, receipt_role, or task_scope"
                        .into(),
                    claim_id: Some(slot.claim_id.clone()),
                    receipt_role: Some(slot.receipt_role.clone()),
                },
                None,
            ));
        }
        let path_present = slot.check_path.is_some();
        let sha_present = slot.expected_payload_sha256.is_some();
        if path_present != sha_present {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "INVENTORY_SLOT_MALFORMED".into(),
                    detail:
                        "pinned inventory slot must pair check_path and expected_payload_sha256"
                            .into(),
                    claim_id: Some(slot.claim_id.clone()),
                    receipt_role: Some(slot.receipt_role.clone()),
                },
                None,
            ));
        }
        if let Some(exp_sha) = &slot.expected_payload_sha256 {
            if !is_lowercase_sha256_hex(exp_sha) {
                return Err((
                    AbstentionReason::ClaimOrBindingError {
                        code: "INVENTORY_SLOT_MALFORMED".into(),
                        detail: "expected_payload_sha256 must be lowercase 64-hex".into(),
                        claim_id: Some(slot.claim_id.clone()),
                        receipt_role: Some(slot.receipt_role.clone()),
                    },
                    None,
                ));
            }
        }
        let key = (slot.claim_id.as_str(), slot.receipt_role.as_str());
        if slot_index.insert(key, slot).is_some() {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "INVENTORY_SLOT_DUPLICATE".into(),
                    detail: format!(
                        "duplicate pinned slot ({}, {})",
                        slot.claim_id, slot.receipt_role
                    ),
                    claim_id: Some(slot.claim_id.clone()),
                    receipt_role: Some(slot.receipt_role.clone()),
                },
                None,
            ));
        }
    }

    let mut seen_submissions: BTreeSet<(&str, &str)> = BTreeSet::new();
    let mut slot_digests = Vec::with_capacity(request.claims.len());
    // Protected report records declared by verified receipt payloads (`report_records`).
    let mut payload_protected: Vec<(String, ReportTable)> = Vec::new();

    // Note: request.cache_hit is intentionally NEVER trusted to skip disk re-read.
    let _advisory_cache_hit = request.cache_hit;

    for sub in &request.claims {
        if sub.task_scope != request.task_scope {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "SLOT_SCOPE_MISMATCH".into(),
                    detail: format!(
                        "claim {} submitted scope '{}' != run task_scope '{}'",
                        sub.claim.id, sub.task_scope, request.task_scope
                    ),
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            ));
        }
        let key = (sub.claim.id.as_str(), sub.receipt_role.as_str());
        if !seen_submissions.insert(key) {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "SLOT_BINDING_DUPLICATE".into(),
                    detail: format!(
                        "duplicate submission for ({}, {})",
                        sub.claim.id, sub.receipt_role
                    ),
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            ));
        }
        let Some(slot) = slot_index.get(&key).copied() else {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "SLOT_BINDING_MISSING".into(),
                    detail: format!(
                        "no pinned run-inventory slot for ({}, {})",
                        sub.claim.id, sub.receipt_role
                    ),
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            ));
        };
        if slot.task_scope != request.task_scope {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "SLOT_SCOPE_MISMATCH".into(),
                    detail: format!(
                        "pinned slot ({}, {}) binds scope '{}' != run scope '{}'",
                        slot.claim_id, slot.receipt_role, slot.task_scope, request.task_scope
                    ),
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            ));
        }

        if sub.claim.bucket == Bucket::Derived && sub.claim.receipt.is_none() {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "CLAIM_DERIVED_WITHOUT_RECEIPT".into(),
                    detail: format!("derived claim {} lacks a ClaimReceipt", sub.claim.id),
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            ));
        }

        match (
            &slot.check_path,
            &slot.expected_payload_sha256,
            &sub.claim.receipt,
        ) {
            (Some(exp_path), Some(exp_sha), Some(rec)) => {
                // Catch transplanted Claim A (payload, sha256) in Claim B's slot BEFORE disk read.
                if rec.check() != exp_path.as_str() || rec.sha256() != exp_sha.as_str() {
                    return Err((
                        AbstentionReason::ClaimOrBindingError {
                            code: "RECEIPT_SLOT_TRANSPLANT".into(),
                            detail: format!(
                                "slot ({}, {}) expects ({}, {}), got ({}, {})",
                                sub.claim.id,
                                sub.receipt_role,
                                exp_path,
                                exp_sha,
                                rec.check(),
                                rec.sha256()
                            ),
                            claim_id: Some(sub.claim.id.clone()),
                            receipt_role: Some(sub.receipt_role.clone()),
                        },
                        Some(rec.sha256().to_owned()),
                    ));
                }
                // Unconditionally re-read raw ClaimReceipt payload bytes even on cache hits.
                let raw_bytes = reader.read_receipt_bytes(exp_path).map_err(|io_err| {
                    (
                        AbstentionReason::OperationalRefused {
                            code: "RECEIPT_BYTES_UNREADABLE".into(),
                            detail: format!(
                                "failed re-reading raw bytes for {} ({}): {io_err}",
                                sub.claim.id, exp_path
                            ),
                        },
                        None,
                    )
                })?;
                let actual_sha = raw_payload_sha256(&raw_bytes);
                if actual_sha != *exp_sha {
                    return Err((
                        AbstentionReason::ClaimOrBindingError {
                            code: "RECEIPT_BYTES_MUTATED".into(),
                            detail: format!(
                                "re-read bytes at {exp_path} hash to {actual_sha}, expected {exp_sha}"
                            ),
                            claim_id: Some(sub.claim.id.clone()),
                            receipt_role: Some(sub.receipt_role.clone()),
                        },
                        Some(actual_sha),
                    ));
                }
                match extract_payload_report_records(&raw_bytes) {
                    Ok(Some(table)) => payload_protected.push((
                        format!("receipt payload {exp_path} ({})", sub.claim.id),
                        table,
                    )),
                    Ok(None) => {}
                    Err(detail) => {
                        return Err((
                            AbstentionReason::ClaimOrBindingError {
                                code: "RECEIPT_REPORT_RECORDS_INVALID".into(),
                                detail: format!("receipt payload {exp_path}: {detail}"),
                                claim_id: Some(sub.claim.id.clone()),
                                receipt_role: Some(sub.receipt_role.clone()),
                            },
                            None,
                        ));
                    }
                }
                slot_digests.push(SlotDigestRecord {
                    claim_id: sub.claim.id.clone(),
                    receipt_role: sub.receipt_role.clone(),
                    payload_sha256: Some(actual_sha),
                });
            }
            (Some(exp_path), Some(_), None) => {
                return Err((
                    AbstentionReason::ClaimOrBindingError {
                        code: "SLOT_RECEIPT_MISSING".into(),
                        detail: format!(
                            "pinned slot ({}, {}) requires receipt for {exp_path}",
                            sub.claim.id, sub.receipt_role
                        ),
                        claim_id: Some(sub.claim.id.clone()),
                        receipt_role: Some(sub.receipt_role.clone()),
                    },
                    None,
                ));
            }
            (None, None, Some(rec)) => {
                return Err((
                    AbstentionReason::ClaimOrBindingError {
                        code: "RECEIPT_SLOT_TRANSPLANT".into(),
                        detail: format!(
                            "receipt ({}, {}) supplied for receipt-free slot ({}, {})",
                            rec.check(),
                            rec.sha256(),
                            sub.claim.id,
                            sub.receipt_role
                        ),
                        claim_id: Some(sub.claim.id.clone()),
                        receipt_role: Some(sub.receipt_role.clone()),
                    },
                    Some(rec.sha256().to_owned()),
                ));
            }
            (None, None, None) => {
                slot_digests.push(SlotDigestRecord {
                    claim_id: sub.claim.id.clone(),
                    receipt_role: sub.receipt_role.clone(),
                    payload_sha256: None,
                });
            }
            _ => {
                return Err((
                    AbstentionReason::ClaimOrBindingError {
                        code: "INVENTORY_SLOT_MALFORMED".into(),
                        detail: "inconsistent pinned slot receipt fields".into(),
                        claim_id: Some(sub.claim.id.clone()),
                        receipt_role: Some(sub.receipt_role.clone()),
                    },
                    None,
                ));
            }
        }
    }

    // A5: Claim terms validation on pinned TermsBook (IMAGINED waives ONLY supplies_terms).
    let mut spliced = snapshot.book.clone();
    for sub in &request.claims {
        spliced
            .add_node(&sub.claim.id, sub.claim.bucket)
            .map_err(|err| {
                (
                    AbstentionReason::ClaimOrBindingError {
                        code: err.code.into(),
                        detail: err.detail,
                        claim_id: Some(sub.claim.id.clone()),
                        receipt_role: Some(sub.receipt_role.clone()),
                    },
                    None,
                )
            })?;
    }
    if let Some(link) = request
        .links
        .iter()
        .find(|l| snapshot.book.bucket(&l.to).is_some())
    {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "CLAIM_LINK_INTO_BOOK".into(),
                detail: format!("{} -> {}", link.from, link.to),
                claim_id: Some(link.to.clone()),
                receipt_role: None,
            },
            None,
        ));
    }
    if let Some(link) = request
        .links
        .iter()
        .find(|l| !request.claims.iter().any(|s| s.claim.id == l.to))
    {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "CLAIM_LINK_UNKNOWN_TARGET".into(),
                detail: format!("{} -> {}", link.from, link.to),
                claim_id: Some(link.to.clone()),
                receipt_role: None,
            },
            None,
        ));
    }
    for sub in &request.claims {
        check_claim(&spliced, &request.links, &sub.claim).map_err(|err| {
            (
                AbstentionReason::ClaimOrBindingError {
                    code: err.code.into(),
                    detail: err.detail,
                    claim_id: Some(sub.claim.id.clone()),
                    receipt_role: Some(sub.receipt_role.clone()),
                },
                None,
            )
        })?;
    }

    // A6: Semantic task input shape validation (no duplicate record_ids, valid F_2 bits).
    validate_task_shapes(&request.task)?;

    // A7: Protected-output binding. The screened report table must equal the report records
    // of the protected output (host-supplied `protected_report_table` and any verified receipt
    // payload declaring `report_records`). A caller-substituted table never passes.
    check_protected_output_binding(request, &payload_protected)?;

    Ok(StageAValidated { slot_digests })
}

/// Parses protected report records from a JSON value: either an array of
/// `{record_id, report, readout}` objects or `{"records": [...]}` (strings only).
pub fn parse_protected_report_records_value(value: &Value) -> Result<ReportTable, String> {
    let items = match value {
        Value::Array(items) => items,
        Value::Object(obj) => match obj.get("records") {
            Some(Value::Array(items)) => items,
            _ => return Err("protected report records object must carry a 'records' array".into()),
        },
        _ => {
            return Err("protected report records must be an array or {\"records\": [...]}".into())
        }
    };
    if items.len() > MAX_RECORDS {
        return Err(format!(
            "protected report record count {} exceeds MAX_RECORDS ({MAX_RECORDS})",
            items.len()
        ));
    }
    let mut records = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let Value::Object(rec) = item else {
            return Err(format!("protected record [{idx}] must be an object"));
        };
        let field = |key: &str| -> Result<String, String> {
            match rec.get(key) {
                Some(Value::String(s)) => Ok(s.clone()),
                _ => Err(format!("protected record [{idx}].{key} must be a string")),
            }
        };
        records.push(BoundRecord {
            record_id: field("record_id")?,
            report: field("report")?,
            readout: field("readout")?,
        });
    }
    Ok(ReportTable { records })
}

/// Extracts protected report records declared by a verified receipt payload.
///
/// Only payloads that parse as a JSON object and declare `report_records`, or a non-empty
/// top-level `records` array whose entries all carry `report` and `readout`, are treated as
/// protected outputs; other payloads (for example check sources) yield `None`.
fn extract_payload_report_records(raw: &[u8]) -> Result<Option<ReportTable>, String> {
    let Ok(Value::Object(obj)) = serde_json::from_slice::<Value>(raw) else {
        return Ok(None);
    };
    if let Some(declared) = obj.get("report_records") {
        return parse_protected_report_records_value(declared).map(Some);
    }
    if let Some(Value::Array(items)) = obj.get("records") {
        let looks_like_report_records = !items.is_empty()
            && items
                .iter()
                .all(|it| it.get("report").is_some() && it.get("readout").is_some());
        if looks_like_report_records {
            return parse_protected_report_records_value(&Value::Array(items.clone())).map(Some);
        }
    }
    Ok(None)
}

fn check_protected_output_binding(
    request: &DescentGateRequest,
    payload_protected: &[(String, ReportTable)],
) -> Result<(), (AbstentionReason, Option<String>)> {
    let task_table = match &request.task {
        SemanticTask::ReportDescent(table) => Some(table),
        SemanticTask::Conjunction { report_table, .. } => Some(report_table),
        SemanticTask::ParityConsistency(_) => None,
    };
    let mut sources: Vec<(&str, &ReportTable)> = payload_protected
        .iter()
        .map(|(label, table)| (label.as_str(), table))
        .collect();
    if let Some(table) = &request.protected_report_table {
        sources.push(("protected_report_records", table));
    }
    for (label, protected) in sources {
        let detail = match task_table {
            None => Some(format!(
                "task kind does not screen the protected report records from {label} ({} records)",
                protected.records.len()
            )),
            Some(screened) if screened.records != protected.records => Some(format!(
                "screened report_table ({} records) differs from protected output records from {label} ({} records)",
                screened.records.len(),
                protected.records.len()
            )),
            Some(_) => None,
        };
        if let Some(detail) = detail {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "DESCENT_TASK_OUTPUT_MISMATCH".into(),
                    detail,
                    claim_id: None,
                    receipt_role: None,
                },
                None,
            ));
        }
    }
    Ok(())
}

fn validate_task_capacities(task: &SemanticTask) -> Result<(), (AbstentionReason, Option<String>)> {
    match task {
        SemanticTask::ReportDescent(table) => validate_report_capacity(table),
        SemanticTask::ParityConsistency(sys) => validate_parity_capacity(sys),
        SemanticTask::Conjunction {
            report_table,
            parity_system,
        } => {
            validate_report_capacity(report_table)?;
            validate_parity_capacity(parity_system)
        }
    }
}

fn validate_report_capacity(table: &ReportTable) -> Result<(), (AbstentionReason, Option<String>)> {
    let n = table.records.len();
    if n > MAX_RECORDS {
        return Err((
            AbstentionReason::OperationalRefused {
                code: "CAPACITY_EXCEEDED".into(),
                detail: format!("record count {n} exceeds MAX_RECORDS ({MAX_RECORDS})"),
            },
            None,
        ));
    }
    let n_u64 = u64::try_from(n).map_err(|_| {
        (
            AbstentionReason::OperationalRefused {
                code: "ARITHMETIC_OVERFLOW".into(),
                detail: "record count exceeds u64".into(),
            },
            None,
        )
    })?;
    let prev = n_u64.saturating_sub(1);
    let _pairs_twice = n_u64.checked_mul(prev).ok_or_else(|| {
        (
            AbstentionReason::OperationalRefused {
                code: "ARITHMETIC_OVERFLOW".into(),
                detail: "record pair count overflowed u64".into(),
            },
            None,
        )
    })?;
    Ok(())
}

fn validate_parity_capacity(sys: &ParitySystem) -> Result<(), (AbstentionReason, Option<String>)> {
    if sys.rows.len() > MAX_PARITY_ROWS || sys.num_cols > MAX_PARITY_COLS {
        return Err((
            AbstentionReason::OperationalRefused {
                code: "CAPACITY_EXCEEDED".into(),
                detail: format!(
                    "parity dimensions {}x{} exceed {}x{}",
                    sys.rows.len(),
                    sys.num_cols,
                    MAX_PARITY_ROWS,
                    MAX_PARITY_COLS
                ),
            },
            None,
        ));
    }
    Ok(())
}

fn validate_task_shapes(task: &SemanticTask) -> Result<(), (AbstentionReason, Option<String>)> {
    match task {
        SemanticTask::ReportDescent(table) => validate_report_shape(table),
        SemanticTask::ParityConsistency(sys) => validate_parity_shape(sys),
        SemanticTask::Conjunction {
            report_table,
            parity_system,
        } => {
            validate_report_shape(report_table)?;
            validate_parity_shape(parity_system)
        }
    }
}

fn validate_report_shape(table: &ReportTable) -> Result<(), (AbstentionReason, Option<String>)> {
    let mut seen_ids = BTreeSet::new();
    for rec in &table.records {
        if rec.record_id.trim().is_empty() {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "RECORD_INVENTORY_INVALID".into(),
                    detail: "record_id must be non-empty".into(),
                    claim_id: None,
                    receipt_role: None,
                },
                None,
            ));
        }
        if !seen_ids.insert(rec.record_id.as_str()) {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "RECORD_INVENTORY_INVALID".into(),
                    detail: format!("duplicate record_id '{}'", rec.record_id),
                    claim_id: None,
                    receipt_role: None,
                },
                None,
            ));
        }
    }
    Ok(())
}

fn validate_parity_shape(sys: &ParitySystem) -> Result<(), (AbstentionReason, Option<String>)> {
    if sys.rows.len() != sys.rhs.len() {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "PARITY_SYSTEM_INVALID".into(),
                detail: format!(
                    "parity rows len {} != rhs len {}",
                    sys.rows.len(),
                    sys.rhs.len()
                ),
                claim_id: None,
                receipt_role: None,
            },
            None,
        ));
    }
    for (r_idx, row) in sys.rows.iter().enumerate() {
        if row.len() != sys.num_cols {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "PARITY_SYSTEM_INVALID".into(),
                    detail: format!(
                        "parity row {r_idx} len {} != num_cols {}",
                        row.len(),
                        sys.num_cols
                    ),
                    claim_id: None,
                    receipt_role: None,
                },
                None,
            ));
        }
        if row.iter().any(|&bit| bit > 1) {
            return Err((
                AbstentionReason::ClaimOrBindingError {
                    code: "PARITY_SYSTEM_INVALID".into(),
                    detail: format!("parity row {r_idx} contains non-F_2 entry"),
                    claim_id: None,
                    receipt_role: None,
                },
                None,
            ));
        }
    }
    if sys.rhs.iter().any(|&bit| bit > 1) {
        return Err((
            AbstentionReason::ClaimOrBindingError {
                code: "PARITY_SYSTEM_INVALID".into(),
                detail: "parity rhs contains non-F_2 entry".into(),
                claim_id: None,
                receipt_role: None,
            },
            None,
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Stage B: Exact Semantic Decision (Report Descent & F_2 Parity Consistency)
// ---------------------------------------------------------------------------

/// Counts all unordered colliding pairs `(i, j)` (`0 <= i < j < n`) with
/// `q(i) == q(j)` and `a(i) != a(j)` using checked integer arithmetic.
pub fn count_unordered_residue_pairs(table: &ReportTable) -> Result<u64, AbstentionReason> {
    let n = table.records.len();
    let mut count = 0u64;
    for i in 0..n {
        let Some(left) = table.records.get(i) else {
            return Err(AbstentionReason::OperationalRefused {
                code: "INDEX_OUT_OF_BOUNDS".into(),
                detail: format!("record index {i} out of bounds"),
            });
        };
        let Some(j_start) = i.checked_add(1) else {
            return Err(AbstentionReason::OperationalRefused {
                code: "ARITHMETIC_OVERFLOW".into(),
                detail: "record scan index overflow".into(),
            });
        };
        for j in j_start..n {
            let Some(right) = table.records.get(j) else {
                return Err(AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: format!("record index {j} out of bounds"),
                });
            };
            if left.report == right.report && left.readout != right.readout {
                count =
                    count
                        .checked_add(1)
                        .ok_or_else(|| AbstentionReason::OperationalRefused {
                            code: "ARITHMETIC_OVERFLOW".into(),
                            detail: "residue count overflowed u64".into(),
                        })?;
            }
        }
    }
    Ok(count)
}

/// Encode the report table as `{"records": [{readout, record_id, report}]}`.
pub fn report_table_to_strict_jcs(table: &ReportTable) -> StrictJcsValue {
    let records = table
        .records
        .iter()
        .map(|rec| {
            StrictJcsValue::Object(vec![
                ("readout".into(), StrictJcsValue::string(&rec.readout)),
                ("record_id".into(), StrictJcsValue::string(&rec.record_id)),
                ("report".into(), StrictJcsValue::string(&rec.report)),
            ])
        })
        .collect();
    StrictJcsValue::Object(vec![("records".into(), StrictJcsValue::Array(records))])
}

fn f2_bit_jcs(bit: u8) -> Result<StrictJcsValue, StrictJcsError> {
    match bit {
        0 => Ok(StrictJcsValue::string("0")),
        1 => Ok(StrictJcsValue::string("1")),
        other => Err(StrictJcsError::InvalidDecimalString(format!(
            "parity bit must be 0 or 1, got {other}"
        ))),
    }
}

/// Encode the parity system with fields `num_cols`, `rhs` and `rows`.
pub fn parity_system_to_strict_jcs(sys: &ParitySystem) -> Result<StrictJcsValue, StrictJcsError> {
    let num_cols_dec = encode_usize_decimal(sys.num_cols)?;
    let mut rows_jcs = Vec::with_capacity(sys.rows.len());
    for row in &sys.rows {
        let mut bits = Vec::with_capacity(row.len());
        for &b in row {
            bits.push(f2_bit_jcs(b)?);
        }
        rows_jcs.push(StrictJcsValue::Array(bits));
    }
    let mut rhs_jcs = Vec::with_capacity(sys.rhs.len());
    for &b in &sys.rhs {
        rhs_jcs.push(f2_bit_jcs(b)?);
    }
    Ok(StrictJcsValue::Object(vec![
        ("num_cols".into(), StrictJcsValue::string(&num_cols_dec)),
        ("rhs".into(), StrictJcsValue::Array(rhs_jcs)),
        ("rows".into(), StrictJcsValue::Array(rows_jcs)),
    ]))
}

/// Encode a semantic task using its kind and task inputs.
pub fn semantic_task_to_strict_jcs(task: &SemanticTask) -> Result<StrictJcsValue, StrictJcsError> {
    Ok(match task {
        SemanticTask::ReportDescent(table) => StrictJcsValue::Object(vec![
            ("kind".into(), StrictJcsValue::string("ReportDescent")),
            ("report_table".into(), report_table_to_strict_jcs(table)),
        ]),
        SemanticTask::ParityConsistency(sys) => StrictJcsValue::Object(vec![
            ("kind".into(), StrictJcsValue::string("ParityConsistency")),
            ("parity_system".into(), parity_system_to_strict_jcs(sys)?),
        ]),
        SemanticTask::Conjunction {
            report_table,
            parity_system,
        } => StrictJcsValue::Object(vec![
            ("kind".into(), StrictJcsValue::string("Conjunction")),
            (
                "parity_system".into(),
                parity_system_to_strict_jcs(parity_system)?,
            ),
            (
                "report_table".into(),
                report_table_to_strict_jcs(report_table),
            ),
        ]),
    })
}

/// Hash the canonical report table with the report-descent domain tag.
pub fn compute_report_descent_input_sha256(table: &ReportTable) -> Result<String, StrictJcsError> {
    domain_separated_envelope_sha256(REPORT_DESCENT_INPUT_TAG, &report_table_to_strict_jcs(table))
}

/// Hash the canonical parity system with its input domain tag.
pub fn compute_parity_system_input_sha256(sys: &ParitySystem) -> Result<String, StrictJcsError> {
    domain_separated_envelope_sha256(PARITY_SYSTEM_INPUT_TAG, &parity_system_to_strict_jcs(sys)?)
}

/// Computes the domain-separated commitment over the whole normalized [`SemanticTask`]
/// (`SEMANTIC_TASK_INPUT_TAG`), used by repair receipts for initial and refined tasks.
pub fn compute_semantic_task_sha256(task: &SemanticTask) -> Result<String, StrictJcsError> {
    domain_separated_envelope_sha256(SEMANTIC_TASK_INPUT_TAG, &semantic_task_to_strict_jcs(task)?)
}

const fn bucket_wire_name(bucket: Bucket) -> &'static str {
    match bucket {
        Bucket::Derived => "DERIVED",
        Bucket::Owed => "OWED",
        Bucket::Imagined => "IMAGINED",
    }
}

/// Build the number-free wire tree for the full normalized acceptance request.
///
/// Covers `schema_tag`, `run_id`, `task_scope`, `pinned_dag_sha256`, every `pinned_inventory`
/// slot field, every claim field (`claim_id`, `bucket`, `holds_on`, `receipt {check, sha256}` or
/// `null`, `receipt_role`, `task_scope`), every `supplies_terms` link, the normalized `task`, and
/// `protected_report_records` (or `null`). Excludes only advisory `cache_hit`, raw
/// `receipt_files`, and the repair-only `allowed_channels` catalog.
pub fn normalized_request_to_strict_jcs(
    request: &DescentGateRequest,
) -> Result<StrictJcsValue, StrictJcsError> {
    let inventory = request
        .pinned_inventory
        .iter()
        .map(|slot| {
            StrictJcsValue::Object(vec![
                (
                    "check_path".into(),
                    StrictJcsValue::opt_string(&slot.check_path),
                ),
                ("claim_id".into(), StrictJcsValue::string(&slot.claim_id)),
                (
                    "expected_payload_sha256".into(),
                    StrictJcsValue::opt_string(&slot.expected_payload_sha256),
                ),
                (
                    "receipt_role".into(),
                    StrictJcsValue::string(&slot.receipt_role),
                ),
                (
                    "task_scope".into(),
                    StrictJcsValue::string(&slot.task_scope),
                ),
            ])
        })
        .collect();
    let claims = request
        .claims
        .iter()
        .map(|sub| {
            let receipt = match &sub.claim.receipt {
                None => StrictJcsValue::Null,
                Some(rec) => StrictJcsValue::Object(vec![
                    ("check".into(), StrictJcsValue::string(rec.check())),
                    ("sha256".into(), StrictJcsValue::string(rec.sha256())),
                ]),
            };
            StrictJcsValue::Object(vec![
                (
                    "bucket".into(),
                    StrictJcsValue::string(bucket_wire_name(sub.claim.bucket)),
                ),
                ("claim_id".into(), StrictJcsValue::string(&sub.claim.id)),
                (
                    "holds_on".into(),
                    StrictJcsValue::Array(
                        sub.claim
                            .holds_on
                            .ids()
                            .iter()
                            .map(StrictJcsValue::string)
                            .collect(),
                    ),
                ),
                ("receipt".into(), receipt),
                (
                    "receipt_role".into(),
                    StrictJcsValue::string(&sub.receipt_role),
                ),
                ("task_scope".into(), StrictJcsValue::string(&sub.task_scope)),
            ])
        })
        .collect();
    let links = request
        .links
        .iter()
        .map(|l| {
            StrictJcsValue::Object(vec![
                ("from".into(), StrictJcsValue::string(&l.from)),
                ("to".into(), StrictJcsValue::string(&l.to)),
            ])
        })
        .collect();
    let protected = match &request.protected_report_table {
        None => StrictJcsValue::Null,
        Some(table) => report_table_to_strict_jcs(table),
    };
    Ok(StrictJcsValue::Object(vec![
        ("claims".into(), StrictJcsValue::Array(claims)),
        ("links".into(), StrictJcsValue::Array(links)),
        (
            "pinned_dag_sha256".into(),
            StrictJcsValue::string(&request.pinned_dag_sha256),
        ),
        ("pinned_inventory".into(), StrictJcsValue::Array(inventory)),
        ("protected_report_records".into(), protected),
        ("run_id".into(), StrictJcsValue::string(&request.run_id)),
        (
            "schema_tag".into(),
            StrictJcsValue::string(REQUEST_COMMITMENT_TAG),
        ),
        ("task".into(), semantic_task_to_strict_jcs(&request.task)?),
        (
            "task_scope".into(),
            StrictJcsValue::string(&request.task_scope),
        ),
    ]))
}

/// Hash the request tag, a zero separator and the canonical bytes of the normalized request.
pub fn compute_request_sha256(request: &DescentGateRequest) -> Result<String, StrictJcsError> {
    domain_separated_envelope_sha256(
        REQUEST_COMMITMENT_TAG,
        &normalized_request_to_strict_jcs(request)?,
    )
}

/// Hash the canonical allowed channel with its channel domain tag.
pub fn compute_allowed_channel_sha256(ch: &AllowedChannel) -> Result<String, StrictJcsError> {
    domain_separated_envelope_sha256(ALLOWED_CHANNEL_TAG, &ch.to_strict_jcs())
}

/// Decides report descent on a Stage-A-validated [`ReportTable`].
///
/// Positive: image-scoped [`FactorWitnessV1`] (`rows` in first-occurrence order,
/// `[]` when `n = 0`, `lookup` returns `None` outside observed image).
/// Negative: lexicographically first [`MinResidueWitness`] `(i, j)` (`i < j`).
fn decide_report_descent(
    request: &DescentGateRequest,
    request_sha256: &str,
    table: &ReportTable,
    slot_digests: &[SlotDigestRecord],
) -> Result<Result<FactorWitnessV1, MinResidueWitness>, AbstentionReason> {
    let n = table.records.len();
    for i in 0..n {
        let Some(left) = table.records.get(i) else {
            return Err(AbstentionReason::OperationalRefused {
                code: "INDEX_OUT_OF_BOUNDS".into(),
                detail: format!("record index {i} out of bounds"),
            });
        };
        let Some(j_start) = i.checked_add(1) else {
            return Err(AbstentionReason::OperationalRefused {
                code: "ARITHMETIC_OVERFLOW".into(),
                detail: "pair index overflow".into(),
            });
        };
        for j in j_start..n {
            let Some(right) = table.records.get(j) else {
                return Err(AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: format!("record index {j} out of bounds"),
                });
            };
            if left.report == right.report && left.readout != right.readout {
                let left_index =
                    encode_usize_decimal(i).map_err(|e| AbstentionReason::OperationalRefused {
                        code: e.code().into(),
                        detail: e.to_string(),
                    })?;
                let right_index =
                    encode_usize_decimal(j).map_err(|e| AbstentionReason::OperationalRefused {
                        code: e.code().into(),
                        detail: e.to_string(),
                    })?;
                return Ok(Err(MinResidueWitness {
                    left_index,
                    right_index,
                    left_record_id: left.record_id.clone(),
                    right_record_id: right.record_id.clone(),
                    shared_report: left.report.clone(),
                    left_readout: left.readout.clone(),
                    right_readout: right.readout.clone(),
                }));
            }
        }
    }

    // Fibre-constant: collect image-scoped rows in first-occurrence order.
    let mut seen_reports: BTreeSet<&str> = BTreeSet::new();
    let mut rows: Vec<FactorRow> = Vec::new();
    for rec in &table.records {
        if seen_reports.insert(rec.report.as_str()) {
            rows.push(FactorRow {
                report: rec.report.clone(),
                readout: rec.readout.clone(),
            });
        }
    }
    let task_input_sha256 = compute_report_descent_input_sha256(table).map_err(|e| {
        AbstentionReason::OperationalRefused {
            code: e.code().into(),
            detail: e.to_string(),
        }
    })?;
    let witness = FactorWitnessV1::build(
        request.run_id.clone(),
        request.task_scope.clone(),
        request.pinned_dag_sha256.clone(),
        task_input_sha256,
        request_sha256.to_owned(),
        n,
        rows,
        slot_digests.to_vec(),
    )
    .map_err(|e| AbstentionReason::OperationalRefused {
        code: e.code().into(),
        detail: e.to_string(),
    })?;

    // Independent self-check on every observed record.
    for rec in &table.records {
        if witness.lookup(&rec.report) != Some(rec.readout.as_str()) {
            return Err(AbstentionReason::OperationalRefused {
                code: "FACTOR_SELF_CHECK_FAILED".into(),
                detail: format!("factor witness disagreed on record {}", rec.record_id),
            });
        }
    }
    Ok(Ok(witness))
}

/// Checks whether an F_2 linear system `A x = b` is consistent using exact bit Gaussian elimination.
fn f2_system_is_consistent(
    num_cols: usize,
    rows: &[Vec<u8>],
    rhs: &[u8],
) -> Result<bool, AbstentionReason> {
    let m = rows.len();
    if m != rhs.len() {
        return Err(AbstentionReason::OperationalRefused {
            code: "F2_SHAPE_INTERNAL".into(),
            detail: "rows and rhs lengths disagree".into(),
        });
    }
    let mut mat = rows.to_vec();
    let mut b = rhs.to_vec();
    let mut pivot_row = 0usize;

    for col in 0..num_cols {
        let mut found = None;
        for r in pivot_row..m {
            let bit = mat
                .get(r)
                .and_then(|row| row.get(col))
                .copied()
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: "F_2 matrix index out of bounds".into(),
                })?;
            if bit == 1 {
                found = Some(r);
                break;
            }
        }
        let Some(p) = found else {
            continue;
        };
        if p != pivot_row {
            mat.swap(p, pivot_row);
            b.swap(p, pivot_row);
        }
        let pivot_vec =
            mat.get(pivot_row)
                .cloned()
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: "pivot row missing".into(),
                })?;
        let pivot_rhs =
            b.get(pivot_row)
                .copied()
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: "pivot rhs missing".into(),
                })?;
        for r in 0..m {
            if r == pivot_row {
                continue;
            }
            let entry = mat
                .get(r)
                .and_then(|row| row.get(col))
                .copied()
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: "elimination index out of bounds".into(),
                })?;
            if entry == 1 {
                let target_row =
                    mat.get_mut(r)
                        .ok_or_else(|| AbstentionReason::OperationalRefused {
                            code: "INDEX_OUT_OF_BOUNDS".into(),
                            detail: "target row missing".into(),
                        })?;
                for c in col..num_cols {
                    let pv = pivot_vec.get(c).copied().ok_or_else(|| {
                        AbstentionReason::OperationalRefused {
                            code: "INDEX_OUT_OF_BOUNDS".into(),
                            detail: "pivot col missing".into(),
                        }
                    })?;
                    let cell = target_row.get_mut(c).ok_or_else(|| {
                        AbstentionReason::OperationalRefused {
                            code: "INDEX_OUT_OF_BOUNDS".into(),
                            detail: "target col missing".into(),
                        }
                    })?;
                    *cell ^= pv;
                }
                let target_b =
                    b.get_mut(r)
                        .ok_or_else(|| AbstentionReason::OperationalRefused {
                            code: "INDEX_OUT_OF_BOUNDS".into(),
                            detail: "target rhs missing".into(),
                        })?;
                *target_b ^= pivot_rhs;
            }
        }
        pivot_row =
            pivot_row
                .checked_add(1)
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "ARITHMETIC_OVERFLOW".into(),
                    detail: "pivot row overflow".into(),
                })?;
        if pivot_row == m {
            break;
        }
    }

    for r in pivot_row..m {
        let row_all_zero = mat
            .get(r)
            .map(|row| row.iter().all(|&v| v == 0))
            .ok_or_else(|| AbstentionReason::OperationalRefused {
                code: "INDEX_OUT_OF_BOUNDS".into(),
                detail: "consistency row missing".into(),
            })?;
        let rhs_val = b
            .get(r)
            .copied()
            .ok_or_else(|| AbstentionReason::OperationalRefused {
                code: "INDEX_OUT_OF_BOUNDS".into(),
                detail: "consistency rhs missing".into(),
            })?;
        if row_all_zero && rhs_val == 1 {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Computes the UNIQUE lexicographically smallest bit vector `v in {0, 1}^{num_cols}`
/// (with `0 < 1` compared from coordinate `0` upward) satisfying `rows * v = rhs (mod 2)`,
/// or `None` if the system is inconsistent.
fn lex_first_f2_solution(
    num_cols: usize,
    rows: &[Vec<u8>],
    rhs: &[u8],
) -> Result<Option<Vec<u8>>, AbstentionReason> {
    if !f2_system_is_consistent(num_cols, rows, rhs)? {
        return Ok(None);
    }
    let mut work_rows = rows.to_vec();
    let mut work_rhs = rhs.to_vec();
    let mut sol = Vec::with_capacity(num_cols);

    for col in 0..num_cols {
        let mut unit = vec![0u8; num_cols];
        let slot = unit
            .get_mut(col)
            .ok_or_else(|| AbstentionReason::OperationalRefused {
                code: "INDEX_OUT_OF_BOUNDS".into(),
                detail: "unit row index out of bounds".into(),
            })?;
        *slot = 1;
        work_rows.push(unit);
        work_rhs.push(0u8);
        if f2_system_is_consistent(num_cols, &work_rows, &work_rhs)? {
            sol.push(0u8);
        } else {
            let last_b =
                work_rhs
                    .last_mut()
                    .ok_or_else(|| AbstentionReason::OperationalRefused {
                        code: "INDEX_OUT_OF_BOUNDS".into(),
                        detail: "missing rhs pin".into(),
                    })?;
            *last_b = 1u8;
            sol.push(1u8);
        }
    }
    Ok(Some(sol))
}

/// Independently verifies `A x = b (mod 2)` over `F_2`.
pub fn verify_parity_solution(sys: &ParitySystem, x: &[u8]) -> bool {
    if x.len() != sys.num_cols || x.iter().any(|&bit| bit > 1) || sys.rows.len() != sys.rhs.len() {
        return false;
    }
    for (row, &target) in sys.rows.iter().zip(sys.rhs.iter()) {
        if row.len() != sys.num_cols {
            return false;
        }
        let mut acc = 0u8;
        for (&a, &v) in row.iter().zip(x.iter()) {
            acc ^= a & v;
        }
        if acc != target {
            return false;
        }
    }
    true
}

/// Independently verifies `w^T A = 0 (mod 2)` and `w^T b = 1 (mod 2)` over `F_2`.
pub fn verify_parity_dual_mask(sys: &ParitySystem, w: &[u8]) -> bool {
    let m = sys.rows.len();
    if w.len() != m || w.iter().any(|&bit| bit > 1) || sys.rhs.len() != m {
        return false;
    }
    for col in 0..sys.num_cols {
        let mut col_sum = 0u8;
        for r in 0..m {
            let Some(&wr) = w.get(r) else {
                return false;
            };
            let Some(a_rc) = sys.rows.get(r).and_then(|row| row.get(col)).copied() else {
                return false;
            };
            col_sum ^= wr & a_rc;
        }
        if col_sum != 0 {
            return false;
        }
    }
    let mut rhs_sum = 0u8;
    for (&wr, &br) in w.iter().zip(sys.rhs.iter()) {
        rhs_sum ^= wr & br;
    }
    rhs_sum == 1
}

/// Decides F_2 parity consistency on a Stage-A-validated [`ParitySystem`].
///
/// Positive: lex-first checked [`ParitySolutionWitnessV1`] (`A x = b`).
/// Negative: lex-first checked [`ParityDualMaskWitness`] (`w^T A = 0, w^T b = 1`).
fn decide_parity_consistency(
    request: &DescentGateRequest,
    request_sha256: &str,
    sys: &ParitySystem,
    slot_digests: &[SlotDigestRecord],
) -> Result<Result<ParitySolutionWitnessV1, ParityDualMaskWitness>, AbstentionReason> {
    if let Some(solution) = lex_first_f2_solution(sys.num_cols, &sys.rows, &sys.rhs)? {
        if !verify_parity_solution(sys, &solution) {
            return Err(AbstentionReason::OperationalRefused {
                code: "PARITY_SOLUTION_SELF_CHECK_FAILED".into(),
                detail: "computed F_2 solution failed A x = b re-verification".into(),
            });
        }
        let task_input_sha256 = compute_parity_system_input_sha256(sys).map_err(|e| {
            AbstentionReason::OperationalRefused {
                code: e.code().into(),
                detail: e.to_string(),
            }
        })?;
        let witness = ParitySolutionWitnessV1::build(
            request.run_id.clone(),
            request.task_scope.clone(),
            request.pinned_dag_sha256.clone(),
            task_input_sha256,
            request_sha256.to_owned(),
            sys.rows.len(),
            sys.num_cols,
            &solution,
            slot_digests.to_vec(),
        )
        .map_err(|e| AbstentionReason::OperationalRefused {
            code: e.code().into(),
            detail: e.to_string(),
        })?;
        return Ok(Ok(witness));
    }

    // Inconsistent: solve dual system [A^T; b^T] w = [0; 1] for lex-first dual mask w in {0,1}^m.
    let m = sys.rows.len();
    let dual_eq_count =
        sys.num_cols
            .checked_add(1)
            .ok_or_else(|| AbstentionReason::OperationalRefused {
                code: "ARITHMETIC_OVERFLOW".into(),
                detail: "dual system row count overflow".into(),
            })?;
    let mut dual_rows = Vec::with_capacity(dual_eq_count);
    let mut dual_rhs = Vec::with_capacity(dual_eq_count);
    for col in 0..sys.num_cols {
        let mut row_t = Vec::with_capacity(m);
        for r in 0..m {
            let val = sys
                .rows
                .get(r)
                .and_then(|row| row.get(col))
                .copied()
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "INDEX_OUT_OF_BOUNDS".into(),
                    detail: "transpose index out of bounds".into(),
                })?;
            row_t.push(val);
        }
        dual_rows.push(row_t);
        dual_rhs.push(0u8);
    }
    dual_rows.push(sys.rhs.clone());
    dual_rhs.push(1u8);

    let Some(mask) = lex_first_f2_solution(m, &dual_rows, &dual_rhs)? else {
        return Err(AbstentionReason::OperationalRefused {
            code: "PARITY_DUAL_MASK_UNFOUND".into(),
            detail: "inconsistent F_2 system lacked dual mask (internal contradiction)".into(),
        });
    };
    if !verify_parity_dual_mask(sys, &mask) {
        return Err(AbstentionReason::OperationalRefused {
            code: "PARITY_DUAL_SELF_CHECK_FAILED".into(),
            detail: "computed F_2 dual mask failed w^T A = 0 and w^T b = 1".into(),
        });
    }

    let mut mask_bits = Vec::with_capacity(m);
    let mut active_row_indices = Vec::new();
    for (idx, &bit) in mask.iter().enumerate() {
        mask_bits.push(if bit == 0 { "0".into() } else { "1".into() });
        if bit == 1 {
            let idx_dec =
                encode_usize_decimal(idx).map_err(|e| AbstentionReason::OperationalRefused {
                    code: e.code().into(),
                    detail: e.to_string(),
                })?;
            active_row_indices.push(idx_dec);
        }
    }
    let num_rows = encode_usize_decimal(m).map_err(|e| AbstentionReason::OperationalRefused {
        code: e.code().into(),
        detail: e.to_string(),
    })?;
    let num_cols =
        encode_usize_decimal(sys.num_cols).map_err(|e| AbstentionReason::OperationalRefused {
            code: e.code().into(),
            detail: e.to_string(),
        })?;
    Ok(Err(ParityDualMaskWitness {
        num_rows,
        num_cols,
        mask_bits,
        active_row_indices,
    }))
}

/// Authoritative Stage A -> Stage B gate decision function.
pub fn evaluate_descent_gate(
    request: &DescentGateRequest,
    snapshot: &PinnedTermsSnapshot,
    reader: &dyn ReceiptByteReader,
) -> GateDecision {
    let validated = match validate_stage_a(request, snapshot, reader) {
        Ok(v) => v,
        Err((reason, observed_sha)) => return refuse_decision(request, reason, observed_sha),
    };
    let request_sha256 = match compute_request_sha256(request) {
        Ok(sha) => sha,
        Err(err) => {
            return refuse_decision(
                request,
                AbstentionReason::OperationalRefused {
                    code: err.code().into(),
                    detail: err.to_string(),
                },
                None,
            )
        }
    };
    let request_sha256 = request_sha256.as_str();

    match &request.task {
        SemanticTask::ReportDescent(table) => {
            match decide_report_descent(request, request_sha256, table, &validated.slot_digests) {
                Ok(Ok(factor)) => GateDecision::Admitted {
                    certificate: PositiveCertificate::ReportFactor(factor),
                },
                Ok(Err(min_residue)) => refuse_decision(
                    request,
                    AbstentionReason::SemanticObstruction {
                        obstruction: SemanticObstruction::ReportResidue(min_residue),
                    },
                    None,
                ),
                Err(op_err) => refuse_decision(request, op_err, None),
            }
        }
        SemanticTask::ParityConsistency(sys) => {
            match decide_parity_consistency(request, request_sha256, sys, &validated.slot_digests) {
                Ok(Ok(sol)) => GateDecision::Admitted {
                    certificate: PositiveCertificate::ParitySolution(sol),
                },
                Ok(Err(dual)) => refuse_decision(
                    request,
                    AbstentionReason::SemanticObstruction {
                        obstruction: SemanticObstruction::ParityDualMask(dual),
                    },
                    None,
                ),
                Err(op_err) => refuse_decision(request, op_err, None),
            }
        }
        SemanticTask::Conjunction {
            report_table,
            parity_system,
        } => {
            let factor = match decide_report_descent(
                request,
                request_sha256,
                report_table,
                &validated.slot_digests,
            ) {
                Ok(Ok(f)) => f,
                Ok(Err(min_residue)) => {
                    return refuse_decision(
                        request,
                        AbstentionReason::SemanticObstruction {
                            obstruction: SemanticObstruction::ReportResidue(min_residue),
                        },
                        None,
                    );
                }
                Err(op_err) => return refuse_decision(request, op_err, None),
            };
            let parity = match decide_parity_consistency(
                request,
                request_sha256,
                parity_system,
                &validated.slot_digests,
            ) {
                Ok(Ok(p)) => p,
                Ok(Err(dual)) => {
                    return refuse_decision(
                        request,
                        AbstentionReason::SemanticObstruction {
                            obstruction: SemanticObstruction::ParityDualMask(dual),
                        },
                        None,
                    );
                }
                Err(op_err) => return refuse_decision(request, op_err, None),
            };
            match ConjunctionWitnessV1::build(factor, parity) {
                Ok(conj) => GateDecision::Admitted {
                    certificate: PositiveCertificate::Conjunction(conj),
                },
                Err(err) => refuse_decision(
                    request,
                    AbstentionReason::OperationalRefused {
                        code: err.code().into(),
                        detail: err.to_string(),
                    },
                    None,
                ),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Live Obstruction-to-Repair Cycle (Connecting Test 1c -> Test 4)
// ---------------------------------------------------------------------------

/// Length-delimited pairing of existing coarse report `q` with appended separating channel `ch`
/// so distinct `(q, ch)` pairs can never collide via separator ambiguity.
pub fn refine_report_with_channel(
    base_report: &str,
    channel_id: &str,
    channel_val: &str,
) -> Result<String, AbstentionReason> {
    let q_len = encode_usize_decimal(base_report.len()).map_err(|e| {
        AbstentionReason::OperationalRefused {
            code: e.code().into(),
            detail: e.to_string(),
        }
    })?;
    let cid_len = encode_usize_decimal(channel_id.len()).map_err(|e| {
        AbstentionReason::OperationalRefused {
            code: e.code().into(),
            detail: e.to_string(),
        }
    })?;
    Ok(format!(
        "pair({q_len}:{base_report},{cid_len}:{channel_id}={channel_val})"
    ))
}

/// Constructive Test 1c (`DER-15020`) decreasing-multiplicity alternating-bit channel:
/// inside every colliding report fibre, groups records by readout class, sorts readout
/// classes by decreasing multiplicity (ties broken by first-occurrence order), and assigns
/// alternating bits `"0"`, `"1"`, `"0"`, `"1"`, ... so `2 R' <= R`.
pub fn construct_alternating_separating_channel(
    channel_id: impl Into<String>,
    table: &ReportTable,
) -> Result<AllowedChannel, AbstentionReason> {
    let mut fibres: BTreeMap<&str, Vec<&BoundRecord>> = BTreeMap::new();
    for rec in &table.records {
        fibres.entry(rec.report.as_str()).or_default().push(rec);
    }
    let mut values = BTreeMap::new();
    for (_report, members) in fibres {
        let mut class_order: Vec<&str> = Vec::new();
        let mut class_counts: BTreeMap<&str, u64> = BTreeMap::new();
        for rec in &members {
            if !class_counts.contains_key(rec.readout.as_str()) {
                class_order.push(rec.readout.as_str());
            }
            let entry = class_counts.entry(rec.readout.as_str()).or_insert(0);
            *entry = entry
                .checked_add(1)
                .ok_or_else(|| AbstentionReason::OperationalRefused {
                    code: "ARITHMETIC_OVERFLOW".into(),
                    detail: "fibre class multiplicity overflow".into(),
                })?;
        }
        // Sort readout classes by decreasing multiplicity, breaking ties by first occurrence.
        let mut ranked: Vec<(u64, usize, &str)> = class_order
            .iter()
            .enumerate()
            .map(|(ord, &readout)| {
                let count = class_counts.get(readout).copied().unwrap_or(0);
                (count, ord, readout)
            })
            .collect();
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

        let mut bit_by_readout: BTreeMap<&str, &'static str> = BTreeMap::new();
        for (rank_idx, (_cnt, _ord, readout)) in ranked.iter().enumerate() {
            let bit = if rank_idx % 2 == 0 { "0" } else { "1" };
            bit_by_readout.insert(*readout, bit);
        }
        for rec in members {
            let bit = bit_by_readout
                .get(rec.readout.as_str())
                .copied()
                .unwrap_or("0");
            values.insert(rec.record_id.clone(), bit.into());
        }
    }
    Ok(AllowedChannel {
        channel_id: channel_id.into(),
        rule_name: "decreasing_multiplicity_alternating_bit".into(),
        values,
    })
}

fn apply_channel_to_table(
    table: &ReportTable,
    channel: &AllowedChannel,
) -> Result<ReportTable, AbstentionReason> {
    if channel.channel_id.trim().is_empty() {
        return Err(AbstentionReason::ClaimOrBindingError {
            code: "CHANNEL_INVALID".into(),
            detail: "allowed channel_id must be non-empty".into(),
            claim_id: None,
            receipt_role: None,
        });
    }
    let mut refined = Vec::with_capacity(table.records.len());
    for rec in &table.records {
        let Some(ch_val) = channel.values.get(&rec.record_id) else {
            return Err(AbstentionReason::ClaimOrBindingError {
                code: "CHANNEL_INCOMPLETE".into(),
                detail: format!(
                    "allowed channel '{}' missing value for record '{}'",
                    channel.channel_id, rec.record_id
                ),
                claim_id: None,
                receipt_role: None,
            });
        };
        let refined_report = refine_report_with_channel(&rec.report, &channel.channel_id, ch_val)?;
        refined.push(BoundRecord {
            record_id: rec.record_id.clone(),
            report: refined_report,
            readout: rec.readout.clone(),
        });
    }
    Ok(ReportTable { records: refined })
}

/// Executes one complete live obstruction-to-repair cycle:
/// 1. Evaluates the initial presentation through Stage A + Stage B.
/// 2. Requires a checked Stage B `MinResidue` obstruction (never fabricating one on Stage A error).
/// 3. Selects the allowed separating channel from `allowed_channels` that separates the
///    witnessed `MinResidue` pair and achieves the lowest refined residue count (`R' < R_0`).
/// 4. Re-checks the refined presentation through the full authoritative Stage A + Stage B gate.
/// 5. Emits a domain-separated [`RepairProgressReceiptV1`] binding before/after counts and decision.
pub fn run_obstruction_to_repair_cycle(
    request: &DescentGateRequest,
    allowed_channels: &[AllowedChannel],
    snapshot: &PinnedTermsSnapshot,
    reader: &dyn ReceiptByteReader,
) -> Result<RepairProgressReceiptV1, GateDecision> {
    if allowed_channels.len() > MAX_ALLOWED_CHANNELS {
        return Err(refuse_decision(
            request,
            AbstentionReason::OperationalRefused {
                code: "CAPACITY_EXCEEDED".into(),
                detail: format!(
                    "allowed channel catalog size {} exceeds {}",
                    allowed_channels.len(),
                    MAX_ALLOWED_CHANNELS
                ),
            },
            None,
        ));
    }

    let mut seen_channel_ids: BTreeSet<&str> = BTreeSet::new();
    for ch in allowed_channels {
        if !seen_channel_ids.insert(ch.channel_id.as_str()) {
            return Err(refuse_decision(
                request,
                AbstentionReason::OperationalRefused {
                    code: "DUPLICATE_ALLOWED_CHANNEL_ID".into(),
                    detail: format!(
                        "duplicate channel_id '{}' in allowed_channels catalog",
                        ch.channel_id
                    ),
                },
                None,
            ));
        }
    }

    let initial_decision = evaluate_descent_gate(request, snapshot, reader);
    let initial_obstruction = match initial_decision {
        GateDecision::Refused { ref receipt } => match &receipt.reason {
            AbstentionReason::SemanticObstruction {
                obstruction: SemanticObstruction::ReportResidue(min_res),
            } => min_res.clone(),
            _ => return Err(initial_decision),
        },
        GateDecision::Admitted { .. } => {
            return Err(refuse_decision(
                request,
                AbstentionReason::OperationalRefused {
                    code: "NO_OBSTRUCTION_TO_REPAIR".into(),
                    detail:
                        "initial presentation already admitted; repair cycle requires ReportResidue"
                            .into(),
                },
                None,
            ));
        }
    };

    let base_table = match &request.task {
        SemanticTask::ReportDescent(t) => t,
        SemanticTask::Conjunction { report_table, .. } => report_table,
        SemanticTask::ParityConsistency(_) => {
            return Err(refuse_decision(
                request,
                AbstentionReason::OperationalRefused {
                    code: "REPAIR_TASK_UNSUPPORTED".into(),
                    detail: "separating-channel repair applies to report-descent tasks".into(),
                },
                None,
            ));
        }
    };

    let initial_residue_count = count_unordered_residue_pairs(base_table)
        .map_err(|err| refuse_decision(request, err, None))?;

    let mut best_choice: Option<(u64, bool, &AllowedChannel, ReportTable)> = None;
    for ch in allowed_channels {
        let refined_table = match apply_channel_to_table(base_table, ch) {
            Ok(t) => t,
            Err(_) => continue,
        };
        let refined_count = count_unordered_residue_pairs(&refined_table)
            .map_err(|err| refuse_decision(request, err, None))?;
        if refined_count >= initial_residue_count {
            continue;
        }
        let separates_initial = ch.values.get(&initial_obstruction.left_record_id)
            != ch.values.get(&initial_obstruction.right_record_id);
        let take = match &best_choice {
            None => true,
            Some((best_count, best_sep, _, _)) => {
                refined_count < *best_count
                    || (refined_count == *best_count && separates_initial && !*best_sep)
            }
        };
        if take {
            best_choice = Some((refined_count, separates_initial, ch, refined_table));
        }
    }

    let Some((refined_residue_count, _, selected_channel, _refined_table)) = best_choice else {
        return Err(refuse_decision(
            request,
            AbstentionReason::OperationalRefused {
                code: "NO_ALLOWED_SEPARATING_CHANNEL".into(),
                detail: "no channel in the allowed catalog strictly reduced the witnessed report residue"
                    .into(),
            },
            None,
        ));
    };

    let as_refusal = |e: StrictJcsError| {
        refuse_decision(
            request,
            AbstentionReason::OperationalRefused {
                code: e.code().into(),
                detail: e.to_string(),
            },
            None,
        )
    };
    let refined_request = refine_request_with_channel(request, selected_channel)
        .map_err(|reason| refuse_decision(request, reason, None))?;
    let refined_decision = evaluate_descent_gate(&refined_request, snapshot, reader);

    RepairProgressReceiptV1::build(RepairProgressInputs {
        run_id: request.run_id.clone(),
        task_scope: request.task_scope.clone(),
        pinned_dag_sha256: request.pinned_dag_sha256.clone(),
        initial_request_sha256: compute_request_sha256(request).map_err(as_refusal)?,
        initial_task_input_sha256: compute_semantic_task_sha256(&request.task)
            .map_err(as_refusal)?,
        initial_residue_count,
        initial_obstruction,
        selected_channel: selected_channel.clone(),
        refined_request_sha256: compute_request_sha256(&refined_request).map_err(as_refusal)?,
        refined_task_input_sha256: compute_semantic_task_sha256(&refined_request.task)
            .map_err(as_refusal)?,
        refined_residue_count,
        refined_decision,
    })
    .map_err(as_refusal)
}

/// Builds the refined request for `channel`: the task's report table (and the protected
/// output records, when present) are refined record-by-record with the channel symbol, so
/// the refined presentation stays bound to the same protected output.
pub fn refine_request_with_channel(
    request: &DescentGateRequest,
    channel: &AllowedChannel,
) -> Result<DescentGateRequest, AbstentionReason> {
    let mut refined_request = request.clone();
    refined_request.task = match &request.task {
        SemanticTask::ReportDescent(table) => {
            SemanticTask::ReportDescent(apply_channel_to_table(table, channel)?)
        }
        SemanticTask::Conjunction {
            report_table,
            parity_system,
        } => SemanticTask::Conjunction {
            report_table: apply_channel_to_table(report_table, channel)?,
            parity_system: parity_system.clone(),
        },
        SemanticTask::ParityConsistency(_) => {
            return Err(AbstentionReason::OperationalRefused {
                code: "REPAIR_TASK_UNSUPPORTED".into(),
                detail: "separating-channel repair applies to report-descent tasks".into(),
            })
        }
    };
    refined_request.protected_report_table = match &request.protected_report_table {
        None => None,
        Some(table) => Some(apply_channel_to_table(table, channel)?),
    };
    Ok(refined_request)
}

// ---------------------------------------------------------------------------
// Strict Wire JSON Decoding & Support Entry Points (for Python / hella.py)
// ---------------------------------------------------------------------------

fn jcs_obj<'a>(
    value: &'a StrictJcsValue,
    label: &str,
) -> Result<BTreeMap<&'a str, &'a StrictJcsValue>, String> {
    let StrictJcsValue::Object(pairs) = value else {
        return Err(format!("{label} must be a JSON object"));
    };
    let mut map = BTreeMap::new();
    for (k, v) in pairs {
        map.insert(k.as_str(), v);
    }
    Ok(map)
}

fn jcs_str<'a>(map: &BTreeMap<&'a str, &'a StrictJcsValue>, key: &str) -> Result<&'a str, String> {
    match map.get(key) {
        Some(StrictJcsValue::String(s)) => Ok(s.as_str()),
        _ => Err(format!("field '{key}' must be a string")),
    }
}

fn jcs_opt_str<'a>(
    map: &BTreeMap<&'a str, &'a StrictJcsValue>,
    key: &str,
) -> Result<Option<String>, String> {
    match map.get(key) {
        None | Some(StrictJcsValue::Null) => Ok(None),
        Some(StrictJcsValue::String(s)) => Ok(Some(s.clone())),
        _ => Err(format!("field '{key}' must be a string or null")),
    }
}

fn jcs_bool(
    map: &BTreeMap<&str, &StrictJcsValue>,
    key: &str,
    default: bool,
) -> Result<bool, String> {
    match map.get(key) {
        None => Ok(default),
        Some(StrictJcsValue::Bool(b)) => Ok(*b),
        _ => Err(format!("field '{key}' must be a boolean")),
    }
}

fn jcs_array<'a>(
    map: &BTreeMap<&'a str, &'a StrictJcsValue>,
    key: &str,
) -> Result<&'a [StrictJcsValue], String> {
    match map.get(key) {
        Some(StrictJcsValue::Array(items)) => Ok(items.as_slice()),
        _ => Err(format!("field '{key}' must be an array")),
    }
}

fn parse_bit_string(value: &StrictJcsValue, label: &str) -> Result<u8, String> {
    match value {
        StrictJcsValue::String(s) if s == "0" => Ok(0),
        StrictJcsValue::String(s) if s == "1" => Ok(1),
        _ => Err(format!(
            "{label} must be canonical bit string \"0\" or \"1\""
        )),
    }
}

fn parse_report_table_jcs(value: &StrictJcsValue) -> Result<ReportTable, String> {
    let obj = jcs_obj(value, "report_table")?;
    let items = jcs_array(&obj, "records")?;
    let mut records = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let rec = jcs_obj(item, &format!("records[{idx}]"))?;
        records.push(BoundRecord {
            record_id: jcs_str(&rec, "record_id")?.to_owned(),
            report: jcs_str(&rec, "report")?.to_owned(),
            readout: jcs_str(&rec, "readout")?.to_owned(),
        });
    }
    Ok(ReportTable { records })
}

fn parse_parity_system_jcs(value: &StrictJcsValue) -> Result<ParitySystem, String> {
    let obj = jcs_obj(value, "parity_system")?;
    let num_cols_str = jcs_str(&obj, "num_cols")?;
    let num_cols = parse_usize_decimal(num_cols_str).map_err(|e| e.to_string())?;
    let raw_rows = jcs_array(&obj, "rows")?;
    let raw_rhs = jcs_array(&obj, "rhs")?;
    let mut rows = Vec::with_capacity(raw_rows.len());
    for (r_idx, row_val) in raw_rows.iter().enumerate() {
        let StrictJcsValue::Array(cells) = row_val else {
            return Err(format!("parity rows[{r_idx}] must be an array"));
        };
        let mut parsed_row = Vec::with_capacity(cells.len());
        for (c_idx, cell) in cells.iter().enumerate() {
            parsed_row.push(parse_bit_string(cell, &format!("rows[{r_idx}][{c_idx}]"))?);
        }
        rows.push(parsed_row);
    }
    let mut rhs = Vec::with_capacity(raw_rhs.len());
    for (r_idx, cell) in raw_rhs.iter().enumerate() {
        rhs.push(parse_bit_string(cell, &format!("rhs[{r_idx}]"))?);
    }
    Ok(ParitySystem {
        num_cols,
        rows,
        rhs,
    })
}

fn parse_request_and_files_jcs(
    root: &StrictJcsValue,
) -> Result<
    (
        DescentGateRequest,
        PinnedTermsSnapshot,
        MemoryReceiptReader,
        AllowedChannelsPolicy,
    ),
    String,
> {
    let obj = jcs_obj(root, "request")?;
    let run_id = jcs_str(&obj, "run_id")?.to_owned();
    let task_scope = jcs_str(&obj, "task_scope")?.to_owned();
    let pinned_dag_sha256 = jcs_str(&obj, "pinned_dag_sha256")?.to_owned();
    let cache_hit = jcs_bool(&obj, "cache_hit", false)?;

    let mut pinned_inventory = Vec::new();
    for (idx, item) in jcs_array(&obj, "pinned_inventory")?.iter().enumerate() {
        let s = jcs_obj(item, &format!("pinned_inventory[{idx}]"))?;
        pinned_inventory.push(RunInventorySlot {
            claim_id: jcs_str(&s, "claim_id")?.to_owned(),
            receipt_role: jcs_str(&s, "receipt_role")?.to_owned(),
            task_scope: jcs_str(&s, "task_scope")?.to_owned(),
            check_path: jcs_opt_str(&s, "check_path")?,
            expected_payload_sha256: jcs_opt_str(&s, "expected_payload_sha256")?,
        });
    }

    let mut claims = Vec::new();
    for (idx, item) in jcs_array(&obj, "claims")?.iter().enumerate() {
        let c = jcs_obj(item, &format!("claims[{idx}]"))?;
        let id = jcs_str(&c, "claim_id")?.to_owned();
        let bucket_str = jcs_str(&c, "bucket")?;
        let bucket = Bucket::parse(bucket_str)
            .ok_or_else(|| format!("claims[{idx}] invalid bucket '{bucket_str}'"))?;
        let raw_terms = jcs_array(&c, "holds_on")?;
        let mut term_ids = Vec::with_capacity(raw_terms.len());
        for t in raw_terms {
            let StrictJcsValue::String(ts) = t else {
                return Err(format!("claims[{idx}].holds_on must contain strings"));
            };
            term_ids.push(ts.clone());
        }
        let receipt = match c.get("receipt") {
            None | Some(StrictJcsValue::Null) => None,
            Some(rv) => {
                let ro = jcs_obj(rv, &format!("claims[{idx}].receipt"))?;
                let check = jcs_str(&ro, "check")?;
                let sha = jcs_str(&ro, "sha256")?;
                Some(reconstruct_claim_receipt(check, sha)?)
            }
        };
        claims.push(ClaimSlotSubmission {
            claim: Claim {
                id,
                bucket,
                holds_on: Terms::new(&term_ids),
                receipt,
            },
            receipt_role: jcs_str(&c, "receipt_role")?.to_owned(),
            task_scope: jcs_str(&c, "task_scope")?.to_owned(),
        });
    }

    let mut links = Vec::new();
    for (idx, item) in jcs_array(&obj, "links")?.iter().enumerate() {
        let l = jcs_obj(item, &format!("links[{idx}]"))?;
        links.push(Link {
            from: jcs_str(&l, "from")?.to_owned(),
            to: jcs_str(&l, "to")?.to_owned(),
        });
    }

    let task_val = obj
        .get("task")
        .copied()
        .ok_or_else(|| "missing field 'task'".to_owned())?;
    let task_obj = jcs_obj(task_val, "task")?;
    // Protected output records (host-supplied). When the task omits `report_table`, the
    // screened table is derived from these records; Stage A then checks exact equality.
    let protected_report_table = match obj.get("protected_report_records") {
        None => None,
        Some(arr @ StrictJcsValue::Array(_)) => Some(parse_report_table_jcs(
            &StrictJcsValue::Object(vec![("records".into(), (*arr).clone())]),
        )?),
        Some(val @ StrictJcsValue::Object(_)) => Some(parse_report_table_jcs(val)?),
        Some(_) => {
            return Err(
                "protected_report_records must be an array or {\"records\": [...]}".to_owned(),
            )
        }
    };
    let report_table_or_protected = |label: &str| -> Result<ReportTable, String> {
        match task_obj.get("report_table").copied() {
            Some(tbl) => parse_report_table_jcs(tbl),
            None => protected_report_table
                .clone()
                .ok_or_else(|| format!("missing task.report_table ({label})")),
        }
    };
    let task = match jcs_str(&task_obj, "kind")? {
        "ReportDescent" => SemanticTask::ReportDescent(report_table_or_protected("ReportDescent")?),
        "ParityConsistency" => {
            let ps = task_obj
                .get("parity_system")
                .copied()
                .ok_or_else(|| "missing task.parity_system".to_owned())?;
            SemanticTask::ParityConsistency(parse_parity_system_jcs(ps)?)
        }
        "Conjunction" => {
            let ps = task_obj
                .get("parity_system")
                .copied()
                .ok_or_else(|| "missing task.parity_system".to_owned())?;
            SemanticTask::Conjunction {
                report_table: report_table_or_protected("Conjunction")?,
                parity_system: parse_parity_system_jcs(ps)?,
            }
        }
        other => return Err(format!("unknown task.kind '{other}'")),
    };

    let mut reader = MemoryReceiptReader::new();
    if let Some(files_val) = obj.get("receipt_files") {
        let files_obj = jcs_obj(files_val, "receipt_files")?;
        for (path, content_val) in files_obj {
            let StrictJcsValue::String(text) = content_val else {
                return Err(format!("receipt_files['{path}'] must be UTF-8 string"));
            };
            reader.insert(path, text.as_bytes().to_vec());
        }
    }

    let allowed_channels = match obj.get("allowed_channels") {
        None => AllowedChannelsPolicy::Automatic,
        Some(StrictJcsValue::Array(ch_items)) => {
            let mut explicit = Vec::with_capacity(ch_items.len());
            for (idx, item) in ch_items.iter().enumerate() {
                let ch_obj = jcs_obj(item, &format!("allowed_channels[{idx}]"))?;
                let channel_id = jcs_str(&ch_obj, "channel_id")?.to_owned();
                let rule_name = jcs_str(&ch_obj, "rule_name")?.to_owned();
                let vals_obj = jcs_obj(
                    ch_obj
                        .get("values")
                        .copied()
                        .ok_or_else(|| format!("allowed_channels[{idx}] missing values"))?,
                    &format!("allowed_channels[{idx}].values"),
                )?;
                let mut values = BTreeMap::new();
                for (k, v) in vals_obj {
                    let StrictJcsValue::String(sv) = v else {
                        return Err(format!(
                            "allowed_channels[{idx}].values['{k}'] must be string"
                        ));
                    };
                    values.insert(k.to_owned(), sv.clone());
                }
                explicit.push(AllowedChannel {
                    channel_id,
                    rule_name,
                    values,
                });
            }
            AllowedChannelsPolicy::Explicit(explicit)
        }
        Some(_) => {
            return Err(
                "ALLOWED_CHANNELS_INVALID: allowed_channels must be an array when present"
                    .to_owned(),
            )
        }
    };

    let snapshot = PinnedTermsSnapshot::load_default_pinned_snapshot()
        .map_err(|err| format!("{}: {:?}", err.code(), err))?;
    Ok((
        DescentGateRequest {
            run_id,
            task_scope,
            pinned_dag_sha256,
            cache_hit,
            pinned_inventory,
            claims,
            links,
            task,
            protected_report_table,
        },
        snapshot,
        reader,
        allowed_channels,
    ))
}

/// Number-free request parser shared across `woland_support`, `complete_bout`,
/// `woland_host`, and `woland_check_gate`.
pub fn parse_descent_gate_request_json(
    request_json_bytes: &[u8],
) -> Result<
    (
        DescentGateRequest,
        PinnedTermsSnapshot,
        MemoryReceiptReader,
        AllowedChannelsPolicy,
    ),
    String,
> {
    let parsed = parse_strict_jcs_bytes(request_json_bytes).map_err(|e| e.to_string())?;
    parse_request_and_files_jcs(&parsed)
}

/// Constructs a `ClaimReceipt` from wire `(check, sha256)` strings so Stage A can
/// catch transplanted digests verbatim without re-hashing the wrong bytes.
pub fn reconstruct_claim_receipt(check: &str, sha256: &str) -> Result<ClaimReceipt, String> {
    if !is_lowercase_sha256_hex(sha256) {
        return Err(format!(
            "receipt sha256 must be lowercase 64-hex, got '{sha256}'"
        ));
    }
    ClaimReceipt::from_recorded_digest(check, sha256)
        .map_err(|err| format!("{}: {}", err.code, err.detail))
}

/// Wire entry point for `woland_support` (`operation: "descent_gate_evaluate"`).
/// Decodes number-free request bytes and returns the authoritative
/// Rust `GateDecision` envelope JSON (optionally re-reading disk receipts from `receipt_root`).
pub fn evaluate_descent_gate_wire(
    request_json_bytes: &[u8],
    receipt_root: Option<&Path>,
) -> Result<Value, String> {
    let parsed = parse_strict_jcs_bytes(request_json_bytes).map_err(|e| e.to_string())?;
    let (request, snapshot, mem_reader, _) = parse_request_and_files_jcs(&parsed)?;
    let decision = match receipt_root {
        Some(root) => {
            let disk = DiskReceiptReader::new(root);
            evaluate_descent_gate(&request, &snapshot, &disk)
        }
        None => evaluate_descent_gate(&request, &snapshot, &mem_reader),
    };
    Ok(decision.to_strict_jcs().to_serde_value())
}

/// Wire entry point for `woland_support` (`operation: "descent_gate_repair_cycle"`).
pub fn run_obstruction_to_repair_cycle_wire(
    request_json_bytes: &[u8],
    receipt_root: Option<&Path>,
) -> Result<Value, String> {
    let parsed = parse_strict_jcs_bytes(request_json_bytes).map_err(|e| e.to_string())?;
    let (request, snapshot, mem_reader, policy) = parse_request_and_files_jcs(&parsed)?;
    let allowed_channels = match policy {
        AllowedChannelsPolicy::Explicit(channels) => channels,
        AllowedChannelsPolicy::Automatic => match request.task {
            SemanticTask::ReportDescent(ref table)
            | SemanticTask::Conjunction {
                report_table: ref table,
                ..
            } => match construct_alternating_separating_channel("auto_alternating_bit", table) {
                Ok(ch) => vec![ch],
                Err(_) => Vec::new(),
            },
            SemanticTask::ParityConsistency(_) => Vec::new(),
        },
    };
    let result = match receipt_root {
        Some(root) => {
            let disk = DiskReceiptReader::new(root);
            run_obstruction_to_repair_cycle(&request, &allowed_channels, &snapshot, &disk)
        }
        None => {
            run_obstruction_to_repair_cycle(&request, &allowed_channels, &snapshot, &mem_reader)
        }
    };
    match result {
        Ok(progress) => Ok(progress.to_strict_jcs().to_serde_value()),
        Err(refused) => Ok(refused.to_strict_jcs().to_serde_value()),
    }
}

#[cfg(test)]
mod pinned_snapshot_tests {
    use super::*;

    #[test]
    fn synthetic_fixture_snapshot_uses_distinct_non_production_digest() {
        let syn = synthetic_test_fixture_snapshot();
        assert_eq!(syn.expected_dag_sha256, SYNTHETIC_FIXTURE_DAG_SHA256);
        assert_ne!(syn.expected_dag_sha256, PINNED_DERIVATION_DAG_SHA256);
        assert_eq!(syn.book.provider("S0_lean_core_host"), Some("OWE-S0"));
        let real = PinnedTermsSnapshot::load_default_pinned_snapshot().expect("real 17dab78b DAG");
        assert_eq!(real.expected_dag_sha256, PINNED_DERIVATION_DAG_SHA256);
        assert_eq!(real.book.provider("S0_lean_core_host"), Some("OWE-01"));
        assert_eq!(real.book.provider("U0_free_single_orbit"), Some("OWE-203"));
    }
}
