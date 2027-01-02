//! Separate offline verifier for context execution records (ticket RPL-01;
//! C32, N27; EXE-01, EXE-02, EXE-03).
//!
//! Input: a record bundle (replay store, sealed records, record log) and the
//! head pin someone outside the bundle kept. Output: one status per axis,
//! never a single verdict:
//!
//! - chain and freshness: the log against the retained pin (EXE-02), and
//!   each record's custody digest named in the log;
//! - record envelope: the ENV-01 signature under the host-records key;
//! - attestation and manifest digests (EXE-03), byte for byte;
//! - replay material: retained, rehashed, and the stored output consistent
//!   with the record;
//! - replay agreement, by mode (below);
//! - answer validation: `verify_certificate_json` on a solve's recorded
//!   certificate, linked here from `omega_wdp`, not from the implementation;
//! - proof status: the manifest's lean and correspondence statuses, copied,
//!   never upgraded.
//!
//! Replay agreement means the same computation ran; validation means the
//! certificate passes the checker; proof status comes from the manifest.
//! They are reported apart.
//!
//! Three modes, never mixed in one report. HISTORICAL runs the binary the
//! record names (a different binary is `BINARY_MISMATCH`; the same binary
//! diverging is `NONDETERMINISM` at the first diverging field). EVIDENCE
//! executes nothing. CROSS_VERSION runs a candidate binary, keeps both
//! digests and reports `SAME` or `DIVERGED`; it changes no record.
//!
//! The implementation runs as a child process (`context-replay`) with an
//! empty environment, so no provider key reaches it; recorded outcomes are
//! the oracle. This crate opens no socket and writes nothing into the
//! bundle: the log is recovered from a scratch copy. It reconstructs
//! deterministic transitions only and trusts the toolchain the manifest
//! names. AuthorityEffect: None.

pub mod offline_bundle;

use omega_contracts::build_attestation::BuildAttestation;
use omega_kernel::receipt_envelope::{self, DsseVerifier, EnvelopeRefusal, Predicate};
use omega_replay::record_log::{Completeness, LogConfig, RecordLog};
use omega_types::execution_record::{check_binary, ExecutionRecord, ReplayMode, NOT_RETAINED};
use omega_wdp::observation_cost::{
    parse_canonical_rational, verify_certificate_json, Instrument, ObservationInstance,
};
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Schema of the report.
pub const REPORT_SCHEMA: &str = "omega.context_verify_report.v1";
/// Schema the implementation's `context-replay` answer must carry.
pub const REPLAY_SCHEMA: &str = "omega.context.replay.v1";
/// Recorded refusals decided by the host from headers, not from the input
/// bytes. They are recorded observations; replay does not recompute them.
const HOST_DECISIONS: [&str; 2] = ["USER_REQUIRED", "USER_INVALID"];
/// Fields compared, in order; the first that differs is the divergence.
const REPLAY_FIELDS: [&str; 3] = ["instance_sha256", "accepted_limits", "outcome"];

/// Statuses that mean the axis holds.
const OK: [&str; 11] = [
    "VERIFIED",
    "COMPLETE",
    "PRESENT",
    "MATCH",
    "RETAINED",
    "AGREES",
    "SAME",
    "NOT_RUN",
    "NOT_APPLICABLE",
    "ABSENT",
    "COPIED",
];
/// Statuses that mean evidence is missing, not contradicted.
const INCOMPLETE: [&str; 5] = [
    "UNBOUND",
    "UNVERIFIABLE",
    "RECOVERABLE_PARTIAL",
    "NOT_SUPPLIED",
    NOT_RETAINED,
];

/// Which question the report answers.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Mode {
    Historical,
    Evidence,
    CrossVersion,
}

impl Mode {
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "HISTORICAL" => Some(Self::Historical),
            "EVIDENCE" => Some(Self::Evidence),
            "CROSS_VERSION" => Some(Self::CrossVersion),
            _ => None,
        }
    }
}

/// One axis: a status, what it covers, and why.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Axis {
    pub status: String,
    pub scope: String,
    pub detail: Option<String>,
}

pub(crate) fn axis(status: &str, scope: &str, detail: impl Into<Option<String>>) -> Axis {
    Axis {
        status: status.to_owned(),
        scope: scope.to_owned(),
        detail: detail.into(),
    }
}

/// A typed setup refusal: the verifier could not start.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerifyRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl std::fmt::Display for VerifyRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for VerifyRefusal {}

fn refuse(code: &'static str, detail: impl Into<String>) -> VerifyRefusal {
    VerifyRefusal {
        code,
        detail: detail.into(),
    }
}

/// Where the bundle and its pin are.
#[derive(Debug, Clone)]
pub struct Bundle {
    /// Holds `replay/`, `records/` and `log/` as the host wrote them.
    pub root: PathBuf,
    /// Holds the head pin; it lies outside the bundle.
    pub pin_dir: PathBuf,
    pub log_run: String,
}

/// What to verify and how.
pub struct Request<'a> {
    pub bundle: Bundle,
    pub record_verifier: &'a dyn DsseVerifier,
    pub mode: Mode,
    /// The implementation binary (HISTORICAL) or the candidate (CROSS_VERSION).
    pub binary: Option<PathBuf>,
    pub attestation: Option<PathBuf>,
    pub manifest: Option<PathBuf>,
    pub timeout: Duration,
}

/// Who ran the check, apart from what it checked.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct VerifierIdentity {
    pub name: String,
    pub version: String,
    pub executable_sha256: Option<String>,
}

/// One obligation's proof status as the manifest states it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ObligationStatus {
    pub id: String,
    pub lean: String,
    pub correspondence: String,
}

/// One record's axes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RecordReport {
    pub run_id: String,
    pub record_custody: Option<String>,
    pub operation: Option<String>,
    pub outcome_kind: Option<String>,
    pub recorded_executable_sha256: Option<String>,
    pub axes: BTreeMap<String, Axis>,
    pub proof_status: Vec<ObligationStatus>,
}

/// The whole report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Report {
    pub schema: String,
    pub mode: Mode,
    pub verifier: VerifierIdentity,
    /// The binary this run executed, if any: the record's own (HISTORICAL)
    /// or the candidate (CROSS_VERSION).
    pub executed_sha256: Option<String>,
    pub log_run: String,
    pub chain: Axis,
    pub rollouts: Axis,
    pub records: Vec<RecordReport>,
    pub failed: usize,
    pub incomplete: usize,
    pub authority_effect: String,
}

impl Report {
    fn axes(&self) -> impl Iterator<Item = &Axis> {
        [&self.chain, &self.rollouts]
            .into_iter()
            .chain(self.records.iter().flat_map(|r| r.axes.values()))
    }

    fn tally(&mut self) {
        let (mut failed, mut incomplete) = (0, 0);
        for a in self.axes() {
            if INCOMPLETE.contains(&a.status.as_str()) {
                incomplete += 1;
            } else if !OK.contains(&a.status.as_str()) {
                failed += 1;
            }
        }
        self.failed = failed;
        self.incomplete = incomplete;
    }

    /// The record report for `run_id`.
    pub fn record(&self, run_id: &str) -> Option<&RecordReport> {
        self.records.iter().find(|r| r.run_id == run_id)
    }
}

/// `sha256:<hex>` of bytes, as records spell digests.
pub fn sha256_ref(bytes: &[u8]) -> String {
    format!("sha256:{}", hex::encode(Sha256::digest(bytes)))
}

/// The strict JSON screen: no float, no duplicate key, object root.
fn admit(bytes: &[u8]) -> Result<Value, (String, String)> {
    Predicate::from_json_bytes(bytes)
        .map(|p| p.to_json_value())
        .map_err(|r| (r.code.to_owned(), r.detail))
}

/// Verifies record envelopes under one Ed25519 key id.
pub struct Ed25519RecordKey {
    keyid: String,
    key: ed25519_dalek::VerifyingKey,
}

impl Ed25519RecordKey {
    pub fn from_hex(keyid: &str, public_hex: &str) -> Result<Self, VerifyRefusal> {
        let raw: [u8; 32] = hex::decode(public_hex)
            .ok()
            .and_then(|b| b.try_into().ok())
            .ok_or_else(|| refuse("RECORD_KEY", "public key is not 32 bytes of hex"))?;
        let key = ed25519_dalek::VerifyingKey::from_bytes(&raw)
            .map_err(|_| refuse("RECORD_KEY", "not a curve point"))?;
        if key.is_weak() {
            return Err(refuse("RECORD_KEY", "small-order public key"));
        }
        Ok(Self {
            keyid: keyid.to_owned(),
            key,
        })
    }
}

impl DsseVerifier for Ed25519RecordKey {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<(), EnvelopeRefusal> {
        let bad = |detail: &str| EnvelopeRefusal {
            code: "RECORD_SIGNATURE",
            detail: detail.into(),
        };
        if keyid != self.keyid {
            return Err(bad("envelope is not signed by the host-records key"));
        }
        let signature = ed25519_dalek::Signature::from_slice(signature)
            .map_err(|_| bad("signature is not 64 bytes"))?;
        self.key
            .verify_strict(pae, &signature)
            .map_err(|_| bad("signature does not verify"))
    }
}

fn self_identity() -> VerifierIdentity {
    VerifierIdentity {
        name: env!("CARGO_PKG_NAME").into(),
        version: env!("CARGO_PKG_VERSION").into(),
        executable_sha256: std::env::current_exe()
            .ok()
            .and_then(|p| std::fs::read(p).ok())
            .map(|b| sha256_ref(&b)),
    }
}

fn copy_tree(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for entry in std::fs::read_dir(from)? {
        let entry = entry?;
        // Prevent path traversal attacks by rejecting paths containing '..'.
        let entry_path = entry.path();
        if entry_path.components().any(|c| c == std::path::Component::ParentDir) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                format!("Invalid input: {}", entry_path.display()),
            ));
        }
        let target = to.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            copy_tree(&entry_path, &target)?;
        } else {
            std::fs::copy(&entry_path, &target)?;
        }
    }
    Ok(())
}

static SCRATCH: AtomicU64 = AtomicU64::new(0);

/// The log against the pin, recovered from a scratch copy so the bundle is
/// never opened for writing. Returns the axis and `run_id -> custody`.
pub(crate) fn chain(bundle: &Bundle) -> (Axis, Vec<(String, String)>) {
    let scope = "log segments from genesis against the retained head pin";
    let scratch = std::env::temp_dir().join(format!(
        "omega_context_verify-{}-{}",
        std::process::id(),
        SCRATCH.fetch_add(1, Ordering::SeqCst)
    ));
    let _ = std::fs::remove_dir_all(&scratch);
    let result = (|| {
        copy_tree(&bundle.root.join("log"), &scratch)
            .map_err(|e| ("LOG_MISSING".to_owned(), e.to_string()))?;
        RecordLog::recover(
            &scratch,
            &bundle.pin_dir,
            &bundle.log_run,
            LogConfig::default(),
        )
        .map_err(|r| (r.code.to_owned(), r.detail))
        .and_then(|(log, completeness)| {
            let payloads = log.payloads().map_err(|r| (r.code.to_owned(), r.detail))?;
            Ok((completeness, payloads))
        })
    })();
    let _ = std::fs::remove_dir_all(&scratch);
    match result {
        Err((code, detail)) => (axis(&code, scope, detail), Vec::new()),
        Ok((completeness, payloads)) => {
            let named = payloads
                .iter()
                .filter(|p| p.get("kind").and_then(Value::as_str) == Some("record"))
                .filter_map(|p| {
                    Some((
                        p.get("run_id")?.as_str()?.to_owned(),
                        p.get("record_custody")?.as_str()?.to_owned(),
                    ))
                })
                .collect();
            let detail = match &completeness {
                Completeness::RecoverablePartial { unacknowledged } => Some(format!(
                    "{} record(s) past the pin, never acknowledged",
                    unacknowledged.len()
                )),
                Completeness::Unverifiable => Some("no pin found: freshness unknown".to_owned()),
                Completeness::Complete => None,
            };
            (axis(completeness.as_str(), scope, detail), named)
        }
    }
}

/// N27: every live rollout names provider, endpoint, quantization and the
/// live-versus-fixture flag. `rollouts.json` at the bundle root is optional;
/// no host writes it yet.
fn rollouts(root: &Path) -> Axis {
    let scope = "rollouts.json: provider, endpoint, quantization, live";
    let path = root.join("rollouts.json");
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return axis(
                "ABSENT",
                scope,
                Some("the bundle records no live rollout".to_owned()),
            )
        }
        Err(error) => return axis("ROLLOUT_UNREADABLE", scope, error.to_string()),
    };
    let value = match admit(&bytes) {
        Ok(v) => v,
        Err((code, detail)) => return axis(&code, scope, detail),
    };
    let Some(items) = value.get("rollouts").and_then(Value::as_array) else {
        return axis(
            "ROLLOUT_INCOMPLETE",
            scope,
            Some("rollouts is not an array".to_owned()),
        );
    };
    for (i, item) in items.iter().enumerate() {
        for field in ["provider", "endpoint", "quantization"] {
            if !item
                .get(field)
                .and_then(Value::as_str)
                .is_some_and(|s| !s.is_empty())
            {
                return axis(
                    "ROLLOUT_INCOMPLETE",
                    scope,
                    Some(format!("rollouts[{i}] lacks {field}")),
                );
            }
        }
        if !item.get("live").is_some_and(Value::is_boolean) {
            return axis(
                "ROLLOUT_INCOMPLETE",
                scope,
                Some(format!("rollouts[{i}] lacks the live flag")),
            );
        }
    }
    axis(
        "VERIFIED",
        scope,
        Some(format!("{} rollout(s)", items.len())),
    )
}

fn material(root: &Path, digest: &str) -> Result<Vec<u8>, (String, String)> {
    let hex = digest
        .strip_prefix("sha256:")
        .filter(|h| h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        .ok_or_else(|| ("RECORD_DIGEST".to_owned(), digest.to_owned()))?;
    let bytes = std::fs::read(root.join("replay").join(hex))
        .map_err(|_| (NOT_RETAINED.to_owned(), digest.to_owned()))?;
    if sha256_ref(&bytes) != digest {
        return Err(("RECORD_MATERIAL_TAMPERED".to_owned(), digest.to_owned()));
    }
    Ok(bytes)
}

fn instance_value(record: &ExecutionRecord) -> Option<Value> {
    Some(
        record
            .instance_sha256
            .clone()
            .map(Value::from)
            .unwrap_or(Value::Null),
    )
}

fn record_field(record: &ExecutionRecord, field: &str) -> Option<Value> {
    match field {
        "instance_sha256" => instance_value(record),
        "accepted_limits" => Some(record.accepted_limits.clone()),
        "outcome" => Some(record.outcome.clone()),
        _ => None,
    }
}

fn first_difference(record: &ExecutionRecord, other: &Value) -> Option<&'static str> {
    REPLAY_FIELDS
        .into_iter()
        .find(|f| record_field(record, f).as_ref() != Some(other.get(*f).unwrap_or(&Value::Null)))
}

fn outcome_kind(record: &ExecutionRecord) -> Option<String> {
    record
        .outcome
        .get("kind")
        .and_then(Value::as_str)
        .map(str::to_owned)
}

fn refusal_code(record: &ExecutionRecord) -> Option<&str> {
    record.outcome.get("code").and_then(Value::as_str)
}

/// The bytes a replay feeds: the admitted command for a resolved outcome,
/// the received input otherwise.
fn replay_input(root: &Path, record: &ExecutionRecord) -> Result<Vec<u8>, (String, String)> {
    match (
        &record.replay.command_bytes,
        outcome_kind(record).as_deref(),
    ) {
        (Some(command), Some("resolved")) => material(root, command),
        _ => material(root, &record.replay.input_bytes),
    }
}

// Own the direct child on every early return. Pipe collection is separately
// deadline-bound: a descendant may retain a pipe after this child exits.
struct ReplayChild(Child);

impl Drop for ReplayChild {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

const MAX_REPLAY_OUTPUT: u64 = 1 << 20;

enum ReplayIo {
    Written(std::io::Result<()>),
    Output(std::io::Result<Vec<u8>>),
    Stderr(std::io::Result<u64>),
}

/// Run `binary context-replay <operation>` with `input` on stdin and an
/// empty environment. One deadline covers writes, child exit and pipe EOF;
/// stdout is capped at 1 MiB and stderr is drained without retaining it.
/// This is process transport, not an operating-system network sandbox.
pub fn run_replay(
    binary: &Path,
    operation: &str,
    input: &[u8],
    timeout: Duration,
) -> Result<Value, (String, String)> {
    let deadline = Instant::now().checked_add(timeout).ok_or_else(|| {
        (
            "REPLAY_TIMEOUT".to_owned(),
            "timeout is out of range".to_owned(),
        )
    })?;
    let mut command = Command::new(binary);
    command.arg("context-replay").arg(operation).env_clear();
    if let Some(root) = std::env::var_os("SYSTEMROOT") {
        command.env("SYSTEMROOT", root);
    }
    let mut child = ReplayChild(
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| {
                (
                    "REPLAY_SPAWN".to_owned(),
                    format!("{}: {e}", binary.display()),
                )
            })?,
    );
    let mut stdin = child
        .0
        .stdin
        .take()
        .ok_or_else(|| ("REPLAY_SPAWN".to_owned(), "no stdin".to_owned()))?;
    let input = input.to_vec();
    let stdout = child
        .0
        .stdout
        .take()
        .ok_or_else(|| ("REPLAY_SPAWN".to_owned(), "no stdout".to_owned()))?;
    let mut stderr = child
        .0
        .stderr
        .take()
        .ok_or_else(|| ("REPLAY_SPAWN".to_owned(), "no stderr".to_owned()))?;
    // Each worker sends exactly one event. No output stream can grow a queue.
    let (events, received) = mpsc::sync_channel(3);
    let written = events.clone();
    std::thread::spawn(move || {
        let result = stdin.write_all(&input);
        drop(stdin);
        let _ = written.send(ReplayIo::Written(result));
    });
    let output = events.clone();
    std::thread::spawn(move || {
        let mut out = Vec::new();
        let result = stdout
            .take(MAX_REPLAY_OUTPUT + 1)
            .read_to_end(&mut out)
            .map(|_| out);
        let _ = output.send(ReplayIo::Output(result));
    });
    std::thread::spawn(move || {
        let result = std::io::copy(&mut stderr, &mut std::io::sink());
        let _ = events.send(ReplayIo::Stderr(result));
    });
    let mut status = None;
    let mut out = None;
    let mut completed = 0;
    loop {
        if Instant::now() >= deadline {
            return Err(("REPLAY_TIMEOUT".to_owned(), format!("over {timeout:?}")));
        }
        while let Ok(event) = received.try_recv() {
            completed += 1;
            let result = match event {
                ReplayIo::Written(result) => result,
                ReplayIo::Stderr(result) => result.map(|_| ()),
                ReplayIo::Output(result) => match result {
                    Ok(bytes) if bytes.len() as u64 > MAX_REPLAY_OUTPUT => {
                        return Err((
                            "REPLAY_OUTPUT_TOO_LARGE".to_owned(),
                            format!("over {MAX_REPLAY_OUTPUT} bytes"),
                        ))
                    }
                    Ok(bytes) => {
                        out = Some(bytes);
                        Ok(())
                    }
                    Err(error) => Err(error),
                },
            };
            result.map_err(|error| ("REPLAY_IO".to_owned(), error.to_string()))?;
        }
        if status.is_none() {
            status = child
                .0
                .try_wait()
                .map_err(|error| ("REPLAY_WAIT".to_owned(), error.to_string()))?;
        }
        if let Some(status) = status {
            if !status.success() {
                return Err(("REPLAY_BINARY_FAILED".to_owned(), format!("exit {status}")));
            }
            if completed == 3 {
                break;
            }
        }
        std::thread::sleep(Duration::from_millis(5));
    }
    let out = out.ok_or_else(|| ("REPLAY_IO".to_owned(), "stdout capture missing".to_owned()))?;
    let value = admit(&out)?;
    if value.get("schema").and_then(Value::as_str) != Some(REPLAY_SCHEMA) {
        return Err((
            "REPLAY_SHAPE".to_owned(),
            format!("answer is not {REPLAY_SCHEMA}"),
        ));
    }
    Ok(value)
}

fn strings(value: Option<&Value>) -> Option<Vec<String>> {
    value?
        .as_array()?
        .iter()
        .map(|v| v.as_str().map(str::to_owned))
        .collect()
}

/// The instance inside a recorded command, read independently of the
/// implementation's admission.
fn read_instance(command: &Value) -> Option<ObservationInstance> {
    let instance = command.get("instance")?;
    let instruments = instance
        .get("instruments")?
        .as_array()?
        .iter()
        .map(|item| {
            Some(Instrument {
                name: item.get("name")?.as_str()?.to_owned(),
                outcomes: strings(item.get("outcomes"))?,
                cost: parse_canonical_rational(item.get("cost")?.as_str()?).ok()?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    ObservationInstance::new(
        strings(instance.get("states"))?,
        strings(instance.get("visible"))?,
        strings(instance.get("query"))?,
        instruments,
    )
    .ok()
}

fn validate_answer(root: &Path, record: &ExecutionRecord) -> Axis {
    let scope = "verify_certificate_json (omega_wdp) on a solve's recorded certificate";
    let resolved = outcome_kind(record).as_deref() == Some("resolved");
    match record.operation.as_deref() {
        Some("observation-cost/solve") if resolved => {}
        Some("observation-cost/verify") if resolved => {
            return axis(
                "NOT_APPLICABLE",
                scope,
                Some("a verify outcome is itself a verdict".to_owned()),
            )
        }
        _ => {
            return axis(
                "NOT_APPLICABLE",
                scope,
                Some("no resolved solve to validate".to_owned()),
            )
        }
    }
    let command = match replay_input(root, record).and_then(|b| admit(&b)) {
        Ok(v) => v,
        Err((code, detail)) => return axis(&code, scope, detail),
    };
    let Some(instance) = read_instance(&command) else {
        return axis(
            "INSTANCE_UNREADABLE",
            scope,
            Some("the recorded command has no admissible instance".to_owned()),
        );
    };
    if Some(instance.instance_sha256()) != record.instance_sha256 {
        return axis(
            "INSTANCE_MISMATCH",
            scope,
            Some("command instance differs from the recorded digest".to_owned()),
        );
    }
    let Some(certificate) = record
        .outcome
        .get("result")
        .and_then(|r| r.get("certificate"))
    else {
        return axis("CERTIFICATE_MISSING", scope, None);
    };
    let verdict = verify_certificate_json(&instance, certificate);
    if verdict.accepted {
        axis("VERIFIED", scope, Some(verdict.code.to_owned()))
    } else {
        axis(
            "REJECTED",
            scope,
            Some(format!("{}: {}", verdict.code, verdict.detail)),
        )
    }
}

fn replay_axis(request: &Request<'_>, record: &ExecutionRecord, executed: Option<&str>) -> Axis {
    let scope = match request.mode {
        Mode::Historical => "HISTORICAL: the recorded binary on the recorded command",
        Mode::CrossVersion => "CROSS_VERSION: a candidate binary on the recorded command",
        Mode::Evidence => "EVIDENCE: nothing executes",
    };
    if request.mode == Mode::Evidence {
        return axis("NOT_RUN", scope, None);
    }
    if !record.steps.is_empty() {
        return axis(
            "REPLAY_EFFECTS_UNSUPPORTED",
            scope,
            Some("recorded effect outcomes are not fed back yet".to_owned()),
        );
    }
    let Some(operation) = record.operation.as_deref() else {
        return axis(
            "NOT_APPLICABLE",
            scope,
            Some("the record names no operation".to_owned()),
        );
    };
    if outcome_kind(record).as_deref() == Some("refused")
        && refusal_code(record).is_some_and(|c| HOST_DECISIONS.contains(&c))
    {
        return axis(
            "NOT_APPLICABLE",
            scope,
            Some("a host decision from headers: recorded, not recomputed".to_owned()),
        );
    }
    if let Err(r) = omega_types::execution_record::check_retained(record) {
        return axis(r.code, scope, r.detail);
    }
    let Some(binary) = request.binary.as_deref() else {
        return axis("NOT_SUPPLIED", scope, Some("no binary given".to_owned()));
    };
    if request.mode == Mode::Historical {
        if let Err(r) = check_binary(record, ReplayMode::Historical, executed) {
            return axis(r.code, scope, r.detail);
        }
    }
    let input = match replay_input(&request.bundle.root, record) {
        Ok(bytes) => bytes,
        Err((code, detail)) => return axis(&code, scope, detail),
    };
    let answer = match run_replay(binary, operation, &input, request.timeout) {
        Ok(v) => v,
        Err((code, detail)) => return axis(&code, scope, detail),
    };
    let digests = format!(
        "recorded binary {}, executed {}",
        record
            .build
            .executable_sha256
            .as_deref()
            .unwrap_or("unknown"),
        executed.unwrap_or("unknown")
    );
    match (request.mode, first_difference(record, &answer)) {
        (Mode::Historical, None) => axis("AGREES", scope, Some(digests)),
        (Mode::Historical, Some(field)) => axis(
            "NONDETERMINISM",
            scope,
            Some(format!("first divergence at {field}; {digests}")),
        ),
        (_, None) => axis("SAME", scope, Some(digests)),
        (_, Some(field)) => axis(
            "DIVERGED",
            scope,
            Some(format!("first divergence at {field}; {digests}")),
        ),
    }
}

fn attestation_axis(request: &Request<'_>, record: &ExecutionRecord) -> Axis {
    let scope = "attestation.v1 sidecar bytes against the record's digests";
    if record.build.status != "BOUND" {
        return axis("UNBOUND", scope, record.build.reason.clone());
    }
    let Some(path) = &request.attestation else {
        return axis(
            "NOT_SUPPLIED",
            scope,
            Some("no attestation file given".to_owned()),
        );
    };
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => return axis("ATTESTATION_UNREADABLE", scope, Some(e.to_string())),
    };
    if Some(sha256_ref(&bytes)) != record.build.attestation_sha256 {
        return axis(
            "ATTESTATION_MISMATCH",
            scope,
            Some("sidecar digest differs from the record".to_owned()),
        );
    }
    match BuildAttestation::from_bytes(&bytes) {
        Err(e) => axis("ATTESTATION_MALFORMED", scope, Some(e)),
        Ok(a) if Some(&a.executable_sha256) != record.build.executable_sha256.as_ref() => axis(
            "ATTESTATION_MISMATCH",
            scope,
            Some("attested executable differs from the record".to_owned()),
        ),
        Ok(a) if Some(&a.manifest_sha256) != record.build.manifest_sha256.as_ref() => axis(
            "ATTESTATION_MISMATCH",
            scope,
            Some("attested manifest differs from the record".to_owned()),
        ),
        Ok(_) => axis("MATCH", scope, None),
    }
}

fn manifest_axis(request: &Request<'_>, record: &ExecutionRecord) -> (Axis, Vec<ObligationStatus>) {
    let scope = "evidence manifest bytes against the record; statuses copied";
    if record.build.status != "BOUND" {
        return (
            axis("UNBOUND", scope, record.build.reason.clone()),
            Vec::new(),
        );
    }
    let Some(path) = &request.manifest else {
        return (
            axis("NOT_SUPPLIED", scope, Some("no manifest given".to_owned())),
            Vec::new(),
        );
    };
    let bytes = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            return (
                axis("MANIFEST_UNREADABLE", scope, Some(e.to_string())),
                Vec::new(),
            )
        }
    };
    if Some(sha256_ref(&bytes)) != record.build.manifest_sha256 {
        return (
            axis(
                "MANIFEST_MISMATCH",
                scope,
                Some("manifest digest differs from the record".to_owned()),
            ),
            Vec::new(),
        );
    }
    let value = match admit(&bytes) {
        Ok(v) => v,
        Err((code, detail)) => return (axis(&code, scope, detail), Vec::new()),
    };
    let text = |v: &Value, k: &str| {
        v.get(k)
            .and_then(|o| o.get("status"))
            .and_then(Value::as_str)
            .unwrap_or("ABSENT")
            .to_owned()
    };
    let statuses = value
        .get("obligations")
        .and_then(Value::as_array)
        .map(|items| {
            items
                .iter()
                .map(|o| ObligationStatus {
                    id: o.get("id").and_then(Value::as_str).unwrap_or("").to_owned(),
                    lean: text(o, "lean"),
                    correspondence: text(o, "correspondence"),
                })
                .collect()
        })
        .unwrap_or_default();
    (axis("MATCH", scope, None), statuses)
}

fn material_axis(root: &Path, record: &ExecutionRecord) -> Axis {
    let scope = "replay store bytes rehashed; stored output consistent with the record";
    if record.replay.retention == NOT_RETAINED {
        return axis(
            NOT_RETAINED,
            scope,
            Some("the retention policy kept no replay material".to_owned()),
        );
    }
    let digests = [
        Some(&record.replay.input_bytes),
        record.replay.command_bytes.as_ref(),
        Some(&record.replay.output_bytes),
    ];
    for digest in digests.into_iter().flatten() {
        if let Err((code, detail)) = material(root, digest) {
            return axis(&code, scope, detail);
        }
    }
    if record.replay.input_bytes != record.input_sha256
        || record.replay.output_bytes != record.output_sha256
    {
        return axis(
            "RECORD_DIGEST",
            scope,
            Some("replay digests differ from the record's".to_owned()),
        );
    }
    let output = match material(root, &record.replay.output_bytes).and_then(|b| admit(&b)) {
        Ok(v) => v,
        Err((code, detail)) => return axis(&code, scope, detail),
    };
    match first_difference(record, &output) {
        None => axis("RETAINED", scope, None),
        Some(field) => axis(
            "RECORD_OUTPUT_MISMATCH",
            scope,
            Some(format!("stored output differs at {field}")),
        ),
    }
}

fn verify_record(
    request: &Request<'_>,
    run_id: &str,
    in_log: Option<&str>,
    executed: Option<&str>,
) -> RecordReport {
    let mut report = RecordReport {
        run_id: run_id.to_owned(),
        record_custody: None,
        operation: None,
        outcome_kind: None,
        recorded_executable_sha256: None,
        axes: BTreeMap::new(),
        proof_status: Vec::new(),
    };
    let mut put = |name: &str, a: Axis| {
        report.axes.insert(name.to_owned(), a);
    };
    let path = request
        .bundle
        .root
        .join("records")
        .join(format!("{run_id}.dsse.json"));
    let bytes = match std::fs::read(&path) {
        Ok(b) => b,
        Err(e) => {
            put(
                "record_envelope",
                axis(
                    "RECORD_MISSING",
                    "records/<run_id>.dsse.json",
                    Some(e.to_string()),
                ),
            );
            return report;
        }
    };
    let custody = sha256_ref(&bytes);
    let membership = match in_log {
        Some(named) if named == custody => {
            axis("PRESENT", "record custody digest named in the log", None)
        }
        Some(_) => axis(
            "RECORD_CUSTODY_MISMATCH",
            "record custody digest named in the log",
            None,
        ),
        None => axis(
            "RECORD_NOT_IN_LOG",
            "record custody digest named in the log",
            None,
        ),
    };
    put("chain_membership", membership);
    let record = match receipt_envelope::verify(&bytes, request.record_verifier)
        .map_err(|r| (r.code.to_owned(), r.detail))
        .and_then(|receipt| {
            ExecutionRecord::from_statement(&receipt.statement)
                .map_err(|r| (r.code.to_owned(), r.detail))
        }) {
        Ok(record) => record,
        Err((code, detail)) => {
            put(
                "record_envelope",
                axis(&code, "ENV-01 signature and record shape", detail),
            );
            report.record_custody = Some(custody);
            return report;
        }
    };
    put(
        "record_envelope",
        axis("VERIFIED", "ENV-01 signature and record shape", None),
    );
    if record.run_id != run_id {
        put(
            "record_envelope",
            axis(
                "RECORD_RUN_ID",
                "ENV-01 signature and record shape",
                Some(record.run_id.clone()),
            ),
        );
    }
    let root = &request.bundle.root;
    put("attestation", attestation_axis(request, &record));
    let (manifest, statuses) = manifest_axis(request, &record);
    put("manifest", manifest);
    put("replay_material", material_axis(root, &record));
    put("replay", replay_axis(request, &record, executed));
    put("answer_validation", validate_answer(root, &record));
    if !statuses.is_empty() {
        put(
            "proof_status",
            axis(
                "COPIED",
                "lean and correspondence statuses as the manifest states them",
                None,
            ),
        );
    }
    report.proof_status = statuses;
    report.record_custody = Some(custody);
    report.operation = record.operation.clone();
    report.outcome_kind = outcome_kind(&record);
    report.recorded_executable_sha256 = record.build.executable_sha256.clone();
    report
}

/// Verify every record the log run names, plus any record file the log
/// does not name.
pub fn verify(request: &Request<'_>) -> Result<Report, VerifyRefusal> {
    if request.mode != Mode::Evidence && request.binary.is_none() {
        return Err(refuse(
            "USAGE",
            "HISTORICAL and CROSS_VERSION need a binary",
        ));
    }
    let executed = match &request.binary {
        Some(path) if request.mode != Mode::Evidence => {
            Some(sha256_ref(&std::fs::read(path).map_err(|e| {
                refuse("BINARY_UNREADABLE", format!("{}: {e}", path.display()))
            })?))
        }
        _ => None,
    };
    let (chain, named) = chain(&request.bundle);
    let mut order: Vec<String> = Vec::new();
    let mut in_log: BTreeMap<String, String> = BTreeMap::new();
    for (run_id, custody) in named {
        if !in_log.contains_key(&run_id) {
            order.push(run_id.clone());
        }
        in_log.insert(run_id, custody);
    }
    let listed: BTreeSet<String> = order.iter().cloned().collect();
    if let Ok(entries) = std::fs::read_dir(request.bundle.root.join("records")) {
        let mut extra: Vec<String> = entries
            .filter_map(Result::ok)
            .filter_map(|e| {
                e.file_name()
                    .to_str()?
                    .strip_suffix(".dsse.json")
                    .map(str::to_owned)
            })
            .filter(|id| !listed.contains(id))
            .collect();
        extra.sort();
        order.extend(extra);
    }
    let records = order
        .iter()
        .map(|id| {
            verify_record(
                request,
                id,
                in_log.get(id).map(String::as_str),
                executed.as_deref(),
            )
        })
        .collect();
    let mut report = Report {
        schema: REPORT_SCHEMA.into(),
        mode: request.mode,
        verifier: self_identity(),
        executed_sha256: executed,
        log_run: request.bundle.log_run.clone(),
        chain,
        rollouts: rollouts(&request.bundle.root),
        records,
        failed: 0,
        incomplete: 0,
        authority_effect: "None".into(),
    };
    report.tally();
    Ok(report)
}
#[cfg(test)]
mod transport_regressions {
    use super::*;

    #[test]
    fn admitted_number_objects_remain_objects() {
        let value = admit(br#"{"nested":{"\u0024serde_json::private::Number":"1.5"}}"#).unwrap();
        assert!(value["nested"].is_object());
    }

    #[test]
    fn unreadable_rollouts_are_not_absent() {
        let root = std::env::temp_dir().join(format!(
            "omega-rollout-read-{}-{}",
            std::process::id(),
            SCRATCH.fetch_add(1, Ordering::SeqCst)
        ));
        std::fs::create_dir_all(root.join("rollouts.json")).unwrap();
        assert_eq!(rollouts(&root).status, "ROLLOUT_UNREADABLE");
        std::fs::remove_dir_all(&root).unwrap();
        std::fs::create_dir_all(&root).unwrap();
        assert_eq!(rollouts(&root).status, "ABSENT");
        std::fs::remove_dir_all(root).unwrap();
    }
}
