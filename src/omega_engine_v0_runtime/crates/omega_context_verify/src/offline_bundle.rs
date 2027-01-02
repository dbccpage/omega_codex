//! Offline replay bundle: its envelopes verify with zero network (ticket
//! RPL-02; C33, B06-05).
//!
//! The bundle carries, beside RPL-01's `replay/`, `records/` and `log/`:
//!
//! - `receipts.intoto.jsonl`: one ENV-01 DSSE envelope per line, each the
//!   exact bytes of a sealed execution record;
//! - `trust/policy.json`: the trust policy the registry is checked under;
//! - `trust/registry.dsse.json`: the signed capability registry (ENV-02);
//! - `sigstore/*.sigstore.json`: Sigstore v0.3 bundles, optional.
//!
//! The caller supplies a [`TrustPin`] kept outside the bundle: the policy's
//! digest and the registry version. A different policy or version is
//! refused. Every signature is checked with keys already in hand, so nothing
//! is fetched.
//!
//! Order and completeness come from the log and the head pin, never from
//! the bundle: a line the log names but the bundle lacks is
//! `ENVELOPE_MISSING`, a line the log does not name is
//! `ENVELOPE_NOT_IN_LOG`. The bundle's own line order is not evidence.
//!
//! Sigstore bundles are reported `SIGSTORE_NOT_VERIFIED` when present: this
//! module has no offline Rekor inclusion-proof checker, and a bundle it
//! cannot check is never counted as checked.
//!
//! Offline verification covers signatures and the pinned policy;
//! completeness comes from the log and head pin. AuthorityEffect: None.

use crate::{axis, chain, sha256_ref, Axis, Bundle};
use omega_epistemic_immune_system::authenticated::TrustPolicy;
use omega_epistemic_immune_system::capability_registry::verify_registry;
use omega_kernel::receipt_envelope::{self, DsseVerifier};
use omega_types::execution_record::{ExecutionRecord, RECORD_PREDICATE};
use serde::Serialize;
use std::collections::BTreeMap;

pub const OFFLINE_REPORT_SCHEMA: &str = "omega.offline_bundle_report.v1";
pub const RECEIPTS_FILE: &str = "receipts.intoto.jsonl";
pub const POLICY_FILE: &str = "trust/policy.json";
pub const REGISTRY_FILE: &str = "trust/registry.dsse.json";
pub const SIGSTORE_DIR: &str = "sigstore";

const OK: [&str; 3] = ["VERIFIED", "COMPLETE", "ABSENT"];
const INCOMPLETE: [&str; 3] = ["UNVERIFIABLE", "RECOVERABLE_PARTIAL", "SIGSTORE_NOT_VERIFIED"];

/// What the caller kept outside the bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrustPin {
    /// `sha256:<hex>` of `trust/policy.json`.
    pub policy_sha256: String,
    /// The capability-registry version the caller pinned.
    pub registry_version: u64,
}

/// One line of `receipts.intoto.jsonl`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LineReport {
    /// 1-based line number in the bundle file.
    pub line: usize,
    pub custody: String,
    pub run_id: Option<String>,
    pub status: String,
    pub detail: Option<String>,
}

/// The offline report: one axis per question, never one verdict.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OfflineBundleReport {
    pub schema: String,
    pub trust_policy: Axis,
    pub registry: Axis,
    pub registry_version: Option<u64>,
    pub envelopes: Axis,
    pub chain: Axis,
    pub completeness: Axis,
    pub sigstore: Axis,
    pub lines: Vec<LineReport>,
    pub failed: usize,
    pub incomplete: usize,
    pub authority_effect: String,
}

impl OfflineBundleReport {
    fn tally(&mut self) {
        let axes = [
            &self.trust_policy,
            &self.registry,
            &self.envelopes,
            &self.chain,
            &self.completeness,
            &self.sigstore,
        ];
        self.failed = 0;
        self.incomplete = 0;
        for a in axes {
            if INCOMPLETE.contains(&a.status.as_str()) {
                self.incomplete += 1;
            } else if !OK.contains(&a.status.as_str()) {
                self.failed += 1;
            }
        }
    }
}

fn trust(bundle: &Bundle, pin: &TrustPin, now: u64) -> (Axis, Axis, Option<u64>) {
    let policy_scope = "trust/policy.json against the caller's pinned digest";
    let registry_scope = "trust/registry.dsse.json under the pinned policy and version";
    let policy_bytes = match std::fs::read(bundle.root.join(POLICY_FILE)) {
        Ok(b) => b,
        Err(e) => {
            return (
                axis("TRUST_POLICY_MISSING", policy_scope, e.to_string()),
                axis("NOT_CHECKED", registry_scope, Some("no policy".to_owned())),
                None,
            )
        }
    };
    let digest = sha256_ref(&policy_bytes);
    if digest != pin.policy_sha256 {
        return (
            axis("TRUST_POLICY_MISMATCH", policy_scope, Some(format!("pinned {}, bundle {digest}", pin.policy_sha256))),
            axis("NOT_CHECKED", registry_scope, Some("policy not pinned".to_owned())),
            None,
        );
    }
    let policy: TrustPolicy = match serde_json::from_slice(&policy_bytes) {
        Ok(p) => p,
        Err(e) => {
            return (
                axis("TRUST_POLICY_SHAPE", policy_scope, e.to_string()),
                axis("NOT_CHECKED", registry_scope, Some("policy unreadable".to_owned())),
                None,
            )
        }
    };
    let policy_axis = axis("VERIFIED", policy_scope, None);
    let registry_bytes = match std::fs::read(bundle.root.join(REGISTRY_FILE)) {
        Ok(b) => b,
        Err(e) => return (policy_axis, axis("REGISTRY_MISSING", registry_scope, e.to_string()), None),
    };
    match verify_registry(&registry_bytes, &policy, now) {
        Err(r) => (policy_axis, axis(&r.code, registry_scope, Some(r.message)), None),
        Ok(v) if v.registry.version != pin.registry_version => (
            policy_axis,
            axis(
                "REGISTRY_VERSION_MISMATCH",
                registry_scope,
                Some(format!("pinned v{}, bundle v{}", pin.registry_version, v.registry.version)),
            ),
            Some(v.registry.version),
        ),
        Ok(v) => (
            policy_axis,
            axis("VERIFIED", registry_scope, Some(format!("v{}, set {}", v.registry.version, v.set_digest))),
            Some(v.registry.version),
        ),
    }
}

fn read_lines(bundle: &Bundle, verifier: &dyn DsseVerifier) -> Result<Vec<LineReport>, Axis> {
    let scope = "receipts.intoto.jsonl: one ENV-01 record envelope per line";
    let bytes = std::fs::read(bundle.root.join(RECEIPTS_FILE))
        .map_err(|e| axis("RECEIPTS_MISSING", scope, e.to_string()))?;
    let body = bytes.strip_suffix(b"\n").unwrap_or(&bytes);
    if body.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for (index, line) in body.split(|b| *b == b'\n').enumerate() {
        let custody = sha256_ref(line);
        let mut report = LineReport {
            line: index + 1,
            custody,
            run_id: None,
            status: "VERIFIED".into(),
            detail: None,
        };
        if line.is_empty() || line.contains(&b'\r') {
            report.status = "RECEIPTS_LINE_SHAPE".into();
            report.detail = Some("empty line or CR".into());
            out.push(report);
            continue;
        }
        let parsed = receipt_envelope::verify(line, verifier)
            .map_err(|r| (r.code.to_owned(), r.detail))
            .and_then(|receipt| {
                if receipt.statement.predicate_type() != RECORD_PREDICATE {
                    return Err(("RECEIPTS_PREDICATE".to_owned(), receipt.statement.predicate_type().to_owned()));
                }
                ExecutionRecord::from_statement(&receipt.statement).map_err(|r| (r.code.to_owned(), r.detail))
            });
        match parsed {
            Ok(record) => report.run_id = Some(record.run_id),
            Err((code, detail)) => {
                report.status = code;
                report.detail = Some(detail);
            }
        }
        out.push(report);
    }
    Ok(out)
}

fn sigstore(bundle: &Bundle) -> Axis {
    let scope = "sigstore/*.sigstore.json (Sigstore v0.3, persisted inclusion proofs)";
    let directory = bundle.root.join(SIGSTORE_DIR);
    match std::fs::symlink_metadata(&directory) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            return axis("ABSENT", scope, Some("no Sigstore bundle carried".to_owned()));
        }
        Err(e) => return axis("SIGSTORE_UNREADABLE", scope, e.to_string()),
        Ok(metadata) if !metadata.file_type().is_dir() => {
            return axis("SIGSTORE_DIRECTORY_INVALID", scope, Some("Sigstore path must be a regular directory".to_owned()));
        }
        Ok(_) => {}
    }
    let entries = match std::fs::read_dir(&directory) {
        Ok(entries) => entries,
        Err(e) => return axis("SIGSTORE_UNREADABLE", scope, e.to_string()),
    };
    let mut count = 0;
    for entry in entries {
        let entry = match entry {
            Ok(entry) => entry,
            Err(e) => return axis("SIGSTORE_UNREADABLE", scope, e.to_string()),
        };
        if !entry.file_name().to_str().is_some_and(|n| n.ends_with(".sigstore.json")) {
            continue;
        }
        match entry.file_type() {
            Ok(kind) if kind.is_file() => count += 1,
            Ok(_) => return axis("SIGSTORE_ENTRY_INVALID", scope, Some("Sigstore bundle must be a regular file".to_owned())),
            Err(e) => return axis("SIGSTORE_UNREADABLE", scope, e.to_string()),
        }
    }
    if count == 0 {
        return axis("ABSENT", scope, Some("no Sigstore bundle carried".to_owned()));
    }
    axis(
        "SIGSTORE_NOT_VERIFIED",
        scope,
        Some(format!("{count} bundle(s) carried; no offline inclusion-proof checker is built")),
    )
}

/// Verify the bundle's envelopes offline. `record_verifier` holds the
/// host-records key; `pin` and `now` come from outside the bundle.
pub fn verify_offline_bundle(
    bundle: &Bundle,
    record_verifier: &dyn DsseVerifier,
    pin: &TrustPin,
    now: u64,
) -> OfflineBundleReport {
    let (trust_policy, registry, registry_version) = trust(bundle, pin, now);
    let (chain_axis, named) = chain(bundle);
    let envelope_scope = "receipts.intoto.jsonl: one ENV-01 record envelope per line";
    let completeness_scope = "every record the log names has its envelope, and no other";
    let (envelopes, lines) = match read_lines(bundle, record_verifier) {
        Err(a) => (a, Vec::new()),
        Ok(lines) => {
            let bad = lines.iter().find(|l| l.status != "VERIFIED");
            let a = match bad {
                Some(l) => axis(&l.status, envelope_scope, Some(format!("line {}", l.line))),
                None => axis("VERIFIED", envelope_scope, Some(format!("{} envelope(s)", lines.len()))),
            };
            (a, lines)
        }
    };

    let completeness = if !matches!(chain_axis.status.as_str(), "COMPLETE") {
        axis(
            &chain_axis.status,
            completeness_scope,
            Some("the log does not establish completeness against the pin".to_owned()),
        )
    } else {
        let by_custody: BTreeMap<&str, &LineReport> = lines.iter().map(|l| (l.custody.as_str(), l)).collect();
        let mut named_custody: BTreeMap<&str, &str> = BTreeMap::new();
        let mut verdict = axis("COMPLETE", completeness_scope, Some(format!("{} record(s)", named.len())));
        for (run_id, custody) in &named {
            named_custody.insert(custody.as_str(), run_id.as_str());
            if !by_custody.contains_key(custody.as_str()) {
                let same_run = lines.iter().any(|l| l.run_id.as_deref() == Some(run_id.as_str()));
                verdict = axis(
                    if same_run { "ENVELOPE_CUSTODY_MISMATCH" } else { "ENVELOPE_MISSING" },
                    completeness_scope,
                    Some(format!("{run_id}: the log names {custody}")),
                );
                break;
            }
        }
        if verdict.status == "COMPLETE" {
            if let Some(extra) = lines.iter().find(|l| !named_custody.contains_key(l.custody.as_str())) {
                verdict = axis(
                    "ENVELOPE_NOT_IN_LOG",
                    completeness_scope,
                    Some(format!("line {} ({:?}) is not named in the log", extra.line, extra.run_id)),
                );
            }
        }
        verdict
    };

    let mut report = OfflineBundleReport {
        schema: OFFLINE_REPORT_SCHEMA.into(),
        trust_policy,
        registry,
        registry_version,
        envelopes,
        chain: chain_axis,
        completeness,
        sigstore: sigstore(bundle),
        lines,
        failed: 0,
        incomplete: 0,
        authority_effect: "None".into(),
    };
    report.tally();
    report
}
