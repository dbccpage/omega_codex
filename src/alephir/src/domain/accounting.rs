//! Full-cost compression accounting (ALEPHIR_REFACTOR_004, TARGET 004).
//!
//! AuthorityEffect: None.
//!
//! Pure domain: the caller hands in measured byte counts and digests (the
//! infrastructure reads and compresses the files); this module checks the
//! manifest's obligations and builds the ledger. Every byte the decoder needs
//! is charged either to `shared_infrastructure_bytes` (reusable across
//! corpora: decoders, shared dictionaries, toolchain pieces the manifest lists)
//! or to `incremental_corpus_bytes` (this corpus: the archive, residuals,
//! corpus-specific rules), never both and never neither. When original `.lean`
//! sources exist, their raw, zlib-9 and zstd-19 sizes are the baseline every
//! ratio is reported against; a ratio against literal ExportIR JSONL is
//! reported only beside them. Ratios are exact integer pairs
//! `[candidate_bytes, baseline_bytes]`; no float is computed.
//!
//! Authority (final repair F01-F03): a replay receipt
//! (`aleph_ir.replay-receipt/v1`) is checked for integrity and consistency
//! only (SHA-256 recomputes, payload digest is the archive's, toolchain,
//! axiom allowlist by exact full name, flags, distinct pair, class/relation).
//! An unsigned, self-sealed receipt cannot show that Lean ran, and a checked
//! declaration pair is not a checked archive, so no receipt here ever sets
//! `verified_mathematical_consolidation`: a verified-consolidation claim is
//! always refused `archive-verification-unavailable` (Phase 10 obligation:
//! decode the archive, map each substitution to the declarations it
//! rebuilds, run the hardened verifier on exactly those, cover every
//! transformation). Costs are reported in three classes: declared (what the
//! caller's manifest lists, measured), reconstruction-complete and
//! verification-complete (both unestablished here and reported as such).
//! Declaring M1 or M4 does not check exact-source reconstruction or demand
//! preservation; the ledger says so.

use crate::outcome::{MathematicalOutcome, RefusalReason};
use serde::Serialize;
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

pub const ACCOUNT_MANIFEST_SCHEMA: &str = "aleph_ir.account-manifest/v1";
pub const ACCOUNT_LEDGER_SCHEMA: &str = "aleph_ir.account-ledger/v1";
pub const REPLAY_RECEIPT_SCHEMA: &str = "aleph_ir.replay-receipt/v1";
/// Exact full names; `Fake.propext` is not `propext`.
pub const STANDARD_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
pub const ZSTD_LEVEL: i32 = 19;
pub const ARCHIVE_VERIFICATION_UNAVAILABLE: &str = "archive-verification-unavailable";
pub const ZLIB_LEVEL: u32 = 9;

/// verify_replay class -> the consolidation relation it promotes.
pub const VERIFIED_CLASSES: [(&str, &str); 3] = [
    ("exact-structural", "exact structural agreement"),
    ("proved-propositional", "propositional equality"),
    ("proved-logical-iff", "logical equivalence"),
];

#[derive(Clone, Copy, PartialEq, Eq, Debug, Serialize)]
pub enum Mode {
    M1,
    M2,
    M3,
    M4,
    M5,
}

impl Mode {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw {
            "M1" => Some(Self::M1),
            "M2" => Some(Self::M2),
            "M3" => Some(Self::M3),
            "M4" => Some(Self::M4),
            "M5" => Some(Self::M5),
            _ => None,
        }
    }

    pub fn meaning(self) -> &'static str {
        match self {
            Self::M1 => "exact .lean source reconstruction",
            Self::M2 => "elaborated declaration reconstruction (ExportIR records)",
            Self::M3 => "theorem statements plus independently checked replacement proofs",
            Self::M4 => "preservation of a declared demand, with a loss ledger",
            Self::M5 => "lossy summarization (no reconstruction credit)",
        }
    }

    fn credit(self) -> &'static str {
        match self {
            Self::M5 => "none",
            Self::M4 => "demand-only",
            _ => "reconstruction",
        }
    }
}

/// One measured file of the cost ledger.
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct MeasuredFile {
    pub path: String,
    pub role: String,
    pub bytes: u64,
    pub sha256: String,
    #[serde(skip)]
    pub declared_sha256: Option<String>,
}

/// Original `.lean` source baseline: every `*.lean` file under the source
/// root, not a caller-chosen subset.
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
pub struct SourceBaseline {
    pub status: &'static str,
    pub file_count: u64,
    pub raw_bytes: u64,
    pub zlib9_concat_bytes: u64,
    pub zstd19_concat_bytes: u64,
    pub zlib9_per_file_bytes: u64,
    pub zstd19_per_file_bytes: u64,
    /// SHA-256 over the sorted `path\tsha256\n` lines of the source files.
    pub files_sha256: String,
}

#[derive(Clone, Debug)]
pub enum SourceInput {
    Measured(SourceBaseline),
    /// Source root given but no `.lean` file under it.
    Empty,
    /// No source root; the manifest must say why.
    Absent(Option<String>),
}

#[derive(Clone, Debug)]
pub struct AccountInput {
    pub mode_raw: String,
    pub claims_verified: bool,
    pub declared_toolchain: Option<String>,
    pub observed_toolchain: Option<String>,
    pub source: SourceInput,
    pub archive: Option<MeasuredFile>,
    pub shared: Vec<MeasuredFile>,
    pub incremental: Vec<MeasuredFile>,
    pub literal_jsonl: Option<MeasuredFile>,
    pub incremental_zlib9_bytes: u64,
    pub incremental_zstd19_bytes: u64,
    pub replay_receipt: Option<Value>,
    /// The receipt file as charged bytes (a required certificate).
    pub receipt_file: Option<MeasuredFile>,
    pub demand: Option<String>,
    pub loss_ledger: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct ReceiptSummary {
    pub receipt_sha256: String,
    pub payload_sha256: String,
    pub relation: String,
    pub verify_class: String,
    pub left: String,
    pub right: String,
    pub axioms: Vec<String>,
    pub toolchain: String,
    /// `measured` (the `lean` binary was run) or `manifest-declared`.
    pub toolchain_source: &'static str,
    pub authenticated: bool,
    /// Always `integrity-only`: consistency of the record, not evidence
    /// that Lean ran or that the archive is the checked transformation.
    pub authority: &'static str,
}

#[derive(Clone, Debug, Serialize)]
pub struct Ledger {
    pub schema: &'static str,
    pub authority_effect: &'static str,
    pub mode: Mode,
    pub mode_meaning: &'static str,
    pub reconstruction_credit: &'static str,
    pub shared_infrastructure_bytes: u64,
    pub incremental_corpus_bytes: u64,
    pub total_bytes: u64,
    pub incremental_corpus_zlib9_bytes: u64,
    pub incremental_corpus_zstd19_bytes: u64,
    pub shared_infrastructure: Vec<MeasuredFile>,
    pub incremental_corpus: Vec<MeasuredFile>,
    pub archive: MeasuredFile,
    pub source_baseline: Value,
    pub literal_jsonl: Option<MeasuredFile>,
    pub ratios: Map<String, Value>,
    pub beats: Map<String, Value>,
    pub verified_mathematical_consolidation: bool,
    pub replay_receipt: Option<ReceiptSummary>,
    pub cost_classes: Value,
    pub mode_semantics: Value,
    pub demand: Option<String>,
    pub loss_ledger: Vec<String>,
    pub kolmogorov_claimed: bool,
    pub non_claims: Vec<&'static str>,
}

fn refuse<T>(code: &str, detail: impl Into<String>) -> MathematicalOutcome<T> {
    MathematicalOutcome::Refused(RefusalReason::new(code, detail))
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn is_digest(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Canonical receipt digest: SHA-256 of the receipt without
/// `receipt_sha256`, serialized with sorted keys, no whitespace, UTF-8
/// (the same bytes as Python `json.dumps(sort_keys=True,
/// separators=(",", ":"), ensure_ascii=False)`).
pub fn receipt_digest(receipt: &Map<String, Value>) -> String {
    let mut body = receipt.clone();
    body.remove("receipt_sha256");
    let text = serde_json::to_string(&Value::Object(body)).unwrap_or_default();
    sha256_hex(text.as_bytes())
}

fn str_field<'a>(obj: &'a Map<String, Value>, key: &str) -> Option<&'a str> {
    obj.get(key).and_then(Value::as_str)
}

/// Validate a replay receipt against the archive digest and the accounting
/// toolchain. Returns the refusal code on failure.
pub fn validate_receipt(
    receipt: &Value,
    archive_sha256: &str,
    toolchain: &str,
    toolchain_source: &'static str,
) -> Result<ReceiptSummary, (String, String)> {
    let err = |code: &str, detail: String| Err((code.to_string(), detail));
    let Some(obj) = receipt.as_object() else {
        return err("replay-receipt-schema", "receipt is not an object".into());
    };
    if str_field(obj, "schema") != Some(REPLAY_RECEIPT_SCHEMA) {
        return err("replay-receipt-schema", "schema".into());
    }
    let declared = str_field(obj, "receipt_sha256").unwrap_or("");
    if !is_digest(declared) || receipt_digest(obj) != declared {
        return err(
            "replay-receipt-digest-mismatch",
            "receipt_sha256 does not recompute".into(),
        );
    }
    let payload = str_field(obj, "payload_sha256").unwrap_or("");
    if payload != archive_sha256 {
        return err(
            "replay-receipt-payload-mismatch",
            format!("receipt binds {payload}, archive is {archive_sha256}"),
        );
    }
    let receipt_toolchain = str_field(obj, "toolchain").unwrap_or("");
    if receipt_toolchain.is_empty() || receipt_toolchain != toolchain {
        return err(
            "replay-receipt-toolchain-mismatch",
            format!("receipt {receipt_toolchain:?} vs accounting {toolchain:?}"),
        );
    }
    let Some(axioms) = obj.get("axioms").and_then(Value::as_array) else {
        return err("replay-receipt-schema", "axioms".into());
    };
    let mut names = Vec::with_capacity(axioms.len());
    for axiom in axioms {
        match axiom.as_str() {
            Some(name) if STANDARD_AXIOMS.contains(&name) => names.push(name.to_string()),
            Some(name) => {
                return err(
                    "replay-receipt-axiom-outside-allowlist",
                    format!("axiom {name} is not in the standard allowlist"),
                )
            }
            None => return err("replay-receipt-schema", "axiom not a string".into()),
        }
    }
    if str_field(obj, "axiom_policy") != Some("standard-mathematical") {
        return err(
            "replay-receipt-axiom-outside-allowlist",
            "axiom_policy".into(),
        );
    }
    let flag = |key: &str| obj.get(key).and_then(Value::as_bool) == Some(true);
    if !flag("kernel_checked") || !flag("policy_checked") || !flag("edge_promoted") {
        return err(
            "replay-receipt-not-kernel-checked",
            "kernel_checked, policy_checked and edge_promoted must all be true".into(),
        );
    }
    let left = str_field(obj, "left").unwrap_or("");
    let right = str_field(obj, "right").unwrap_or("");
    if left.is_empty() || right.is_empty() || left == right {
        return err(
            "replay-receipt-circular",
            "a declaration checked against itself consolidates nothing".into(),
        );
    }
    let class = str_field(obj, "verify_class").unwrap_or("");
    let relation = str_field(obj, "relation").unwrap_or("");
    if !VERIFIED_CLASSES.contains(&(class, relation)) {
        return err(
            "replay-receipt-relation",
            format!("class {class:?} does not promote relation {relation:?}"),
        );
    }
    for key in [
        "checked_source_sha256",
        "checked_log_sha256",
        "verifier_sha256",
    ] {
        if !str_field(obj, key).is_some_and(is_digest) {
            return err(
                "replay-receipt-schema",
                format!("{key} is not a SHA-256 digest"),
            );
        }
    }
    Ok(ReceiptSummary {
        receipt_sha256: declared.to_string(),
        payload_sha256: payload.to_string(),
        relation: relation.to_string(),
        verify_class: class.to_string(),
        left: left.to_string(),
        right: right.to_string(),
        axioms: names,
        toolchain: receipt_toolchain.to_string(),
        toolchain_source,
        authenticated: false,
        authority: "integrity-only",
    })
}

fn ratio(candidate: u64, baseline: u64) -> Value {
    if baseline == 0 {
        Value::Null
    } else {
        serde_json::json!([candidate, baseline])
    }
}

fn check_digest(file: &MeasuredFile, code: &str) -> Result<(), RefusalReason> {
    match &file.declared_sha256 {
        Some(declared) if declared != &file.sha256 => Err(RefusalReason::new(
            code,
            format!(
                "{}: declared {declared}, measured {}",
                file.path, file.sha256
            ),
        )),
        _ => Ok(()),
    }
}

/// Build the full-cost ledger, or refuse (exit 11) on any unmet obligation.
pub fn account(input: AccountInput) -> MathematicalOutcome<Ledger> {
    let Some(mode) = Mode::parse(&input.mode_raw) else {
        return refuse(
            "unknown-mode",
            format!("mode {:?} is not M1..M5", input.mode_raw),
        );
    };
    let Some(archive) = input.archive.clone() else {
        return refuse("archive-missing", "the manifest names no candidate archive");
    };
    if let Err(r) = check_digest(&archive, "archive-digest-mismatch") {
        return MathematicalOutcome::Refused(r);
    }
    let mut seen = BTreeSet::new();
    seen.insert(archive.path.clone());
    for file in input.shared.iter().chain(input.incremental.iter()) {
        if let Err(r) = check_digest(file, "file-digest-mismatch") {
            return MathematicalOutcome::Refused(r);
        }
        if !seen.insert(file.path.clone()) {
            return refuse(
                "duplicate-cost-entry",
                format!("{} is charged more than once", file.path),
            );
        }
    }
    if let Some(jsonl) = &input.literal_jsonl {
        if let Err(r) = check_digest(jsonl, "file-digest-mismatch") {
            return MathematicalOutcome::Refused(r);
        }
    }
    let baseline = match &input.source {
        SourceInput::Measured(b) => Some(b.clone()),
        SourceInput::Empty => {
            return refuse(
                "source-baseline-empty",
                "the source root holds no .lean file",
            )
        }
        SourceInput::Absent(Some(reason)) if !reason.trim().is_empty() => None,
        SourceInput::Absent(_) => {
            return refuse(
                "source-baseline-missing",
                "give source_root, or source_absent_reason when no .lean source exists",
            )
        }
    };
    if input.claims_verified && !matches!(mode, Mode::M2 | Mode::M3) {
        return refuse(
            "verified-claim-mode",
            format!("{mode:?} cannot carry verified mathematical consolidation"),
        );
    }
    if input.claims_verified && input.replay_receipt.is_none() {
        return refuse(
            "replay-receipt-missing",
            "a verified claim needs a replay receipt",
        );
    }
    // Integrity of any offered receipt (refuse a broken one by name).
    let mut receipt_summary = None;
    if let Some(receipt) = &input.replay_receipt {
        let (toolchain, source) = match (&input.observed_toolchain, &input.declared_toolchain) {
            (Some(t), _) => (t.clone(), "measured"),
            (None, Some(t)) => (t.clone(), "manifest-declared"),
            (None, None) => {
                return refuse(
                    "replay-receipt-toolchain-mismatch",
                    "no accounting toolchain: pass --lean or declare toolchain",
                )
            }
        };
        if let (Some(observed), Some(declared)) =
            (&input.observed_toolchain, &input.declared_toolchain)
        {
            if observed != declared {
                return refuse(
                    "replay-receipt-toolchain-mismatch",
                    format!("measured {observed:?} vs declared {declared:?}"),
                );
            }
        }
        match validate_receipt(receipt, &archive.sha256, &toolchain, source) {
            Ok(summary) => receipt_summary = Some(summary),
            Err((code, detail)) => return refuse(&code, detail),
        }
    }
    if input.claims_verified {
        // F01/F02: integrity is not authority, and a checked pair is not a
        // checked archive. Fail closed until Phase 10 binds them.
        return refuse(
            ARCHIVE_VERIFICATION_UNAVAILABLE,
            "receipt integrity is consistent, but no path here decodes the archive, \
             maps every substitution to the declarations it rebuilds and runs the \
             hardened verifier on exactly those (Phase 10 obligation)",
        );
    }
    if mode == Mode::M4
        && (input.demand.as_deref().unwrap_or("").trim().is_empty() || input.loss_ledger.is_empty())
    {
        return refuse(
            "demand-ledger-missing",
            "M4 needs a demand and a non-empty loss ledger",
        );
    }

    let shared_bytes = input
        .shared
        .iter()
        .fold(0u64, |acc, f| acc.saturating_add(f.bytes));
    // A supplied receipt is a required certificate: charged as incremental.
    let mut incremental_files = input.incremental.clone();
    if let Some(file) = &input.receipt_file {
        if !seen.insert(file.path.clone()) {
            return refuse(
                "duplicate-cost-entry",
                format!("{} is charged more than once", file.path),
            );
        }
        incremental_files.push(file.clone());
    }
    let incremental_bytes = incremental_files
        .iter()
        .fold(archive.bytes, |acc, f| acc.saturating_add(f.bytes));
    let total = shared_bytes.saturating_add(incremental_bytes);

    let mut ratios = Map::new();
    let mut beats = Map::new();
    let mut put = |name: &str, candidate: u64, base: Option<u64>| {
        let (r, b) = match base {
            Some(base) if base > 0 => (ratio(candidate, base), Value::Bool(candidate < base)),
            _ => (Value::Null, Value::Null),
        };
        ratios.insert(name.to_string(), r);
        beats.insert(name.to_string(), b);
    };
    let src = baseline.as_ref();
    for (who, bytes) in [("incremental", incremental_bytes), ("total", total)] {
        put(
            &format!("{who}_vs_source_raw"),
            bytes,
            src.map(|b| b.raw_bytes),
        );
        put(
            &format!("{who}_vs_source_zlib9"),
            bytes,
            src.map(|b| b.zlib9_concat_bytes),
        );
        put(
            &format!("{who}_vs_source_zstd19"),
            bytes,
            src.map(|b| b.zstd19_concat_bytes),
        );
    }
    put(
        "incremental_zstd19_vs_source_zstd19",
        input.incremental_zstd19_bytes,
        src.map(|b| b.zstd19_concat_bytes),
    );
    put(
        "incremental_vs_literal_jsonl",
        incremental_bytes,
        input.literal_jsonl.as_ref().map(|f| f.bytes),
    );
    let source_baseline = match (&baseline, &input.source) {
        (Some(b), _) => serde_json::to_value(b).unwrap_or(Value::Null),
        (None, SourceInput::Absent(Some(reason))) => {
            serde_json::json!({"status": "absent", "reason": reason})
        }
        _ => Value::Null,
    };
    MathematicalOutcome::Accepted(Ledger {
        schema: ACCOUNT_LEDGER_SCHEMA,
        authority_effect: "None",
        mode,
        mode_meaning: mode.meaning(),
        reconstruction_credit: mode.credit(),
        shared_infrastructure_bytes: shared_bytes,
        incremental_corpus_bytes: incremental_bytes,
        total_bytes: total,
        incremental_corpus_zlib9_bytes: input.incremental_zlib9_bytes,
        incremental_corpus_zstd19_bytes: input.incremental_zstd19_bytes,
        shared_infrastructure: input.shared,
        incremental_corpus: incremental_files,
        archive,
        source_baseline,
        literal_jsonl: input.literal_jsonl,
        ratios,
        beats,
        verified_mathematical_consolidation: false,
        replay_receipt: receipt_summary,
        cost_classes: serde_json::json!({
            "declared_artifact_bytes": total,
            "declared_by": "caller-manifest",
            "declared_package_complete": false,
            "reconstruction_complete": {
                "status": "unchecked",
                "bytes": null,
                "reason": "no decoder run here shows the listed files rebuild the corpus; \
                           unlisted interpreters, schemas or residuals may be required",
            },
            "verification_complete": {
                "status": "unavailable",
                "bytes": null,
                "reason": "archive-to-proof correspondence is a Phase 10 obligation",
            },
        }),
        mode_semantics: serde_json::json!({
            "mode_declared_only": true,
            "reconstruction_checked": false,
            "demand_preservation_checked": false,
            "detail": match mode {
                Mode::M1 => "exact .lean source reconstruction was not checked",
                Mode::M4 => "preservation of the declared demand was not checked",
                Mode::M5 => "lossy: no reconstruction credit",
                _ => "record reconstruction was not checked by the ledger; run aleph-ir-subst-verify",
            },
        }),
        demand: input.demand,
        loss_ledger: input.loss_ledger,
        kolmogorov_claimed: false,
        non_claims: vec![
            "byte counts are of the files listed; unlisted runtime (Lean toolchain, OS) is outside the ledger unless listed",
            "a replay receipt is integrity-bound by SHA-256, not authenticated, and never establishes verified consolidation",
            "the ledger does not check that the archive decodes to the corpus; run the decoder/verifier for that",
            "no Lean reconstruction or corpus-wide compression is claimed",
        ],
    })
}

#[cfg(test)]
mod phase04_tests {
    use super::*;

    #[test]
    fn receipt_digest_ignores_its_own_field_and_sorts_keys() {
        let a: Value = serde_json::from_str(r#"{"b":1,"a":"é","receipt_sha256":"x"}"#).unwrap();
        let b: Value = serde_json::from_str(r#"{"a":"é","b":1}"#).unwrap();
        assert_eq!(
            receipt_digest(a.as_object().unwrap()),
            receipt_digest(b.as_object().unwrap())
        );
        // Same bytes Python json.dumps(sort_keys, compact, ensure_ascii=False) gives.
        assert_eq!(
            receipt_digest(b.as_object().unwrap()),
            sha256_hex("{\"a\":\"é\",\"b\":1}".as_bytes())
        );
    }

    /// Same cases file the Python validator runs
    /// (omega_engine/alephir/tests/test_phase04_replay_receipt.py).
    #[test]
    fn shared_receipt_cases_match_python() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../omega_engine/alephir/tests/fixtures/replay_receipt_v1/cases.json");
        let text = std::fs::read_to_string(path).expect("shared cases file");
        let cases: Value = serde_json::from_str(&text).unwrap();
        let cases = cases.as_array().unwrap();
        assert!(cases.len() >= 10);
        for case in cases {
            let got = match validate_receipt(
                &case["receipt"],
                case["payload_sha256"].as_str().unwrap(),
                case["toolchain"].as_str().unwrap(),
                "manifest-declared",
            ) {
                Ok(_) => "ok".to_string(),
                Err((code, _)) => code,
            };
            assert_eq!(got, case["expected"].as_str().unwrap(), "{}", case["name"]);
        }
    }

    #[test]
    fn ratio_is_exact_pair_or_null() {
        assert_eq!(ratio(3, 7), serde_json::json!([3, 7]));
        assert_eq!(ratio(3, 0), Value::Null);
    }
}
