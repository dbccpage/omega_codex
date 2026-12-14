//! Woland W-RUN gates.
//!
//! This crate is the executable schedule for wave W-RUN. It is not a version
//! after v013. `src/rust/omega_engine/woland_v013` remains the maintained
//! v001–v012 implementation. AuthorityEffect is None. This crate does not open
//! a socket, call a model, or move an archive path.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use serde_json::{json, Value};
use sha2::{Digest, Sha256};

pub const LIVE_REFUSAL: &str = "ERROR: --mode live is not authorized";
pub const MISSING_FUGU_BASE_ERROR: &str = "fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env";

pub const WAVE0_PATHS: [&str; 5] = [
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/001_the_omega_engine.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/textbook.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/the_white_barn.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_narrative_system.md",
    "experiments/anomalon/omega_engine_moscow/omega_engine/moscow/unified_trace_system.md",
];

pub const HELD_OUT: [&str; 2] = [
    "experiments/anomalon/omega_engine_moscow/woland/002_first_consolidation.md",
    "experiments/anomalon/omega_engine_moscow/woland/003_kwik_kwio_and_matryoshka_design.md",
];

pub const HISTORICAL_CONTRACTS: &[HistoricalContract] = &[
    HistoricalContract {
        name: "CogOps",
        live_rel: "experiments/anomalon/omega_engine_moscow/cogops/contracts.py",
        archive_rel: "experiments/anomalon/omega_engine_moscow/_archive/wave1_v13/cogops/moscow/contracts.py",
    },
    HistoricalContract {
        name: "Woland",
        live_rel: "experiments/anomalon/omega_engine_moscow/woland_v0001/contracts.py",
        archive_rel: "experiments/anomalon/omega_engine_moscow/_archive/wave1_v13/woland/v0000/contracts.py",
    },
    HistoricalContract {
        name: "Operads",
        live_rel: "experiments/anomalon/omega_engine_moscow/operads/contracts.py",
        archive_rel:
            "experiments/anomalon/omega_engine_moscow/_archive/live_remainder_20261213/symbol_game/operads/contracts.py",
    },
    HistoricalContract {
        name: "EIS",
        live_rel: "experiments/anomalon/omega_engine_moscow/eis/contracts.py",
        archive_rel: "experiments/anomalon/omega_engine_moscow/_archive/wave1_v13/eis/moscow/contracts.py",
    },
    HistoricalContract {
        name: "Omega Engine OS",
        live_rel: "experiments/anomalon/omega_engine_os/contracts.py",
        archive_rel: "experiments/anomalon/omega_engine_moscow/_archive/wave1_v13/os/moscow/contracts.py",
    },
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HistoricalContract {
    pub name: &'static str,
    pub live_rel: &'static str,
    pub archive_rel: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractCheck {
    Missing,
    Modified { observed: String },
    Bound,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveStatus {
    pub wave_id: &'static str,
    pub authority_effect: &'static str,
    pub required_tests_complete: bool,
    pub offline_scope_complete: bool,
    pub live_scope_authorized: bool,
    pub live_scope_complete: bool,
    pub archive_authorized: bool,
}

impl WaveStatus {
    /// A finished offline scope is not a finished wave. Live and archive stay separate.
    pub fn fully_complete(&self) -> bool {
        self.required_tests_complete
            && self.offline_scope_complete
            && self.live_scope_authorized
            && self.live_scope_complete
            && self.archive_authorized
    }
}

pub struct WaveReport {
    pub passing: Vec<String>,
    pub failing: Vec<String>,
    pub excluded: Vec<String>,
    pub blocked: Vec<String>,
    pub from_clean_checkout: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchiveRequest<'a> {
    pub completeness: &'a str,
    pub stop_after: &'a str,
    pub path: &'a str,
    pub schedule: &'a WaveStatus,
    pub allowed_paths: &'a [&'a str],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchiveDecision {
    pub refused: bool,
    pub reason: String,
    pub moved: bool,
}

impl ArchiveDecision {
    pub fn refused(reason: &str) -> Self {
        Self {
            refused: true,
            reason: reason.to_string(),
            moved: false,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProviderReply {
    pub ok: bool,
    pub family: String,
    pub model: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OfflineReceipt {
    pub ok: bool,
    pub error: String,
    pub http_calls: usize,
    pub transport_calls: usize,
    pub fallback_rejected: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtractionDisposition {
    Admitted,
    EncounteredAndRejected,
    NotEncountered,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CorrespondenceReport {
    pub matches: bool,
    pub failures: Vec<String>,
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(digest.len() * 2);
    for byte in digest {
        out.push_str(&format!("{byte:02x}"));
    }
    out
}

pub fn w_run_declared_status() -> WaveStatus {
    WaveStatus {
        wave_id: "W-RUN",
        authority_effect: "None",
        required_tests_complete: false,
        offline_scope_complete: false,
        live_scope_authorized: false,
        live_scope_complete: false,
        archive_authorized: false,
    }
}

pub fn status_from_execution(report: &WaveReport) -> WaveStatus {
    // Excluded and blocked rows are not failing defects.
    let offline_ok =
        report.failing.is_empty() && report.from_clean_checkout && !report.passing.is_empty();
    WaveStatus {
        wave_id: "W-RUN",
        authority_effect: "None",
        required_tests_complete: offline_ok,
        offline_scope_complete: offline_ok,
        live_scope_authorized: false,
        live_scope_complete: false,
        archive_authorized: false,
    }
}

pub fn archive_admitted(completeness: &str, stop_after: &str) -> bool {
    completeness == "FULL" && stop_after == "l4"
}

pub fn w_run_allowed_archive() -> &'static [&'static str] {
    &[]
}

pub fn prose_authorizes_archive(text: &str) -> bool {
    text.lines()
        .any(|line| line.trim() == "archive_authorized = true")
}

/// Consult the exact completeness gate and the schedule. Do not move a file.
pub fn cmd_archive(request: &ArchiveRequest<'_>) -> ArchiveDecision {
    if !archive_admitted(request.completeness, request.stop_after) {
        return ArchiveDecision::refused("completeness fields do not match FULL and l4 exactly");
    }
    if !request.schedule.archive_authorized {
        return ArchiveDecision::refused("Complete is not Authorized");
    }
    if !request
        .allowed_paths
        .iter()
        .any(|path| *path == request.path)
    {
        return ArchiveDecision::refused("path is not on the wave allow list");
    }
    if !request.schedule.required_tests_complete {
        return ArchiveDecision::refused("required tests are not complete");
    }
    ArchiveDecision::refused("archive moves are forbidden")
}

pub fn fallback_rejected(fallback: &str) -> bool {
    !fallback.is_empty()
}

pub fn live_mode_authorized(mode: &str) -> bool {
    mode == "offline"
}

pub fn dispatch_mode(mode: &str, transport: impl FnOnce()) -> i32 {
    if !live_mode_authorized(mode) {
        return 2;
    }
    transport();
    0
}

fn fugu_base(env: &BTreeMap<String, String>) -> Option<String> {
    let raw = env.get("FUGU_BASE_URL")?;
    let base = raw.trim().trim_end_matches('/');
    if base.is_empty() {
        None
    } else {
        Some(base.to_string())
    }
}

fn refused_receipt(error: &str, fallback_was_rejected: bool) -> OfflineReceipt {
    OfflineReceipt {
        ok: false,
        error: error.to_string(),
        http_calls: 0,
        transport_calls: 0,
        fallback_rejected: fallback_was_rejected,
    }
}

/// One bout, one counter. The closures do not receive a log.
pub fn run_offline(
    env: &BTreeMap<String, String>,
    fallback_url: &str,
    openrouter: impl FnOnce() -> ProviderReply,
    fugu: impl FnOnce() -> ProviderReply,
) -> OfflineReceipt {
    if fallback_rejected(fallback_url) {
        if fugu_base(env).is_none() {
            return refused_receipt(MISSING_FUGU_BASE_ERROR, true);
        }
        return refused_receipt("silent fallback URL is a failure", true);
    }
    if fugu_base(env).is_none() {
        return refused_receipt(MISSING_FUGU_BASE_ERROR, false);
    }
    let mut calls = 0;
    calls += 1;
    let openrouter_reply = openrouter();
    calls += 1;
    let fugu_reply = fugu();
    if !openrouter_reply.ok || !fugu_reply.ok {
        return OfflineReceipt {
            ok: false,
            error: "unsuccessful provider response".to_string(),
            http_calls: calls,
            transport_calls: calls,
            fallback_rejected: false,
        };
    }
    if openrouter_reply.family.is_empty()
        || fugu_reply.family.is_empty()
        || openrouter_reply.family == fugu_reply.family
    {
        return OfflineReceipt {
            ok: false,
            error: "mocked providers did not return two families".to_string(),
            http_calls: calls,
            transport_calls: calls,
            fallback_rejected: false,
        };
    }
    OfflineReceipt {
        ok: true,
        error: String::new(),
        http_calls: calls,
        transport_calls: calls,
        fallback_rejected: false,
    }
}

pub fn otherwise_eligible(path: &str) -> bool {
    !path.trim().is_empty() && path.ends_with(".md")
}

pub fn wave0_feeds_extraction(path: &str) -> bool {
    WAVE0_PATHS.contains(&path)
}

pub fn classify_presented(path: &str, candidates: &[&str]) -> ExtractionDisposition {
    if !candidates.iter().any(|candidate| *candidate == path) {
        return ExtractionDisposition::NotEncountered;
    }
    if wave0_feeds_extraction(path) {
        ExtractionDisposition::Admitted
    } else {
        ExtractionDisposition::EncounteredAndRejected
    }
}

pub fn model_family(model_id: &str) -> String {
    let head = model_id
        .split_once('/')
        .map(|(head, _)| head)
        .unwrap_or(model_id);
    head.trim().to_lowercase()
}

pub fn recorded_model_family(model_id: &str) -> &'static str {
    match model_id {
        "meta/muse-ember-1.1:free" | "meta/other" => "meta",
        "nvidia/nemotron-3.5-super-vl:free" | "nvidia/nemotron-3-ultra-550b-a55b:free" => "nvidia",
        "recursive/flint-v1.1:free" => "recursive",
        _ => "",
    }
}

pub fn first_different_recorded_family<'a>(avoid: &str, pool: &[&'a str]) -> Option<&'a str> {
    let avoid_family = recorded_model_family(avoid);
    pool.iter()
        .copied()
        .find(|model| recorded_model_family(model) != avoid_family)
}

pub fn pick_different_family(avoid_model: &str, pool: &[&str]) -> Result<String, String> {
    let avoid_family = model_family(avoid_model);
    for model in pool {
        if model_family(model) != avoid_family {
            return Ok((*model).to_string());
        }
    }
    Err(format!(
        "M-08 cross-family violation: no model in {pool:?} differs in family from {avoid_model:?}"
    ))
}

pub fn check_historical_contract(bytes: Option<&[u8]>, expected_sha256: &str) -> ContractCheck {
    let Some(bytes) = bytes else {
        return ContractCheck::Missing;
    };
    let observed = sha256_hex(bytes);
    if observed == expected_sha256 {
        ContractCheck::Bound
    } else {
        ContractCheck::Modified { observed }
    }
}

pub fn manifest_sha256(paths: &[&str]) -> String {
    let mut ordered = paths.to_vec();
    ordered.sort_unstable();
    ordered.dedup();
    sha256_hex(ordered.join("\n").as_bytes())
}

pub fn manifest_matches(paths: &[&str], expected: &str) -> bool {
    manifest_sha256(paths) == expected
}

pub fn execution_receipt_json(
    wave_id: &str,
    git_commit: &str,
    dirty_worktree: bool,
    test_registry_digest: &str,
    test_id: &str,
    command: &str,
    exit_code: i32,
    dependency_digests: &BTreeMap<String, String>,
) -> Value {
    json!({
        "wave_id": wave_id,
        "git_commit": git_commit,
        "dirty_worktree": dirty_worktree,
        "test_registry_digest": test_registry_digest,
        "test_id": test_id,
        "command": command,
        "exit_code": exit_code,
        "dependency_digests": dependency_digests,
        "authority_effect": "None",
    })
}

pub fn check_correspondence(ledger: &str, independent_wave0: &[&str]) -> CorrespondenceReport {
    let mut failures = Vec::new();
    if !archive_admitted("FULL", "l4") {
        failures.push("FULL and l4 must be admitted".to_string());
    }
    if archive_admitted("FULL ", "l4") || archive_admitted("FULL", "l4 ") {
        failures.push("trailing space must be refused".to_string());
    }
    if !fallback_rejected(" ") || !fallback_rejected("https://silent-fallback.invalid/v1") {
        failures.push("nonempty fallback must be rejected".to_string());
    }
    if fallback_rejected("") {
        failures.push("empty fallback must not be rejected".to_string());
    }
    if live_mode_authorized("live") || !live_mode_authorized("offline") {
        failures.push("only offline mode is authorized".to_string());
    }
    let mut left = independent_wave0.to_vec();
    let mut right = WAVE0_PATHS.to_vec();
    left.sort_unstable();
    right.sort_unstable();
    if independent_wave0.len() != 5 || left != right {
        failures.push("wave0 set does not match the independent five paths".to_string());
    }
    let presented: Vec<&str> = WAVE0_PATHS.iter().copied().chain(HELD_OUT).collect();
    for path in HELD_OUT {
        if !otherwise_eligible(path) || wave0_feeds_extraction(path) {
            failures.push(format!(
                "held-out path is not an eligible exclusion: {path}"
            ));
        }
        if classify_presented(path, &presented) != ExtractionDisposition::EncounteredAndRejected {
            failures.push(format!(
                "held-out path was not rejected when presented: {path}"
            ));
        }
    }
    for key in [
        "required_tests_complete = ",
        "offline_scope_complete = ",
        "live_scope_authorized = ",
        "live_scope_complete = ",
        "archive_authorized = ",
    ] {
        if !ledger.contains(key) {
            failures.push(format!("ledger missing {key}"));
        }
    }
    if !ledger.contains("archive_authorized = false") {
        failures.push("ledger missing archive_authorized = false".to_string());
    }
    if !ledger.contains("w_run_allowed_archive = []") {
        failures.push("ledger missing empty archive allow list".to_string());
    }
    if ledger.contains("W-RUN finished this session") {
        failures.push("ledger still calls the wave finished".to_string());
    }
    let mut env = BTreeMap::new();
    env.insert(
        "FUGU_BASE_URL".to_string(),
        "https://fugu.example/v1".to_string(),
    );
    let bout = run_offline(
        &env,
        "",
        || ProviderReply {
            ok: true,
            family: "openrouter".to_string(),
            model: "meta/muse-ember-1.1:free".to_string(),
        },
        || ProviderReply {
            ok: true,
            family: "fugu".to_string(),
            model: "fugu-ultra-v2.0".to_string(),
        },
    );
    if !bout.ok || bout.http_calls != 2 {
        failures.push("positive offline bout did not measure two calls".to_string());
    }
    let decision = cmd_archive(&ArchiveRequest {
        completeness: "FULL",
        stop_after: "l4",
        path: "not/authorized",
        schedule: &w_run_declared_status(),
        allowed_paths: &[],
    });
    if decision.moved || decision.reason != "Complete is not Authorized" {
        failures.push("archive command did not keep Complete separate from Authorized".to_string());
    }
    if !w_run_allowed_archive().is_empty() {
        failures.push("W-RUN allow list is not empty".to_string());
    }
    if first_different_recorded_family(
        "meta/muse-ember-1.1:free",
        &[
            "meta/muse-ember-1.1:free",
            "nvidia/nemotron-3.5-super-vl:free",
            "nvidia/nemotron-3-ultra-550b-a55b:free",
            "recursive/flint-v1.1:free",
        ],
    ) != Some("nvidia/nemotron-3.5-super-vl:free")
    {
        failures.push("recorded family pick does not match the Lean ids".to_string());
    }
    if first_different_recorded_family(
        "meta/muse-ember-1.1:free",
        &["meta/muse-ember-1.1:free", "meta/other"],
    )
    .is_some()
    {
        failures.push("same-family recorded pool must refuse".to_string());
    }
    CorrespondenceReport {
        matches: failures.is_empty(),
        failures,
    }
}

fn reply_from(value: Option<&Value>) -> ProviderReply {
    let Some(value) = value else {
        return ProviderReply {
            ok: false,
            family: String::new(),
            model: String::new(),
        };
    };
    ProviderReply {
        ok: value
            .get("ok")
            .and_then(|item| item.as_bool())
            .unwrap_or(false),
        family: value
            .get("family")
            .and_then(|item| item.as_str())
            .unwrap_or("")
            .to_string(),
        model: value
            .get("model")
            .and_then(|item| item.as_str())
            .unwrap_or("")
            .to_string(),
    }
}

fn offline_json(receipt: &OfflineReceipt) -> Value {
    json!({
        "ok": receipt.ok,
        "error": receipt.error,
        "http_calls": receipt.http_calls,
        "transport_calls": receipt.transport_calls,
        "fallback_rejected": receipt.fallback_rejected,
        "authority_effect": "None",
    })
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, (i32, Value)> {
    match cmd {
        "live" => Err((
            2,
            json!({
                "ok": false,
                "error": LIVE_REFUSAL,
                "http_calls": 0,
                "transport_calls": 0,
                "authority_effect": "None",
            }),
        )),
        "offline" => {
            let mut env = BTreeMap::new();
            if let Some(map) = body.get("env").and_then(|item| item.as_object()) {
                for (key, value) in map {
                    if let Some(text) = value.as_str() {
                        env.insert(key.clone(), text.to_string());
                    }
                }
            }
            let fallback = body
                .get("fallback_url")
                .and_then(|item| item.as_str())
                .unwrap_or("");
            let openrouter = reply_from(body.get("openrouter"));
            let fugu = reply_from(body.get("fugu"));
            let receipt = run_offline(&env, fallback, || openrouter.clone(), || fugu.clone());
            let value = offline_json(&receipt);
            if receipt.ok {
                Ok(value)
            } else {
                Err((2, value))
            }
        }
        "schedule" => {
            let status = w_run_declared_status();
            Ok(json!({
                "ok": true,
                "wave_id": status.wave_id,
                "authority_effect": status.authority_effect,
                "required_tests_complete": status.required_tests_complete,
                "offline_scope_complete": status.offline_scope_complete,
                "live_scope_authorized": status.live_scope_authorized,
                "live_scope_complete": status.live_scope_complete,
                "archive_authorized": status.archive_authorized,
                "fully_complete": status.fully_complete(),
            }))
        }
        other => Err((
            1,
            json!({
                "ok": false,
                "error": format!("unknown command: {other}"),
                "authority_effect": "None",
            }),
        )),
    }
}
