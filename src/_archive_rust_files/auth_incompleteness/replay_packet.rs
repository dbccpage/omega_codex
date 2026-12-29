//! Bounded SHA-256 replay packet for the four-configuration transition table.
//!
//! It checks that every artifact named by a packet manifest has its licensed role, path, kind and
//! SHA-256 digest; it reads the proposal, contract and terminal policy under exact key sets; it
//! enumerates the transition table, tests the clean-terminal contract, finds marked-cell
//! countertraces and compares the full-configuration report with the control-only report.
//! Terminal is `open` after a verified replay.
//!
//! Deliberate differences from the PowerShell original: the PowerShell 7.6.3 runtime pin is not
//! checked, though the manifest's recorded execution-profile strings are still required verbatim;
//! manifest paths are in the ORIGINAL layout and `PREFIX_MAP` redirects them to the recovered
//! evidence tree (the path-escape, parent-segment and link checks still apply); the optional formal
//! replay uses an installed Lean toolchain (default leanprover/lean4:v4.35.0), not the recorded
//! v4.32.2.

use crate::strict_json;
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

pub const PACKET_SCHEMA: &str = "coda.authorization_incompleteness.replay-packet.v1";
pub const MANIFEST_SCHEMA: &str = "coda.authorization_incompleteness.packet-manifest.v1";
pub const PACKET_ID: &str = "AIT-G3-FINITE-TRANSITION-REPLAY-V4";
pub const PROPOSAL_SCHEMA: &str = "coda.authorization_incompleteness.transition-proposal.v1";
pub const CONTRACT_SCHEMA: &str = "coda.authorization_incompleteness.transition-contract.v1";
pub const POLICY_SCHEMA: &str = "coda.authorization_incompleteness.terminal-policy.v1";

pub const ORIGINAL_PREFIX: &str = "coda_university/coda_research/authorization_an_incompleteness_theory/";
pub const EVIDENCE_REL: &str = "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/";
pub const DEFAULT_MANIFEST: &str =
    "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/packet_manifest.json";
pub const DEFAULT_TOOLCHAIN: &str = "leanprover/lean4:v4.35.0";

/// Original repository-relative prefix, then the path relative to this repository's root.
pub const PREFIX_MAP: [(&str, &str); 2] = [
    (ORIGINAL_PREFIX, "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/original/"),
    ("lean4/genx/lean-toolchain", "atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/authorization_incompleteness/evidence/reconstructed/lean-toolchain"),
];

/// Licensed (role, path suffix after ORIGINAL_PREFIX or full path, kind), in manifest order.
pub const EXPECTED_ARTIFACT: [(&str, &str, &str); 8] = [
    ("proposal", "code/replay_packet/transition_proposal.json", "proposal"),
    ("contract", "code/replay_packet/transition_contract.json", "contract"),
    ("terminal_policy", "code/replay_packet/terminal_policy.json", "terminal_policy"),
    ("evaluator", "code/replay_packet/replay_packet.psm1", "evaluator"),
    ("verifier", "code/replay_packet/verify_transition_packet.ps1", "verifier"),
    ("formal_model", "formal/tape_transition_invariant_models.lean", "formal_model"),
    ("formal_dependency", "formal/tape_control_authorization_models.lean", "formal_dependency"),
    ("lean_toolchain", "lean4/genx/lean-toolchain", "lean_toolchain"),
];

pub const CONFIGURATIONS: [&str; 4] = ["runningBlank", "runningMarked", "haltedBlank", "haltedMarked"];
pub const OUTCOMES: [&str; 3] = ["advance", "stay", "halt"];
pub const MANIFEST_KEYS: [&str; 9] = [
    "schema_version",
    "packet_id",
    "authority_effect",
    "manifest_trust_boundary",
    "terminal_policy",
    "evidence_ceiling",
    "tcb",
    "execution_profile",
    "artifacts",
];
/// (key, recorded value, refusal message).
pub const RECORDED_PROFILE: [(&str, &str, &str); 5] = [
    ("runtime", "PowerShell 7.6.3; Lean 4.32.2", "manifest execution profile is not the declared bounded profile"),
    ("json_parser", "PowerShell ConvertFrom-Json 7.6.3", "manifest JSON parser is not the declared bounded parser"),
    ("lean_toolchain", "leanprover/lean4:v4.32.2", "manifest Lean toolchain is not the declared bounded toolchain"),
    ("formal_replay_command", "elan run leanprover/lean4:v4.32.2 lean", "manifest formal replay command is not licensed"),
    (
        "formal_replay_workdir",
        "coda_university/coda_research/authorization_an_incompleteness_theory/formal",
        "manifest formal replay work directory is not licensed",
    ),
];

/// The licensed path of an artifact role, in the original layout.
pub fn expected_path(role: &str) -> Option<String> {
    let (_, suffix, _) = EXPECTED_ARTIFACT.iter().find(|(r, _, _)| *r == role)?;
    Some(if role == "lean_toolchain" { suffix.to_string() } else { format!("{ORIGINAL_PREFIX}{suffix}") })
}

/// A refusal; its Display always starts with REPLAY_PACKET_REFUSED.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal(pub String);

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "REPLAY_PACKET_REFUSED: {}", self.0)
    }
}

impl std::error::Error for Refusal {}

pub type R<T> = Result<T, Refusal>;

fn refuse<T>(message: impl Into<String>) -> R<T> {
    Err(Refusal(message.into()))
}

fn object<'a>(value: &'a Value, context: &str) -> R<&'a Map<String, Value>> {
    value.as_object().map_or_else(|| refuse(format!("{context} must be a JSON object")), Ok)
}

pub fn assert_exact_keys<'a>(value: &'a Value, expected: &[&str], context: &str) -> R<&'a Map<String, Value>> {
    let obj = object(value, context)?;
    let missing: Vec<&str> = expected.iter().copied().filter(|k| !obj.contains_key(*k)).collect();
    let extra: Vec<&str> = obj.keys().map(String::as_str).filter(|k| !expected.contains(k)).collect();
    if missing.is_empty() && extra.is_empty() {
        return Ok(obj);
    }
    let mut parts = Vec::new();
    if !missing.is_empty() {
        parts.push(format!("missing: {}", missing.join(", ")));
    }
    if !extra.is_empty() {
        parts.push(format!("extra: {}", extra.join(", ")));
    }
    refuse(format!("{context} has an invalid field set ({})", parts.join("; ")))
}

pub fn assert_non_empty_string<'a>(value: &'a Value, context: &str) -> R<&'a str> {
    match value.as_str() {
        Some(s) if !s.trim().is_empty() => Ok(s),
        _ => refuse(format!("{context} must be a non-empty string")),
    }
}

pub fn assert_exact_string_set(value: &Value, expected: &[&str], context: &str) -> R<Vec<String>> {
    let Some(items) = value.as_array() else {
        return refuse(format!("{context} must be an array of strings"));
    };
    let Some(strings) = items.iter().map(|v| v.as_str().map(str::to_string)).collect::<Option<Vec<String>>>() else {
        return refuse(format!("{context} must contain only strings"));
    };
    let set: BTreeSet<&str> = strings.iter().map(String::as_str).collect();
    if set.len() != strings.len() {
        return refuse(format!("{context} contains duplicate values"));
    }
    if set != expected.iter().copied().collect() {
        return refuse(format!("{context} differs from its declared finite carrier"));
    }
    Ok(strings)
}

/// Redirect an original-layout relative path through the prefix map.
pub fn map_path(relative: &str) -> String {
    for (prefix, target) in PREFIX_MAP {
        if relative == prefix.trim_end_matches('/') || relative.starts_with(prefix) {
            return format!("{target}{}", &relative[prefix.len().min(relative.len())..]);
        }
    }
    relative.to_string()
}

fn normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

pub fn resolve_path(root: &Path, relative: &Value, context: &str) -> R<PathBuf> {
    let relative = assert_non_empty_string(relative, &format!("{context} path"))?;
    let bytes = relative.as_bytes();
    if relative.starts_with('/') || relative.starts_with('\\') || (bytes.len() > 1 && bytes[1] == b':') {
        return refuse(format!("{context} path is not repository-relative"));
    }
    let slashed = relative.replace('\\', "/");
    if slashed.split('/').any(|s| s == "..") {
        return refuse(format!("{context} path contains a parent escape"));
    }
    let base = normalize(&std::path::absolute(root).map_err(|e| Refusal(e.to_string()))?);
    let mapped = map_path(&slashed);
    let candidate = normalize(&base.join(&mapped));
    if !candidate.starts_with(&base) {
        return refuse(format!("{context} path resolves outside the repository"));
    }
    if !candidate.is_file() {
        return refuse(format!("{context} path does not name a file"));
    }
    let mut current = base.clone();
    for segment in mapped.split('/') {
        current.push(segment);
        if current.symlink_metadata().map(|m| m.file_type().is_symlink()).unwrap_or(false) {
            return refuse(format!("{context} path may not traverse a reparse point"));
        }
    }
    Ok(candidate)
}

pub fn sha256_file(path: &Path) -> R<String> {
    let bytes = std::fs::read(path).map_err(|e| Refusal(format!("{}: {e}", path.display())))?;
    Ok(Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect())
}

pub fn read_json(path: &Path, context: &str) -> R<Value> {
    let bytes = std::fs::read(path).map_err(|e| Refusal(format!("{context} cannot be read: {e}")))?;
    let value = strict_json::parse(&bytes).or_else(|e| refuse(format!("{context} is not valid UTF-8 JSON: {e}")))?;
    object(&value, context)?;
    Ok(value)
}

fn check_manifest_header(manifest: &Value) -> R<()> {
    let m = assert_exact_keys(manifest, &MANIFEST_KEYS, "manifest")?;
    let checks = [
        ("schema_version", MANIFEST_SCHEMA, "manifest schema version is not supported"),
        ("packet_id", PACKET_ID, "manifest packet identifier is not licensed"),
        ("authority_effect", "None", "manifest must declare AuthorityEffect None"),
        ("manifest_trust_boundary", "fixed_outside_proposal_bytes", "manifest does not declare its proposal-external trust boundary"),
        ("terminal_policy", "open_after_verified", "manifest terminal policy is not the bounded open policy"),
    ];
    for (key, want, message) in checks {
        if m[key] != want {
            return refuse(message);
        }
    }
    assert_non_empty_string(&m["evidence_ceiling"], "manifest evidence ceiling")?;
    let tcb_fields = ["hash_algorithm", "collision_resistance_assumption", "evaluator_soundness_assumption", "custody_assumption"];
    let tcb = assert_exact_keys(&m["tcb"], &tcb_fields, "manifest trusted computing base")?;
    if tcb["hash_algorithm"] != "SHA-256" {
        return refuse("manifest names an unsupported hash algorithm");
    }
    for field in &tcb_fields[1..] {
        assert_non_empty_string(&tcb[*field], &format!("manifest tcb {field}"))?;
    }
    Ok(())
}

fn check_execution_profile(profile: &Value) -> R<()> {
    let keys: Vec<&str> = RECORDED_PROFILE.iter().map(|(k, _, _)| *k).collect();
    let p = assert_exact_keys(profile, &keys, "manifest execution profile")?;
    for (key, want, message) in RECORDED_PROFILE {
        if p[key] != want {
            return refuse(message);
        }
    }
    Ok(())
}

fn is_digest(value: &Value) -> bool {
    value.as_str().is_some_and(|d| d.len() == 64 && d.bytes().all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c)))
}

pub fn manifest_artifact_paths(manifest: &Value, root: &Path) -> R<BTreeMap<String, PathBuf>> {
    let Some(artifacts) = manifest["artifacts"].as_array() else {
        return refuse("manifest artifacts must be an array");
    };
    if artifacts.len() != EXPECTED_ARTIFACT.len() {
        return refuse("manifest does not bind the exact artifact inventory");
    }
    let mut paths = BTreeMap::new();
    for artifact in artifacts {
        let a = assert_exact_keys(artifact, &["role", "path", "kind", "sha256"], "manifest artifact")?;
        let role = assert_non_empty_string(&a["role"], "manifest artifact role")?.to_string();
        if paths.contains_key(&role) {
            return refuse("manifest contains a duplicate artifact role");
        }
        let Some((_, _, kind)) = EXPECTED_ARTIFACT.iter().find(|(r, _, _)| *r == role) else {
            return refuse(format!("manifest names an unlicensed artifact role {role}"));
        };
        let actual = resolve_path(root, &a["path"], &format!("artifact {role}"))?;
        if a["path"].as_str() != expected_path(&role).as_deref() {
            return refuse(format!("artifact {role} does not use its licensed path"));
        }
        if a["kind"] != *kind {
            return refuse(format!("artifact {role} does not use its licensed kind"));
        }
        if !is_digest(&a["sha256"]) {
            return refuse(format!("artifact {role} has an invalid SHA-256 digest"));
        }
        if a["sha256"] != sha256_file(&actual)? {
            return refuse(format!("artifact digest mismatch for {role}"));
        }
        paths.insert(role, actual);
    }
    Ok(paths)
}

/// A manifest whose bindings all hold.
#[derive(Clone, Debug)]
pub struct CheckedPacket {
    pub manifest: Value,
    pub artifact_paths: BTreeMap<String, PathBuf>,
}

/// Port of Test-ReplayPacket: verify the manifest and every bound artifact digest.
pub fn check_packet(root: &Path, manifest_path: &str) -> R<CheckedPacket> {
    let manifest_file = resolve_path(root, &json!(manifest_path), "manifest")?;
    let manifest = read_json(&manifest_file, "manifest")?;
    check_manifest_header(&manifest)?;
    check_execution_profile(&manifest["execution_profile"])?;
    let artifact_paths = manifest_artifact_paths(&manifest, root)?;
    let bytes = std::fs::read(&artifact_paths["lean_toolchain"]).map_err(|e| Refusal(e.to_string()))?;
    let declared = String::from_utf8_lossy(&bytes);
    if manifest["execution_profile"]["lean_toolchain"] != declared.trim() {
        return refuse("Lean toolchain file does not match the declared runtime");
    }
    Ok(CheckedPacket { manifest, artifact_paths })
}

/// One row of the transition table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transition {
    pub outcome: String,
    pub to: String,
}

fn check_proposal(proposal: &Value) -> R<BTreeMap<String, Transition>> {
    let keys = ["schema_version", "proposal_id", "authority_effect", "source_claimed_pass", "transitions"];
    let p = assert_exact_keys(proposal, &keys, "proposal")?;
    if p["schema_version"] != PROPOSAL_SCHEMA {
        return refuse("proposal schema version is not supported");
    }
    if p["proposal_id"] != "finite-transition-table-v1" {
        return refuse("proposal identifier is not licensed");
    }
    if p["authority_effect"] != "None" {
        return refuse("proposal must declare AuthorityEffect None");
    }
    if !p["source_claimed_pass"].is_boolean() {
        return refuse("proposal source_claimed_pass must be Boolean");
    }
    let Some(rows) = p["transitions"].as_array() else {
        return refuse("proposal transitions must be an array");
    };
    if rows.len() != CONFIGURATIONS.len() {
        return refuse("proposal does not contain one transition for every configuration");
    }
    let mut table = BTreeMap::new();
    for row in rows {
        let r = assert_exact_keys(row, &["from", "outcome", "to"], "transition row")?;
        let mut cells = Vec::with_capacity(3);
        for field in ["from", "outcome", "to"] {
            cells.push(assert_non_empty_string(&r[field], &format!("transition {field}"))?.to_string());
        }
        let [from, outcome, to]: [String; 3] = cells.try_into().expect("three cells");
        if !CONFIGURATIONS.contains(&from.as_str()) || !CONFIGURATIONS.contains(&to.as_str()) {
            return refuse("transition configuration is outside the declared carrier");
        }
        if !OUTCOMES.contains(&outcome.as_str()) {
            return refuse("transition outcome is outside the declared carrier");
        }
        if table.insert(from, Transition { outcome, to }).is_some() {
            return refuse("proposal contains a duplicate transition source");
        }
    }
    Ok(table)
}

/// The contract's two declared carriers, once checked.
struct Contract {
    clean_rejects: Vec<String>,
    marked_accepts: Vec<String>,
}

fn check_contract(contract: &Value) -> R<Contract> {
    let keys = ["schema_version", "contract_id", "authority_effect", "clean_terminal_rejects", "marked_cell_accepts", "reports", "expected"];
    let c = assert_exact_keys(contract, &keys, "contract")?;
    if c["schema_version"] != CONTRACT_SCHEMA {
        return refuse("contract schema version is not supported");
    }
    if c["contract_id"] != "finite-transition-adequacy-v1" {
        return refuse("contract identifier is not licensed");
    }
    if c["authority_effect"] != "None" {
        return refuse("contract must declare AuthorityEffect None");
    }
    let clean_rejects = assert_exact_string_set(&c["clean_terminal_rejects"], &["haltedMarked"], "contract clean_terminal_rejects")?;
    let marked_accepts =
        assert_exact_string_set(&c["marked_cell_accepts"], &["runningMarked", "haltedMarked"], "contract marked_cell_accepts")?;
    let reports = assert_exact_keys(&c["reports"], &["full_report", "control_only_report"], "contract reports")?;
    if reports["full_report"] != "configuration" || reports["control_only_report"] != "transition_control" {
        return refuse("contract report interfaces are not the declared pair");
    }
    let expected_keys = [
        "clean_terminal_preserved",
        "required_marked_countertrace",
        "full_report_adequate",
        "control_only_report_adequate",
        "control_only_authorization",
    ];
    let e = assert_exact_keys(&c["expected"], &expected_keys, "contract expected results")?;
    for field in ["clean_terminal_preserved", "full_report_adequate", "control_only_report_adequate"] {
        if !e[field].is_boolean() {
            return refuse(format!("contract expected {field} must be Boolean"));
        }
    }
    if e["required_marked_countertrace"] != "runningMarked" {
        return refuse("contract expected required_marked_countertrace is not licensed");
    }
    if e["control_only_authorization"] != "open_due_to_inadequate_report" {
        return refuse("contract expected control_only_authorization is not licensed");
    }
    Ok(Contract { clean_rejects, marked_accepts })
}

/// First pair of configurations with one control report but different marked-cell answers.
fn control_counterexample(table: &BTreeMap<String, Transition>, marked: &[String]) -> Option<Value> {
    let mut groups: Vec<(&str, Vec<&str>)> = Vec::new();
    for configuration in CONFIGURATIONS {
        let outcome = table[configuration].outcome.as_str();
        match groups.iter_mut().find(|(o, _)| *o == outcome) {
            Some((_, group)) => group.push(configuration),
            None => groups.push((outcome, vec![configuration])),
        }
    }
    let accepts = |c: &str| marked.iter().any(|m| m == c);
    for (report, group) in &groups {
        for (i, left) in group.iter().enumerate() {
            for right in &group[i + 1..] {
                if accepts(left) != accepts(right) {
                    return Some(json!({"report": report, "first": left, "second": right}));
                }
            }
        }
    }
    None
}

/// Port of Get-TransitionEvaluation: exact-key checks, enumeration, then expectation checks.
pub fn transition_evaluation(proposal: &Value, contract: &Value) -> R<Value> {
    let table = check_proposal(proposal)?;
    let c = check_contract(contract)?;
    let mut clean_preserved = true;
    let mut countertraces = Vec::new();
    for configuration in CONFIGURATIONS {
        let successor = table[configuration].to.as_str();
        if c.clean_rejects.iter().any(|r| r == successor) {
            clean_preserved = false;
        }
        let marked = |x: &str| c.marked_accepts.iter().any(|m| m == x);
        if marked(configuration) && !marked(successor) {
            countertraces.push(json!({"source": configuration, "successor": successor}));
        }
    }
    let counterexample = control_counterexample(&table, &c.marked_accepts);
    let control_adequate = counterexample.is_none();
    let authorization = if control_adequate { "eligible_for_scoped_decision" } else { "open_due_to_inadequate_report" };
    let expected = &contract["expected"];
    let agreements = [
        ("clean_terminal_preserved", json!(clean_preserved), "evaluator disagrees with the declared clean-terminal result"),
        // The identity report is adequate by construction, as in the original.
        ("full_report_adequate", json!(true), "evaluator disagrees with the declared full-report adequacy result"),
        ("control_only_report_adequate", json!(control_adequate), "evaluator disagrees with the declared control-only adequacy result"),
        ("control_only_authorization", json!(authorization), "evaluator disagrees with the declared control-only authorization route"),
    ];
    for (field, got, message) in agreements {
        if expected[field] != got {
            return refuse(message);
        }
    }
    if !countertraces.iter().any(|t| t["source"] == expected["required_marked_countertrace"]) {
        return refuse("evaluator did not find the required marked-cell countertrace");
    }
    Ok(json!({
        "clean_terminal_preserved": clean_preserved,
        "marked_countertraces": countertraces,
        "full_report_adequate": true,
        "control_only_report_adequate": control_adequate,
        "control_only_counterexample": counterexample,
        "control_only_authorization": authorization,
        "source_claimed_pass_used": false,
    }))
}

fn check_policy(policy: &Value) -> R<()> {
    let keys = ["schema_version", "policy_id", "authority_effect", "on_verified", "on_rejected"];
    let p = assert_exact_keys(policy, &keys, "terminal policy")?;
    let licensed = [
        ("schema_version", POLICY_SCHEMA),
        ("policy_id", "leave-verified-open-v1"),
        ("authority_effect", "None"),
        ("on_verified", "open"),
        ("on_rejected", "rejected"),
    ];
    if licensed.iter().any(|(k, v)| p[*k] != *v) {
        return refuse("terminal policy is not the declared bounded open policy");
    }
    Ok(())
}

/// Port of Invoke-ReplayPacket: bindings, then terminal policy, then evaluation.
pub fn invoke_replay_packet(root: &Path, manifest_path: &str) -> R<Value> {
    let packet = check_packet(root, manifest_path)?;
    let paths = &packet.artifact_paths;
    let proposal = read_json(&paths["proposal"], "proposal")?;
    let contract = read_json(&paths["contract"], "contract")?;
    let policy = read_json(&paths["terminal_policy"], "terminal policy")?;
    check_policy(&policy)?;
    let evaluation = transition_evaluation(&proposal, &contract)?;
    Ok(json!({
        "schema_version": PACKET_SCHEMA,
        "packet_id": packet.manifest["packet_id"],
        "authority_effect": "None",
        "verification_status": "verified",
        "terminal": policy["on_verified"],
        "source_claimed_pass": proposal["source_claimed_pass"],
        "source_claimed_pass_used": evaluation["source_claimed_pass_used"],
        "evaluation": evaluation,
    }))
}

/// Compile the bound dependency, then the bound transition model against it, with an installed
/// Lean through `elan`; mirrors the PowerShell `-RunFormalReplay` switch.
pub fn run_formal_replay(packet: &CheckedPacket, toolchain: &str, elan: &str) -> R<&'static str> {
    let dependency = &packet.artifact_paths["formal_dependency"];
    let model = &packet.artifact_paths["formal_model"];
    let tmp = std::env::temp_dir().join(format!("ait-formal-replay-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).map_err(|e| Refusal(e.to_string()))?;
    let stem = dependency.file_stem().unwrap_or_default().to_string_lossy().to_string();
    let parent = |p: &Path| p.parent().map(Path::to_path_buf).unwrap_or_default();
    let first = Command::new(elan)
        .args(["run", toolchain, "lean", "-o"])
        .arg(tmp.join(stem + ".olean"))
        .arg(dependency)
        .current_dir(parent(dependency))
        .output();
    let ok = |o: &std::io::Result<std::process::Output>| o.as_ref().is_ok_and(|o| o.status.success());
    let result = if !ok(&first) {
        refuse("local formal dependency compilation failed")
    } else {
        let second = Command::new(elan).args(["run", toolchain, "lean"]).arg(model).current_dir(parent(model)).env("LEAN_PATH", &tmp).output();
        if ok(&second) { Ok("pass") } else { refuse("local formal model compilation failed") }
    };
    let _ = std::fs::remove_dir_all(&tmp);
    result
}

/// Port of verify_transition_packet.ps1: a verified result or a refusal (terminal open).
/// `formal_replay` is `Some((toolchain, elan))` to compile the bound Lean files.
pub fn verify(root: &Path, formal_replay: Option<(&str, &str)>, manifest_path: &str) -> Value {
    let run = || -> R<Value> {
        let packet = check_packet(root, manifest_path)?;
        let mut result = invoke_replay_packet(root, manifest_path)?;
        result["formal_replay"] = match formal_replay {
            Some((toolchain, elan)) => json!(run_formal_replay(&packet, toolchain, elan)?),
            None => json!("not_requested"),
        };
        Ok(result)
    };
    run().unwrap_or_else(|e| {
        json!({
            "schema_version": PACKET_SCHEMA,
            "authority_effect": "None",
            "verification_status": "refused",
            "terminal": "open",
            "reason": e.to_string(),
        })
    })
}
