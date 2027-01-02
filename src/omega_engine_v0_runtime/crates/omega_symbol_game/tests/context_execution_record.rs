//! EXE-01 acceptance: one execution record per context request, sealed as
//! an ENV-01 envelope, with replay material kept apart from redacted views.
//! AuthorityEffect: None.

mod common;
use common::*;
use ed25519_dalek::{Signature, Verifier, VerifyingKey};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{CapabilityEntry, CapabilityKind};
use omega_kernel::receipt_envelope::{DsseVerifier, EnvelopeRefusal};
use omega_symbol_game::context::record::{
    read_record, redacted_view, replay, replay_input, ContextRecords, RetentionPolicy,
};
use omega_symbol_game::context::registry::OperationId;
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::server::App;
use omega_types::execution_record::{
    check_binary, EffectIntent, ExecutionRecord, IntentInput, ReplayMode, Tier, BINARY_MISMATCH,
    UnixSeconds, NOT_RETAINED, VIEW_LABEL,
};
use omega_types::labeled::{Capacity, Labeled};
use serde_json::Value;
use std::path::PathBuf;
use std::sync::Arc;

const SOLVE: &str = "/v1/context/observation-cost/solve";
const BODY: &str = r#"{"instance":{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;
/// The same instance with one extra space: new input bytes, same command.
const BODY_SPACED: &str = r#"{"instance": {"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;
/// Two state labels that the scrubber maps to the same marker.
const BODY_SK: &str = r#"{"instance":{"states":["sk-alpha","sk-beta"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;
const SEED: [u8; 32] = [9; 32];

struct Key;
impl DsseVerifier for Key {
    fn verify(&self, keyid: &str, pae: &[u8], sig: &[u8]) -> Result<(), EnvelopeRefusal> {
        let bad = || EnvelopeRefusal { code: "BAD", detail: keyid.into() };
        let public = VerifyingKey::from(&ed25519_dalek::SigningKey::from_bytes(&SEED));
        let sig = Signature::from_slice(sig).map_err(|_| bad())?;
        public.verify(pae, &sig).map_err(|_| bad())
    }
}

fn dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("exe01-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

fn app(tag: &str, retain: bool) -> (Rig, Arc<App>, PathBuf) {
    let r = rig(PolicyConfig::default());
    let root = dir(tag);
    let signer = TestKeySigner::new("test-only/host-records", SEED).unwrap();
    let records = ContextRecords::new(
        root.join("bundle"),
        &root.join("pins"),
        "host-log",
        RetentionPolicy { retain_replay_material: retain, retention_days: 183 },
        Box::new(signer),
    )
    .unwrap();
    let app = Arc::try_unwrap(rig(PolicyConfig::default()).app)
        .ok()
        .expect("fresh app")
        .with_records(records);
    (r, Arc::new(app), root)
}

fn post(app: &App, body: &str) -> (u16, Value) {
    app.route("POST", SOLVE, &headers(Some("alice"), None), body.as_bytes())
}

fn load(root: &PathBuf, v: &Value) -> (Vec<u8>, ExecutionRecord) {
    let run_id = v["record_ref"]["run_id"].as_str().expect("record_ref names a run");
    let bytes = std::fs::read(root.join("bundle").join("records").join(format!("{run_id}.dsse.json"))).unwrap();
    let record = read_record(&bytes, &Key).unwrap();
    (bytes, record)
}

#[test]
fn two_runs_of_one_input_differ_only_in_run_identity_and_metadata() {
    let (_r, app, root) = app("twice", true);
    let (s1, v1) = post(&app, BODY);
    let (s2, v2) = post(&app, BODY);
    assert_eq!((s1, s2), (200, 200), "{v1}");
    let (_, a) = load(&root, &v1);
    let (_, b) = load(&root, &v2);
    assert_ne!(a.run_id, b.run_id);
    assert_eq!(a.replay_identity().unwrap(), b.replay_identity().unwrap());
    assert!(a.steps.is_empty(), "P4 has no effects");
}

#[test]
fn one_changed_input_byte_changes_input_digest_and_may_keep_instance() {
    let (_r, app, root) = app("spaced", true);
    let (_, a) = load(&root, &post(&app, BODY).1);
    let (_, b) = load(&root, &post(&app, BODY_SPACED).1);
    assert_ne!(a.input_sha256, b.input_sha256);
    assert!(a.instance_sha256.is_some());
    assert_eq!(a.instance_sha256, b.instance_sha256);
}

#[test]
fn a_record_built_without_a_manifest_says_unbound() {
    let (_r, app, root) = app("unbound", true);
    let (_, record) = load(&root, &post(&app, BODY).1);
    assert_eq!(record.build.status, "UNBOUND");
    assert_eq!(record.build.reason.as_deref(), Some("BUILD_ATTESTATION_MISSING"));
    assert!(record.build.manifest_sha256.is_none());
}

#[test]
fn the_record_verifies_as_an_env01_envelope() {
    let (_r, app, root) = app("envelope", true);
    let (_, v) = post(&app, BODY);
    let (bytes, record) = load(&root, &v);
    assert_eq!(v["record_ref"]["record_custody"].as_str().unwrap(), omega_types::execution_record::sha256_ref(&bytes));
    assert_eq!(record.outcome, v["outcome"]);
    let mut forged = bytes.clone();
    let at = forged.len() / 2;
    forged[at] ^= 1;
    assert!(read_record(&forged, &Key).is_err());
}

#[test]
fn a_different_binary_refuses_resume_and_historical_replay() {
    let (_r, app, root) = app("binary", true);
    let (_, record) = load(&root, &post(&app, BODY).1);
    let ours = record.build.executable_sha256.clone();
    assert!(ours.is_some(), "the test executable is hashed even when unbound");
    let other = format!("sha256:{}", "0".repeat(63) + "1");
    for mode in [ReplayMode::Resume, ReplayMode::Recovery, ReplayMode::Historical] {
        assert_eq!(check_binary(&record, mode, Some(&other)).unwrap_err().code, BINARY_MISMATCH);
        assert_eq!(check_binary(&record, mode, None).unwrap_err().code, BINARY_MISMATCH);
        assert!(check_binary(&record, mode, ours.as_deref()).is_ok());
    }
    assert!(check_binary(&record, ReplayMode::Evidence, Some(&other)).is_ok());
    assert!(check_binary(&record, ReplayMode::CrossVersion, Some(&other)).is_ok());
    let records = app.records.as_ref().unwrap();
    assert_eq!(replay(records, &record, ReplayMode::Historical, Some(&other)).unwrap_err().code, BINARY_MISMATCH);
    assert!(replay(records, &record, ReplayMode::Historical, ours.as_deref()).unwrap().agrees);
}

fn capability(tier: Tier) -> omega_types::execution_record::CapabilityRef {
    CapabilityEntry {
        capability_id: "files/read_file".into(),
        kind: CapabilityKind::Tool,
        source_revision: "rev-1".into(),
        capability_digest: format!("omegaCanonJcsUtf16v1_sha256:{}", "ab".repeat(32)),
        tier,
        scopes: vec![],
        predicate_types: vec![],
        signer_key_id: None,
        public_key_hex: None,
        max_calls_per_run: 1,
        not_before: 0,
        not_after: 10,
        revoked: false,
    }
    .capability_ref()
}

fn intent<'a>(labels: &'a [omega_types::labeled::Label], tier: Tier) -> IntentInput<'a> {
    IntentInput {
        run_id: "run-1",
        step_seq: 0,
        effect_type: "tool_call",
        claimed_tier: tier,
        input_digest: "sha256:0000000000000000000000000000000000000000000000000000000000000001",
        wall_start: UnixSeconds(1),
        arg_labels: labels,
        principal: "alice",
        decision_id: None,
    }
}

#[test]
fn intent_rows_need_labels_a_capability_digest_and_the_registry_tier() {
    let labels = [Labeled::user_prompt(true, Capacity::Bool).unwrap().label().clone()];
    let ok = EffectIntent::new(intent(&labels, Tier::ReadOnly), &capability(Tier::ReadOnly)).unwrap();
    assert_eq!(ok.tier, Tier::ReadOnly);
    assert_eq!(ok.arg_labels.len(), 1);
    assert_eq!(ok.idempotency_key, omega_types::execution_record::idempotency_key("run-1", 0, "tool_call").unwrap());
    let r = EffectIntent::new(intent(&[], Tier::ReadOnly), &capability(Tier::ReadOnly)).unwrap_err();
    assert_eq!(r.code, "RECORD_INTENT_ARG_LABELS");
    let mut no_digest = capability(Tier::ReadOnly);
    no_digest.capability_digest.clear();
    assert_eq!(EffectIntent::new(intent(&labels, Tier::ReadOnly), &no_digest).unwrap_err().code, "RECORD_INTENT_CAPABILITY");
    let r = EffectIntent::new(intent(&labels, Tier::ReadOnly), &capability(Tier::Irreversible)).unwrap_err();
    assert_eq!(r.code, "RECORD_INTENT_TIER");
}

#[test]
fn synthetic_labels_replay_from_material_and_never_from_the_view() {
    let (_r, app, root) = app("sk", true);
    let (status, v) = post(&app, BODY_SK);
    assert_eq!(status, 200, "{v}");
    let (_, record) = load(&root, &v);
    let records = app.records.as_ref().unwrap();
    // Replay material reconstructs the same instance: no duplicate-state refusal.
    let report = replay(records, &record, ReplayMode::Evidence, None).unwrap();
    assert!(report.agrees);
    assert_eq!(report.instance_sha256, record.instance_sha256);
    // The view shows the scrubbed labels and is refused as a replay input.
    let view = redacted_view(records, &record).unwrap();
    let text = String::from_utf8(view.bytes.clone()).unwrap();
    assert!(text.contains("[REDACTED]") && !text.contains("sk-alpha"), "{text}");
    assert!(view.redacted >= 2);
    assert_eq!(replay_input(OperationId::ObservationCostSolve, &view.bytes).unwrap_err().code, VIEW_LABEL);
    // What replaying the scrubbed input would have done: both states collapse.
    let scrubbed: Value = serde_json::from_slice(&view.bytes).unwrap();
    let (_, outcome) = replay_input(OperationId::ObservationCostSolve, scrubbed["input"].as_str().unwrap().as_bytes()).unwrap();
    assert_eq!(outcome["kind"], "refused", "{outcome}");
}

#[test]
fn an_input_not_retained_is_reported_unreplayable() {
    let (_r, app, root) = app("noretain", false);
    let (_, record) = load(&root, &post(&app, BODY).1);
    assert_eq!(record.replay.retention, NOT_RETAINED);
    let records = app.records.as_ref().unwrap();
    for mode in [ReplayMode::Evidence, ReplayMode::Historical] {
        let ours = record.build.executable_sha256.clone();
        assert_eq!(replay(records, &record, mode, ours.as_deref()).unwrap_err().code, NOT_RETAINED);
    }
}

#[test]
fn authentication_material_has_no_field_to_arrive_in() {
    let (_r, app, _root) = app("auth", true);
    let body = r#"{"instance":{"states":["1"],"visible":["v"],"query":["a"],"instruments":[]},"api_key":"sk-live"}"#;
    let (status, v) = post(&app, body);
    assert_eq!(status, 422, "{v}");
    assert_eq!(v["outcome"]["code"], "UNKNOWN_FIELD");
    assert!(v["record_ref"].is_object(), "a refused request is recorded too");
}

#[test]
fn without_records_the_ref_stays_null() {
    let r = rig(PolicyConfig::default());
    let (_, v) = post(&r.app, BODY);
    assert_eq!(v["record_ref"], Value::Null);
}

#[test]
fn every_record_returns_the_log_head_and_the_pin_matches() {
    let (_r, app, root) = app("loghead", true);
    let (_, v1) = post(&app, BODY);
    let (_, v2) = post(&app, BODY);
    assert_eq!(v1["record_ref"]["log"]["len"], 1);
    assert_eq!(v2["record_ref"]["log"]["len"], 2);
    let pin: Value = serde_json::from_slice(&std::fs::read(root.join("pins").join("host-log.head.json")).unwrap()).unwrap();
    assert_eq!(pin["head"], v2["record_ref"]["log"]["head"]);
    drop(app);
    let c = ContextRecords::recover_log(&root.join("bundle"), &root.join("pins"), "host-log").unwrap();
    assert_eq!(c.as_str(), "COMPLETE");
}
