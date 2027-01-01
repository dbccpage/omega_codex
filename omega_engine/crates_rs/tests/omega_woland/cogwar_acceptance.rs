//! cognitive_warfare golden inputs through the Woland checker port.
//! Source: the pinned zip named in fixtures/cogwar/provenance.json. AuthorityEffect: None.
use omega_epistemic_immune_system::authenticated::{Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{
    seal_registry, verify_registry, CapabilityEntry, CapabilityKind, Registry, Tier, VerifiedRegistry,
    REGISTRY_PREDICATE,
};
use omega_wdp::action_observation::{self, Certificate, Request};
use omega_woland::action_observation_checker::{ActionObservationChecker, CHECKER_ID};
use omega_woland::checker_ports::{
    CandidateCheckRequest, CandidateCheckerPort, NullCandidateChecker, RegisteredChecker,
};
use omega_woland::evidence::{CandidateCheck, CheckerVerdict};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::path::PathBuf;
use std::process::Command;

const INSTITUTION: &str = include_str!("fixtures/cogwar/institution.json");
const FEED: &str = include_str!("fixtures/cogwar/feed_item_provenance_residual_v1.json");
const PROVENANCE: &str = include_str!("fixtures/cogwar/provenance.json");

/// cogwar finite_decisions fixture -> v2 request: field renames only; any other key refuses.
fn v2_request(fixture: &Value, identity: bool, budget: u64) -> Request {
    let allowed = ["id", "context", "assumptions", "models", "actions", "tests"];
    assert!(fixture.as_object().unwrap().keys().all(|k| allowed.contains(&k.as_str())));
    let models: Vec<String> = serde_json::from_value(fixture["models"].clone()).unwrap();
    let actions: Value = if identity {
        Value::Object(models.iter().map(|m| (m.clone(), json!([m]))).collect::<Map<_, _>>())
    } else {
        fixture["actions"].clone()
    };
    serde_json::from_value(json!({
        "schema": "institution-witness-decision/v2", "states": models,
        "permitted_actions": actions, "instruments": fixture["tests"],
        "observation_budget": budget, "compute_limit": 1000,
        "context": {"fixture": fixture["id"], "source": "cognitive_warfare@75e7487a7"},
    })).unwrap()
}

fn check(request: Request, certificate_bytes: &[u8]) -> CandidateCheck {
    ActionObservationChecker::new(request).check_candidate(&CandidateCheckRequest {
        run_key: "cogwar", objective: "ACT-05", candidate_id: "c1",
        candidate_bytes: certificate_bytes, carrier_context: None,
    }).unwrap()
}

fn bytes(c: &Certificate) -> Vec<u8> { serde_json::to_vec(c).unwrap() }

#[test]
fn act05_action_cost_is_one_and_identification_cost_is_eleven() {
    let fixture: Value = serde_json::from_str(INSTITUTION).unwrap();
    let worst = |identity, budget| {
        let c = action_observation::solve(&v2_request(&fixture, identity, budget)).unwrap();
        (c.rows.last().unwrap().value, c.status)
    };
    assert_eq!(worst(false, 1), (Some(1), "certified_actionable".to_owned()));
    assert_eq!(worst(true, 11), (Some(11), "certified_actionable".to_owned()));
    assert_eq!(worst(true, 10), (Some(11), "unresolved_budget".to_owned()));
}

#[test]
fn act05_certificate_is_accepted_and_the_receipt_binds_both_digests() {
    let fixture: Value = serde_json::from_str(INSTITUTION).unwrap();
    let request = v2_request(&fixture, false, 1);
    let certificate = action_observation::solve(&request).unwrap();
    let checked = check(request.clone(), &bytes(&certificate));
    assert_eq!((checked.verdict(), checked.checker_id()), (CheckerVerdict::Accepted, CHECKER_ID));
    let receipt: Value = serde_json::from_slice(checked.receipt_bytes()).unwrap();
    assert_eq!(receipt["request_sha256"], action_observation::digest(&request));
    assert_eq!(receipt["certificate_sha256"], action_observation::digest(&certificate));
    assert_eq!((receipt["status"].as_str(), receipt["authority_effect"].as_str()),
               (Some("certified_actionable"), Some("None")));
}

#[test]
fn a_seat_cannot_buy_acceptance_with_a_forged_row_or_status() {
    let fixture: Value = serde_json::from_str(INSTITUTION).unwrap();
    let request = v2_request(&fixture, true, 10);
    let honest = action_observation::solve(&request).unwrap();
    assert_eq!(check(request.clone(), &bytes(&honest)).verdict(), CheckerVerdict::NotMeasured);
    let mut forged = honest.clone();
    forged.status = "certified_actionable".into();
    assert_eq!(check(request.clone(), &bytes(&forged)).verdict(), CheckerVerdict::Rejected);
    for row in 1..honest.rows.len() {
        let mut bad = honest.clone();
        bad.rows[row].value = Some(99);
        assert_eq!(check(request.clone(), &bytes(&bad)).verdict(), CheckerVerdict::Rejected, "row {row}");
    }
}

#[test]
fn floats_never_reach_a_check_passed_path() {
    let fixture: Value = serde_json::from_str(INSTITUTION).unwrap();
    let mut wire = serde_json::to_value(v2_request(&fixture, false, 1)).unwrap();
    wire["instruments"]["t1"]["cost"] = json!(1.0);
    assert!(serde_json::from_value::<Request>(wire).is_err());
    let request = v2_request(&fixture, false, 1);
    let mut certificate = serde_json::to_value(action_observation::solve(&request).unwrap()).unwrap();
    certificate["rows"][7]["value"] = json!(1.0); // last of 8 rows for 3 states
    let checked = check(request, &serde_json::to_vec(&certificate).unwrap());
    assert_eq!(checked.verdict(), CheckerVerdict::Rejected);
    let receipt: Value = serde_json::from_slice(checked.receipt_bytes()).unwrap();
    assert_eq!(receipt["refusal"], "CERTIFICATE_UNPARSEABLE");
}

#[test]
fn cogwar_golden_files_are_integer_only_and_match_their_provenance() {
    fn integer_only(v: &Value) -> bool {
        match v {
            Value::Number(n) => n.as_u64().is_some() || n.as_i64().is_some(),
            Value::Array(a) => a.iter().all(integer_only),
            Value::Object(o) => o.values().all(integer_only),
            _ => true,
        }
    }
    let provenance: Value = serde_json::from_str(PROVENANCE).unwrap();
    let files = provenance["files"].as_object().unwrap();
    assert_eq!(
        files.keys().cloned().collect::<Vec<_>>(),
        ["feed_item_provenance_residual_v1.json", "institution.json"]
    );
    for (name, text) in [
        ("feed_item_provenance_residual_v1.json", FEED),
        ("institution.json", INSTITUTION),
    ] {
        assert!(integer_only(&serde_json::from_str(text).unwrap()), "{name}");
        assert_eq!(files[name]["sha256"], format!("{:x}", Sha256::digest(text.as_bytes())), "{name}");
    }
    assert!(provenance.get("source_commit").is_none());
    assert_eq!(
        provenance["source_zip_sha256"],
        "5224025864950a00b9eb79b4d202d051be9d85bfb3bf748492875fd1a023af7e"
    );
    assert_eq!(
        files["institution.json"]["source_entry"],
        "cognitive_warfare-main/dag/derivations/institutional_decisions/fixtures/institution.json"
    );
    assert!(files["institution.json"].get("source_commit").is_none());
    assert!(files["feed_item_provenance_residual_v1.json"].get("source_entry").is_none());
    assert!(files["feed_item_provenance_residual_v1.json"].get("source_commit").is_none());
}

#[test]
fn feed_item_with_a_provenance_residual_is_never_check_passed() {
    let case: Value = serde_json::from_str(FEED).unwrap();
    let mut seen = Vec::new();
    for c in case["cases"].as_array().unwrap() {
        let request = v2_request(&c["fixture"], false, c["budget"].as_u64().unwrap());
        let honest = action_observation::solve(&request).unwrap();
        let mut claimed = honest.clone();
        claimed.status = "certified_actionable".into();
        seen.push((c["case_id"].as_str().unwrap().to_owned(), honest.status.clone(),
                   check(request.clone(), &bytes(&honest)).verdict(), check(request, &bytes(&claimed)).verdict()));
    }
    assert_eq!(seen, vec![
        ("signature_absent".to_owned(), "impossible_witness_family".to_owned(), CheckerVerdict::Rejected, CheckerVerdict::Rejected),
        ("signature_priced_out".to_owned(), "unresolved_budget".to_owned(), CheckerVerdict::NotMeasured, CheckerVerdict::Rejected),
    ]);
}

fn host_check_json(request: &Request, certificate: &Certificate) -> Value {
    let tmp = tempfile::tempdir().expect("tempdir");
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../omega_wdp_action_host/Cargo.toml");
    let target = tmp.path().join("target");
    let built = Command::new("cargo")
        .args(["build", "-j", "1", "--offline", "--locked", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(&target)
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_MANIFEST_DIR")
        .output()
        .unwrap_or_else(|error| panic!("omega_wdp_action_host build did not start: {error}"));
    assert!(
        built.status.success(),
        "omega_wdp_action_host binary missing\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let exe_name = if cfg!(windows) {
        "omega_wdp_action_host.exe"
    } else {
        "omega_wdp_action_host"
    };
    let exe = target.join("debug").join(exe_name);
    assert!(exe.is_file(), "missing binary {}", exe.display());
    let payload = serde_json::to_vec(&json!({
        "action": "check",
        "request": request,
        "certificate": certificate,
    }))
    .unwrap();
    let mut child = Command::new(&exe)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("host binary failed to start: {error}"));
    std::io::Write::write_all(&mut child.stdin.take().expect("stdin"), &payload).expect("write stdin");
    let output = child.wait_with_output().expect("wait host");
    assert!(
        output.status.success(),
        "host check failed {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!("host stdout is not json: {error}\n{}", String::from_utf8_lossy(&output.stdout))
    })
}

#[test]
fn host_check_agrees_before_woland_accepted() {
    let fixture: Value = serde_json::from_str(INSTITUTION).unwrap();
    let request = v2_request(&fixture, false, 1);
    let certificate = action_observation::solve(&request).unwrap();
    let host = host_check_json(&request, &certificate);
    assert_eq!(host["accepted"], true);
    assert_eq!(host["request_sha256"], action_observation::digest(&request));
    assert_eq!(host["certificate_sha256"], action_observation::digest(&certificate));
    let checked = check(request, &bytes(&certificate));
    assert_eq!(checked.verdict(), CheckerVerdict::Accepted);
}

const REGISTRY_NOW: u64 = 1_700_000_000;

fn capability(id: &str, revoked: bool, not_after: u64) -> CapabilityEntry {
    CapabilityEntry {
        capability_id: id.into(),
        kind: CapabilityKind::Checker,
        source_revision: "rev-1".into(),
        capability_digest: format!("omegaCanonJcsUtf16v1_sha256:{}", "ab".repeat(32)),
        tier: Tier::ReadOnly,
        scopes: vec![],
        predicate_types: vec![],
        signer_key_id: None,
        public_key_hex: None,
        max_calls_per_run: 1,
        not_before: REGISTRY_NOW - 100,
        not_after,
        revoked,
    }
}

fn verified_registry(entries: Vec<CapabilityEntry>) -> VerifiedRegistry {
    let reg = Registry::new(1, entries, vec![]).unwrap();
    let held = TestKeySigner::new("test-only/registry", [7; 32]).unwrap();
    let policy = TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: "test-only/registry".into(),
            public_key_hex: held.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: REGISTRY_NOW - 10,
            not_after: REGISTRY_NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    };
    let bytes = seal_registry(&reg, &held).unwrap().to_bytes().unwrap();
    verify_registry(&bytes, &policy, REGISTRY_NOW).unwrap()
}

struct CountingChecker {
    calls: std::rc::Rc<std::cell::Cell<u32>>,
}

impl CandidateCheckerPort for CountingChecker {
    fn check_candidate(
        &mut self,
        request: &CandidateCheckRequest<'_>,
    ) -> Result<CandidateCheck, omega_woland::stage::ports::Refusal> {
        self.calls.set(self.calls.get() + 1);
        NullCandidateChecker.check_candidate(request)
    }
}

#[test]
fn unregistered_revoked_and_expired_checkers_do_not_call_inner() {
    let registry = verified_registry(vec![
        capability("checker.expired", false, REGISTRY_NOW - 1),
        capability("checker.revoked", true, REGISTRY_NOW + 100),
    ]);
    let request = CandidateCheckRequest {
        run_key: "cogwar",
        objective: "ACT-05",
        candidate_id: "c1",
        candidate_bytes: b"candidate",
        carrier_context: None,
    };
    for (id, code) in [
        ("checker.unknown", "CAPABILITY_UNKNOWN"),
        ("checker.revoked", "CAPABILITY_REVOKED"),
        ("checker.expired", "CAPABILITY_EXPIRED"),
    ] {
        let calls = std::rc::Rc::new(std::cell::Cell::new(0));
        let mut checker = RegisteredChecker::new(
            CountingChecker { calls: std::rc::Rc::clone(&calls) },
            id,
            &registry,
            REGISTRY_NOW,
        );
        let refusal = checker.check_candidate(&request).unwrap_err();
        assert_eq!(refusal.code, code, "{id}");
        assert_eq!(calls.get(), 0, "{id}");
    }
}
