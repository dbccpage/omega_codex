//! RPL-01 acceptance: the separate offline verifier replays recorded context
//! requests with the implementation binary, never linking it, and reports
//! each axis apart. The binary under test is this package's own
//! `omega_symbol_game`, copied and attested beside the pilot manifest.
//! AuthorityEffect: None.

mod common;
#[cfg(windows)]
#[path = "../../../../../../omega_engine/crates_rs/tests/common/process_fixture.rs"]
mod process_fixture;
use common::*;
use ed25519_dalek::SigningKey;
use omega_context_verify::{verify, Bundle, Ed25519RecordKey, Mode, Report, Request};
use omega_contracts::build_attestation::{check, sidecar_path, write_sidecar, BuildEvidence};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_symbol_game::context::handle_with_evidence;
use omega_symbol_game::context::record::{ContextRecords, RetentionPolicy};
use omega_symbol_game::context::replay::replay_bytes;
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::server::App;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

const SOLVE: &str = "/v1/context/observation-cost/solve";
const VERIFY: &str = "/v1/context/observation-cost/verify";
const SEED: [u8; 32] = [7; 32];
const KEY_ID: &str = "test-only/host-records";

fn instance(outcomes_b: [&str; 2]) -> Value {
    json!({
        "states": ["1", "2"],
        "visible": ["v", "v"],
        "query": ["a", "b"],
        "instruments": [
            {"name": "A", "outcomes": ["0", "0"], "cost": "1"},
            {"name": "B", "outcomes": outcomes_b, "cost": "3/2"}
        ]
    })
}

fn feasible() -> Value {
    instance(["0", "1"])
}

fn infeasible() -> Value {
    instance(["0", "0"])
}

fn manifest() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json")
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("rpl01-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Write an executable file from a child process, so no fork in this test
/// binary inherits a write handle to it (ETXTBSY).
#[cfg(unix)]
fn write_executable(path: &Path, bytes: &[u8]) {
    let staging = path.with_extension("staging");
    std::fs::write(&staging, bytes).unwrap();
    let status = std::process::Command::new("/bin/sh")
        .arg("-c")
        .arg("cp \"$0\" \"$1\" && chmod 755 \"$1\"")
        .arg(&staging)
        .arg(path)
        .status()
        .unwrap();
    assert!(status.success());
}

#[cfg(windows)]
fn write_executable(path: &Path, bytes: &[u8]) {
    std::fs::write(path, bytes).unwrap();
}

/// The implementation binary, copied with its attestation sidecar.
fn attested_binary(dir: &Path, extra: &[u8]) -> PathBuf {
    let mut bytes = std::fs::read(env!("CARGO_BIN_EXE_omega_symbol_game")).unwrap();
    bytes.extend_from_slice(extra);
    let path = dir.join(format!(
        "{}{}",
        if extra.is_empty() {
            "omega_symbol_game"
        } else {
            "omega_symbol_game_rebuilt"
        },
        std::env::consts::EXE_SUFFIX
    ));
    write_executable(&path, &bytes);
    write_sidecar(
        &path,
        &manifest(),
        "rustc test",
        "test-target",
        vec![],
        "debug",
    )
    .unwrap();
    path
}

struct Host {
    app: Arc<App>,
    root: PathBuf,
    evidence: BuildEvidence,
}

impl Host {
    fn new(tag: &str, retain: bool, executable: &Path) -> Self {
        let root = scratch(tag);
        let signer = TestKeySigner::new(KEY_ID, SEED).unwrap();
        let records = ContextRecords::new(
            root.join("bundle"),
            &root.join("pins"),
            "host-log",
            RetentionPolicy {
                retain_replay_material: retain,
                retention_days: 183,
            },
            Box::new(signer),
        )
        .unwrap();
        let app = Arc::try_unwrap(rig(PolicyConfig::default()).app)
            .ok()
            .expect("fresh app")
            .with_records(records);
        let evidence = check(executable);
        assert!(
            matches!(evidence, BuildEvidence::Bound { .. }),
            "{evidence:?}"
        );
        Self {
            app: Arc::new(app),
            root,
            evidence,
        }
    }

    fn post(&self, path: &str, user: Option<&str>, body: &Value) -> Value {
        let bytes = serde_json::to_vec(body).unwrap();
        let (_, v) = handle_with_evidence(
            &self.app,
            path,
            &headers(user, None),
            &bytes,
            &self.evidence,
            false,
        );
        v
    }

    fn bundle(&self) -> Bundle {
        Bundle {
            root: self.root.join("bundle"),
            pin_dir: self.root.join("pins"),
            log_run: "host-log".into(),
        }
    }
}

fn record_key() -> Ed25519RecordKey {
    let public = hex::encode(SigningKey::from_bytes(&SEED).verifying_key().to_bytes());
    Ed25519RecordKey::from_hex(KEY_ID, &public).unwrap()
}

fn run(host: &Host, mode: Mode, binary: Option<&Path>, attestation: Option<&Path>) -> Report {
    let key = record_key();
    let request = Request {
        bundle: host.bundle(),
        record_verifier: &key,
        mode,
        binary: binary.map(Path::to_path_buf),
        attestation: attestation.map(Path::to_path_buf),
        manifest: Some(manifest()),
        timeout: Duration::from_secs(60),
    };
    verify(&request).unwrap()
}

fn status<'a>(report: &'a Report, run_id: &str, axis: &str) -> &'a str {
    report
        .record(run_id)
        .unwrap()
        .axes
        .get(axis)
        .map(|a| a.status.as_str())
        .unwrap_or("MISSING_AXIS")
}

fn run_id(v: &Value) -> String {
    v["record_ref"]["run_id"]
        .as_str()
        .expect("a record_ref")
        .to_owned()
}

fn tree_digest(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else {
                out.insert(p.clone(), std::fs::read(&p).unwrap());
            }
        }
    }
    out
}

struct Pilot {
    host: Host,
    binary: PathBuf,
    feasible: String,
    infeasible: String,
    accepted: String,
    rejected: String,
    refused: String,
    no_user: String,
}

fn pilot(tag: &str) -> Pilot {
    let dir = scratch(&format!("{tag}-bin"));
    let binary = attested_binary(&dir, b"");
    let host = Host::new(tag, true, &binary);
    let solved = host.post(SOLVE, Some("alice"), &json!({"instance": feasible()}));
    assert_eq!(
        solved["outcome"]["result"]["status"], "feasible",
        "{solved}"
    );
    let none = host.post(SOLVE, Some("alice"), &json!({"instance": infeasible()}));
    assert_eq!(none["outcome"]["result"]["status"], "infeasible", "{none}");
    let certificate = solved["outcome"]["result"]["certificate"].clone();
    let accepted = host.post(
        VERIFY,
        Some("alice"),
        &json!({"instance": feasible(), "certificate": certificate}),
    );
    assert_eq!(
        accepted["outcome"]["result"]["status"], "verified",
        "{accepted}"
    );
    let mut wrong = certificate.clone();
    wrong["fixed"]["value"] = json!("7");
    let rejected = host.post(
        VERIFY,
        Some("alice"),
        &json!({"instance": feasible(), "certificate": wrong}),
    );
    assert_eq!(
        rejected["outcome"]["result"]["status"], "rejected",
        "{rejected}"
    );
    let refused = host.post(
        SOLVE,
        Some("alice"),
        &json!({"instance": feasible(), "unexpected": 1}),
    );
    assert_eq!(refused["outcome"]["kind"], "refused", "{refused}");
    let no_user = host.post(SOLVE, None, &json!({"instance": feasible()}));
    assert_eq!(no_user["outcome"]["code"], "USER_REQUIRED", "{no_user}");
    Pilot {
        feasible: run_id(&solved),
        infeasible: run_id(&none),
        accepted: run_id(&accepted),
        rejected: run_id(&rejected),
        refused: run_id(&refused),
        no_user: run_id(&no_user),
        host,
        binary,
    }
}

#[test]
fn historical_replay_agrees_on_every_kind_of_round_trip_and_reports_each_axis() {
    let p = pilot("historical");
    let sidecar = sidecar_path(&p.binary);
    let before = tree_digest(&p.host.root.join("bundle"));
    let report = run(&p.host, Mode::Historical, Some(&p.binary), Some(&sidecar));
    assert_eq!(
        tree_digest(&p.host.root.join("bundle")),
        before,
        "the verifier writes nothing into the bundle"
    );
    assert_eq!(report.chain.status, "COMPLETE", "{:?}", report.chain);
    assert_eq!(report.rollouts.status, "ABSENT");
    assert_eq!(report.records.len(), 6);
    for id in [
        &p.feasible,
        &p.infeasible,
        &p.accepted,
        &p.rejected,
        &p.refused,
    ] {
        for axis in [
            "chain_membership",
            "record_envelope",
            "attestation",
            "manifest",
            "replay_material",
            "proof_status",
        ] {
            assert!(
                matches!(
                    status(&report, id, axis),
                    "PRESENT" | "VERIFIED" | "MATCH" | "RETAINED" | "COPIED"
                ),
                "{id} {axis}: {:?}",
                report.record(id).unwrap().axes.get(axis)
            );
        }
        assert_eq!(
            status(&report, id, "replay"),
            "AGREES",
            "{id}: {:?}",
            report.record(id).unwrap().axes["replay"]
        );
    }
    assert_eq!(
        status(&report, &p.feasible, "answer_validation"),
        "VERIFIED"
    );
    assert_eq!(
        status(&report, &p.infeasible, "answer_validation"),
        "VERIFIED"
    );
    for id in [&p.accepted, &p.rejected, &p.refused] {
        assert_eq!(status(&report, id, "answer_validation"), "NOT_APPLICABLE");
    }
    assert_eq!(
        status(&report, &p.no_user, "replay"),
        "NOT_APPLICABLE",
        "a header decision is recorded, not recomputed"
    );
    // Proof status is copied from the manifest, never upgraded by a replay.
    let statuses = &report.record(&p.feasible).unwrap().proof_status;
    let file: Value = serde_json::from_slice(&std::fs::read(manifest()).unwrap()).unwrap();
    let expected: Vec<(String, String, String)> = file["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|o| {
            let s = |k: &str| o[k]["status"].as_str().unwrap().to_owned();
            (
                o["id"].as_str().unwrap().to_owned(),
                s("lean"),
                s("correspondence"),
            )
        })
        .collect();
    let got: Vec<(String, String, String)> = statuses
        .iter()
        .map(|s| (s.id.clone(), s.lean.clone(), s.correspondence.clone()))
        .collect();
    assert!(!got.is_empty());
    assert_eq!(got, expected);
    assert_eq!((report.failed, report.incomplete), (0, 0), "{report:#?}");
    assert_eq!(
        report.executed_sha256,
        report
            .record(&p.feasible)
            .unwrap()
            .recorded_executable_sha256
    );
    assert_ne!(
        report.verifier.executable_sha256, report.executed_sha256,
        "verifier identity is kept apart"
    );
}

#[test]
fn evidence_mode_executes_nothing_and_still_validates_the_certificate() {
    let p = pilot("evidence");
    let report = run(
        &p.host,
        Mode::Evidence,
        None,
        Some(&sidecar_path(&p.binary)),
    );
    assert!(report.executed_sha256.is_none());
    assert_eq!(status(&report, &p.feasible, "replay"), "NOT_RUN");
    assert_eq!(
        status(&report, &p.feasible, "answer_validation"),
        "VERIFIED"
    );
    assert_eq!(status(&report, &p.feasible, "attestation"), "MATCH");
}

#[test]
fn historical_with_a_different_binary_is_binary_mismatch_and_cross_version_says_same() {
    let p = pilot("versions");
    let rebuilt = attested_binary(&scratch("versions-rebuilt"), b"\0rebuilt");
    let historical = run(&p.host, Mode::Historical, Some(&rebuilt), None);
    assert_eq!(
        status(&historical, &p.feasible, "replay"),
        "BINARY_MISMATCH"
    );
    let before = tree_digest(&p.host.root.join("bundle"));
    let cross = run(&p.host, Mode::CrossVersion, Some(&rebuilt), None);
    assert_eq!(tree_digest(&p.host.root.join("bundle")), before);
    for id in [
        &p.feasible,
        &p.infeasible,
        &p.accepted,
        &p.rejected,
        &p.refused,
    ] {
        let axis = &cross.record(id).unwrap().axes["replay"];
        assert_eq!(axis.status, "SAME", "{id}: {axis:?}");
        let detail = axis.detail.as_deref().unwrap();
        let recorded = cross
            .record(id)
            .unwrap()
            .recorded_executable_sha256
            .clone()
            .unwrap();
        let executed = cross.executed_sha256.clone().unwrap();
        assert_ne!(recorded, executed);
        assert!(
            detail.contains(&recorded) && detail.contains(&executed),
            "both digests kept: {detail}"
        );
    }
}

#[cfg(unix)]
fn changed_candidate(dir: &Path) -> PathBuf {
    // The real binary's answer with one outcome field changed.
    let real = env!("CARGO_BIN_EXE_omega_symbol_game");
    let script = format!(
        "#!/bin/sh\n\"{real}\" \"$@\" | /bin/sed 's/\"feasible\"/\"feasible_changed\"/; s/\"verified\"/\"verified_changed\"/'\n"
    );
    let path = dir.join("candidate.sh");
    write_executable(&path, script.as_bytes());
    path
}

#[cfg(windows)]
fn changed_candidate(dir: &Path) -> PathBuf {
    let path = dir.join("candidate.exe");
    std::fs::copy(process_fixture::binary(), &path).unwrap();
    std::fs::write(
        path.with_extension("real"),
        env!("CARGO_BIN_EXE_omega_symbol_game"),
    )
    .unwrap();
    path
}

#[test]
fn cross_version_with_a_changed_step_reports_diverged_and_changes_no_record() {
    #[cfg(unix)]
    if !Path::new("/bin/sed").exists() {
        return;
    }
    let p = pilot("diverged");
    let candidate = changed_candidate(&scratch("diverged-candidate"));
    let before = tree_digest(&p.host.root.join("bundle"));
    let report = run(&p.host, Mode::CrossVersion, Some(&candidate), None);
    assert_eq!(
        tree_digest(&p.host.root.join("bundle")),
        before,
        "the original records stay byte-identical"
    );
    let axis = &report.record(&p.feasible).unwrap().axes["replay"];
    assert_eq!(axis.status, "DIVERGED");
    assert!(
        axis.detail.as_deref().unwrap().contains("at outcome"),
        "{axis:?}"
    );
    assert_eq!(
        status(&report, &p.infeasible, "replay"),
        "SAME",
        "only the changed step diverges"
    );
    assert!(report.failed > 0);
}

#[test]
fn the_same_binary_diverging_in_historical_mode_is_nondeterminism() {
    #[cfg(unix)]
    if !Path::new("/bin/sed").exists() {
        return;
    }
    let dir = scratch("nondet-bin");
    let candidate = changed_candidate(&dir);
    write_sidecar(
        &candidate,
        &manifest(),
        "rustc test",
        "test-target",
        vec![],
        "debug",
    )
    .unwrap();
    let host = Host::new("nondet", true, &candidate);
    let id = run_id(&host.post(SOLVE, Some("alice"), &json!({"instance": feasible()})));
    let report = run(&host, Mode::Historical, Some(&candidate), None);
    let axis = &report.record(&id).unwrap().axes["replay"];
    assert_eq!(axis.status, "NONDETERMINISM", "{axis:?}");
    assert!(axis.detail.as_deref().unwrap().contains("at outcome"));
}

#[test]
fn a_record_whose_input_was_not_retained_is_never_agreement() {
    let dir = scratch("unretained-bin");
    let binary = attested_binary(&dir, b"");
    let host = Host::new("unretained", false, &binary);
    let id = run_id(&host.post(SOLVE, Some("alice"), &json!({"instance": feasible()})));
    let report = run(&host, Mode::Historical, Some(&binary), None);
    assert_eq!(
        status(&report, &id, "replay"),
        "REPLAY_MATERIAL_NOT_RETAINED"
    );
    assert_eq!(
        status(&report, &id, "replay_material"),
        "REPLAY_MATERIAL_NOT_RETAINED"
    );
    assert!(report.incomplete > 0);
}

#[test]
fn a_live_rollout_without_its_four_fields_refuses_the_bundle() {
    let p = pilot("rollouts");
    let path = p.host.root.join("bundle").join("rollouts.json");
    std::fs::write(
        &path,
        br#"{"rollouts":[{"provider":"p","endpoint":"e","live":true}]}"#,
    )
    .unwrap();
    let report = run(&p.host, Mode::Evidence, None, None);
    assert_eq!(report.rollouts.status, "ROLLOUT_INCOMPLETE");
    assert!(report
        .rollouts
        .detail
        .as_deref()
        .unwrap()
        .contains("quantization"));
    std::fs::write(
        &path,
        br#"{"rollouts":[{"provider":"p","endpoint":"e","quantization":"bf16","live":false}]}"#,
    )
    .unwrap();
    assert_eq!(
        run(&p.host, Mode::Evidence, None, None).rollouts.status,
        "VERIFIED"
    );
}

#[test]
fn a_lost_pin_a_tampered_record_and_tampered_material_are_named() {
    let p = pilot("tamper");
    let bundle = p.host.root.join("bundle");
    // Tampered replay material: the stored input bytes no longer hash to their name.
    let report = run(&p.host, Mode::Evidence, None, None);
    let record = report.record(&p.refused).unwrap();
    assert_eq!(record.axes["replay_material"].status, "RETAINED");
    let material = std::fs::read_dir(bundle.join("replay"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    std::fs::write(&material, b"tampered").unwrap();
    let tampered = run(&p.host, Mode::Evidence, None, None);
    assert!(tampered
        .records
        .iter()
        .any(|r| r.axes["replay_material"].status == "RECORD_MATERIAL_TAMPERED"));
    // A record file with one byte flipped no longer matches the log or verifies.
    let path = bundle
        .join("records")
        .join(format!("{}.dsse.json", p.feasible));
    let mut bytes = std::fs::read(&path).unwrap();
    let last = bytes.len() - 3;
    bytes[last] ^= 1;
    std::fs::write(&path, &bytes).unwrap();
    let flipped = run(&p.host, Mode::Evidence, None, None);
    assert_eq!(
        status(&flipped, &p.feasible, "chain_membership"),
        "RECORD_CUSTODY_MISMATCH"
    );
    assert_ne!(status(&flipped, &p.feasible, "record_envelope"), "VERIFIED");
    // Without the retained pin, freshness is unknown, never complete.
    std::fs::remove_dir_all(p.host.root.join("pins")).unwrap();
    assert_eq!(
        run(&p.host, Mode::Evidence, None, None).chain.status,
        "UNVERIFIABLE"
    );
}

#[test]
fn the_replay_entry_matches_the_live_seam_and_refuses_a_redacted_view() {
    let body = serde_json::to_vec(&json!({"instance": feasible()})).unwrap();
    let answer = replay_bytes("observation-cost/solve", &body);
    assert_eq!(answer["schema"], "omega.context.replay.v1");
    assert_eq!(answer["outcome"]["result"]["status"], "feasible");
    let view = br#"{"label":"VIEW_NOT_REPLAY_INPUT","record":"x","input":"y"}"#;
    assert_eq!(
        replay_bytes("observation-cost/solve", view)["outcome"]["code"],
        "VIEW_NOT_REPLAY_INPUT"
    );
    assert_eq!(replay_bytes("nope", &body)["outcome"]["kind"], "refused");
}

/// EXP-01 recorder, run by hand: writes one seed, its solve and verify
/// responses and the HISTORICAL verifier report into the directory named by
/// `ANOMALON_WEB_FIXTURE_DIR`. The anomalon_web context page renders these
/// recorded files; it computes nothing. Ignored in normal runs because it
/// writes outside the test's scratch space, and it fails when the variable
/// is unset rather than writing nowhere.
#[test]
#[ignore = "recorder for anomalon_web fixtures; run with ANOMALON_WEB_FIXTURE_DIR set"]
fn record_anomalon_web_pilot_fixtures() {
    let out = PathBuf::from(
        std::env::var("ANOMALON_WEB_FIXTURE_DIR").expect("ANOMALON_WEB_FIXTURE_DIR must be set"),
    );
    std::fs::create_dir_all(&out).unwrap();
    let dir = scratch("web-fixtures-bin");
    let binary = attested_binary(&dir, b"");
    let host = Host::new("web-fixtures", true, &binary);
    let seed = json!({"instance": feasible()});
    let solved = host.post(SOLVE, Some("alice"), &seed);
    assert_eq!(
        solved["outcome"]["result"]["status"], "feasible",
        "{solved}"
    );
    let verify_body = json!({
        "instance": feasible(),
        "certificate": solved["outcome"]["result"]["certificate"].clone(),
    });
    let verified = host.post(VERIFY, Some("alice"), &verify_body);
    assert_eq!(
        verified["outcome"]["result"]["status"], "verified",
        "{verified}"
    );
    let report = run(
        &host,
        Mode::Historical,
        Some(&binary),
        Some(&sidecar_path(&binary)),
    );
    assert_eq!(report.chain.status, "COMPLETE", "{:?}", report.chain);
    let write = |name: &str, v: &Value| {
        let mut text = serde_json::to_string_pretty(v).unwrap();
        text.push('\n');
        std::fs::write(out.join(name), text).unwrap();
    };
    write("seed.json", &seed);
    write("solve_response.json", &solved);
    write("verify_response.json", &verified);
    write(
        "verifier_report.json",
        &serde_json::to_value(&report).unwrap(),
    );
}
