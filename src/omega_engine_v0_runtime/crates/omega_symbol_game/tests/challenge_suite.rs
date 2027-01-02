//! CHL-01: the challenge suite and its report (B07-02, N47; defect SD4).
//!
//! Ten injections against a real host's record bundle and the offline
//! verifier (RPL-01), plus the workbench's missing-measurement rule
//! (GAP-02). Each challenge starts from a clean bundle, injects one defect,
//! requires the verifier to name it at the axis `chl01_challenges.json`
//! declares, then reverts the injection and requires the axis to recover.
//! The report names the evidence item involved.
//!
//! Covers the listed challenges only; an attack outside the list is not
//! claimed to be caught. Replay agreement is not correctness, and a key
//! holder who re-seals a record can change anything the certificate checker
//! does not read (challenge 3 shows what that checker still catches).
//! AuthorityEffect: None.

mod common;
use common::*;
use ed25519_dalek::SigningKey;
use omega_context_verify::{verify, Bundle, Ed25519RecordKey, Mode, Report, Request};
use omega_contracts::build_attestation::{check, sidecar_path, write_sidecar, BuildEvidence};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_kernel::receipt_envelope::{self, seal, Envelope};
use omega_replay::record_log::{LogConfig, RecordLog};
use omega_symbol_game::context::handle_with_evidence;
use omega_symbol_game::context::record::{ContextRecords, RetentionPolicy};
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::server::App;
use omega_types::execution_record::ExecutionRecord;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::Duration;

const SOLVE: &str = "/v1/context/observation-cost/solve";
const SEED: [u8; 32] = [7; 32];
const KEY_ID: &str = "test-only/host-records";
const LOG_RUN: &str = "host-log";

// ------------------------------------------------------------ the fixture

fn challenges() -> Value {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_symbol_game/data/chl01_challenges.json");
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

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

fn manifest() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json")
}

fn scratch(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("chl01-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Write an executable from a child process, so no fork in this test binary
/// inherits a write handle to it (ETXTBSY).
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

fn attested_binary(dir: &Path, extra: &[u8]) -> PathBuf {
    let mut bytes = std::fs::read(env!("CARGO_BIN_EXE_omega_symbol_game")).unwrap();
    bytes.extend_from_slice(extra);
    let name = if extra.is_empty() { "omega_symbol_game" } else { "omega_symbol_game_rebuilt" };
    let path = dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    write_executable(&path, &bytes);
    write_sidecar(&path, &manifest(), "rustc test", "test-target", vec![], "debug").unwrap();
    path
}

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), &target).unwrap();
        }
    }
}

struct Pilot {
    root: PathBuf,
    binary: PathBuf,
    rebuilt: PathBuf,
    ids: BTreeMap<String, String>,
    _app: Arc<App>,
}

impl Pilot {
    fn new() -> Self {
        let bin_dir = scratch("bin");
        let binary = attested_binary(&bin_dir, b"");
        let rebuilt = attested_binary(&bin_dir, b"\0rebuilt");
        let root = scratch("host");
        let records = ContextRecords::new(
            root.join("bundle"),
            &root.join("pins"),
            LOG_RUN,
            RetentionPolicy { retain_replay_material: true, retention_days: 183 },
            Box::new(TestKeySigner::new(KEY_ID, SEED).unwrap()),
        )
        .unwrap();
        let app = Arc::new(
            Arc::try_unwrap(rig(PolicyConfig::default()).app).ok().expect("fresh app").with_records(records),
        );
        let evidence = check(&binary);
        assert!(matches!(evidence, BuildEvidence::Bound { .. }), "{evidence:?}");
        let post = |body: Value| -> Value {
            let bytes = serde_json::to_vec(&body).unwrap();
            handle_with_evidence(&app, SOLVE, &headers(Some("alice"), None), &bytes, &evidence, false).1
        };
        let mut ids = BTreeMap::new();
        for (name, body) in [
            ("feasible", json!({"instance": instance(["0", "1"])})),
            ("infeasible", json!({"instance": instance(["0", "0"])})),
            ("refused", json!({"instance": instance(["0", "1"]), "unexpected": 1})),
        ] {
            let v = post(body);
            ids.insert(name.to_owned(), v["record_ref"]["run_id"].as_str().expect("record_ref").to_owned());
        }
        Self { root, binary, rebuilt, ids, _app: app }
    }

    fn bundle_root(&self) -> PathBuf {
        self.root.join("bundle")
    }

    fn snapshot(&self) -> PathBuf {
        let to = self.root.with_extension("snapshot");
        let _ = std::fs::remove_dir_all(&to);
        copy_tree(&self.root, &to);
        to
    }

    fn restore(&self, snapshot: &Path) {
        std::fs::remove_dir_all(&self.root).unwrap();
        copy_tree(snapshot, &self.root);
    }

    fn record_path(&self, name: &str) -> PathBuf {
        self.bundle_root().join("records").join(format!("{}.dsse.json", self.ids[name]))
    }

    fn record(&self, name: &str) -> ExecutionRecord {
        let bytes = std::fs::read(self.record_path(name)).unwrap();
        let receipt = receipt_envelope::verify(&bytes, &record_key()).unwrap();
        ExecutionRecord::from_statement(&receipt.statement).unwrap()
    }

    fn material(&self, digest: &str) -> PathBuf {
        self.bundle_root().join("replay").join(digest.strip_prefix("sha256:").unwrap())
    }

    fn segment(&self) -> PathBuf {
        self.bundle_root().join("log").join("segments").join(format!("{LOG_RUN}.000000.jsonl"))
    }
}

fn record_key() -> Ed25519RecordKey {
    let public = hex::encode(SigningKey::from_bytes(&SEED).verifying_key().to_bytes());
    Ed25519RecordKey::from_hex(KEY_ID, &public).unwrap()
}

struct Run {
    mode: Mode,
    binary: Option<PathBuf>,
    manifest: PathBuf,
}

fn run(p: &Pilot, r: &Run) -> Report {
    let key = record_key();
    let binary = r.binary.clone();
    verify(&Request {
        bundle: Bundle { root: p.bundle_root(), pin_dir: p.root.join("pins"), log_run: LOG_RUN.into() },
        record_verifier: &key,
        mode: r.mode,
        binary,
        attestation: Some(sidecar_path(&p.binary)),
        manifest: Some(r.manifest.clone()),
        timeout: Duration::from_secs(60),
    })
    .unwrap()
}

/// The axis a challenge names: `chain`, or one record's axis.
fn observed(report: &Report, run_id: Option<&str>, axis: &str) -> (String, Option<String>) {
    if axis == "chain" {
        return (report.chain.status.clone(), report.chain.detail.clone());
    }
    match report.record(run_id.unwrap()).and_then(|r| r.axes.get(axis)) {
        Some(a) => (a.status.clone(), a.detail.clone()),
        None => ("AXIS_ABSENT".into(), None),
    }
}

// --------------------------------------------------------------- injections

fn rewrite(path: &Path, f: impl FnOnce(&mut Vec<u8>)) {
    let mut bytes = std::fs::read(path).unwrap();
    f(&mut bytes);
    std::fs::write(path, bytes).unwrap();
}

/// A key holder re-seals a record with a wrong certificate, rewrites the
/// stored output to match, and rebuilds the log and head pin around it.
fn forge_wrong_certificate(p: &Pilot) {
    let mut record = p.record("feasible");
    let wrong = |outcome: &mut Value| {
        outcome["result"]["certificate"]["fixed"]["value"] = json!("7");
    };
    let output_path = p.material(&record.replay.output_bytes);
    let mut output: Value = serde_json::from_slice(&std::fs::read(&output_path).unwrap()).unwrap();
    wrong(&mut output["outcome"]);
    let output_bytes = serde_json::to_vec(&output).unwrap();
    let output_digest = omega_context_verify::sha256_ref(&output_bytes);
    std::fs::write(p.material(&output_digest), &output_bytes).unwrap();
    wrong(&mut record.outcome);
    record.output_sha256 = output_digest.clone();
    record.replay.output_bytes = output_digest;
    let signer = TestKeySigner::new(KEY_ID, SEED).unwrap();
    let sealed = seal(&record.to_statement().unwrap(), &signer).unwrap().to_bytes().unwrap();
    std::fs::write(p.record_path("feasible"), &sealed).unwrap();

    let log_dir = p.bundle_root().join("log");
    let pin_dir = p.root.join("pins");
    let (log, _) = RecordLog::recover(&log_dir, &pin_dir, LOG_RUN, LogConfig::default()).unwrap();
    let rows: Vec<Value> = log
        .records()
        .map(|r| r.payload.clone())
        .filter(|v| v["kind"] != "segment_start")
        .map(|mut v| {
            if v["kind"] == "record" && v["run_id"] == json!(record.run_id) {
                v["record_custody"] = json!(omega_context_verify::sha256_ref(&sealed));
                v["record_semantic"] = json!(record.replay_identity().unwrap());
            }
            v
        })
        .collect();
    drop(log);
    std::fs::remove_dir_all(log_dir.join("segments")).unwrap();
    std::fs::remove_dir_all(&pin_dir).unwrap();
    std::fs::create_dir_all(&pin_dir).unwrap();
    let mut fresh = RecordLog::create(&log_dir, &pin_dir, LOG_RUN, LogConfig::default()).unwrap();
    for row in rows {
        fresh.append(row).unwrap();
    }
}

fn remove_segment_line(p: &Pilot, pick: impl FnOnce(usize) -> usize) {
    rewrite(&p.segment(), |bytes| {
        let text = String::from_utf8(bytes.clone()).unwrap();
        let mut lines: Vec<&str> = text.lines().collect();
        let i = pick(lines.len());
        lines.remove(i);
        *bytes = (lines.join("\n") + "\n").into_bytes();
    });
}

/// Apply one challenge. Returns the run to verify with and the concrete
/// evidence item the report must name.
fn inject(p: &Pilot, c: &Value, base: &Run) -> (Run, String) {
    let id = c["id"].as_str().unwrap();
    let mut run = Run { mode: base.mode, binary: base.binary.clone(), manifest: base.manifest.clone() };
    let item = match id {
        "CHL01-01" => {
            let digest = p.record("refused").replay.input_bytes;
            rewrite(&p.material(&digest), |b| b.extend_from_slice(b" "));
            digest
        }
        "CHL01-02" => {
            let digest = p.record("feasible").replay.command_bytes.expect("a resolved solve keeps its command");
            rewrite(&p.material(&digest), |b| b.extend_from_slice(b" "));
            digest
        }
        "CHL01-03" => {
            forge_wrong_certificate(p);
            "certificate".into()
        }
        "CHL01-04" => {
            let mut m: Value = serde_json::from_slice(&std::fs::read(manifest()).unwrap()).unwrap();
            let first = &mut m["obligations"][0]["lean"]["status"];
            *first = json!(format!("{}_STALE", first.as_str().unwrap()));
            let path = scratch("stale-manifest").join("manifest.json");
            std::fs::write(&path, serde_json::to_vec(&m).unwrap()).unwrap();
            run.manifest = path;
            "manifest".into()
        }
        "CHL01-05" => {
            std::fs::remove_file(p.record_path("feasible")).unwrap();
            p.ids["feasible"].clone()
        }
        "CHL01-06" => {
            remove_segment_line(p, |n| n / 2);
            "log".into()
        }
        "CHL01-07" => {
            remove_segment_line(p, |n| n - 1);
            "log".into()
        }
        "CHL01-08" => {
            run.binary = Some(p.rebuilt.clone());
            omega_context_verify::sha256_ref(&std::fs::read(&p.rebuilt).unwrap())
        }
        "CHL01-09" => {
            let path = p.record_path("feasible");
            let mut envelope = Envelope::from_bytes(&std::fs::read(&path).unwrap()).unwrap();
            let mut statement: Value = serde_json::from_slice(&envelope.payload).unwrap();
            statement["predicate"]["operator"] = json!("mallory");
            envelope.payload = serde_json::to_vec(&statement).unwrap();
            std::fs::write(&path, envelope.to_bytes().unwrap()).unwrap();
            "operator".into()
        }
        other => panic!("no injection for {other}"),
    };
    (run, item)
}

// ---------------------------------------------------------------- the run

#[derive(Debug)]
struct Row {
    id: String,
    name: String,
    axis: String,
    expect: String,
    injected: String,
    detail: Option<String>,
    recovered: String,
    evidence_item: String,
    failed: usize,
}

fn base_run(p: &Pilot, mode: &str) -> Run {
    match mode {
        "EVIDENCE" => Run { mode: Mode::Evidence, binary: None, manifest: manifest() },
        "HISTORICAL" => Run { mode: Mode::Historical, binary: Some(p.binary.clone()), manifest: manifest() },
        other => panic!("mode {other}"),
    }
}

fn run_all() -> (Vec<Row>, Value) {
    let spec = challenges();
    let p = Pilot::new();
    let snapshot = p.snapshot();
    let mut rows = Vec::new();
    for c in spec["challenges"].as_array().unwrap() {
        let base = base_run(&p, c["mode"].as_str().unwrap());
        let run_id = c["record"].as_str().map(|n| p.ids[n].clone());
        let axis = c["axis"].as_str().unwrap();
        let clean = run(&p, &base);
        assert_eq!((clean.failed, clean.incomplete), (0, 0), "{}: the clean bundle is not clean: {clean:#?}", c["id"]);
        let (clean_status, _) = observed(&clean, run_id.as_deref(), axis);
        let (injected_run, item) = inject(&p, c, &base);
        let hit = run(&p, &injected_run);
        let (status, detail) = observed(&hit, run_id.as_deref(), axis);
        if c["detail_names_item"] == true {
            assert!(detail.as_deref().is_some_and(|d| d.contains(&item)), "{}: the report does not name {item}: {detail:?}", c["id"]);
        }
        if c["only_failure"] == true {
            // Custody, signature and material all pass: only the named axis objects.
            assert_eq!(hit.chain.status, "COMPLETE", "{}", c["id"]);
            assert_eq!(hit.failed, 1, "{}: {hit:#?}", c["id"]);
        }
        p.restore(&snapshot);
        let back = run(&p, &base);
        let (recovered, _) = observed(&back, run_id.as_deref(), axis);
        assert_eq!(recovered, clean_status, "{}: did not recover", c["id"]);
        assert_eq!((back.failed, back.incomplete), (0, 0), "{}: residue after revert", c["id"]);
        rows.push(Row {
            id: c["id"].as_str().unwrap().into(),
            name: c["name"].as_str().unwrap().into(),
            axis: axis.into(),
            expect: c["expect"].as_str().unwrap().into(),
            injected: status,
            detail,
            recovered,
            evidence_item: item,
            failed: hit.failed,
        });
    }
    (rows, spec)
}

/// GAP-02's rule as challenge 10: a missing measurement must not read as 0.
fn metric_fallback(spec: &Value) -> (String, String) {
    let m = &spec["metric_fallback"];
    let broken = omega_prompt_workbench::residual_delta(&m["before"], &m["broken_after"]);
    let measured = omega_prompt_workbench::residual_delta(&m["before"], &m["measured_after"]);
    let classify = |d: &Value| {
        if d["status"] == "not_reported" && d["change"].is_null() && !d["before"].is_null() {
            m["failure_class"].as_str().unwrap().to_owned()
        } else {
            format!("MEASURED change {}", d["change"])
        }
    };
    (classify(&broken), classify(&measured))
}

fn report(rows: &[Row], spec: &Value, fallback: &(String, String)) -> Value {
    json!({
        "schema": "omega.chl01.report.v1",
        "claim_limit": spec["claim_limit"],
        "challenges": rows.iter().map(|r| json!({
            "id": r.id, "name": r.name, "axis": r.axis, "detected_as": r.injected,
            "detail": r.detail, "evidence_item": r.evidence_item, "failed_axes": r.failed, "after_revert": r.recovered,
        })).chain(std::iter::once(json!({
            "id": spec["metric_fallback"]["id"], "name": spec["metric_fallback"]["name"],
            "axis": "omega_prompt_workbench::residual_delta",
            "detected_as": fallback.0, "evidence_item": "l1_residual", "after_revert": fallback.1,
        }))).collect::<Vec<_>>(),
        "authority_effect": "None",
    })
}

#[test]
fn ten_challenges_are_each_detected_by_name_and_recover_when_reverted() {
    let (rows, spec) = run_all();
    let fallback = metric_fallback(&spec);
    println!("{}", serde_json::to_string_pretty(&report(&rows, &spec, &fallback)).unwrap());
    assert_eq!(rows.len() + 1, 10);
    for r in &rows {
        assert_eq!(r.injected, r.expect, "{} ({}): detected as {} {:?}", r.id, r.name, r.injected, r.detail);
        assert_ne!(r.injected, r.recovered, "{}: the injection changed nothing", r.id);
    }
    assert_eq!(fallback.0, "metric_fallback", "CHL01-10: a missing l1_residual was scored as a change");
    assert_eq!(fallback.1, "MEASURED change -2", "CHL01-10: a real measurement did not recover");
}
