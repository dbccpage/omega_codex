//! EXE-02 at the HTTP seam (#1580 deviation 4): an `Idempotency-Key` header
//! on a context request is served at most once per operator, through
//! `RecordLog::serve_once`. A retry with the same key, path and bytes gets
//! the stored answer without running again, also after a restart that
//! reopens the log. AuthorityEffect: None.

mod common;
use common::*;
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_symbol_game::context::record::{ContextRecords, RetentionPolicy};
use omega_symbol_game::policy::PolicyConfig;
use omega_symbol_game::server::{App, Headers};
use serde_json::Value;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const SOLVE: &str = "/v1/context/observation-cost/solve";
const VERIFY: &str = "/v1/context/observation-cost/verify";
const BODY: &str = r#"{"instance":{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;
const BODY_SPACED: &str = r#"{"instance": {"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;
const LOG_RUN: &str = "host-log";

fn dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("exe02-key-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    d
}

fn policy() -> RetentionPolicy {
    RetentionPolicy { retain_replay_material: true, retention_days: 183 }
}

fn signer() -> Box<TestKeySigner> {
    Box::new(TestKeySigner::new("test-only/host-records", [9; 32]).unwrap())
}

fn with(records: Option<ContextRecords>) -> Arc<App> {
    let app = Arc::try_unwrap(rig(PolicyConfig::default()).app).ok().expect("fresh app");
    Arc::new(match records {
        Some(r) => app.with_records(r),
        None => app,
    })
}

fn fresh(root: &Path) -> Arc<App> {
    with(Some(ContextRecords::new(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).unwrap()))
}

fn keyed(user: &str, key: Option<&str>) -> Headers {
    let mut h = headers(Some(user), None);
    h.request_key = key.map(str::to_owned);
    h
}

fn post(app: &App, path: &str, h: &Headers, body: &str) -> (u16, Value) {
    app.route("POST", path, h, body.as_bytes())
}

/// Record envelopes written: one per execution.
fn executions(root: &Path) -> usize {
    std::fs::read_dir(root.join("bundle").join("records")).unwrap().count()
}

fn pin(root: &Path) -> PathBuf {
    root.join("pins").join(format!("{LOG_RUN}.head.json"))
}

fn without_served(mut v: Value) -> Value {
    v.as_object_mut().unwrap().remove("request_key");
    v
}

#[test]
fn a_retry_with_the_same_key_gets_the_stored_answer_and_runs_once() {
    let root = dir("retry");
    let app = fresh(&root);
    let h = keyed("alice", Some("solve-1"));
    let (s1, v1) = post(&app, SOLVE, &h, BODY);
    let (s2, v2) = post(&app, SOLVE, &h, BODY);
    assert_eq!((s1, s2), (200, 200), "{v1}");
    assert_eq!(v1["request_key"]["served"], "EXECUTED");
    assert_eq!(v2["request_key"]["served"], "STORED");
    // The same answer, byte for byte, including the record it names and the
    // log position that record was acknowledged at.
    assert_eq!(without_served(v1.clone()), without_served(v2));
    assert_eq!(executions(&root), 1);
    assert_eq!(v1["record_ref"]["log"]["len"], 2);
    let pinned: Value = serde_json::from_slice(&std::fs::read(pin(&root)).unwrap()).unwrap();
    assert_eq!(pinned["head"], v1["record_ref"]["log"]["head"]);
}

#[test]
fn the_same_key_with_other_bytes_or_another_path_is_refused_as_reused() {
    let root = dir("reused");
    let app = fresh(&root);
    let h = keyed("alice", Some("k"));
    assert_eq!(post(&app, SOLVE, &h, BODY).0, 200);
    let (s, v) = post(&app, SOLVE, &h, BODY_SPACED);
    assert_eq!((s, v["outcome"]["code"].as_str()), (422, Some("REQUEST_KEY_REUSED")), "{v}");
    let (s, v) = post(&app, VERIFY, &h, BODY);
    assert_eq!((s, v["outcome"]["code"].as_str()), (422, Some("REQUEST_KEY_REUSED")), "{v}");
    // The refusals are answers too, so each has its record.
    assert!(v["record_ref"]["run_id"].is_string());
    assert_eq!(executions(&root), 3);
}

#[test]
fn two_operators_with_one_key_do_not_share_answers() {
    let root = dir("scope");
    let app = fresh(&root);
    let (_, a) = post(&app, SOLVE, &keyed("alice", Some("same")), BODY);
    let (_, b) = post(&app, SOLVE, &keyed("bob", Some("same")), BODY);
    assert_eq!(a["request_key"]["served"], "EXECUTED");
    assert_eq!(b["request_key"]["served"], "EXECUTED");
    assert_ne!(a["operator"], b["operator"]);
    assert_eq!(executions(&root), 2);
}

#[test]
fn a_malformed_key_is_refused_and_recorded() {
    let root = dir("invalid");
    let app = fresh(&root);
    let long = "k".repeat(129);
    for bad in ["", "has space", "slash/key", long.as_str()] {
        let (s, v) = post(&app, SOLVE, &keyed("alice", Some(bad)), BODY);
        assert_eq!((s, v["outcome"]["code"].as_str()), (400, Some("REQUEST_KEY_INVALID")), "{bad:?}: {v}");
        assert!(v["record_ref"]["run_id"].is_string());
    }
    let boundary = "k".repeat(128);
    assert_eq!(post(&app, SOLVE, &keyed("alice", Some(&boundary)), BODY).0, 200);
}

#[test]
fn a_key_on_a_host_without_a_record_log_is_refused_not_ignored() {
    let app = with(None);
    let (s, v) = post(&app, SOLVE, &keyed("alice", Some("k")), BODY);
    assert_eq!((s, v["outcome"]["code"].as_str()), (503, Some("REQUEST_KEY_UNAVAILABLE")), "{v}");
    // Without a key the same host answers as before.
    let (s, v) = post(&app, SOLVE, &keyed("alice", None), BODY);
    assert_eq!(s, 200, "{v}");
    assert!(v.get("request_key").is_none());
}

#[test]
fn unkeyed_requests_are_unchanged_and_each_runs() {
    let root = dir("unkeyed");
    let app = fresh(&root);
    let (_, v1) = post(&app, SOLVE, &keyed("alice", None), BODY);
    let (_, v2) = post(&app, SOLVE, &keyed("alice", None), BODY);
    assert!(v1.get("request_key").is_none());
    assert_ne!(v1["record_ref"]["run_id"], v2["record_ref"]["run_id"]);
    assert_eq!(executions(&root), 2);
}

#[test]
fn a_missing_operator_runs_unkeyed_and_is_refused_as_before() {
    let root = dir("nouser");
    let app = fresh(&root);
    let mut h = headers(None, None);
    h.request_key = Some("k".into());
    let (s, v) = post(&app, SOLVE, &h, BODY);
    assert_eq!((s, v["outcome"]["code"].as_str()), (400, Some("USER_REQUIRED")), "{v}");
    assert!(v.get("request_key").is_none());
}

#[test]
fn crash_after_checkpoint_before_response_a_retry_after_restart_is_served_stored() {
    let root = dir("restart");
    let h = keyed("alice", Some("solve-1"));
    let first = {
        let app = fresh(&root);
        post(&app, SOLVE, &h, BODY).1
    }; // the process dies here, as if the response never left
    let (records, completeness) =
        ContextRecords::reopen(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).unwrap();
    assert_eq!(completeness.as_str(), "COMPLETE");
    let app = with(Some(records));
    let (s, retry) = post(&app, SOLVE, &h, BODY);
    assert_eq!(s, 200);
    assert_eq!(retry["request_key"]["served"], "STORED");
    assert_eq!(without_served(first), without_served(retry));
    assert_eq!(executions(&root), 1);
    // New work after the restart extends the same log.
    let (_, next) = post(&app, SOLVE, &keyed("alice", Some("solve-2")), BODY);
    assert_eq!(next["record_ref"]["log"]["len"], 4);
}

#[test]
fn crash_between_append_and_checkpoint_reopens_partial_and_the_retry_is_served_stored() {
    let root = dir("partial");
    let h = keyed("alice", Some("solve-1"));
    let first = {
        let app = fresh(&root);
        post(&app, SOLVE, &keyed("alice", Some("solve-0")), BODY);
        let first = post(&app, SOLVE, &h, BODY).1;
        // Restore the pin immediately before the outcome. Its dispatch
        // marker was already acknowledged when the operation ran.
        let mut previous: Value = serde_json::from_slice(&std::fs::read(pin(&root)).unwrap()).unwrap();
        let log_path = root.join(format!("bundle/log/segments/{LOG_RUN}.000000.jsonl"));
        let rows = std::fs::read_to_string(log_path).unwrap();
        let pending: Value = serde_json::from_str(rows.lines().rev().nth(1).unwrap()).unwrap();
        assert_eq!(pending["payload"]["kind"], "request_pending");
        previous["len"] = serde_json::json!(pending["sequence"].as_u64().unwrap() + 1);
        previous["head"] = pending["record_sha256"].clone();
        std::fs::write(pin(&root), serde_json::to_vec(&previous).unwrap()).unwrap();
        first
    };
    let (records, completeness) =
        ContextRecords::reopen(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).unwrap();
    assert_eq!(completeness.as_str(), "RECOVERABLE_PARTIAL");
    let app = with(Some(records));
    let (_, retry) = post(&app, SOLVE, &h, BODY);
    assert_eq!(retry["request_key"]["served"], "STORED");
    assert_eq!(without_served(first), without_served(retry.clone()));
    assert_eq!(executions(&root), 2);
    // The tail is acknowledged on reopening: the pin now names it.
    let pinned: Value = serde_json::from_slice(&std::fs::read(pin(&root)).unwrap()).unwrap();
    assert_eq!(pinned["head"], retry["record_ref"]["log"]["head"]);
}

#[test]
fn reopening_without_a_pin_is_refused() {
    let root = dir("nopin");
    {
        let app = fresh(&root);
        post(&app, SOLVE, &keyed("alice", Some("k")), BODY);
    }
    std::fs::remove_file(pin(&root)).unwrap();
    let refused = ContextRecords::reopen(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).err().unwrap();
    assert_eq!(refused.code, "RECORD_LOG_UNVERIFIABLE");
}

#[test]
fn the_host_log_exports_to_otlp_with_each_request_at_its_recorded_time() {
    let root = dir("otlp");
    let app = fresh(&root);
    let (s1, _) = post(&app, SOLVE, &keyed("alice", Some("solve-otlp")), BODY);
    let (s2, _) = post(&app, SOLVE, &keyed("alice", None), BODY);
    assert_eq!((s1, s2), (200, 200));
    drop(app);
    let bytes = omega_replay::otlp_projection::export_run(&root.join("bundle").join("log"), &root.join("pins"), LOG_RUN, None).unwrap();
    let v: Value = serde_json::from_slice(&bytes.traces).unwrap();
    let spans = v["resourceSpans"][0]["scopeSpans"][0]["spans"].as_array().unwrap();
    // The rig's manual clock reads 20 days + 100 s for both ends.
    let at = ((20 * omega_symbol_game::policy::DAY_SECS + 100) * 1_000_000_000).to_string();
    let timed: Vec<&str> = spans
        .iter()
        .filter(|s| s.get("parentSpanId").is_some())
        .map(|s| {
            assert_eq!((s["startTimeUnixNano"].as_str(), s["endTimeUnixNano"].as_str()), (Some(at.as_str()), Some(at.as_str())), "{}", s["name"]);
            s["name"].as_str().unwrap()
        })
        .collect();
    assert_eq!(timed, [format!("omega.request {SOLVE}").as_str(), "omega.record"]);
    let logs: Value = serde_json::from_slice(&bytes.logs).unwrap();
    assert_eq!(logs["resourceLogs"][0]["scopeLogs"][0]["logRecords"].as_array().unwrap().len(), 1, "the dispatch marker is untimed");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn pending_keyed_attempt_refuses_retry_at_the_http_seam() {
    use omega_replay::record_log::{LogConfig, RecordLog, ServeError};
    use omega_symbol_game::context::admission::input_sha256;

    let root = dir("pending");
    let operator = {
        let app = fresh(&root);
        let (_, response) = post(&app, SOLVE, &keyed("alice", Some("baseline")), BODY);
        response["operator"].as_str().unwrap().to_owned()
    };
    let scoped = input_sha256(format!("omega.context.request_key.v1\0{operator}\0pending").as_bytes());
    let digest = input_sha256(BODY.as_bytes());
    let binding = serde_json::json!({"path": SOLVE, "input_sha256": digest});
    {
        let (mut log, _) = RecordLog::recover(
            &root.join("bundle/log"), &root.join("pins"), LOG_RUN, LogConfig::default(),
        ).unwrap();
        let result = log.serve_bound_once(&scoped, &binding, || Err::<Value, _>("outcome interrupted"));
        assert!(matches!(result, Err(ServeError::Execute(_))));
    }
    let (records, _) =
        ContextRecords::reopen(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).unwrap();
    let attempt = records.pending_keyed(&scoped, SOLVE, &digest).unwrap().unwrap();
    {
        let app = with(Some(records));
        let (s, v) = post(&app, SOLVE, &keyed("alice", Some("pending")), BODY);
        assert_eq!(s, 503);
        assert_eq!(v["outcome"]["code"], "RECORD_UNAVAILABLE");
        assert_eq!(v["outcome"]["scope"], "LOG_REQUEST_PENDING");
        assert_eq!(executions(&root), 1);
        let (s, v) = post(&app, VERIFY, &keyed("alice", Some("pending")), BODY);
        assert_eq!((s, v["outcome"]["code"].as_str()), (422, Some("REQUEST_KEY_REUSED")));
    }
    let (records, _) =
        ContextRecords::reopen(root.join("bundle"), &root.join("pins"), LOG_RUN, policy(), signer()).unwrap();
    records.resolve_keyed(
        &scoped, SOLVE, &digest, &attempt,
        omega_symbol_game::context::record::KeyedReadback::DidNotExecute,
    ).unwrap();
    let (s, v) = post(&with(Some(records)), SOLVE, &keyed("alice", Some("pending")), BODY);
    assert_eq!(s, 200);
    assert_eq!(v["request_key"]["served"], "EXECUTED");
}
