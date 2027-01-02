//! EXP-02 acceptance: the OTLP projection of a record log is one-way and
//! deterministic. Two exports of one log are byte-identical; an altered input
//! changes the hashes; a removed suffix is visible; the semantic-conventions
//! pin is a commit. AuthorityEffect: None.

use omega_replay::otlp_projection::{
    export_run, project, semconv_pin, OtlpBytes, CONTENT_CAPTURE, EVENT_UNTIMED_ROW, ORPHAN_INTENT,
    UNPAIRED_OUTCOME,
};
use omega_replay::record_log::{Completeness, EffectJournal, LogConfig, RecordLog};
use omega_types::execution_record::{idempotency_key, EffectIntent, EffectOutcome, Tier, UnixSeconds};
use omega_types::verdict_encoding::{encode_lggr, RowOrigin, Verdict, VerdictRow};
use serde_json::{json, Value};
use std::fs;
use std::path::PathBuf;

struct Dirs {
    _tmp: tempfile::TempDir,
    bundle: PathBuf,
    pins: PathBuf,
}

fn dirs() -> Dirs {
    let tmp = tempfile::tempdir().unwrap();
    let bundle = tmp.path().join("bundle");
    let pins = tmp.path().join("pins");
    Dirs { bundle, pins, _tmp: tmp }
}

fn config() -> LogConfig {
    LogConfig { blob_threshold: 512, segment_max_records: 4, witness_every: 0 }
}

const SECRET_RESPONSE: &str = "response text that must never reach an outside tool";

fn intent(run: &str, step: u64, input_digest: &str) -> EffectIntent {
    EffectIntent {
        effect_id: format!("effect-{step}"),
        run_id: run.into(),
        step_seq: step,
        effect_type: "fs.write".into(),
        tier: Tier::Reversible,
        idempotency_key: idempotency_key(run, step, "fs.write").unwrap(),
        input_digest: input_digest.into(),
        wall_start: UnixSeconds(1_700_000_000 + step),
        arg_labels: vec![json!({"label": "public"})],
        capability_id: "cap.fs.write".into(),
        capability_digest: format!("sha256:{}", "c".repeat(64)),
        principal: "operator-1".into(),
        decision_id: Some("decision-7".into()),
    }
}

/// A run with a request row, a completed effect, an orphan intent and,
/// past the segment limit, a rolled-over segment.
fn build(d: &Dirs, run: &str, input_byte: char) -> RecordLog {
    let mut log = RecordLog::create(&d.bundle, &d.pins, run, config()).unwrap();
    let input = format!("sha256:{}", input_byte.to_string().repeat(64));
    log.append(json!({
        "kind": "request",
        "request_key": "key-1",
        "outcome": {
            "path": "/v1/context/observation-cost/solve",
            "input_sha256": input,
            "status": 200,
            "response": {"text": SECRET_RESPONSE},
            "record": {"run_id": "rec-1", "record_custody": format!("sha256:{}", "a".repeat(64)), "record_semantic": format!("sha256:{}", "b".repeat(64))},
        },
    }))
    .unwrap();
    {
        let mut journal = EffectJournal::new(&mut log);
        let done = intent(run, 1, &input);
        journal.intend(&done).unwrap();
        journal
            .observe(&EffectOutcome {
                effect_id: done.effect_id.clone(),
                status: "OK_OBSERVED".into(),
                output_digest: format!("sha256:{}", "d".repeat(64)),
                wall_end: UnixSeconds(done.wall_start.0 + 2),
            })
            .unwrap();
        journal.intend(&intent(run, 2, &input)).unwrap();
    }
    log.append(json!({
        "kind": "selection",
        "selection_id": "sel-1",
        "chosen": "candidate-b",
        "candidates": ["candidate-a", "candidate-b"],
        "params": {"temperature": "0.70"},
        "prompt_contract": {"id": "pfp.decompose.v2", "digest": format!("sha256:{}", "e".repeat(64))},
    }))
    .unwrap();
    log
}

fn exported(d: &Dirs, run: &str) -> OtlpBytes {
    export_run(&d.bundle, &d.pins, run, None).unwrap()
}

fn spans(bytes: &OtlpBytes) -> Vec<Value> {
    let v: Value = serde_json::from_slice(&bytes.traces).unwrap();
    v["resourceSpans"][0]["scopeSpans"][0]["spans"].as_array().unwrap().clone()
}

fn attr<'a>(span: &'a Value, key: &str) -> Option<&'a Value> {
    span["attributes"].as_array().unwrap().iter().find(|kv| kv["key"] == key).map(|kv| &kv["value"])
}

fn attr_str<'a>(span: &'a Value, key: &str) -> Option<&'a str> {
    attr(span, key).and_then(|v| v["stringValue"].as_str())
}

fn root(bytes: &OtlpBytes) -> Value {
    spans(bytes).into_iter().find(|s| s.get("parentSpanId").is_none()).unwrap()
}

/// The log records: one per row that records no wall time, then the
/// verdict rows.
fn logs(bytes: &OtlpBytes) -> Vec<Value> {
    let v: Value = serde_json::from_slice(&bytes.logs).unwrap();
    v["resourceLogs"][0]["scopeLogs"][0]["logRecords"].as_array().unwrap().clone()
}

fn untimed(bytes: &OtlpBytes) -> Vec<Value> {
    logs(bytes).into_iter().filter(|l| l["eventName"] == EVENT_UNTIMED_ROW).collect()
}

fn untimed_row<'a>(rows: &'a [Value], name: &str) -> &'a Value {
    rows.iter().find(|l| attr_str(l, "omega.row.name") == Some(name)).unwrap_or_else(|| panic!("no log record {name}"))
}

#[test]
fn two_exports_of_one_log_are_byte_identical() {
    let d = dirs();
    let log = build(&d, "run-same", 'a');
    let first = project(&log, &Completeness::Complete, None).unwrap();
    drop(log);
    let second = exported(&d, "run-same");
    let third = exported(&d, "run-same");
    assert_eq!(first, second);
    assert_eq!(second, third);
}

#[test]
fn an_altered_input_changes_the_hashes() {
    let (a, b) = (dirs(), dirs());
    build(&a, "run-x", 'a');
    build(&b, "run-x", 'f');
    let (ea, eb) = (exported(&a, "run-x"), exported(&b, "run-x"));
    let (sa, sb) = (spans(&ea), spans(&eb));
    assert_eq!(sa.len(), sb.len());
    // Same run identity: one trace id.
    assert_eq!(sa[0]["traceId"], sb[0]["traceId"]);
    assert_ne!(attr_str(&root(&ea), "omega.log.head"), attr_str(&root(&eb), "omega.log.head"));
    // The request row and every row chained after it get new span ids,
    // whether the row is a span or a root link.
    for (x, y) in sa.iter().zip(&sb).skip(1) {
        assert_ne!(x["spanId"], y["spanId"], "{}", x["name"]);
        assert_ne!(attr_str(x, "omega.record.sha256"), attr_str(y, "omega.record.sha256"));
    }
    let (la, lb) = (untimed(&ea), untimed(&eb));
    assert_eq!(la.len(), lb.len());
    assert!(!la.is_empty());
    for (x, y) in la.iter().zip(&lb) {
        assert_ne!(attr_str(x, "omega.record.sha256"), attr_str(y, "omega.record.sha256"));
    }
}

fn drop_last_line(path: &PathBuf) {
    let text = fs::read_to_string(path).unwrap();
    let mut lines: Vec<&str> = text.lines().collect();
    lines.pop();
    fs::write(path, lines.join("\n") + "\n").unwrap();
}

#[test]
fn a_removed_suffix_is_visible() {
    let d = dirs();
    let mut log = build(&d, "run-cut", 'a');
    let held = log.append(json!({"kind": "note", "n": 1})).unwrap();
    drop(log);
    let full = exported(&d, "run-cut");
    let last_segment = d.bundle.join("segments").join(format!("run-cut.{:06}.jsonl", held.segment));
    let pin = d.pins.join("run-cut.head.json");
    let pin_bytes = fs::read(&pin).unwrap();

    // Suffix removed, pin kept: no export.
    drop_last_line(&last_segment);
    assert_eq!(export_run(&d.bundle, &d.pins, "run-cut", None).unwrap_err().code, "LOG_HEAD_MISMATCH");

    // Suffix removed and the pin lost: freshness unknown, no export.
    fs::remove_file(&pin).unwrap();
    assert_eq!(export_run(&d.bundle, &d.pins, "run-cut", None).unwrap_err().code, "EXPORT_RUN_UNVERIFIABLE");

    // Suffix removed and the pin forged to the shorter log: the export
    // succeeds, and differs from the full one where a holder of the
    // acknowledged head can see it.
    let (short_log, _) = RecordLog::recover(&d.bundle, &d.pins, "run-cut", config()).unwrap();
    let new_last = short_log.records().last().unwrap().clone();
    drop(short_log);
    let mut forged: Value = serde_json::from_slice(&pin_bytes).unwrap();
    forged["len"] = json!(new_last.sequence + 1);
    forged["head"] = json!(new_last.record_sha256);
    fs::write(&pin, serde_json::to_vec(&forged).unwrap()).unwrap();
    let short = exported(&d, "run-cut");
    let (rf, rs) = (root(&full), root(&short));
    assert_eq!(attr_str(&rf, "omega.log.head"), Some(held.head.as_str()));
    assert_ne!(attr_str(&rs, "omega.log.head"), Some(held.head.as_str()));
    assert_eq!(attr(&rf, "omega.log.len").unwrap()["intValue"], json!(held.len.to_string()));
    assert_eq!(attr(&rs, "omega.log.len").unwrap()["intValue"], json!((held.len - 1).to_string()));
    // The removed row was a note: no wall time, so a log record.
    let removed = Some(held.head.as_str());
    assert!(untimed(&full).iter().any(|l| attr_str(l, "omega.record.sha256") == removed));
    assert!(!untimed(&short).iter().any(|l| attr_str(l, "omega.record.sha256") == removed));
    assert_eq!(untimed(&full).len(), untimed(&short).len() + 1);
    assert_eq!(spans(&full).len(), spans(&short).len());
}

#[test]
fn semconv_commit_is_pinned_to_a_commit_not_a_version() {
    let d = dirs();
    build(&d, "run-pin", 'a');
    let bytes = exported(&d, "run-pin");
    let v: Value = serde_json::from_slice(&bytes.traces).unwrap();
    let resource = &v["resourceSpans"][0]["resource"];
    let commit = attr_str(resource, "omega.export.semconv_commit").unwrap();
    assert_eq!(commit.len(), 40);
    assert!(commit.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    assert!(!commit.contains('.') && !commit.starts_with('v'));
    assert_eq!(commit, semconv_pin().unwrap().commit);
    assert_eq!(
        attr_str(resource, "omega.export.semconv_repository"),
        Some("https://github.com/open-telemetry/semantic-conventions-genai")
    );
    assert_eq!(attr_str(resource, "omega.export.content_capture"), Some(CONTENT_CAPTURE));
}

#[test]
fn an_intent_and_its_outcome_are_one_span_and_an_orphan_is_an_error() {
    let d = dirs();
    build(&d, "run-fx", 'a');
    let all = spans(&exported(&d, "run-fx"));
    let effects: Vec<&Value> = all.iter().filter(|s| s["name"] == "omega.effect fs.write").collect();
    assert_eq!(effects.len(), 2, "two intents, two spans; the outcome row is folded in");
    let done = effects.iter().find(|s| attr_str(s, "omega.effect.id") == Some("effect-1")).unwrap();
    assert_eq!(done["status"]["code"], 0);
    assert_eq!(attr_str(done, "omega.effect.status"), Some("OK_OBSERVED"));
    assert_eq!(done["endTimeUnixNano"], "1700000003000000000");
    let orphan = effects.iter().find(|s| attr_str(s, "omega.effect.id") == Some("effect-2")).unwrap();
    assert_eq!(orphan["status"]["code"], 2);
    assert_eq!(attr_str(orphan, "error.type"), Some(ORPHAN_INTENT));
    assert_eq!(attr_str(orphan, "omega.decision.id"), Some("decision-7"));
    assert_eq!(attr(orphan, "omega.decision.display_only").unwrap()["boolValue"], true);
}

#[test]
fn an_outcome_with_no_intent_is_an_error_span() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-unpaired", config()).unwrap();
    EffectJournal::new(&mut log)
        .observe(&EffectOutcome {
            effect_id: "ghost".into(),
            status: "OK_OBSERVED".into(),
            output_digest: format!("sha256:{}", "d".repeat(64)),
            wall_end: UnixSeconds(5),
        })
        .unwrap();
    let all = spans(&project(&log, &Completeness::Complete, None).unwrap());
    let ghost = all.iter().find(|s| attr_str(s, "omega.effect.id") == Some("ghost")).unwrap();
    assert_eq!(ghost["status"]["code"], 2);
    assert_eq!(attr_str(ghost, "error.type"), Some(UNPAIRED_OUTCOME));
    // Its only time is its own wall_end: a zero-length span there.
    assert_eq!(ghost["startTimeUnixNano"], "5000000000");
    assert_eq!(ghost["endTimeUnixNano"], "5000000000");
}

#[test]
fn a_rolled_over_segment_names_the_previous_head() {
    let d = dirs();
    build(&d, "run-roll", 'a');
    let bytes = exported(&d, "run-roll");
    let (all, rows) = (spans(&bytes), untimed(&bytes));
    // segment_max_records = 4 rolls over; a segment start records no time.
    let start = untimed_row(&rows, "omega.segment_start");
    let head = attr_str(start, "omega.segment.previous_head_record_sha256").unwrap();
    assert!(
        all.iter().chain(&rows).any(|s| attr_str(s, "omega.record.sha256") == Some(head)),
        "the previous head is a record this export carries"
    );
}

#[test]
fn no_span_is_ok_no_double_is_written_and_no_content_leaves() {
    let d = dirs();
    build(&d, "run-content", 'a');
    let bytes = exported(&d, "run-content");
    let text = String::from_utf8([bytes.traces.clone(), bytes.logs.clone()].concat()).unwrap();
    assert!(!text.contains("doubleValue"));
    assert!(!text.contains(SECRET_RESPONSE));
    assert!(!text.contains("operator-1"), "the principal leaves only as a reference");
    for span in spans(&bytes) {
        assert_ne!(span["status"]["code"], 1, "{}", span["name"]);
        assert_eq!(attr_str(&span, "omega.authorization.ceiling"), Some("NONE"), "{}", span["name"]);
    }
    let rows = untimed(&bytes);
    for link in &rows {
        assert_eq!(attr_str(link, "omega.authorization.ceiling"), Some("NONE"));
    }
    let request = untimed_row(&rows, "omega.request /v1/context/observation-cost/solve");
    assert!(attr_str(request, "omega.request.outcome_ref").unwrap().starts_with("omega+sha256://"));
}

#[test]
fn no_time_is_invented() {
    let d = dirs();
    build(&d, "run-time", 'a');
    let bytes = exported(&d, "run-time");
    for span in spans(&bytes) {
        for key in ["startTimeUnixNano", "endTimeUnixNano"] {
            let t: u64 = span[key].as_str().unwrap().parse().unwrap();
            assert!(t >= 1_700_000_000_000_000_000, "{} {key} = {t}", span["name"]);
        }
    }
    let rows = untimed(&bytes);
    assert_eq!(attr(&root(&bytes), "omega.log.untimed_rows").unwrap()["intValue"], json!(rows.len().to_string()));
    let root_id = root(&bytes)["spanId"].clone();
    for record in logs(&bytes) {
        assert_eq!(record["spanId"], root_id, "a log record names only the exported root span");
        assert!(record.get("timeUnixNano").is_none() && record.get("observedTimeUnixNano").is_none());
    }
    for name in ["omega.request /v1/context/observation-cost/solve", "plan sel-1"] {
        untimed_row(&rows, name);
    }

    // A run whose rows record no time at all has no root time: refused.
    let n = dirs();
    let mut log = RecordLog::create(&n.bundle, &n.pins, "run-untimed", config()).unwrap();
    log.append(json!({"kind": "note", "n": 1})).unwrap();
    assert_eq!(project(&log, &Completeness::Complete, None).unwrap_err().code, "EXPORT_NO_TIMED_ROWS");

    // A recorded wall time of 0 is an unset clock, not 1970: refused.
    let z = dirs();
    let mut log = RecordLog::create(&z.bundle, &z.pins, "run-zero", config()).unwrap();
    let mut zero = intent("run-zero", 1, &format!("sha256:{}", "a".repeat(64)));
    zero.wall_start = UnixSeconds(0);
    EffectJournal::new(&mut log).intend(&zero).unwrap();
    assert_eq!(project(&log, &Completeness::Complete, None).unwrap_err().code, "EXPORT_TIME_UNSET");
}

#[test]
fn a_selection_is_a_plan_row_and_a_prompt_contract_maps_to_gen_ai() {
    let d = dirs();
    build(&d, "run-sel", 'a');
    let rows = untimed(&exported(&d, "run-sel"));
    // A selection row records no time, so it is a root link, not a span.
    let plan = untimed_row(&rows, "plan sel-1");
    assert_eq!(attr_str(plan, "omega.span.kind"), Some("plan"));
    assert_eq!(attr_str(plan, "omega.selection.chosen"), Some("candidate-b"));
    assert_eq!(attr(plan, "omega.selection.candidates").unwrap()["arrayValue"]["values"][1]["stringValue"], "candidate-b");
    // A decimal string stays a string: no double in this projection.
    assert_eq!(attr_str(plan, "omega.selection.params.temperature"), Some("0.70"));
    assert_eq!(attr_str(plan, "gen_ai.prompt.name"), Some("pfp.decompose.v2"));
    assert_eq!(attr_str(plan, "gen_ai.prompt.version").map(|s| s.len()), Some(71));
}

fn checked(name: &str, verdict: Verdict) -> VerdictRow {
    VerdictRow {
        name: name.into(),
        verdict,
        origin: RowOrigin::Checker,
        checker_id: Some("checker-1".into()),
        evidence_hash: Some(format!("sha256:{}", "9".repeat(64))),
    }
}

#[test]
fn local_greens_over_a_refuting_global_never_export_pass() {
    let d = dirs();
    let log = build(&d, "run-lggr", 'a');
    let verdict = encode_lggr(&[checked("a", Verdict::Pass), checked("b", Verdict::Pass)], &checked("g", Verdict::Refuted)).unwrap();
    let bytes = project(&log, &Completeness::Complete, Some(&verdict)).unwrap();
    let r = root(&bytes);
    assert_eq!(attr_str(&r, "omega.verdict"), Some("REFUTED_PANEL_ILLUSION"));
    assert_eq!(r["status"]["code"], 2);
    // A verdict records no time: its rows are log records on the root
    // span, never span events dated at the last effect.
    assert!(r["events"].as_array().unwrap().is_empty());
    let rows: Vec<Value> = logs(&bytes).into_iter().filter(|l| l["eventName"] != EVENT_UNTIMED_ROW).collect();
    let names: Vec<&str> = rows.iter().map(|e| e["eventName"].as_str().unwrap()).collect();
    assert_eq!(names, ["omega.local.a", "omega.local.b", "omega.global.g"]);
    for row in &rows {
        assert_eq!(row["spanId"], r["spanId"]);
        assert!(row.get("timeUnixNano").is_none());
        assert_eq!(attr_str(row, "omega.authorization.ceiling"), Some("NONE"));
    }
    // Each local row keeps its own PASS; only the root is the run's verdict.
    let event_label = |i: usize| attr_str(&rows[i], "omega.verdict").map(str::to_owned);
    assert_eq!((event_label(0), event_label(2)), (Some("PASS".into()), Some("REFUTED".into())));
    assert_ne!(attr_str(&r, "omega.verdict"), Some("PASS"));
    // Without a VRD-01 encoding the root carries no verdict at all.
    let bare = project(&log, &Completeness::Complete, None).unwrap();
    assert!(attr(&root(&bare), "omega.verdict").is_none());
}

#[test]
fn only_a_complete_run_exports() {
    let d = dirs();
    let mut log = build(&d, "run-tail", 'a');
    log.append_unacknowledged(json!({"kind": "note"})).unwrap();
    drop(log);
    assert_eq!(export_run(&d.bundle, &d.pins, "run-tail", None).unwrap_err().code, "EXPORT_RUN_NOT_RECOVERED");
    // Reopened through the host (the tail acknowledged), it exports.
    let (mut log, c) = RecordLog::recover(&d.bundle, &d.pins, "run-tail", config()).unwrap();
    if let Completeness::RecoverablePartial { unacknowledged } = c {
        for row in unacknowledged {
            log.checkpoint(row).unwrap();
        }
    }
    drop(log);
    assert!(export_run(&d.bundle, &d.pins, "run-tail", None).is_ok());
}

#[test]
fn an_externalised_payload_is_projected_from_its_blob() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-blob", config()).unwrap();
    log.append(json!({"kind": "note", "pad": "x".repeat(2048)})).unwrap();
    EffectJournal::new(&mut log).intend(&intent("run-blob", 1, &format!("sha256:{}", "a".repeat(64)))).unwrap();
    let rows = untimed(&project(&log, &Completeness::Complete, None).unwrap());
    let row = untimed_row(&rows, "omega.row");
    assert_eq!(attr(row, "omega.log.payload_externalised").unwrap()["boolValue"], true);
    assert_eq!(attr_str(row, "omega.row.kind"), Some("note"));
}

fn paired(run: &str, start: u64, end: u64) -> Result<OtlpBytes, String> {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, run, config()).unwrap();
    let mut i = intent(run, 1, &format!("sha256:{}", "a".repeat(64)));
    i.wall_start = UnixSeconds(start);
    let mut journal = EffectJournal::new(&mut log);
    journal.intend(&i).unwrap();
    journal
        .observe(&EffectOutcome {
            effect_id: i.effect_id.clone(),
            status: "OK_OBSERVED".into(),
            output_digest: format!("sha256:{}", "d".repeat(64)),
            wall_end: UnixSeconds(end),
        })
        .unwrap();
    project(&log, &Completeness::Complete, None).map_err(|r| r.code.to_owned())
}

#[test]
fn a_paired_effect_time_is_exported_as_recorded_or_refused() {
    let t = 1_700_000_100;
    // Valid and equal intervals export exactly as recorded.
    for (end, nanos) in [(t + 5, "1700000105000000000"), (t, "1700000100000000000")] {
        let bytes = paired("run-pair", t, end).unwrap();
        let span = spans(&bytes).into_iter().find(|s| s["name"] == "omega.effect fs.write").unwrap();
        assert_eq!(span["startTimeUnixNano"], "1700000100000000000");
        assert_eq!(span["endTimeUnixNano"], nanos);
    }
    // An end of 0 is an unset clock, not the start: refused.
    assert_eq!(paired("run-pair", t, 0).unwrap_err(), "EXPORT_TIME_REVERSED");
    // An end before its start is refused, never clamped to the start.
    assert_eq!(paired("run-pair", t, t - 1).unwrap_err(), "EXPORT_TIME_REVERSED");
    // A start of 0 with a later end is refused as unset.
    assert_eq!(paired("run-pair", 0, t).unwrap_err(), "EXPORT_TIME_UNSET");
}

#[test]
fn a_request_with_recorded_times_is_a_span_over_them() {
    let d = dirs();
    let mut log = RecordLog::create(&d.bundle, &d.pins, "run-req", config()).unwrap();
    let record = |start: Value, end: Value| {
        json!({
            "kind": "request",
            "request_key": format!("key-{start}-{end}"),
            "outcome": {
                "path": "/v1/context/observation-cost/solve",
                "input_sha256": format!("sha256:{}", "a".repeat(64)),
                "status": 200,
                "response": {},
                "record": {"run_id": "rec-1", "record_custody": format!("sha256:{}", "a".repeat(64)), "record_semantic": format!("sha256:{}", "b".repeat(64)), "wall_start": start, "wall_end": end},
            },
        })
    };
    log.append(record(json!(1_700_000_200), json!(1_700_000_203))).unwrap();
    let bytes = project(&log, &Completeness::Complete, None).unwrap();
    let request = spans(&bytes).into_iter().find(|s| s["name"] == "omega.request /v1/context/observation-cost/solve").unwrap();
    assert_eq!(request["startTimeUnixNano"], "1700000200000000000");
    assert_eq!(request["endTimeUnixNano"], "1700000203000000000");
    assert!(untimed(&bytes).is_empty());

    for (start, end, code) in [
        (json!(1_700_000_203), json!(1_700_000_200), "EXPORT_TIME_REVERSED"),
        (json!(1_700_000_200), Value::Null, "EXPORT_ROW_SHAPE"),
        (json!(0), json!(0), "EXPORT_TIME_UNSET"),
    ] {
        let b = dirs();
        let mut bad = RecordLog::create(&b.bundle, &b.pins, "run-req-bad", config()).unwrap();
        let mut row = record(start, end);
        if row["outcome"]["record"]["wall_end"].is_null() {
            row["outcome"]["record"].as_object_mut().unwrap().remove("wall_end");
        }
        bad.append(row).unwrap();
        assert_eq!(project(&bad, &Completeness::Complete, None).unwrap_err().code, code);
    }
}
