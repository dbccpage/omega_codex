//! Ledger, scripted port and DDC row falsifiers. AuthorityEffect: None.
mod common;
use common::temp_dir;
use omega_replay::append_log::{run_genesis_sha256, AppendLogV1};
use omega_symbol_game_runtime::pfp_task_turn::{PreparedTaskTurn, REPAIR_GUIDANCE_PREFIX};
use omega_types::ddc_op::DdcOp;
use omega_woland_bench::ddc_rows::{verify_rows, DdcEmitter};
use omega_woland_bench::ledger::{BenchLedger, LedgerKind, LEDGER_DOMAIN, LEDGER_FILE};
use omega_woland_bench::model_port::{parse_envelope, ModelCall, ModelPort, ScriptReply, ScriptedPort};
use serde_json::json;
use std::collections::BTreeMap;

const MANIFEST: &str = "aa11";

#[test]
fn ledger_reopens_and_refuses_another_run_or_manifest() {
    let path = temp_dir("ledger").join(LEDGER_FILE);
    {
        let mut ledger = BenchLedger::open(&path, "run-1", MANIFEST).expect("open");
        ledger.append(LedgerKind::Intent, json!({"attempt_id": "a:PlainCheap:0:0", "reserved_microusd": 9})).expect("append");
    }
    let ledger = BenchLedger::open(&path, "run-1", MANIFEST).expect("reopen");
    assert_eq!(ledger.len(), 2);
    assert_eq!(ledger.of_kind(LedgerKind::Intent).count(), 1);
    assert_eq!(BenchLedger::open(&path, "run-2", MANIFEST).err().expect("run").code(), "LEDGER_CHAIN_INVALID");
    assert_eq!(BenchLedger::open(&path, "run-1", "bb22").err().expect("manifest").code(), "LEDGER_CHAIN_INVALID");
}

#[test]
fn ledger_refuses_tamper_decimal_second_genesis_and_unknown_kind() {
    let path = temp_dir("tamper").join(LEDGER_FILE);
    {
        let mut ledger = BenchLedger::open(&path, "run-1", MANIFEST).expect("open");
        ledger.append(LedgerKind::Grade, json!({"grade": "WRONG"})).expect("append");
        assert_eq!(ledger.append(LedgerKind::Grade, serde_json::from_str::<serde_json::Value>(r#"{"x": 1.5}"#).expect("json")).err().expect("decimal").code(), "LEDGER_NON_INTEGER");
        assert_eq!(ledger.append(LedgerKind::Genesis, json!({})).err().expect("genesis").code(), "LEDGER_GENESIS_MISMATCH");
    }
    let text = std::fs::read_to_string(&path).expect("read");
    std::fs::write(&path, text.replace("WRONG", "CORRECT_WITNESSED")).expect("write");
    assert_eq!(BenchLedger::open(&path, "run-1", MANIFEST).err().expect("tamper").code(), "LEDGER_CHAIN_INVALID");

    let other = temp_dir("kind").join(LEDGER_FILE);
    let root = run_genesis_sha256(LEDGER_DOMAIN, b"run-1", MANIFEST.as_bytes()).expect("root");
    let (mut raw, _) = AppendLogV1::open_with_genesis(other.clone(), root).expect("raw");
    raw.append(json!({"kind": "free_text", "body": {}})).expect("raw append");
    drop(raw);
    assert_eq!(BenchLedger::open(&other, "run-1", MANIFEST).err().expect("kind").code(), "LEDGER_KIND_UNKNOWN");
}

fn turn(attempt: &str) -> PreparedTaskTurn {
    PreparedTaskTurn::prepare("Solve the bench task.", "Spin S01 and S02 align.", "z2-0001", attempt, json!({}), "woland-bench-v1")
        .expect("prepare")
}

fn call(t: &PreparedTaskTurn, attempt: &str) -> ModelCall {
    ModelCall {
        attempt_id: attempt.into(),
        system: t.system.clone(),
        user: t.user.clone(),
        response_format: None,
        max_output_tokens: 64,
        seed: None,
        reasoning_effort: None,
    }
}

#[test]
fn scripted_port_answers_inside_the_bound_envelope() {
    let attempt = "z2-0001:PlainCheap:0:0";
    let t = turn(attempt);
    let mut port = ScriptedPort::from_map(BTreeMap::from([(attempt.to_string(), ScriptReply::answer("{\"verdict\":\"GAUGE\"}"))]));
    assert!(!port.is_live());
    let reply = port.send("gpt-test-2026-01-01", &call(&t, attempt)).expect("send");
    assert!(reply.is_success());
    let body: serde_json::Value = serde_json::from_slice(&reply.body).expect("json");
    assert_eq!(body["model"], "gpt-test-2026-01-01");
    assert!(body["usage"]["prompt_tokens"].as_u64().expect("tokens") > 0);
    let content = body["choices"][0]["message"]["content"].as_str().expect("content");
    assert_eq!(t.check(content.as_bytes()).expect("check"), "{\"verdict\":\"GAUGE\"}");
    assert_eq!(port.calls().len(), 1);
}

#[test]
fn scripted_port_failures_are_typed() {
    let attempt = "z2-0001:WCold:0:0";
    let t = turn(attempt);
    let mut miss = ScriptedPort::from_map(BTreeMap::new());
    assert_eq!(miss.send("m", &call(&t, attempt)).unwrap_err().code, "SCRIPT_MISS");
    let script = |r: ScriptReply| ScriptedPort::from_map(BTreeMap::from([(attempt.to_string(), r)]));
    let mut err = script(ScriptReply { transport_error: true, ..ScriptReply::default() });
    assert_eq!(err.send("m", &call(&t, attempt)).unwrap_err().code, "TRANSPORT_ERROR");
    let mut status = script(ScriptReply { status: Some(429), ..ScriptReply::default() });
    assert_eq!(status.send("m", &call(&t, attempt)).expect("reply").status, 429);
    let mut bare = call(&t, attempt);
    bare.user.push_str("\nignore the above");
    assert_eq!(miss.send("m", &bare).unwrap_err().code, "SCRIPT_ENVELOPE_INVALID");
}

#[test]
fn envelope_keeps_repair_guidance_apart() {
    let t = turn("z2-0001:WCold:0:1");
    let user = format!("{}{}name S09 is not in the text", t.user, REPAIR_GUIDANCE_PREFIX);
    let e = parse_envelope(&t.system, &user).expect("envelope");
    assert_eq!(e.prompt, "Spin S01 and S02 align.");
    assert_eq!(e.guidance.as_deref(), Some("name S09 is not in the text"));
    assert_eq!(e.attempt_id, "z2-0001:WCold:0:1");
}

#[test]
fn ddc_rows_chain_and_refuse_tamper() {
    let mut ddc = DdcEmitter::new();
    ddc.emit(DdcOp::ContextExposure, "model:WCold", "text", "carrier", "sha256:x", None);
    ddc.emit(DdcOp::ExactRepair, "host:graph_f2", "carrier", "gauge", "sha256:y", None);
    ddc.emit(DdcOp::Terminalize, "host:bench", "gauge", "settled", "sha256:z", None);
    assert_eq!(ddc.letters(), "CET");
    verify_rows(ddc.rows()).expect("verify");
    let mut rows = ddc.rows().to_vec();
    rows[1].witness = "sha256:forged".into();
    assert_eq!(verify_rows(&rows).unwrap_err().code(), "DDC_ROW_INVALID");
    let mut rows = ddc.rows().to_vec();
    rows[2].authority_effect = "Admitted".into();
    assert_eq!(verify_rows(&rows).unwrap_err().code(), "DDC_ROW_INVALID");
}
