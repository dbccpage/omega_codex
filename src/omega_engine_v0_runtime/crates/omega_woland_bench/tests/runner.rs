//! Runner falsifiers, all on the scripted port (no network, no spend).
//! AuthorityEffect: None.
mod common;
use common::{frozen, keys, perfect, single_test};
use omega_symbol_game_runtime::pfp_task_turn::REPAIR_GUIDANCE_PREFIX;
use omega_woland_bench::answer::{AnswerEdge, Relation, Verdict};
use omega_woland_bench::ledger::{BenchLedger, LedgerKind};
use omega_woland_bench::manifest::{load_manifest, Arm, TestKind};
use omega_woland_bench::model_port::{Envelope, ScriptReply, ScriptedPort};
use omega_woland_bench::runner::{ledger_path, triple_key, FinalAnswer, NoHooks, Runner, Terminal};
use serde_json::json;
use std::collections::BTreeMap;

fn oracle_port(dir: &std::path::Path, woland: bool) -> ScriptedPort {
    let k = keys(dir);
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let a = perfect(&k[&e.task_id], woland);
        Some(ScriptReply::answer(serde_json::to_string(&a).expect("json")))
    }))
}

fn grades(r: &Runner<ScriptedPort>) -> Vec<(String, String)> {
    r.ledger()
        .of_kind(LedgerKind::Grade)
        .map(|e| (e.body["arm"].as_str().unwrap().to_string(), e.body["grade"].as_str().unwrap().to_string()))
        .collect()
}

#[test]
fn plain_arm_one_call_answer_is_final() {
    let dir = frozen("plain", &single_test(31, "T3", TestKind::Clean, 3, &[Arm::PlainCheap], 1));
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, false)).expect("open");
    let s = r.run_test("T3", &mut NoHooks).expect("run");
    assert_eq!((s.triples, s.graded), (3, 3));
    assert_eq!(r.port().calls().len(), 3);
    assert!(r.settled().values().all(|o| o.calls == 1 && o.terminal == Terminal::Answered));
    let g = grades(&r);
    assert_eq!(g.iter().filter(|(a, x)| a == "PlainCheap" && x == "CORRECT_WITNESSED").count(), 3);
    assert_eq!(g.iter().filter(|(a, _)| a == "HostOnly").count(), 3);
}

#[test]
fn w_cold_host_supplies_witness() {
    let dir = frozen("wcold", &single_test(32, "T3", TestKind::Clean, 4, &[Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, true)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    for o in r.settled().values() {
        assert_eq!(o.calls, 1);
        assert_eq!(o.ddc_letters, "CET", "{o:?}");
        let Some(FinalAnswer::Answer(a)) = &o.final_answer else { panic!("{o:?}") };
        assert!(a.gauge.is_some() || a.cycle.is_some(), "host supplies the witness");
    }
    assert!(grades(&r).iter().filter(|(a, _)| a == "WCold").all(|(_, g)| g == "CORRECT_WITNESSED"));
}

fn misreading_port(dir: &std::path::Path, fix_on_retry: bool) -> ScriptedPort {
    let k = keys(dir);
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let mut a = perfect(&k[&e.task_id], true);
        if e.guidance.is_none() || !fix_on_retry {
            let c = a.carrier.as_mut().expect("carrier");
            let first = c.vertices[0].clone();
            c.edges.push(AnswerEdge { a: first, b: "Zed99".into(), relation: Relation::Same });
        }
        Some(ScriptReply::answer(serde_json::to_string(&a).expect("json")))
    }))
}

#[test]
fn w_cold_retries_once_on_rejected_check() {
    let dir = frozen("retry", &single_test(33, "T3", TestKind::Clean, 1, &[Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-a", misreading_port(&dir, true)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    let o = r.settled().values().next().expect("outcome");
    assert_eq!(o.calls, 2);
    let second = &r.port().calls()[1].user;
    let guidance = second.split(REPAIR_GUIDANCE_PREFIX).nth(1).expect("guidance");
    assert!(guidance.contains("Zed99"), "{guidance}");
    assert!(!r.port().calls()[0].user.contains(REPAIR_GUIDANCE_PREFIX));
    assert_eq!(grades(&r).iter().find(|(a, _)| a == "WCold").expect("grade").1, "CORRECT_WITNESSED");
}

#[test]
fn w_cold_never_exceeds_max_calls() {
    let dir = frozen("maxcalls", &single_test(34, "T3", TestKind::Clean, 2, &[Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-a", misreading_port(&dir, false)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    assert_eq!(r.port().calls().len(), 4);
    for o in r.settled().values() {
        assert_eq!((o.calls, &o.terminal), (2, &Terminal::Answered));
        let Some(FinalAnswer::Answer(a)) = &o.final_answer else { panic!() };
        assert_eq!(a.verdict, Verdict::Refused);
        assert_eq!(o.host_outcome.as_deref(), Some("CARRIER_REJECTED"));
    }
    assert!(grades(&r).iter().filter(|(a, _)| a == "WCold").all(|(_, g)| g == "REFUSED_UNJUSTIFIED"));
}

#[test]
fn control_instance_skips_z2_solve() {
    let dir = frozen("control", &single_test(35, "T7", TestKind::Control, 2, &[Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, true)).expect("open");
    r.run_test("T7", &mut NoHooks).expect("run");
    let k = keys(&dir);
    for o in r.settled().values() {
        assert_eq!(o.host_outcome.as_deref(), Some("NOT_Z2_FAMILY"));
        assert_eq!(o.final_answer, Some(FinalAnswer::Answer(perfect(&k[&o.instance_id], true))));
        assert!(!o.ddc_letters.contains('E'));
    }
    assert!(grades(&r).iter().all(|(_, g)| g == "CORRECT_WITNESSED"));
}

#[test]
fn provider_failures_are_typed_not_graded() {
    let dir = frozen("fail", &single_test(36, "T3", TestKind::Clean, 4, &[Arm::PlainCheap], 1));
    let (manifest, _) = load_manifest(&dir).expect("manifest");
    let ids: Vec<String> = manifest.instances.iter().map(|i| i.id.clone()).collect();
    let script: BTreeMap<String, ScriptReply> = [
        ScriptReply { status: Some(429), ..ScriptReply::default() },
        ScriptReply { status: Some(500), ..ScriptReply::default() },
        ScriptReply { answer: Some("{\"verdict\":\"GAUGE\"}".into()), finish: Some("length".into()), ..ScriptReply::default() },
        ScriptReply { answer: Some("x".into()), truncated: Some("SWARM_PROVIDER_REPLY_TOO_LARGE".into()), ..ScriptReply::default() },
    ]
    .into_iter()
    .zip(&ids)
    .map(|(reply, id)| (format!("{}:0", triple_key(id, Arm::PlainCheap, 0)), reply))
    .collect();
    let mut r = Runner::open(&dir, "run-a", ScriptedPort::from_map(script)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    assert_eq!(r.port().calls().len(), 4, "no second send");
    let terminal = |id: &str| r.settled()[&triple_key(id, Arm::PlainCheap, 0)].terminal.clone();
    assert_eq!(terminal(&ids[0]), Terminal::InfrastructureFailure("HTTP_429".into()));
    assert_eq!(terminal(&ids[1]), Terminal::InfrastructureFailure("HTTP_500".into()));
    assert_eq!(terminal(&ids[2]), Terminal::BudgetExhausted);
    assert_eq!(terminal(&ids[3]), Terminal::InfrastructureFailure("SWARM_PROVIDER_REPLY_TOO_LARGE".into()));
    assert!(r.settled()[&triple_key(&ids[2], Arm::PlainCheap, 0)].cost_microusd > 0, "cost kept");
    assert!(r.settled()[&triple_key(&ids[3], Arm::PlainCheap, 0)].cost_microusd > 0, "reservation kept");
    assert!(grades(&r).iter().all(|(a, _)| a == "HostOnly"), "no model grade row");
    assert_eq!(r.ledger().of_kind(LedgerKind::ReplyBytes).count(), 4);
}

#[test]
fn reply_model_must_match_pin() {
    let dir = frozen("pin", &single_test(37, "T3", TestKind::Clean, 1, &[Arm::PlainCheap], 1));
    let port = ScriptedPort::new(Box::new(|_e: &Envelope| {
        Some(ScriptReply { answer: Some("{\"verdict\":\"GAUGE\"}".into()), model: Some("gpt-test-2026-02-02".into()), ..ScriptReply::default() })
    }));
    let mut r = Runner::open(&dir, "run-a", port).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    let o = r.settled().values().next().expect("outcome");
    assert_eq!(o.terminal, Terminal::ModelIdMismatch);
    let bytes = r.ledger().of_kind(LedgerKind::ReplyBytes).next().expect("bytes");
    let body = hex::decode(bytes.body["body_hex"].as_str().unwrap()).unwrap();
    assert!(String::from_utf8(body).unwrap().contains("gpt-test-2026-02-02"));
    assert!(grades(&r).iter().all(|(a, _)| a == "HostOnly"));
}

#[test]
fn restart_skips_settled_and_reports_open_holds() {
    let dir = frozen("restart", &single_test(38, "T3", TestKind::Clean, 10, &[Arm::PlainCheap], 1));
    let (manifest, sha) = load_manifest(&dir).expect("manifest");
    {
        let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, false)).expect("open");
        r.run_test_bounded("T3", &mut NoHooks, Some(4)).expect("run");
        assert_eq!(r.port().calls().len(), 4);
    }
    let held = &manifest.instances[4];
    let held_triple = triple_key(&held.id, Arm::PlainCheap, 0);
    {
        // A crash after the intent was written and before the reply arrived.
        let mut ledger = BenchLedger::open(&ledger_path(&dir, "run-a"), "run-a", &sha).expect("ledger");
        ledger
            .append(LedgerKind::Intent, json!({"attempt_id": format!("{held_triple}:0"), "triple": held_triple,
                "instance_id": held.id, "test": "T3", "arm": "PlainCheap", "sample": 0, "reserved_microusd": 777}))
            .expect("intent");
    }
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, false)).expect("reopen");
    let hold = r.ledger().of_kind(LedgerKind::AmbiguousHold).next().expect("hold");
    assert_eq!(hold.body["reserved_microusd"], 777);
    assert_eq!(r.settled()[&held_triple].terminal, Terminal::AmbiguousHold);
    r.run_test("T3", &mut NoHooks).expect("rerun");
    assert_eq!(r.port().calls().len(), 5, "4 settled and 1 held are never resent");
    assert!(r.port().calls().iter().all(|c| !c.attempt_id.starts_with(&held.id)));
    assert_eq!(r.settled().len(), 10);
    let reopened = Runner::open(&dir, "run-a", oracle_port(&dir, false)).expect("third open");
    assert_eq!(reopened.ledger().of_kind(LedgerKind::AmbiguousHold).count(), 1, "a hold is reported once");
    assert!(reopened.spent_microusd() >= 777);
}

#[test]
fn key_is_revealed_after_settlement_only() {
    let dir = frozen("order", &single_test(39, "T3", TestKind::Clean, 3, &[Arm::PlainCheap, Arm::WCold], 2));
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, true)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    let mut settled_count: BTreeMap<String, u32> = BTreeMap::new();
    for e in r.ledger().entries() {
        match e.kind {
            LedgerKind::Settled => *settled_count.entry(e.body["instance_id"].as_str().unwrap().into()).or_default() += 1,
            LedgerKind::KeyReveal => assert_eq!(settled_count.get(e.body["id"].as_str().unwrap()), Some(&4)),
            LedgerKind::Grade => assert!(settled_count.contains_key(e.body["instance_id"].as_str().unwrap())),
            _ => {}
        }
    }
    assert_eq!(r.ledger().of_kind(LedgerKind::KeyReveal).count(), 3);
}

#[test]
fn no_prompt_contains_the_key() {
    let dir = frozen("leak", &single_test(40, "T3", TestKind::Clean, 4, &[Arm::PlainCheap, Arm::WCold], 1));
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, true)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    let keys_text = std::fs::read_to_string(dir.join(omega_woland_bench::manifest::KEYS_FILE)).unwrap();
    let salts: Vec<String> = keys_text
        .lines()
        .map(|l| serde_json::from_str::<serde_json::Value>(l).unwrap()["salt"].as_str().unwrap().to_string())
        .collect();
    for c in r.port().calls() {
        for s in &salts {
            assert!(!c.user.contains(s.as_str()) && !c.system.contains(s.as_str()));
        }
        for word in ["\"truth\"", "\"flipped\":true", "\"gauge\":{\""] {
            assert!(!c.user.contains(word), "{word}");
        }
    }
}

#[test]
fn budget_cap_stops_before_any_send() {
    let mut spec = single_test(41, "T3", TestKind::Clean, 2, &[Arm::PlainCheap], 1);
    spec.cap_microusd = 1;
    let dir = frozen("budget", &spec);
    let mut r = Runner::open(&dir, "run-a", oracle_port(&dir, false)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("run");
    assert!(r.port().calls().is_empty());
    assert!(r.settled().values().all(|o| o.terminal == Terminal::BudgetExhausted && o.calls == 0));
    assert_eq!(r.ledger().of_kind(LedgerKind::Intent).count(), 0);
}
