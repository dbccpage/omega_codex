//! T9a reuse falsifiers. AuthorityEffect: None.
mod common;
use common::{frozen, keys, perfect, spec};
use omega_woland_bench::answer::Relation;
use omega_woland_bench::learn::ReuseIndex;
use omega_woland_bench::ledger::LedgerKind;
use omega_woland_bench::manifest::{Arm, Phase1Spec};
use omega_woland_bench::model_port::{Envelope, ScriptReply, ScriptedPort};
use omega_woland_bench::runner::{FinalAnswer, NoHooks, Runner};

fn t3_then_t9a(seed: u64) -> Phase1Spec {
    let mut s = spec(seed, Some(4));
    s.tests.retain(|k, _| k == "T3" || k == "T9a");
    s.order = vec!["T3".into(), "T9a".into()];
    for t in s.tests.values_mut() {
        t.arms = vec![Arm::WCold];
        t.samples = 1;
    }
    s.tests.get_mut("T9a").unwrap().count = 2;
    s
}

fn port(dir: &std::path::Path, misread: bool) -> ScriptedPort {
    let k = keys(dir);
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let id = e.task_id.split(".p").next().unwrap_or(&e.task_id);
        let instance = k.get(id).or_else(|| k.values().find(|i| e.prompt.starts_with(&i.text)))?;
        let mut a = perfect(instance, true);
        if misread {
            for edge in &mut a.carrier.as_mut()?.edges {
                edge.relation = Relation::Same;
            }
        }
        Some(ScriptReply::answer(serde_json::to_string(&a).unwrap()))
    }))
}

#[test]
fn seen_part_costs_zero_calls_and_reuses_the_stored_answer() {
    let dir = frozen("reuse", &t3_then_t9a(61));
    let mut r = Runner::open(&dir, "run-a", port(&dir, false)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("t3");
    let before = r.port().calls().len();
    let s = r.run_test("T9a", &mut NoHooks).expect("t9a");
    assert_eq!(s.triples, 2);
    assert_eq!(r.port().calls().len() - before, 2, "only the fresh part of each composite is sent");
    assert_eq!(r.ledger().of_kind(LedgerKind::ReuseHit).count(), 4);
    assert_eq!(r.ledger().of_kind(LedgerKind::ReuseMiss).count(), 2);
    assert_eq!(r.ledger().of_kind(LedgerKind::PromptNode).count(), 2);
    for hit in r.ledger().of_kind(LedgerKind::ReuseHit) {
        let src = &r.settled()[hit.body["source_triple"].as_str().unwrap()];
        let Some(FinalAnswer::Answer(a)) = &src.final_answer else { panic!() };
        let digest = omega_woland_bench::manifest::sha256_hex(serde_json::to_string(a).unwrap().as_bytes());
        assert_eq!(hit.body["answer_sha256"], digest.as_str());
    }
    let composite = r.settled().values().find(|o| o.host_outcome.as_deref() == Some("COMPOSITE")).unwrap();
    assert_eq!((composite.calls, composite.part_triples.len()), (1, 3));
    let part_grades = r.ledger().of_kind(LedgerKind::Grade).filter(|e| e.body["test"] == "T9a/part" && e.body["arm"] == "WCold").count();
    assert_eq!(part_grades, 2);
}

#[test]
fn one_flipped_sign_misses() {
    let dir = frozen("flip", &t3_then_t9a(62));
    let mut r = Runner::open(&dir, "run-a", port(&dir, false)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("t3");
    let index = ReuseIndex::from_ledger(r.ledger(), r.manifest(), r.settled(), None);
    let text = r.manifest().test_instances("T3").next().unwrap().text.clone();
    assert!(index.lookup(&text).is_some());
    let swapped = if text.contains("sign 0") { text.replacen("sign 0", "sign 1", 1) }
        else if text.contains(" allies") { text.replacen(" allies", " rivals", 1) }
        else if text.contains("same convention") { text.replacen("same convention", "flipped convention", 1) }
        else { text.replacen(" ferromagnetically", " antiferromagnetically", 1) };
    assert_ne!(swapped, text);
    assert!(index.lookup(&swapped).is_none());
}

#[test]
fn only_correct_witnessed_results_enter_index() {
    let dir = frozen("wrongidx", &t3_then_t9a(63));
    let mut r = Runner::open(&dir, "run-a", port(&dir, true)).expect("open");
    r.run_test("T3", &mut NoHooks).expect("t3");
    let wrong = r.ledger().of_kind(LedgerKind::Grade).filter(|e| e.body["arm"] == "WCold" && e.body["grade"] != "CORRECT_WITNESSED").count();
    let index = ReuseIndex::from_ledger(r.ledger(), r.manifest(), r.settled(), None);
    assert_eq!(index.len(), 4 - wrong);
    let before = r.port().calls().len();
    r.run_test("T9a", &mut NoHooks).expect("t9a");
    assert_eq!(r.ledger().of_kind(LedgerKind::ReuseHit).count() + r.ledger().of_kind(LedgerKind::ReuseMiss).count(), 6);
    assert_eq!(r.port().calls().len() - before, r.ledger().of_kind(LedgerKind::ReuseMiss).count());
}

#[test]
fn composite_restart_does_not_resend_parts() {
    let dir = frozen("cmprestart", &t3_then_t9a(64));
    {
        let mut r = Runner::open(&dir, "run-a", port(&dir, false)).expect("open");
        r.run_test("T3", &mut NoHooks).expect("t3");
        r.run_test("T9a", &mut NoHooks).expect("t9a");
    }
    let mut r = Runner::open(&dir, "run-a", port(&dir, false)).expect("reopen");
    r.run_test("T9a", &mut NoHooks).expect("rerun");
    assert!(r.port().calls().is_empty());
    let grades = r.ledger().of_kind(LedgerKind::Grade).filter(|e| e.body["test"] == "T9a/part" && e.body["arm"] == "WCold").count();
    assert_eq!(grades, 2, "grading is idempotent");
}
