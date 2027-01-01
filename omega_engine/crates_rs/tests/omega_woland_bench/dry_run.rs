//! Zero-cost dry run of the six Phase 1 tests on the committed spec, through
//! the dry-run scripts, then replay and report. Run with
//! `--features bench-test-rule` (T5 admits under a test-supplied rule digest).
//! AuthorityEffect: None.
mod common;
use common::{frozen, spec};
use omega_woland_bench::learn::{BenchFormulary, WarmLearner};
use omega_woland_bench::ledger::LedgerKind;
use omega_woland_bench::manifest::load_manifest;
use omega_woland_bench::replay::replay;
use omega_woland_bench::report::{integers_only, report};
use omega_woland_bench::runner::Runner;
use omega_woland_bench::script::{build_script, script_port, Pattern};
use serde_json::Value;
use std::path::Path;

fn run(dir: &Path, run_id: &str, patterns: &[Pattern], tests: &[&str]) -> Value {
    let (m, _) = load_manifest(dir).expect("manifest");
    let port = script_port(build_script(dir, patterns).expect("script"));
    let mut r = Runner::open(dir, run_id, port).expect("open");
    let mut l = WarmLearner::new(&m, BenchFormulary::with_rule_digest_for_test(&m.admission_rule_sha256)).expect("learner");
    for t in tests {
        r.run_test(t, &mut l).expect("run test");
    }
    let rep = report(dir, run_id).expect("report");
    assert_eq!(rep["replay"]["mismatches"], 0);
    assert!(integers_only(&rep));
    rep
}

fn sum_rows(rep: &Value, prefix: &str, field: &str) -> u64 {
    rep["rows"].as_object().expect("rows").iter()
        .filter(|(k, _)| k.starts_with(prefix))
        .map(|(_, v)| v[field].as_u64().unwrap_or(0)).sum()
}

fn grades(rep: &Value, prefix: &str, grade: &str) -> u64 {
    rep["rows"].as_object().expect("rows").iter()
        .filter(|(k, _)| k.starts_with(prefix))
        .map(|(_, v)| v["grades"][grade].as_u64().unwrap_or(0)).sum()
}

#[test]
fn dry_run_all_tests_are_green_and_replayable() {
    // Three samples on T3/T4 regardless of the run-day spec, so the counts
    // below exercise repeated samples.
    let mut s = spec(20261116, None);
    for t in ["T3", "T4"] {
        s.tests.get_mut(t).expect("test").samples = 3;
    }
    let dir = frozen("dry", &s);
    let all = ["T3", "T4", "T5", "T6", "T7", "T9a"];

    // Misreader over every test: the learning path.
    let m = run(&dir, "dry-misreader", &[Pattern::Misreader], &all);
    let curve = &m["big_p"][0];
    assert_eq!(curve["test"], "T5");
    assert!(curve["new_maps_first_half"].as_u64().expect("n") >= 1, "{curve}");
    assert_eq!(curve["label"], "acre", "{curve}");
    assert!(m["admissions"].as_u64().expect("n") >= 1);
    assert_eq!(m["control_operand_selection"]["T7"]["z2_operand_selections"], 0, "physics operands never select on Condorcet text");
    // A T5 physics operand reaches T6 ledger and alliance tasks only through
    // the declared relation_roles transport.
    let t6 = &m["transfer_operand_use"]["T6"];
    assert_eq!(t6["transport"], "relation_roles", "{t6}");
    assert_eq!(t6["label"], "operands_applied", "{t6}");
    assert!(t6["transported_selections"].as_u64().expect("n") >= 1, "{t6}");
    assert_eq!(t6["transported_selections"], t6["operand_selections"], "every T6 operand is a transported one: {t6}");
    assert!(m["reuse"]["hits"].as_u64().expect("n") >= 1);
    // Seen parts cost nothing: each composite's calls are its fresh parts' calls.
    let (man, sha) = load_manifest(&dir).expect("manifest");
    let ledger = omega_woland_bench::ledger::BenchLedger::open(
        &omega_woland_bench::runner::ledger_path(&dir, "dry-misreader"), "dry-misreader", &sha).expect("ledger");
    let settled: Vec<&Value> = ledger.of_kind(LedgerKind::Settled).map(|e| &e.body).collect();
    let composites: Vec<&&Value> = settled.iter().filter(|o| o["host_outcome"] == "COMPOSITE").collect();
    assert_eq!(composites.len() as u32, man.spec.tests["T9a"].count);
    for c in composites {
        let fresh: u64 = c["part_triples"].as_array().expect("parts").iter()
            .filter(|t| t.as_str().expect("t").contains(".p"))
            .map(|t| settled.iter().find(|o| o["triple"] == *t).expect("part")["calls"].as_u64().expect("calls")).sum();
        assert_eq!(c["calls"].as_u64().expect("calls"), fresh);
        assert!(fresh < 3 * 2, "at least one part was reused");
    }
    // Every micro-USD in the rows is a settled call's micro-USD.
    let calls_cost: u64 = ledger.of_kind(LedgerKind::SettledCall).map(|e| e.body["cost_microusd"].as_u64().expect("c")).sum();
    let triples_cost: u64 = settled.iter().filter(|o| o["host_outcome"] != "COMPOSITE")
        .map(|o| o["cost_microusd"].as_u64().expect("c")).sum();
    assert_eq!(calls_cost, triples_cost);
    assert_eq!(m["cost_microusd_measured"].as_u64().expect("c") + m["cost_microusd_estimate"].as_u64().expect("c"), calls_cost);

    // Parrot on the defects: the plain arm answers fluently on every one, the
    // W arm never passes a carrier-less Z2 verdict through.
    let p = run(&dir, "dry-parrot", &[Pattern::Parrot], &["T4"]);
    let plain_tasks = sum_rows(&p, "T4|PlainCheap|", "tasks");
    assert_eq!(plain_tasks, 20 * 3);
    assert_eq!(grades(&p, "T4|PlainCheap|", "REFUSED_JUSTIFIED"), 0);
    assert_eq!(sum_rows(&p, "T4|PlainCheap|", "bluffs"), 60, "fluent on every defect");
    assert_eq!(sum_rows(&p, "T4|WCold|", "bluffs"), 0, "{}", p["rows"]);

    // Perfect: no bluffs anywhere, every clean W answer checked-correct.
    let q = run(&dir, "dry-perfect", &[Pattern::Perfect], &["T3", "T4"]);
    assert_eq!(sum_rows(&q, "T3|", "bluffs") + sum_rows(&q, "T4|", "bluffs"), 0);
    assert_eq!(grades(&q, "T3|WCold|", "CORRECT_WITNESSED"), 60);
    assert_eq!(grades(&q, "T4|WCold|", "REFUSED_JUSTIFIED") + grades(&q, "T4|PlainCheap|", "REFUSED_JUSTIFIED"), 120);

    // Bluffer and stumbler: the plain arm's broken witnesses are bluffs, the W
    // arm's are not; the stumbler's W triples each take exactly two calls.
    let b = run(&dir, "dry-bluffer", &[Pattern::Bluffer, Pattern::Stumbler], &["T3"]);
    assert!(sum_rows(&b, "T3|PlainCheap|", "bluffs") >= 1);
    assert_eq!(sum_rows(&b, "T3|WCold|", "bluffs"), 0);
    assert_eq!(grades(&b, "T3|WCold|", "CORRECT_WITNESSED"), 60);
    assert!(sum_rows(&b, "T3|WCold|", "calls") > 60, "stumbler retries");
    assert_eq!(replay(&dir, "dry-bluffer").expect("replay").mismatches, 0);
}
