//! Raw-count report of one replayed run. Integers only: every ratio is a
//! `[quotient, remainder]` pair. AuthorityEffect: None.
//!
//! The report refuses a ledger that does not replay. Costs settled from the
//! price table are measurements; costs kept at the reservation (no usage in
//! the reply, a transport hold) are upper-bound estimates and are counted
//! apart under `cost_microusd_estimate`.
use crate::ledger::{BenchLedger, LedgerKind};
use crate::manifest::{load_manifest, Arm, Manifest, TestKind};
use crate::replay::replay;
use crate::runner::{ledger_path, RunOutcome, Terminal};
use crate::BenchError;
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const REPORT_SCHEMA: &str = "omega.woland-bench.report.v1";

#[derive(Default)]
struct Row {
    tasks: u64,
    grades: BTreeMap<String, u64>,
    terminals: BTreeMap<String, u64>,
    bluffs: u64,
    refused_justified: u64,
    checked_correct: u64,
    calls: u64,
    input_tokens: u64,
    output_tokens: u64,
    cost_microusd: u64,
    wall_ms: u64,
}

fn qr(n: u64, d: u64) -> Value {
    if d == 0 {
        Value::Null
    } else {
        json!([n / d, n % d])
    }
}

impl Row {
    fn add(&mut self, o: &RunOutcome) {
        self.tasks += 1;
        let t = match &o.terminal {
            Terminal::Answered => "ANSWERED".to_string(),
            Terminal::InfrastructureFailure(c) => format!("INFRASTRUCTURE_FAILURE:{c}"),
            Terminal::BudgetExhausted => "BUDGET_EXHAUSTED".into(),
            Terminal::ModelIdMismatch => "MODEL_ID_MISMATCH".into(),
            Terminal::AmbiguousHold => "AMBIGUOUS_HOLD".into(),
        };
        *self.terminals.entry(t).or_default() += 1;
        self.calls += u64::from(o.calls);
        self.input_tokens += o.input_tokens;
        self.output_tokens += o.output_tokens;
        self.cost_microusd += o.cost_microusd;
        self.wall_ms += o.wall_ms;
    }

    fn grade(&mut self, g: &str, bluff: bool) {
        *self.grades.entry(g.to_string()).or_default() += 1;
        self.bluffs += u64::from(bluff);
        self.refused_justified += u64::from(g == "REFUSED_JUSTIFIED");
        self.checked_correct += u64::from(g == "CORRECT_WITNESSED");
    }

    fn value(&self) -> Value {
        let c = self.checked_correct;
        json!({
            "tasks": self.tasks, "grades": self.grades, "terminals": self.terminals,
            "bluffs": self.bluffs, "refused_justified": self.refused_justified, "checked_correct": c,
            "calls": self.calls, "input_tokens": self.input_tokens, "output_tokens": self.output_tokens,
            "cost_microusd": self.cost_microusd, "wall_ms_measured": self.wall_ms,
            "per_checked_correct": {
                "calls": qr(self.calls, c),
                "tokens": qr(self.input_tokens + self.output_tokens, c),
                "cost_microusd": qr(self.cost_microusd, c),
                "wall_ms": qr(self.wall_ms, c),
            },
        })
    }
}

fn row_key(m: &Manifest, o: &RunOutcome) -> String {
    let i = m.instance(&o.instance_id);
    let size = i.map_or(0, |i| i.size);
    let disguise = i.map_or_else(|| "UNKNOWN".to_string(), |i| format!("{:?}", i.disguise));
    format!("{}|{}|{}|{}", o.test, o.arm.as_str(), size, disguise)
}

/// The big-P curve of one accumulating test (design 0b): per family member, in
/// manifest order, the maps paid (operands admitted from that member) and the
/// W-warm cost per checked-correct answer. `acre` when the first half paid new
/// maps and the second half paid none; `grain` when maps are still being paid
/// in the second half; `no_maps` when nothing was admitted.
fn big_p(m: &Manifest, test: &str, ledger: &BenchLedger, settled: &BTreeMap<String, RunOutcome>) -> Value {
    // One map per admission record, credited to the member its candidate was
    // mined from (the latest candidate before it with that operand id).
    let mut admitted_from: Vec<String> = Vec::new();
    for a in ledger.of_kind(LedgerKind::Admission).filter(|a| a.body["admitted"] == true) {
        let op = a.body["operand"]["id"].as_str().unwrap_or_default();
        let source = ledger
            .of_kind(LedgerKind::Candidate)
            .filter(|c| c.sequence < a.sequence && c.body["item"]["operand"]["id"] == op)
            .last()
            .and_then(|c| c.body["item"]["source_instance"].as_str())
            .unwrap_or_default();
        admitted_from.push(source.to_string());
    }
    let grades: BTreeMap<&str, &str> = ledger
        .of_kind(LedgerKind::Grade)
        .filter_map(|g| Some((g.body["triple"].as_str()?, g.body["grade"].as_str()?)))
        .collect();
    let members: Vec<_> = m.test_instances(test).collect();
    let mut curve = Vec::new();
    let mut cumulative = 0u64;
    let (mut first, mut second) = (0u64, 0u64);
    for (k, inst) in members.iter().enumerate() {
        let new_maps = admitted_from.iter().filter(|s| *s == &inst.id).count() as u64;
        cumulative += new_maps;
        if 2 * k < members.len() {
            first += new_maps;
        } else {
            second += new_maps;
        }
        let warm: Vec<&RunOutcome> = settled
            .values()
            .filter(|o| o.instance_id == inst.id && o.arm == crate::manifest::Arm::WWarm)
            .collect();
        let cost: u64 = warm.iter().map(|o| o.cost_microusd).sum();
        let correct = warm.iter().filter(|o| grades.get(o.triple.as_str()) == Some(&"CORRECT_WITNESSED")).count() as u64;
        curve.push(json!({
            "member": k, "instance_id": inst.id, "new_maps": new_maps, "maps_held": cumulative,
            "w_warm_cost_microusd": cost, "w_warm_checked_correct": correct,
            "w_warm_cost_per_checked_correct": qr(cost, correct),
        }));
    }
    // The curve is labelled only when every member's W-warm triples were graded.
    let complete = members.iter().all(|inst| {
        let warm: Vec<&RunOutcome> = settled.values().filter(|o| o.instance_id == inst.id && o.arm == crate::manifest::Arm::WWarm).collect();
        !warm.is_empty() && warm.iter().all(|o| grades.contains_key(o.triple.as_str()))
    });
    let label = match (complete, first + second, second) {
        (false, _, _) => "incomplete",
        (_, 0, _) => "no_maps",
        (_, _, 0) => "acre",
        _ => "grain",
    };
    json!({"test": test, "label": label, "new_maps_first_half": first, "new_maps_second_half": second, "curve": curve})
}

/// Report one run. Replays it first; a run that does not replay is refused.
pub fn report(dir: &Path, run_id: &str) -> Result<Value, BenchError> {
    let replayed = replay(dir, run_id)?;
    let (manifest, sha) = load_manifest(dir)?;
    let ledger = BenchLedger::open(&ledger_path(dir, run_id), run_id, &sha)?;
    let mut settled: BTreeMap<String, RunOutcome> = BTreeMap::new();
    for e in ledger.of_kind(LedgerKind::Settled) {
        let o: RunOutcome = serde_json::from_value(e.body.clone()).map_err(|err| BenchError::new("REPORT_INVALID", err.to_string()))?;
        settled.insert(o.triple.clone(), o);
    }
    let mut rows: BTreeMap<String, Row> = BTreeMap::new();
    for o in settled.values() {
        rows.entry(row_key(&manifest, o)).or_default().add(o);
    }
    for g in ledger.of_kind(LedgerKind::Grade) {
        let triple = g.body["triple"].as_str().unwrap_or_default();
        let key = match settled.get(triple) {
            Some(o) => row_key(&manifest, o),
            None => {
                let i = manifest.instance(g.body["instance_id"].as_str().unwrap_or_default());
                let size = i.map_or(0, |i| i.size);
                let disguise = i.map_or_else(|| "UNKNOWN".to_string(), |i| format!("{:?}", i.disguise));
                format!("{}|HostOnly|{size}|{disguise}", g.body["test"].as_str().unwrap_or_default())
            }
        };
        let row = rows.entry(key).or_default();
        if g.body["arm"] == "HostOnly" {
            row.tasks += 1;
        }
        row.grade(g.body["grade"].as_str().unwrap_or_default(), g.body["is_bluff"] == true);
    }
    // A composite has no key of its own: it is checked-correct when every one
    // of its parts (fresh or reused) carries a checked-correct grade.
    let part_grades: BTreeMap<String, String> = ledger
        .of_kind(LedgerKind::Grade)
        .filter_map(|g| Some((g.body["triple"].as_str()?.to_string(), g.body["grade"].as_str()?.to_string())))
        .collect();
    for o in settled.values().filter(|o| o.host_outcome.as_deref() == Some("COMPOSITE")) {
        let all = !o.part_triples.is_empty()
            && o.part_triples.iter().all(|t| part_grades.get(t).map(String::as_str) == Some("CORRECT_WITNESSED"));
        let row = rows.entry(row_key(&manifest, o)).or_default();
        let g = if all { "ALL_PARTS_CORRECT_WITNESSED" } else { "SOME_PART_NOT_CORRECT_WITNESSED" };
        *row.grades.entry(g.to_string()).or_default() += 1;
        row.checked_correct += u64::from(all);
    }
    let mut table = Map::new();
    for (k, r) in &rows {
        table.insert(k.clone(), r.value());
    }
    let mut cost_source: BTreeMap<String, u64> = BTreeMap::new();
    let (mut measured, mut estimate) = (0u64, 0u64);
    for c in ledger.of_kind(LedgerKind::SettledCall) {
        let src = c.body["cost_source"].as_str().unwrap_or_default().to_string();
        let cost = c.body["cost_microusd"].as_u64().unwrap_or(0);
        if src.ends_with("reservation_kept") {
            estimate += cost;
        } else {
            measured += cost;
        }
        *cost_source.entry(src).or_default() += 1;
    }
    for h in ledger.of_kind(LedgerKind::AmbiguousHold) {
        *cost_source.entry("hold_reservation_kept".into()).or_default() += 1;
        estimate += h.body["reserved_microusd"].as_u64().unwrap_or(0);
    }
    // An intent the runner has not yet reopened (no settlement, no hold) is
    // counted at its reservation, so a crash never shrinks the spend.
    let closed: std::collections::BTreeSet<&str> = ledger
        .of_kind(LedgerKind::SettledCall)
        .chain(ledger.of_kind(LedgerKind::AmbiguousHold))
        .filter_map(|e| e.body["attempt_id"].as_str())
        .collect();
    for i in ledger.of_kind(LedgerKind::Intent).filter(|i| !closed.contains(i.body["attempt_id"].as_str().unwrap_or_default())) {
        *cost_source.entry("open_intent_reservation".into()).or_default() += 1;
        estimate += i.body["reserved_microusd"].as_u64().unwrap_or(0);
    }
    let mut curves = Vec::new();
    let mut control = Map::new();
    let mut transfer = Map::new();
    for (name, t) in &manifest.spec.tests {
        if t.accumulate {
            curves.push(big_p(&manifest, name, &ledger, &settled));
        }
        if t.kind != TestKind::Control {
            if let Some(src) = &t.frozen_from {
                transfer.insert(name.clone(), frozen_use(&manifest, name, src, t.transport.as_deref(), &ledger, &settled));
            }
        }
        if t.kind == TestKind::Control {
            let warm: Vec<&RunOutcome> = settled.values().filter(|o| &o.test == name && o.arm.is_woland()).collect();
            control.insert(
                name.clone(),
                json!({
                    "w_triples": warm.len() as u64,
                    "triples_with_z2_operands": warm.iter().filter(|o| !o.operand_ids.is_empty()).count() as u64,
                    "z2_operand_selections": warm.iter().map(|o| o.operand_ids.len() as u64).sum::<u64>(),
                }),
            );
        }
    }
    let reuse = json!({
        "hits": ledger.of_kind(LedgerKind::ReuseHit).count() as u64,
        "misses": ledger.of_kind(LedgerKind::ReuseMiss).count() as u64,
    });
    let dry_run = ledger.of_kind(LedgerKind::DryRun).next().is_some();
    Ok(json!({
        "schema": REPORT_SCHEMA,
        "run_id": run_id,
        "manifest_sha256": sha,
        "head_sha256": replayed.head_sha256,
        "replay": replayed,
        "dry_run": dry_run,
        "model": manifest.spec.model.model_id,
        "cap_microusd": manifest.spec.cap_microusd,
        "cost_microusd_measured": measured,
        "cost_microusd_estimate": estimate,
        "cost_source_calls": cost_source,
        "within_cap": measured + estimate <= manifest.spec.cap_microusd,
        "rows": table,
        "big_p": curves,
        "control_operand_selection": control,
        "transfer_operand_use": transfer,
        "reuse": reuse,
        "admissions": ledger.of_kind(LedgerKind::Admission).filter(|a| a.body["admitted"] == true).count() as u64,
        "authority_effect": "None",
    }))
}

/// True when every number in `v` is an integer (no decimal point, no exponent).
pub fn integers_only(v: &Value) -> bool {
    match v {
        Value::Number(n) => n.to_string().bytes().all(|b| b.is_ascii_digit() || b == b'-'),
        Value::Array(a) => a.iter().all(integers_only),
        Value::Object(o) => o.values().all(integers_only),
        _ => true,
    }
}

/// Operand use on a frozen-formulary transfer test (T6): how many operands the
/// source test admitted, how many W-warm triples carried one, how many of
/// those were host-transported, and a label. `no_applicable_map` means no
/// learned operand reached any task, so no score difference there can be read
/// as transfer.
fn frozen_use(
    manifest: &Manifest,
    test: &str,
    source: &str,
    transport: Option<&str>,
    ledger: &BenchLedger,
    settled: &BTreeMap<String, RunOutcome>,
) -> Value {
    let admitted: BTreeSet<String> = ledger
        .of_kind(LedgerKind::Admission)
        .filter(|a| a.body["admitted"] == true)
        .filter_map(|a| {
            let id = a.body["operand"]["id"].as_str()?;
            let from = ledger
                .of_kind(LedgerKind::Candidate)
                .find(|c| c.body["item"]["operand"]["id"] == id)?
                .body["item"]["source_instance"]
                .as_str()?
                .to_string();
            (manifest.instance(&from)?.test == source).then(|| id.to_string())
        })
        .collect();
    let warm: Vec<&RunOutcome> = settled.values().filter(|o| o.test == test && o.arm == Arm::WWarm).collect();
    let selections: u64 = warm.iter().map(|o| o.operand_ids.len() as u64).sum();
    let transported: u64 = warm.iter().flat_map(|o| o.operand_ids.iter()).filter(|id| !admitted.contains(*id)).count() as u64;
    let label = if admitted.is_empty() {
        "no_maps"
    } else if selections == 0 {
        "no_applicable_map"
    } else {
        "operands_applied"
    };
    json!({
        "source_test": source,
        "transport": transport.unwrap_or("none"),
        "admitted_in_source": admitted.len() as u64,
        "w_warm_triples": warm.len() as u64,
        "triples_with_operands": warm.iter().filter(|o| !o.operand_ids.is_empty()).count() as u64,
        "operand_selections": selections,
        "transported_selections": transported,
        "label": label,
    })
}
