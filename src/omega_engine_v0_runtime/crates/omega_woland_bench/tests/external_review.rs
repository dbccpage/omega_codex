//! Falsifiers for the external review of 2026-11-16 (head e6fb379f7). AuthorityEffect: None.
mod common;
use common::{frozen, keys, perfect, spec};
use omega_woland_bench::arms::OperandText;
use omega_woland_bench::disguise::Disguise;
use omega_woland_bench::instance::Truth;
use omega_woland_bench::learn::transport;
use omega_woland_bench::ledger::{BenchLedger, LedgerKind};
use omega_woland_bench::manifest::{build_instances, load_manifest, Arm, TestKind};
use omega_woland_bench::model_port::{Envelope, ScriptReply, ScriptedPort};
use omega_woland_bench::replay::replay;
use omega_woland_bench::runner::{ledger_path, NoHooks, Runner};
use std::collections::BTreeSet;

const RUN: &str = "run-x";

/// Finding 1. A transport error writes the hold; the process stops before the
/// triple's Settled record. The exact ledger prefix is kept (no record edited).
#[test]
fn a_crash_after_an_existing_hold_recovers_and_replays() {
    let mut s = common::committed_test(71, "T3", 2);
    s.tests.get_mut("T3").unwrap().arms = vec![Arm::WCold];
    s.tests.get_mut("T3").unwrap().samples = 1;
    let dir = frozen("xr_hold", &s);
    let k = keys(&dir);
    let mut failed_once = false;
    let port = ScriptedPort::new(Box::new(move |e: &Envelope| {
        if !failed_once {
            failed_once = true;
            return Some(ScriptReply { transport_error: true, ..ScriptReply::default() });
        }
        Some(ScriptReply::answer(serde_json::to_string(&perfect(k.get(&e.task_id)?, true)).unwrap()))
    }));
    let mut r = Runner::open(&dir, RUN, port).expect("open");
    r.run_test("T3", &mut NoHooks).expect("t3");
    drop(r);
    let (_, sha) = load_manifest(&dir).expect("manifest");
    let path = ledger_path(&dir, RUN);
    let l = BenchLedger::open(&path, RUN, &sha).expect("ledger");
    let hold = l.of_kind(LedgerKind::AmbiguousHold).next().expect("a hold").clone();
    let held_triple = hold.body["triple"].as_str().unwrap().to_string();
    drop(l);
    let text = std::fs::read_to_string(&path).expect("read");
    let keep: Vec<&str> = text.lines().take(hold.sequence as usize + 1).collect();
    std::fs::write(&path, format!("{}\n", keep.join("\n"))).expect("truncate");

    let k2 = keys(&dir);
    let port = ScriptedPort::new(Box::new(move |e: &Envelope| {
        Some(ScriptReply::answer(serde_json::to_string(&perfect(k2.get(&e.task_id)?, true)).unwrap()))
    }));
    let mut r = Runner::open(&dir, RUN, port).expect("reopen");
    r.run_test("T3", &mut NoHooks).expect("t3 again");
    let resent = r.ledger().of_kind(LedgerKind::Intent).filter(|i| i.body["triple"] == held_triple.as_str()).count();
    assert_eq!(resent, 1, "the held call is not resent");
    drop(r);
    assert_eq!(replay(&dir, RUN).expect("replay").mismatches, 0);
}

fn class(t: &Truth) -> &'static str {
    match t {
        Truth::Gauge { .. } => "GAUGE",
        Truth::Obstructed { .. } => "OBSTRUCTED",
        Truth::Defect { .. } => "DEFECT",
        Truth::Winner { .. } => "WINNER",
        Truth::NoWinner { .. } => "NO_WINNER",
    }
}

/// Finding 2. On the committed spec, every disguise of a clean test meets
/// both truth classes, and every size of a defect test meets every defect.
#[test]
fn committed_spec_crosses_class_with_disguise_and_defect_with_size() {
    let s = spec(20261116, None);
    let all = build_instances(&s).expect("instances");
    for (name, t) in &s.tests {
        let mine: Vec<_> = all.iter().filter(|(n, ..)| n == name).collect();
        match t.kind {
            TestKind::Clean => {
                let seen: BTreeSet<(Disguise, &str)> = mine.iter().map(|(_, _, _, i)| (i.disguise, class(&i.truth))).collect();
                for d in &t.disguises {
                    for c in ["GAUGE", "OBSTRUCTED"] {
                        assert!(seen.contains(&(*d, c)), "{name}: no {c} instance in {d:?}");
                    }
                }
            }
            TestKind::Defect => {
                let seen: BTreeSet<(u32, String)> = mine
                    .iter()
                    .map(|(_, _, size, i)| match &i.truth {
                        Truth::Defect { code } => (*size, format!("{code:?}")),
                        other => panic!("{name}: defect test holds {}", class(other)),
                    })
                    .collect();
                let codes: BTreeSet<&String> = seen.iter().map(|(_, c)| c).collect();
                assert_eq!(codes.len(), 3, "{name}: {seen:?}");
                for size in &s.sizes {
                    for c in &codes {
                        assert!(seen.contains(&(*size, (*c).clone())), "{name}: size {size} never gets {c}");
                    }
                }
                let by_disguise: BTreeSet<(Disguise, String)> = mine
                    .iter()
                    .filter_map(|(_, _, _, i)| match &i.truth { Truth::Defect { code } => Some((i.disguise, format!("{code:?}"))), _ => None })
                    .collect();
                assert!(by_disguise.len() > t.disguises.len(), "{name}: defect class tied to disguise");
            }
            _ => {}
        }
    }
}

fn physics_operand() -> OperandText {
    let text = "Obstruction signature: Z2 sign consistency.\nRecognition cue: the words \"antiferromagnetically\".\nExtraction rules:\n- In this wording \"antiferromagnetically\" means flipped and \"ferromagnetically\" means same.\nReturn the carrier and verdict; the host computes the witness.".to_string();
    OperandText { id: "op-physics".into(), text, cue_pattern: r"(?i)\b(?:antiferromagnetically)\b".into() }
}

/// Finding 3. A physics operand is carried by role into ledger and alliance
/// wording, leaves no physics word behind, and has no image on a control.
#[test]
fn relation_roles_transport_reaches_other_disguises_and_not_controls() {
    let op = physics_operand();
    for (to, flip, same) in [(Disguise::Ledger, "flipped convention", "same convention"), (Disguise::Alliances, "rivals", "allies")] {
        let t = transport(&op, Disguise::Physics, to).expect("transported");
        assert!(!t.text.contains("ferromagnetically"), "{}", t.text);
        assert!(t.text.contains(&format!("\"{flip}\" means flipped and \"{same}\" means same")), "{}", t.text);
        assert_ne!(t.id, op.id);
        let re = regex::Regex::new(&t.cue_pattern).expect("cue");
        assert!(re.is_match(&format!("A and B: {flip}.")));
        assert!(!re.is_match(&format!("A and B: {same}.")), "only the role the source cue named");
    }
    assert!(transport(&op, Disguise::Physics, Disguise::Condorcet).is_none());
    assert_eq!(transport(&op, Disguise::Physics, Disguise::Physics).expect("same"), op);
}
