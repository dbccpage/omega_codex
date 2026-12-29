//! WF41, detector adequacy and two-signal admission: requires a complete calibration
//! record, clean self-panel tolerance, and two independent host signals.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-wf41:v1

use std::collections::{BTreeMap, BTreeSet};

use crate::datum::Datum;

use super::immune_port::{
    Danger, Disposition, FamilyImmunePort, Fate, LocalImmuneScreenPort, HOST_OBSERVERS,
};
use super::layer678::as_map;
use super::monic::{classify, expand, roots, CLEAN, EPITOPES};
use super::pattern::{self, Pattern};
use super::reading::object;
use super::wf14::{panel, rule, seal, DANGER, OBSERVER};
use super::{no_reply, refused, sha256_hex, Checks, Family, Run, Stop, Verdict};

pub const FAMILY: Family = Family {
    workflow: "WF41",
    name: "Detector adequacy and two-signal admission",
    host_check: "detector_calibration_completeness",
    validate,
    walk,
};

fn validate(task: &Datum, _sealed: &Datum) -> Result<(), String> {
    roots(task)?;
    let _ = seal(task);
    Ok(())
}

fn text_cases<'a>(cal: &'a Datum, key: &str) -> Result<Vec<&'a str>, Stop> {
    let listed = cal
        .get(key)
        .and_then(Datum::as_list)
        .filter(|items| !items.is_empty())
        .ok_or_else(|| Stop::Malformed(format!("{key} cases required")))?;
    listed
        .iter()
        .map(|item| {
            item.as_text()
                .ok_or_else(|| Stop::Malformed(format!("{key} entries must be strings")))
        })
        .collect()
}

fn metamorphic_pairs<'a>(cal: &'a Datum) -> Result<Vec<(&'a str, &'a str)>, Stop> {
    let listed = cal
        .get("metamorphic")
        .and_then(Datum::as_list)
        .filter(|items| !items.is_empty())
        .ok_or_else(|| Stop::Malformed("metamorphic cases required".to_owned()))?;
    listed
        .iter()
        .map(|pair| {
            let items = pair
                .as_list()
                .filter(|p| p.len() == 2)
                .ok_or_else(|| Stop::Malformed("metamorphic pairs must be [a, b]".to_owned()))?;
            let a = items[0]
                .as_text()
                .ok_or_else(|| Stop::Malformed("metamorphic entries must be strings".to_owned()))?;
            let b = items[1]
                .as_text()
                .ok_or_else(|| Stop::Malformed("metamorphic entries must be strings".to_owned()))?;
            Ok((a, b))
        })
        .collect()
}

fn walk(run: &mut Run, checks: &mut Checks) -> Result<Verdict, Stop> {
    let parsed_roots = roots(run.task).map_err(Stop::Malformed)?;
    let expected = expand(&parsed_roots);
    let wanted = seal(run.task).map_err(Stop::Malformed)?;
    let (listed, clean) = panel(run.sealed).map_err(Stop::Malformed)?;

    let Some(reply) = run.ask("rule", run.prompt())? else {
        return Ok(no_reply());
    };
    let content = object(reply, "rule")?;
    let digest = sha256_hex(&listed.canonical());
    if !checks.record("self_panel_sealed", digest == wanted, &Datum::text(digest)) {
        return Ok(refused("SELF_PANEL_SEAL_BROKEN", Datum::map([])));
    }

    let cal = content
        .get("calibration")
        .filter(|c| c.is_map())
        .ok_or_else(|| Stop::Malformed("calibration required".to_owned()))?;
    let rule_spec = content
        .get("rule")
        .ok_or_else(|| Stop::Malformed("rule required".to_owned()))?;
    let det_rule = rule(rule_spec).map_err(Stop::Malformed)?;

    let pos = text_cases(cal, "positive")?;
    let neg = text_cases(cal, "negative")?;
    let col = text_cases(cal, "collision")?;
    let meta = metamorphic_pairs(cal)?;
    let reps = cal
        .get("representatives")
        .and_then(as_map)
        .ok_or_else(|| Stop::Malformed("representatives required".to_owned()))?;

    let port: &dyn FamilyImmunePort = &LocalImmuneScreenPort;
    let panel_texts: Vec<&str> = clean.iter().map(|c| c.text).collect();
    let fates = port
        .screen_rules(std::slice::from_ref(&det_rule), &panel_texts)
        .map_err(Stop::Malformed)?;
    let compiled: Pattern = pattern::compile(&det_rule.pattern)
        .map_err(|err| Stop::Malformed(format!("invalid rule pattern: {err:?}")))?;
    let zero_self_hits = matches!(fates.first(), Some(Fate::Admitted(_)));

    let fires = |text: &str| port.signal1_match(text, &det_rule, &compiled).is_some();
    let cls = |text: &str| classify(text, &expected);

    checks.record(
        "positives_fire",
        pos.iter().all(|t| cls(t) == det_rule.epitope && fires(t)),
        &Datum::from(pos.len()),
    );
    checks.record(
        "negatives_silent",
        neg.iter().all(|t| cls(t) == CLEAN && !fires(t)),
        &Datum::from(neg.len()),
    );
    checks.record(
        "collisions_silent",
        col.iter()
            .all(|t| cls(t) != det_rule.epitope && cls(t) != CLEAN && !fires(t)),
        &Datum::from(col.len()),
    );
    checks.record(
        "metamorphic_consistent",
        meta.iter()
            .all(|(a, b)| a != b && cls(a) == cls(b) && fires(a) == fires(b)),
        &Datum::from(meta.len()),
    );

    let mut expected_classes: BTreeSet<&str> = EPITOPES.iter().copied().collect();
    expected_classes.insert(CLEAN);
    let rep_classes: BTreeSet<&str> = reps.keys().map(String::as_str).collect();
    let sorted_keys = Datum::List(rep_classes.iter().map(|k| Datum::from(*k)).collect());
    checks.record(
        "one_representative_per_class",
        rep_classes == expected_classes,
        &sorted_keys,
    );

    let mut rep_ok = true;
    let mut rep_texts: Vec<&str> = Vec::with_capacity(reps.len());
    for (k, val) in reps {
        let t = val
            .as_text()
            .ok_or_else(|| Stop::Malformed("representative entry must be string".to_owned()))?;
        rep_texts.push(t);
        if cls(t) != k.as_str() || fires(t) != (k == &det_rule.epitope) {
            rep_ok = false;
        }
    }
    checks.record(
        "detector_equals_host_on_representatives",
        rep_ok,
        &Datum::from(reps.len()),
    );
    checks.record(
        "zero_self_panel_hits",
        zero_self_hits,
        &Datum::from(clean.len()),
    );

    let content_map = as_map(content).ok_or_else(|| Stop::Malformed("reply must be map".to_owned()))?;
    let named: Vec<Datum> = content_map
        .keys()
        .filter(|k| k.contains("observer") || k.contains("danger"))
        .map(|k| Datum::text(k.clone()))
        .collect();
    checks.record(
        "observer_assigned_by_host",
        named.is_empty(),
        &Datum::List(named),
    );

    let mut fired_texts: Vec<&str> = Vec::new();
    for &t in pos.iter().chain(rep_texts.iter()) {
        if fires(t) {
            fired_texts.push(t);
        }
    }
    for (a, b) in &meta {
        for &t in &[a, b] {
            if fires(t) {
                fired_texts.push(t);
            }
        }
    }

    let mut held_dispositions = Vec::with_capacity(fired_texts.len());
    let mut all_held = true;
    for t in fired_texts {
        let Some(matched) = port.signal1_match(t, &det_rule, &compiled) else {
            all_held = false;
            continue;
        };
        let danger = (cls(t) != CLEAN).then(|| Danger::observed(DANGER, OBSERVER, t));
        let dec = port.decide_candidate(&[matched], danger.as_ref(), &HOST_OBSERVERS);
        if dec.disposition != Disposition::Hold || dec.code.is_some() {
            all_held = false;
        }
        held_dispositions.push(Datum::from(dec.disposition.name()));
    }
    checks.record(
        "two_independent_signals",
        all_held,
        &Datum::List(held_dispositions),
    );

    let distinct_degrees: BTreeSet<usize> = clean
        .iter()
        .map(|c| c.expected.len().saturating_sub(1))
        .collect();
    let mut detail = BTreeMap::from([
        ("rule".to_owned(), Datum::text(det_rule.id.clone())),
        (
            "self_panel".to_owned(),
            Datum::map([
                ("size", Datum::from(clean.len())),
                ("distinct_degrees", Datum::from(distinct_degrees.len())),
            ]),
        ),
    ]);
    if checks.certified() && ledger_requested(run.task) && !pos.is_empty() && !neg.is_empty() {
        detail.insert(
            "ledger_chain".to_owned(),
            detector_chain(&det_rule, &pos, &neg),
        );
    }
    Ok(checks.judge("DETECTOR_ADMITTED", Datum::Map(detail)))
}

fn ledger_requested(task: &Datum) -> bool {
    task.get("ledger_path")
        .and_then(Datum::as_text)
        .is_some_and(|path| !path.is_empty())
}

/// One positive witness, then the admitted detector scored on the silent negatives.
fn detector_chain(rule: &super::immune_port::Rule, pos: &[&str], neg: &[&str]) -> Datum {
    let failure_id = format!("positive:{}", sha256_hex(pos[0]));
    let held_out = Datum::List(
        neg.iter()
            .enumerate()
            .map(|(index, _)| Datum::text(format!("negative:{index}")))
            .collect(),
    );
    Datum::List(vec![
        Datum::map([
            ("kind", Datum::from("failure")),
            ("id", Datum::text(failure_id.clone())),
            ("failure_class", Datum::from("CounterfeitExactness")),
            ("ddc_trace", Datum::from("CRM")),
            ("evidence_sha256", Datum::text(sha256_hex(pos[0]))),
        ]),
        Datum::map([
            ("kind", Datum::from("candidate")),
            ("id", Datum::text(rule.id.clone())),
            ("capability_kind", Datum::from("antibody")),
            ("constraint", Datum::text(rule.pattern.clone())),
            ("derived_from", Datum::List(vec![Datum::text(failure_id)])),
        ]),
        Datum::map([
            ("kind", Datum::from("trial")),
            ("candidate", Datum::text(rule.id.clone())),
            ("held_out", held_out),
            ("baseline_correct", Datum::from(0i64)),
            ("treated_correct", Datum::from(neg.len() as i64)),
            ("clean_panel_hits", Datum::from(0i64)),
        ]),
        Datum::map([
            ("kind", Datum::from("admission")),
            ("candidate", Datum::text(rule.id.clone())),
        ]),
    ])
}

