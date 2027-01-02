//! EIS-003 residual 4: clonal learning composed with exact regulation on a finite bank.
//!
//! AuthorityEffect: None.
//!
//! Learning (decay, mutation, stimulation, anergy counting) and regulation
//! (false-discovery suspension) are separate mechanisms. Composed over a fixed
//! fixture bank, no learning step may carry or create admission state, and no
//! learning step may move a regulated specification. Only `TregSupervisor::review`
//! with enough exact samples suspends; nothing here admits.
use num_bigint::BigInt;
use omega_epistemic_immune_system::clonal_selection::{
    execute, AnergyMonitor, DetectorRule, RULE_FIELDS,
};
use omega_epistemic_immune_system::{
    AntiSkillSpecV2, AntiSkillStatus, DetectorTelemetry, FailureClass, TregSupervisor,
};
use serde_json::{json, Value};

fn parent() -> Value {
    json!({"rule_id": "r0", "target_epitope": "fake_receipt", "match_pattern": "ACCEPTED"})
}

/// The finite learning bank: every operation the native port exposes, applied to `rule`.
fn learning_bank(rule: &Value) -> Vec<(&'static str, Value)> {
    vec![
        ("validate", json!({"operation": "validate", "rule": rule})),
        (
            "apply_decay",
            json!({"operation": "apply_decay", "rule": rule}),
        ),
        (
            "mutate",
            json!({"operation": "mutate", "rule": rule,
                   "mutation_variant": "ACCEPTED\\s+receipt", "new_rule_id": "r1"}),
        ),
        (
            "stimulate",
            json!({"operation": "stimulate", "rule": rule, "affinity_boost": 2}),
        ),
        (
            "stimulate_exact",
            json!({"operation": "stimulate", "rule": rule, "affinity_boost": 2, "exact_boost": true}),
        ),
    ]
}

fn keys(wire: &Value) -> Vec<String> {
    let mut keys: Vec<String> = wire.as_object().unwrap().keys().cloned().collect();
    keys.sort();
    keys
}

#[test]
fn every_learning_output_stays_inside_the_declared_rule_fields() {
    let mut declared: Vec<String> = RULE_FIELDS.iter().map(|s| s.to_string()).collect();
    declared.sort();
    for (label, payload) in learning_bank(&parent()) {
        let out = execute(&payload).unwrap_or_else(|e| panic!("{label}: {e:?}"));
        assert_eq!(keys(&out), declared, "{label}");
    }
}

#[test]
fn admission_state_cannot_be_smuggled_through_learning() {
    for smuggled in [
        ("status", json!("ADMITTED")),
        ("admitted", json!(true)),
        ("admission_receipt", json!("sha256:00")),
        ("authority_effect", json!("Admit")),
    ] {
        let mut rule = parent();
        rule[smuggled.0] = smuggled.1.clone();
        assert!(
            DetectorRule::from_json(&rule).is_err(),
            "from_json kept {}",
            smuggled.0
        );
        for (label, payload) in learning_bank(&rule) {
            let refused = execute(&payload);
            assert!(refused.is_err(), "{label} carried {}", smuggled.0);
        }
    }
}

fn admitted_spec() -> AntiSkillSpecV2 {
    let mut spec = AntiSkillSpecV2::propose(
        "ACCEPTED",
        FailureClass::CounterfeitExactness,
        "fixture",
        "composition control",
        0,
    );
    // Fixture state selection, not an authenticated admission.
    spec.status = AntiSkillStatus::Admitted;
    spec
}

fn telemetry(id: &str, tp: u64, fp: u64) -> DetectorTelemetry {
    DetectorTelemetry {
        anti_skill_id: id.into(),
        true_positives: tp,
        false_positives: fp,
        last_active_epoch: 0,
    }
}

#[test]
fn anergy_proposals_route_to_the_regulator_without_changing_status() {
    let mut spec = admitted_spec();
    let id = spec.id.clone();
    let mut monitor = AnergyMonitor::new(BigInt::from(3));
    let mut proposals = Vec::new();
    for _ in 0..5 {
        if let Some(proposal) = monitor.record_benign_hit(&id) {
            proposals.push(proposal);
        }
    }
    // Hits 3, 4 and 5 reach the threshold; each is only a queued proposal.
    assert_eq!(proposals.len(), 3);
    for proposal in &proposals {
        assert_eq!(proposal["is_suspended"], json!(false));
        assert_eq!(proposal["destination_queue"], json!("TregSupervisor"));
    }
    assert_eq!(spec.status, AntiSkillStatus::Admitted);
    // The regulator decides from exact counts; nine samples are below the minimum.
    let supervisor = TregSupervisor::default();
    assert!(!supervisor.review(&mut spec, &telemetry(&id, 0, 9)));
    assert_eq!(spec.status, AntiSkillStatus::Admitted);
    assert!(supervisor.review(&mut spec, &telemetry(&id, 0, 10)));
    assert_eq!(spec.status, AntiSkillStatus::Suspended);
}

#[test]
fn learning_a_child_neither_inherits_regulation_nor_escapes_it() {
    let supervisor = TregSupervisor::default();
    let mut spec = admitted_spec();
    let id = spec.id.clone();
    // Learning produces a child rule with a new id.
    let child = execute(&learning_bank(&parent())[2].1).unwrap();
    assert_eq!(child["rule_id"], json!("r1"));
    assert_eq!(child["generation"], json!(2));
    // Child telemetry is foreign to the regulated spec: no effect either way.
    assert!(!supervisor.review(&mut spec, &telemetry("r1", 0, 1_000)));
    assert_eq!(spec.status, AntiSkillStatus::Admitted);
    // The parent is suspended on its own exact counts; learning cannot reverse it.
    assert!(supervisor.review(&mut spec, &telemetry(&id, 8, 2)));
    assert_eq!(spec.status, AntiSkillStatus::Suspended);
    for (_, payload) in learning_bank(&parent()) {
        execute(&payload).unwrap();
        assert_eq!(spec.status, AntiSkillStatus::Suspended);
    }
    // A second review of a suspended spec has no regulatory effect.
    assert!(!supervisor.review(&mut spec, &telemetry(&id, 0, 100)));
    assert_eq!(spec.status, AntiSkillStatus::Suspended);
}

#[test]
fn the_finite_regulation_bank_is_exact_at_its_boundaries() {
    // (TP, FP, suspended) at the default 1/10 strict threshold, minimum ten samples.
    let bank = [
        (9, 1, false),  // exactly 1/10: strict comparison does not fire
        (8, 2, true),   // 2/10
        (90, 11, true), // 11/101 > 1/10
        (91, 10, false),
        (0, 9, false), // below minimum samples
        (1, 9, true),  // ten samples, 9/10
    ];
    for (tp, fp, expected) in bank {
        let mut spec = admitted_spec();
        let id = spec.id.clone();
        let fired = TregSupervisor::default().review(&mut spec, &telemetry(&id, tp, fp));
        assert_eq!(fired, expected, "TP={tp} FP={fp}");
        assert_eq!(spec.status == AntiSkillStatus::Suspended, expected);
    }
}
