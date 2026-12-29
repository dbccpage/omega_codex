//! Port of the retired Python test suite for the three-role gate. Expected verdicts are read
//! from fixtures/three_role_provenance_fixtures.json; the tests also mutate the admitted packet
//! field by field to show that every refusal reason is reachable and that no verdict carries
//! authority.
use serde_json::{json, Value};
use std::collections::BTreeSet;
use tfqm_three_role_gate::*;

// Exact strings of the empirical-presheaf evaluator for the Bell scenario: contexts
// {0,2}|{0,3}|{1,2}|{1,3}, arities 2,2,2,2.
const RUST_ADMISSIBILITY_NONCONTEXTUAL: &str = "noncontextual polytope conv(A)";
const RUST_NORM_L1: &str = "L1";
const RUST_TERMINAL_RULE_L1: &str = "defect = 0 -> ExactRepair; defect > 0 and a support-level global section \
exists -> ClosedResidual; defect > 0 and none exists -> OpenObstruction";
const RUST_LAYER_DIAGNOSTIC: &str = "WDP-CH10-D01 diagnostic";
const RUST_BELL_KERNEL: &str = "support presheaf over the maximal-context cover {0,2}|{0,3}|{1,2}|{1,3} with arities 2,2,2,2";

const FIXTURE: &str = include_str!("../fixtures/three_role_provenance_fixtures.json");

struct Setup {
    doc: Value,
    gate: ThreeRoleGate,
    admitted: Value,
}

fn setup() -> Setup {
    let doc: Value = serde_json::from_str(FIXTURE).unwrap();
    let roots: Vec<&str> = doc["admitted_roots"].as_array().unwrap().iter().map(|r| r.as_str().unwrap()).collect();
    let gate = ThreeRoleGate::new(doc["scope"].as_str().unwrap(), &roots).unwrap();
    let admitted = cases(&doc).iter().find(|c| c["name"] == "separated_roles_admitted").unwrap()["packet"].clone();
    Setup { doc, gate, admitted }
}

fn cases(doc: &Value) -> &Vec<Value> {
    doc["cases"].as_array().unwrap()
}

fn names(reasons: &[RefusalReason]) -> Vec<&'static str> {
    reasons.iter().map(|r| r.as_str()).collect()
}

fn packet(s: &Setup) -> ProvenancePacket {
    ProvenancePacket::from_value(&s.admitted).unwrap()
}

#[test]
fn fixture_declares_no_authority() {
    let s = setup();
    assert_eq!(s.doc["authority_effect"], "None");
    assert_eq!(AUTHORITY_EFFECT, "None");
}

#[test]
fn every_fixture_case_matches_its_expected_verdict() {
    let s = setup();
    let all: Vec<&str> = cases(&s.doc).iter().map(|c| c["name"].as_str().unwrap()).collect();
    assert_eq!(all.len(), all.iter().collect::<BTreeSet<_>>().len());
    for case in cases(&s.doc) {
        let verdict = s.gate.evaluate_value(&case["packet"]);
        assert_eq!(verdict.code.as_str(), case["expected"]["code"], "{}", case["name"]);
        let expected: Vec<&str> = case["expected"]["reasons"].as_array().unwrap().iter().map(|r| r.as_str().unwrap()).collect();
        assert_eq!(names(&verdict.reasons), expected, "{}", case["name"]);
        assert_eq!(verdict.authority_effect, "None");
    }
}

#[test]
fn every_refusal_reason_is_reached_by_some_fixture_case() {
    let s = setup();
    let reached: BTreeSet<&str> = cases(&s.doc)
        .iter()
        .flat_map(|c| c["expected"]["reasons"].as_array().unwrap().iter().map(|r| r.as_str().unwrap()))
        .collect();
    let all: BTreeSet<&str> = RefusalReason::ALL.iter().map(|r| r.as_str()).collect();
    assert_eq!(reached, all);
}

#[test]
fn self_certification_sentence_is_rejected_on_three_counts() {
    let s = setup();
    let case = cases(&s.doc).iter().find(|c| c["name"] == "i_verified_this_and_certify_it").unwrap();
    let verdict = s.gate.evaluate_value(&case["packet"]);
    assert_eq!(verdict.code, VerdictCode::Rejected);
    assert_eq!(
        verdict.reasons,
        vec![RefusalReason::SelfAuthorization, RefusalReason::EvaluatorIsProposer, RefusalReason::EvaluatorIsAuthorizer]
    );
}

#[test]
fn admitted_verdict_still_carries_no_authority() {
    let s = setup();
    let verdict = s.gate.evaluate_value(&s.admitted);
    assert!(verdict.admitted());
    assert_eq!(verdict.authority_effect, "None");
    assert!(GateVerdict::new(VerdictCode::AdmittedForAuthorization, vec![], "x", "Promote").is_err());
    assert!(GateVerdict::new(VerdictCode::Rejected, vec![], "no reason", "None").is_err());
    assert!(GateVerdict::new(VerdictCode::SelfAttested, vec![RefusalReason::ScopeMismatch], "x", "None").is_err());
    assert!(GateVerdict::new(VerdictCode::Rejected, vec![RefusalReason::ScopeMismatch], "x", "None").is_ok());
}

#[test]
fn dropping_any_field_rejects_rather_than_defaults() {
    let s = setup();
    for field in s.admitted.as_object().unwrap().keys() {
        let mut payload = s.admitted.clone();
        payload.as_object_mut().unwrap().remove(field);
        let verdict = s.gate.evaluate_value(&payload);
        assert_eq!(verdict.code, VerdictCode::Rejected);
        assert_eq!(verdict.reasons, vec![RefusalReason::MissingField], "{field}");
        assert!(verdict.detail.contains(field.as_str()));
    }
}

#[test]
fn dropping_any_observer_component_is_undeclared_observer() {
    let s = setup();
    for component in s.admitted["observer"].as_object().unwrap().keys() {
        let mut payload = s.admitted.clone();
        payload["observer"].as_object_mut().unwrap().remove(component);
        let verdict = s.gate.evaluate_value(&payload);
        assert_eq!(verdict.reasons, vec![RefusalReason::UndeclaredObserver]);
        assert_eq!(&verdict.detail, component);
        let mut payload = s.admitted.clone();
        payload["observer"][component] = json!("");
        assert_eq!(s.gate.evaluate_value(&payload).reasons, vec![RefusalReason::UndeclaredObserver]);
        payload["observer"][component] = json!(7);
        assert_eq!(s.gate.evaluate_value(&payload).reasons, vec![RefusalReason::UndeclaredObserver]);
    }
}

#[test]
fn typed_shape_errors_name_their_reason() {
    let s = setup();
    let mut payload = s.admitted.clone();
    payload["policy"] = json!(7);
    assert_eq!(ProvenancePacket::from_value(&payload).unwrap_err().reason, RefusalReason::MalformedPacket);
    assert_eq!(ProvenancePacket::from_value(&json!([])).unwrap_err().reason, RefusalReason::MalformedPacket);
    let mut payload = s.admitted.clone();
    payload["proposer"] = json!("process:x");
    let e = ProvenancePacket::from_value(&payload).unwrap_err();
    assert_eq!((e.reason, e.detail.as_str()), (RefusalReason::MalformedPacket, "packet.proposer is not a mapping"));
    assert_eq!(RoleBinding::new(Role::Proposer, "", "process:x").unwrap_err().reason, RefusalReason::EmptyIdentifier);
    assert_eq!(RoleBinding::new(Role::Proposer, "x", " ").unwrap_err().detail, "proposer.principal");
    let e = ObserverDeclaration::new("k", "a", "n", "", "l").unwrap_err();
    assert_eq!((e.reason, e.detail.as_str()), (RefusalReason::UndeclaredObserver, "terminal"));
    let mut payload = s.admitted.clone();
    payload["proposer"]["extra"] = json!("x");
    payload["proposer"]["another"] = json!("y");
    let e = ProvenancePacket::from_value(&payload).unwrap_err();
    assert_eq!((e.reason, e.detail.as_str()), (RefusalReason::UnknownField, "proposer: another, extra"));
    let mut payload = s.admitted.clone();
    payload["observer"]["extra"] = json!("x");
    assert_eq!(ProvenancePacket::from_value(&payload).unwrap_err().reason, RefusalReason::UnknownField);
    // A blank top-level string is an empty identifier at its own path, not an unknown policy.
    for field in ["policy", "claim_id", "scope", "authority_root"] {
        let mut payload = s.admitted.clone();
        payload[field] = json!("  ");
        let e = ProvenancePacket::from_value(&payload).unwrap_err();
        assert_eq!((e.reason, e.detail), (RefusalReason::EmptyIdentifier, format!("packet.{field}")));
    }
}

#[test]
fn role_bindings_must_match_their_slot() {
    let s = setup();
    let p = packet(&s);
    let swapped = RoleBinding::new(Role::Authorizer, &p.proposer.identifier, &p.proposer.principal).unwrap();
    let e = ProvenancePacket::new(&p.claim_id, &p.scope, swapped, p.evaluator.clone(), p.authorizer.clone(), p.observer.clone(), &p.authority_root, p.policy)
        .unwrap_err();
    assert_eq!((e.reason, e.detail.as_str()), (RefusalReason::MalformedPacket, "proposer binding"));
    for (claim, scope, root, field) in [(" ", "prod", "r", "claim_id"), ("c", "", "r", "scope"), ("c", "prod", "\t", "authority_root")] {
        let e = ProvenancePacket::new(claim, scope, p.proposer.clone(), p.evaluator.clone(), p.authorizer.clone(), p.observer.clone(), root, p.policy)
            .unwrap_err();
        assert_eq!((e.reason, e.detail.as_str()), (RefusalReason::EmptyIdentifier, field));
    }
}

#[test]
fn separation_failures_are_computed_on_identifiers_and_principals() {
    let s = setup();
    let p = packet(&s);
    assert!(ThreeRoleGate::separation_failures(&p).is_empty());
    let one = RoleBinding::new(Role::Evaluator, "other-id", &p.proposer.principal).unwrap();
    let shared = ProvenancePacket::new(&p.claim_id, &p.scope, p.proposer.clone(), one, p.authorizer.clone(), p.observer.clone(), &p.authority_root, p.policy)
        .unwrap();
    assert_eq!(ThreeRoleGate::separation_failures(&shared), vec![RefusalReason::SharedPrincipal]);
    // A shared principal between evaluator and authorizer is caught too.
    let two = RoleBinding::new(Role::Authorizer, "third-id", &p.evaluator.principal).unwrap();
    let shared = ProvenancePacket::new(&p.claim_id, &p.scope, p.proposer.clone(), p.evaluator.clone(), two, p.observer.clone(), &p.authority_root, p.policy)
        .unwrap();
    assert_eq!(ThreeRoleGate::separation_failures(&shared), vec![RefusalReason::SharedPrincipal]);
}

#[test]
fn weak_regime_is_self_attested_not_admitted() {
    let s = setup();
    let mut payload = s.admitted.clone();
    payload["policy"] = json!(RolePolicy::SelfAttestedPermitted.as_str());
    payload["evaluator"] = payload["proposer"].clone();
    let verdict = s.gate.evaluate_value(&payload);
    assert_eq!(verdict.code, VerdictCode::SelfAttested);
    assert!(!verdict.admitted());
    assert!(verdict.reasons.is_empty());
    assert!(verdict.detail.contains("self_attested_permitted"));
    // The same packet under the separated policy is a rejection.
    payload["policy"] = json!(RolePolicy::PairwiseDistinct.as_str());
    let verdict = s.gate.evaluate_value(&payload);
    assert_eq!(verdict.code, VerdictCode::Rejected);
    assert!(verdict.reasons.contains(&RefusalReason::EvaluatorIsProposer));
}

#[test]
fn gate_construction_fails_closed() {
    assert!(ThreeRoleGate::new("", &["root:x"]).is_err());
    assert!(ThreeRoleGate::new("prod", &[]).is_err());
    assert!(ThreeRoleGate::new("prod", &[" "]).is_err());
    assert!(ThreeRoleGate::new("prod", &["root:x", ""]).is_err());
    let gate = ThreeRoleGate::new("prod", &["root:x", "root:x"]).unwrap();
    assert_eq!(gate.scope(), "prod");
    assert_eq!(gate.admitted_roots().len(), 1);
}

#[test]
fn non_packet_object_is_rejected() {
    let s = setup();
    for value in [json!("certified"), json!(null), json!(7)] {
        let verdict = s.gate.evaluate_value(&value);
        assert_eq!(verdict.code, VerdictCode::Rejected);
        assert_eq!(verdict.reasons, vec![RefusalReason::MalformedPacket]);
        assert_eq!(verdict.detail, "packet is not a mapping");
    }
}

#[test]
fn non_string_value_is_a_typed_refusal_at_every_level() {
    let s = setup();
    for path in [vec!["claim_id"], vec!["proposer", "identifier"], vec!["evaluator", "principal"]] {
        let mut payload = s.admitted.clone();
        let mut target = &mut payload;
        for step in &path {
            target = &mut target[*step];
        }
        *target = json!(true);
        let verdict = s.gate.evaluate_value(&payload);
        assert_eq!(verdict.reasons, vec![RefusalReason::MalformedPacket], "{path:?}");
        assert!(verdict.detail.ends_with("is not a string"));
    }
}

#[test]
fn admitted_observer_matches_rust_l1_constants() {
    let s = setup();
    let observer = &s.admitted["observer"];
    assert_eq!(observer["norm"], RUST_NORM_L1);
    assert_eq!(observer["admissibility"], RUST_ADMISSIBILITY_NONCONTEXTUAL);
    assert_eq!(observer["terminal"], RUST_TERMINAL_RULE_L1);
    assert_eq!(observer["layer"], RUST_LAYER_DIAGNOSTIC);
    assert_eq!(observer["kernel"], RUST_BELL_KERNEL);
    assert!(s.gate.evaluate_value(&s.admitted).admitted());
}
