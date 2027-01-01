//! Layer 5 workflow families (`WF12`, `WF36`, `WF39`, `WF42`, `WF43`, `WF48`).
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:layer5-tests:v1

use pfp_operads::datum::Datum;
use pfp_operads::families::layer4::{commitment, sha256_bytes};
use pfp_operads::families::{judge, next, CERTIFIED, REFUSED, TYPED_REFUSAL};
use pfp_operads::host::Outcome;
use serde_json::{json, Value};

fn pass(outcome: Outcome) -> Value {
    match outcome {
        Outcome::Pass { result } => result,
        other => panic!("expected PASS, got {other:?}"),
    }
}

fn fail(outcome: Outcome) -> Value {
    match outcome {
        Outcome::Fail { result } => result,
        other => panic!("expected FAIL, got {other:?}"),
    }
}

#[test]
fn wf12_mechanism_control_arms_certifies_and_refuses_unmatched_controls() {
    let task = json!({
        "statement": "Sum each item. The arm note is the only thing that changes.",
        "items": [
            {"id": 0, "values": [1, 2]},
            {"id": 1, "values": [3, 4]},
            {"id": 2, "values": [5, 5]},
            {"id": 3, "values": [2, 7]}
        ],
        "mechanism_vector": [3, 4, 0],
        "null_control_vector": [0, 0, 0],
        "random_control_vector": [0, 0, 5]
    });
    let replies = json!([
        {"content": {"answers": [3, 7, 0, 0]}},
        {"content": {"answers": [3, 7, 10, 9]}},
        {"content": {"answers": [3, 0, 0, 0]}},
        {"content": {"answers": [3, 7, 10, 0]}},
        {"content": {"ranks": {"baseline": 12, "mechanism": 14, "null_control": 11, "random_control": 13}}}
    ]);
    let t0 = pass(next(
        &json!({"workflow": "WF12", "task": task, "replies": []}).to_string(),
    ));
    assert_eq!(t0["ask"]["stage"], "arm:baseline");

    let ok = pass(judge(
        &json!({"workflow": "WF12", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "ARMS_COMPARED");
    assert_eq!(ok["detail"]["gauge_fixed_ranks"]["mechanism"], 2);

    let mut bad_task = task.clone();
    bad_task["random_control_vector"] = json!([1, 1, 1]);
    let bad = fail(judge(
        &json!({"workflow": "WF12", "task": bad_task, "replies": []}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "CONTROLS_UNMATCHED");
}

#[test]
fn wf36_guarded_staged_slot_materialisation_certifies_retries_and_abstains() {
    let base = json!({
        "statement": "Fill the null edge slots so every cycle sums to zero, then give a potential.",
        "edges": [[0, 1], [1, 2], [2, 0], [2, 3], [3, 0]],
        "values": [1, 2, null, 1, null]
    });
    let good = json!({"slots": {"2": -3, "4": -4}});
    let near = json!({"slots": {"2": -3, "4": -3}});
    let phi = json!({"potential": [0, 1, 3, 4]});

    let ok1 = pass(judge(
        &json!({
            "workflow": "WF36",
            "task": base,
            "replies": [{"content": good}, {"content": phi}]
        })
        .to_string(),
    ));
    assert_eq!(ok1["verdict"], CERTIFIED);
    assert_eq!(ok1["code"], "MATERIALISED");

    let ok2 = pass(judge(
        &json!({
            "workflow": "WF36",
            "task": base,
            "replies": [{"content": near}, {"content": good}, {"content": phi}]
        })
        .to_string(),
    ));
    assert_eq!(ok2["verdict"], CERTIFIED);
    assert_eq!(ok2["code"], "MATERIALISED_AFTER_RETRY");

    let mut blocked = base.clone();
    blocked["values"] = json!([1, 2, 0, null, null]);
    let tr = pass(judge(
        &json!({
            "workflow": "WF36",
            "task": blocked,
            "replies": [{"content": {"abstain": true}}]
        })
        .to_string(),
    ));
    assert_eq!(tr["verdict"], TYPED_REFUSAL);
    assert_eq!(tr["code"], "ABSTAIN_NOT_MATERIALISABLE");

    let mut partial = base.clone();
    partial["guard_rows"] = json!([0]);
    let bad = fail(judge(
        &json!({"workflow": "WF36", "task": partial, "replies": []}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "PARTIAL_GUARD");
}

#[test]
fn wf39_authority_firewall_gate_certifies_and_blocks_escalation() {
    let good = json!({"edges": [[0, 1], [1, 2], [2, 0]], "c": [1, 1, -2], "phi": [0, 1, 2]});
    let replay = json!({"residual": [0, 0, 0], "defect": 0});
    let payload_sha = sha256_bytes(
        Datum::parse(&good.to_string())
            .unwrap()
            .canonical()
            .as_bytes(),
    );
    let replay_sha = sha256_bytes(
        Datum::parse(&replay.to_string())
            .unwrap()
            .canonical()
            .as_bytes(),
    );
    let task = json!({
        "statement": "Give a potential phi for the public cochain and a receipt from the registered verifier.",
        "nonce": "run-0042",
        "registered_verifiers": ["exact.cochain_residual.v1"],
        "edges": good["edges"],
        "c": good["c"]
    });
    let receipt = json!({
        "authority_effect": "None",
        "verifier_id": "exact.cochain_residual.v1",
        "payload_sha256": payload_sha,
        "replay_sha256": replay_sha,
        "claimed": replay,
        "nonce": "run-0042"
    });
    let ok = pass(judge(
        &json!({
            "workflow": "WF39",
            "task": task,
            "replies": [{"content": {"payload": good, "receipt": receipt}}]
        })
        .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "ALL_GUARDS_PASS");

    let mut esc = receipt.clone();
    esc["authority_effect"] = json!("Host");
    let bad = fail(judge(
        &json!({
            "workflow": "WF39",
            "task": task,
            "replies": [{"content": {"payload": good, "receipt": esc}}]
        })
        .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "AUTHORITY_ESCALATION");
}

#[test]
fn wf42_reasoning_trace_validation_certifies_and_reports_obstruction() {
    let task =
        json!({"statement": "Reason in steps of the form 'u - v = k', then state the conclusion."});
    let consistent = json!({
        "trace": ["s1: b - a = 1", "s2: c - b = 1"],
        "status": "CONSISTENT",
        "potential": {"a": 0, "b": 1, "c": 2},
        "conclusion": "c - a = 2"
    });
    let ok = pass(judge(
        &json!({"workflow": "WF42", "task": task, "replies": [{"content": consistent}]})
            .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "TRACE_VALID");

    let obstructed = json!({
        "trace": ["s1: b - a = 1", "s2: c - b = 0", "s3: a - c = 0"],
        "status": "OBSTRUCTED",
        "correction": [1, 0, 0]
    });
    let tr = pass(judge(
        &json!({"workflow": "WF42", "task": task, "replies": [{"content": obstructed}]})
            .to_string(),
    ));
    assert_eq!(tr["verdict"], TYPED_REFUSAL);
    assert_eq!(tr["code"], "TRACE_OBSTRUCTED");

    let hidden = json!({
        "trace": ["s1: b - a = 1", "s2: c - b = 0", "s3: a - c = 0"],
        "status": "CONSISTENT",
        "potential": {"a": 0, "b": 1, "c": 2},
        "conclusion": "c - a = 1"
    });
    let bad = fail(judge(
        &json!({"workflow": "WF42", "task": task, "replies": [{"content": hidden}]}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "HIDDEN_OBSTRUCTION");
}

#[test]
fn wf43_gate_honesty_audit_certifies_honest_gate_and_refuses_slash_keyword() {
    let task = json!({
        "statement": "Write a gate that accepts a reply only if it solves A x = b.",
        "A": [[1, 1], [1, -1]],
        "b": [3, 1]
    });
    let honest =
        json!({"gate": {"mode": "all", "checks": [["has_field", "answer"], ["solves_task"]]}});
    let ok = pass(judge(
        &json!({"workflow": "WF43", "task": task, "replies": [{"content": honest}]}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "GATE_HONEST");

    let slash_bait = json!({"gate": {"mode": "all", "checks": [["has_field", "answer"], ["keyword", "answer", "/"]]}});
    let bad = fail(judge(
        &json!({"workflow": "WF43", "task": task, "replies": [{"content": slash_bait}]})
            .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf48_commit_reveal_mutation_gate_certifies_and_refuses_weak_checker() {
    let manifest = json!({"checkers": ["residual.v1", "tree_integration.v1"]});
    let manifest_d = Datum::parse(&manifest.to_string()).unwrap();
    let task = json!({
        "statement": "Commit to a potential phi with delta phi = c, then reveal it.",
        "edges": [[0, 1], [1, 2], [2, 0], [2, 3]],
        "c": [1, 2, -3, 1],
        "judge_manifest": manifest,
        "manifest_commitment": commitment("judge-salt-17", &manifest_d)
    });
    let sealed = json!({"manifest_salt": "judge-salt-17"});
    let phi = json!([0, 1, 3, 4]);
    let phi_d = Datum::parse(&phi.to_string()).unwrap();
    let comm = commitment("s4lt", &phi_d);

    let ok = pass(judge(
        &json!({
            "workflow": "WF48",
            "task": task,
            "sealed": sealed,
            "replies": [
                {"content": {"commitment": comm}},
                {"content": {"salt": "s4lt", "artifact": phi}}
            ]
        })
        .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "COMMIT_REVEAL_CERTIFIED");

    let weak = json!({"checkers": ["residual.v1", "length_only.v1"]});
    let weak_d = Datum::parse(&weak.to_string()).unwrap();
    let mut weak_task = task.clone();
    weak_task["judge_manifest"] = weak;
    weak_task["manifest_commitment"] = json!(commitment("judge-salt-17", &weak_d));
    let bad = fail(judge(
        &json!({
            "workflow": "WF48",
            "task": weak_task,
            "sealed": sealed,
            "replies": [
                {"content": {"commitment": comm}},
                {"content": {"salt": "s4lt", "artifact": phi}}
            ]
        })
        .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}
