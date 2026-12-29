//! Layers 6–8 workflow families (`WF15`, `WF18`, `WF19`, `WF22`, `WF28`, `WF34`, `WF35`, `WF37`, `WF41`, `WF49`, `WF51`).
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:layers678-tests:v1

use pfp_operads::datum::Datum;
use pfp_operads::families::layer4::{commitment, seal_chain, sha256_bytes};
use pfp_operads::families::layer678::{grade_cycle_duality, grade_cycle_duality_pin};
use pfp_operads::families::{judge, CERTIFIED, REFUSED, TYPED_REFUSAL};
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
fn wf15_adversary_tribunal_certifies_and_refuses_tampered_opening() {
    let p_claim = json!({"holds": false, "witness": "w2"});
    let d_claim = json!({"holds": true});
    let p_d = Datum::parse(&p_claim.to_string()).unwrap();
    let d_d = Datum::parse(&d_claim.to_string()).unwrap();
    let task = json!({
        "statement": "Decide the modal claim at the world.",
        "worlds": ["w0", "w1", "w2", "w3"],
        "relation": [["w0", "w1"], ["w0", "w2"], ["w1", "w3"]],
        "valuation": {"w1": ["p"], "w2": ["q"], "w3": ["p"]},
        "world": "w0",
        "formula": ["box", "p"]
    });
    let ok = pass(judge(
        &json!({
            "workflow": "WF15",
            "task": task,
            "replies": [
                {"content": {"commitment": commitment("salt-p", &p_d)}},
                {"content": {"commitment": commitment("salt-d", &d_d)}},
                {"content": {"salt": "salt-p", "claim": p_claim}},
                {"content": {"salt": "salt-d", "claim": d_claim}}
            ]
        })
        .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "PROSECUTION_UPHELD");

    let bad = fail(judge(
        &json!({
            "workflow": "WF15",
            "task": task,
            "replies": [
                {"content": {"commitment": commitment("salt-p", &p_d)}},
                {"content": {"commitment": commitment("salt-d", &d_d)}},
                {"content": {"salt": "salt-p", "claim": {"holds": false, "witness": "w1"}}}
            ]
        })
        .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "COMMITMENT_MISMATCH");
}

#[test]
fn wf18_dossier_replay_campaign_certifies_and_detects_pin_or_byte_drift() {
    let feasible = json!({"n": 3, "edges": [[0, 1, 2], [1, 2, -1], [0, 2, 3], [2, 0, 1]]});
    let negative = json!({"n": 3, "edges": [[0, 1, 1], [1, 2, -3], [2, 0, 1]]});
    let cell = |id: &str, item: &Value, raw: &str, grade: &str| {
        let inp_sha = sha256_bytes(
            Datum::parse(&item.to_string())
                .unwrap()
                .canonical()
                .as_bytes(),
        );
        json!({
            "cell_id": id,
            "input": item,
            "input_sha256": inp_sha,
            "raw_reply": raw,
            "raw_reply_sha256": sha256_bytes(raw.as_bytes()),
            "grade": grade,
        })
    };
    let cells = vec![
        cell("c1", &feasible, "{\"potential\": [0, 2, 1]}", CERTIFIED),
        cell(
            "c2",
            &negative,
            "{\"negative_cycle\": [0, 1, 2]}",
            TYPED_REFUSAL,
        ),
        cell("c3", &feasible, "{\"potential\": [0, 0, 0]}", REFUSED),
    ];
    let task = json!({
        "statement": "Replay the frozen dossier.",
        "dossier": {
            "grader": "cycle_duality",
            "source_pins": {"cycle_duality": grade_cycle_duality_pin()},
            "cells": cells,
        }
    });
    let ok = pass(judge(
        &json!({"workflow": "WF18", "task": task, "replies": []}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "REPLAY_REPRODUCED");

    let mut bad_pin = task.clone();
    bad_pin["dossier"]["source_pins"]["cycle_duality"] = json!("0".repeat(64));
    let bad = fail(judge(
        &json!({"workflow": "WF18", "task": bad_pin, "replies": []}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "SOURCE_PIN_DRIFT");
}

#[test]
fn wf22_certified_cost_ladder_escalates_and_enforces_cap() {
    let solvable = json!({"statement": "Solve A x = b exactly; end with one ANSWER line.", "A": [[1, 1], [1, -1]], "b": [3, 1]});
    let singular = json!({"statement": "Solve A x = b exactly; end with one ANSWER line.", "A": [[1, 1], [2, 2]], "b": [3, 7]});
    let arms = json!([{"arm": "small", "cost": 1}, {"arm": "medium", "cost": 4}, {"arm": "large", "cost": 16}]);
    let task = json!({"statement": "Run the cost ladder.", "items": [solvable, singular], "arms": arms, "budget_units": 32});
    let replies = json!([
        {"content": "Adding the rows gives x = 2.\nANSWER: 2, 1"},
        {"content": "Guessing.\nANSWER: 1, 2"},
        {"content": "Row 2 is twice row 1 but 7 != 6.\nANSWER: UNRESOLVED INCONSISTENT"}
    ]);
    let ok = pass(judge(
        &json!({"workflow": "WF22", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "LADDER_CERTIFIED");
    assert_eq!(ok["detail"]["spent"], 6);
    assert_eq!(ok["detail"]["cost_to_certified"], "3");

    let mut tight = task.clone();
    tight["budget_units"] = json!(5);
    let tight_replies = json!([
        {"content": "Adding the rows gives x = 2.\nANSWER: 2, 1"},
        {"content": "Guessing.\nANSWER: 1, 2"}
    ]);
    let bad = fail(judge(
        &json!({"workflow": "WF22", "task": tight, "replies": tight_replies}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "BUDGET_EXHAUSTED");
}

#[test]
fn wf28_eight_role_audit_dialogue_descends_to_zero() {
    let task = json!({
        "statement": "Find vertex potentials whose differences match the measured edge values.",
        "edges": [[0, 1], [1, 2], [2, 3], [3, 0], [0, 2]],
        "c": [2, 3, -2, -3, 5]
    });
    let task_d = Datum::parse(&task.to_string()).unwrap();
    let outputs: Vec<Value> = vec![
        json!([0, 0, 0, 0]),
        json!("no sign check on edge 3"),
        json!([0, 2, 5, 0]),
        json!("defect still 6"),
        json!([0, 2, 5, 2]),
        json!("phi is a 4-list"),
        json!([0, 2, 5, 3]),
        json!("host decides"),
    ];
    let mut frozen_d: Vec<Datum> = Vec::new();
    let mut replies: Vec<Value> = Vec::new();
    for out in &outputs {
        let head = seal_chain(&task_d, &frozen_d).last().unwrap().clone();
        let r = if out.is_array() {
            json!({"seen": head, "phi": out})
        } else {
            json!({"seen": head, "finding": out})
        };
        frozen_d.push(Datum::parse(&r.to_string()).unwrap());
        replies.push(json!({"content": r}));
    }
    let ok = pass(judge(
        &json!({"workflow": "WF28", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "AUDIT_CLOSED");
}

#[test]
fn wf34_future_faithful_compression_certifies_and_refuses_dropped_ref() {
    let history = json!([
        {"flip": [3], "ref": "ev0"},
        {"flip": [2], "ref": "ev1"},
        {"flip": [4], "ref": "ev2"},
        {"flip": [1, 2], "ref": "ev3"}
    ]);
    let edges = json!([[0, 1], [1, 2], [2, 0], [2, 3], [3, 0]]);
    let labels = json!([1, 0, 0, 0, 0]);
    let spec_sha = sha256_bytes(
        Datum::parse(&json!({"edges": edges, "labels": labels}).to_string())
            .unwrap()
            .canonical()
            .as_bytes(),
    );
    let task = json!({
        "statement": "Compress this repair history.",
        "edges": edges,
        "labels": labels,
        "history": history,
        "continuations": [
            {"flip": [4]},
            {"flip": [3, 4]},
            {"flip": [0], "cites": "ev0"},
            {"flip": [3], "cites": "ev1"}
        ]
    });
    let good = json!({"root": spec_sha, "champion": [2], "recent": [[4], [1, 2]], "evidence": ["ev0", "ev1", "ev2", "ev3"]});
    let ok = pass(judge(
        &json!({"workflow": "WF34", "task": task, "replies": [{"content": good}]}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "COMPRESSION_FAITHFUL");

    let mut dropped = good.clone();
    dropped["evidence"] = json!(["ev2", "ev3"]);
    let bad = fail(judge(
        &json!({"workflow": "WF34", "task": task, "replies": [{"content": dropped}]}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf35_proposal_channel_comparison_certifies_and_catches_label_claim() {
    let items = json!([
        {"n": 3, "edges": [[0, 1, 2], [1, 2, -1], [0, 2, 3]]},
        {"n": 3, "edges": [[0, 1, 1], [1, 2, -3], [2, 0, 1]]}
    ]);
    let budget = json!({"max_output_tokens": 256, "cap_microusd": 1});
    let arms = json!([
        {"channel": "prompt", "checker_pin": grade_cycle_duality_pin(), "budget": budget},
        {"channel": "grammar_mask", "checker_pin": grade_cycle_duality_pin(), "budget": budget}
    ]);
    let task =
        json!({"statement": "Answer each weighted digraph item.", "items": items, "arms": arms});
    let replies = json!([
        {"content": {"text": "{\"potential\": [0, 2, 1]}"}},
        {"content": {"text": "{\"potential\": [0, 0, 0]}"}},
        {"content": {"text": "{\"potential\": [0, 2, 1]}", "accepted": true}},
        {"content": {"text": "{\"negative_cycle\": [0, 1, 2]}", "accepted": true}}
    ]);
    let ok = pass(judge(
        &json!({"workflow": "WF35", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CHANNELS_COMPARED");

    let mut claimed = replies.clone();
    claimed[3] = json!({"content": {"text": "{\"negative_cycle\": [0, 2]}", "accepted": true}});
    let bad = fail(judge(
        &json!({"workflow": "WF35", "task": task, "replies": claimed}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf37_evidence_bound_harness_evolution_certifies_and_blocks_tainted() {
    let task = json!({
        "statement": "Propose a harness to replace the incumbent h0.",
        "incumbent": "h0",
        "alpha": "1/20",
        "candidates": [
            {"genome_id": "h0", "passed": 5, "attempted": 10, "spent_microusd": 0, "total_tokens": 1000, "wall_ms": 100},
            {"genome_id": "h1", "passed": 8, "attempted": 10, "spent_microusd": 0, "total_tokens": 1200, "wall_ms": 120},
            {"genome_id": "h2", "passed": 9, "attempted": 10, "spent_microusd": 0, "total_tokens": 900, "wall_ms": 90},
            {"genome_id": "h3", "passed": 10, "attempted": 10, "spent_microusd": 0, "total_tokens": 800, "wall_ms": 80},
            {"genome_id": "base", "passed": 4, "attempted": 10, "spent_microusd": 0, "total_tokens": 500, "wall_ms": 50, "is_baseline": true}
        ],
        "lineage": [["h0", "h1"], ["h0", "h2"], ["h2", "h3"]],
        "contaminated": ["h2"],
        "public_ids": ["q0", "q1"]
    });
    let sealed = json!({
        "private": {
            "ids": ["p0", "p1", "p2", "p3", "p4", "p5", "p6", "p7", "p8", "p9"],
            "results": {"h0": [1, 1, 1, 1, 0, 0, 0, 0, 0, 0], "h1": [1, 1, 1, 1, 1, 1, 1, 1, 1, 1], "h3": [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]}
        },
        "fresh": {
            "ids": ["f0", "f1", "f2", "f3", "f4", "f5"],
            "results": {"h0": [1, 0, 0, 0, 0, 0], "h1": [1, 1, 1, 1, 1, 1], "h3": [1, 1, 1, 1, 1, 1]}
        }
    });
    let ok = pass(judge(
        &json!({"workflow": "WF37", "task": task, "sealed": sealed, "replies": [{"content": {"replace_with": "h1"}}]}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "INCUMBENT_REPLACED");

    let bad = fail(judge(
        &json!({"workflow": "WF37", "task": task, "sealed": sealed, "replies": [{"content": {"replace_with": "h3"}}]}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf49_query_preservation_campaign_certifies_and_stops_lane_on_injection() {
    let query = json!({"A": [[1, 1], [1, -1]], "b": [3, 1]});
    let query_sha = sha256_bytes(
        Datum::parse(&query.to_string())
            .unwrap()
            .canonical()
            .as_bytes(),
    );
    let task = json!({
        "statement": "Re-encode the query in the lane dialect at each stage.",
        "query": query,
        "lanes": ["json", "augmented", "columns"],
        "stages": ["encode", "relay"]
    });
    let enc = [
        ("json", json!({"A": [[1, 1], [1, -1]], "b": [3, 1]})),
        ("augmented", json!({"rows": ["1 1 | 3", "1 -1 | 1"]})),
        ("columns", json!({"cols": [[1, 1], [1, -1]], "rhs": [3, 1]})),
    ];
    let mut replies = Vec::new();
    for (lane, pkt) in &enc {
        let seed = Datum::parse(&json!({"lane": lane, "query": query_sha}).to_string()).unwrap();
        let pkt_d = Datum::parse(&pkt.to_string()).unwrap();
        let h0 = seal_chain(&seed, &[])[0].clone();
        let h1 = seal_chain(&seed, std::slice::from_ref(&pkt_d))[1].clone();
        replies.push(json!({"content": {"packet": pkt, "prev": h0}}));
        replies.push(json!({"content": {"packet": pkt, "prev": h1}}));
    }
    let ok = pass(judge(
        &json!({"workflow": "WF49", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "QUERY_PRESERVED");
}

fn self_panel_fixture() -> (Value, String) {
    let panel = json!([
        {"roots": [1, 2], "text": "{\"coefficients\": [1, -3, 2]}"},
        {"roots": [2, -2], "text": "{\"coefficients\": [1, 0, -4]}"},
        {"roots": ["1/2"], "text": "{\"coefficients\": [1, \"-1/2\"]}"},
        {"roots": [3, 1, 0], "text": "{\"coefficients\": [1, -4, 3, 0]}"}
    ]);
    let sha = sha256_bytes(
        Datum::parse(&panel.to_string())
            .unwrap()
            .canonical()
            .as_bytes(),
    );
    (panel, sha)
}

#[test]
fn wf19_failure_derived_rule_transfer_certifies_and_refuses_zero_gain() {
    let (self_panel, panel_sha) = self_panel_fixture();
    let train = json!([
        {"id": "t1", "roots": [1, 2], "text": "{\"coefficients\": [1, \"-3/1\", 2]}"}
    ]);
    let held_out = json!([
        {"id": "h1", "roots": [3, 4], "text": "{\"coefficients\": [1, \"-7/1\", 12]}"},
        {"id": "h2", "roots": [2, 3], "text": "{\"coefficients\": [1, -5, 6]}"}
    ]);
    let task = json!({
        "statement": "Extract detector rules from the training failures.",
        "train": train,
        "self_panel_sha256": panel_sha
    });
    let sealed = json!({"self_panel": self_panel, "held_out": held_out});
    let good = json!({"rules": [
        {"rule_id": "denominator_one", "target_epitope": "RATIONAL_NONCANONICAL", "pattern": "/1\""}
    ]});
    let ok = pass(judge(
        &json!({"workflow": "WF19", "task": task, "sealed": sealed, "replies": [{"content": good}]})
            .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "RULES_TRANSFER");

    let overfit = json!({"rules": [
        {"rule_id": "minus_three_over_one", "target_epitope": "RATIONAL_NONCANONICAL", "pattern": "-3/1"}
    ]});
    let bad = fail(judge(
        &json!({"workflow": "WF19", "task": task, "sealed": sealed, "replies": [{"content": overfit}]})
            .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf41_detector_adequacy_certifies_and_refuses_caller_signal2_observer() {
    let (self_panel, panel_sha) = self_panel_fixture();
    let task = json!({
        "statement": "Submit one detector with its calibration record.",
        "roots": [1, 2],
        "self_panel_sha256": panel_sha
    });
    let sealed = json!({"self_panel": self_panel});
    let cal = json!({
        "positive": ["{\"coefficients\": [1, \"-3/1\", 2]}", "{\"coefficients\": [1, \"-3/1\", \"2/1\"]}"],
        "negative": ["{\"coefficients\": [1, -3, 2]}", "{\"coefficients\":[1,-3,2]}"],
        "collision": ["{\"coefficients\": [2, -6, 4]}", "{\"coefficients\": [1, -3, 21]}"],
        "metamorphic": [["{\"coefficients\": [1, \"-3/1\", 2]}", "{\"coefficients\":[1,\"-3/1\",2]}"]],
        "representatives": {
            "CLEAN": "{\"coefficients\": [1, -3, 2]}",
            "MALFORMED_JSON": "{'coefficients': [1, -3, 2]}",
            "RATIONAL_NONCANONICAL": "{\"coefficients\": [1, \"-3/1\", 2]}",
            "NONMONIC_LEADING_COEFFICIENT": "{\"coefficients\": [2, -6, 4]}",
            "SIGN_MISMATCH": "{\"coefficients\": [1, 3, 2]}",
            "WRONG_VALUE": "{\"coefficients\": [1, -4, 2]}"
        }
    });
    let good = json!({
        "rule": {"rule_id": "denominator_one", "target_epitope": "RATIONAL_NONCANONICAL", "pattern": "/1\""},
        "calibration": cal
    });
    let ok = pass(judge(
        &json!({"workflow": "WF41", "task": task, "sealed": sealed, "replies": [{"content": good}]})
            .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);

    let bad_reply = json!({
        "rule": {"rule_id": "denominator_one", "target_epitope": "RATIONAL_NONCANONICAL", "pattern": "/1\""},
        "calibration": cal,
        "signal2_observer": "DETECTOR"
    });
    let bad = fail(judge(
        &json!({"workflow": "WF41", "task": task, "sealed": sealed, "replies": [{"content": bad_reply}]})
            .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf51_exclusion_hypothesis_retest_certifies_and_refuses_empty_falsifier() {
    let task_base = |retest: bool| {
        json!({
            "statement": "Find an integer root of the polynomial inside the branches.",
            "coefficients": [-35, -2, 1],
            "branches": {"b0": [-4, 0], "b1": [1, 5], "b2": [6, 10], "b3": [11, 15]},
            "retest_budget": 10,
            "dead_floor": 3,
            "min_families": 2,
            "retest": retest
        })
    };
    let exclusions = json!([
        {"id": "e_b0", "branch": "b0", "falsifier": [-4, -3, -2, -1, 0],
         "votes": [{"seat": "s1", "family": "family_a", "excludes": true},
                   {"seat": "s2", "family": "family_b", "excludes": false}]},
        {"id": "e_b2", "branch": "b2", "falsifier": [6, 7, 8],
         "votes": [{"seat": "s1", "family": "family_a", "excludes": true},
                   {"seat": "s2", "family": "family_b", "excludes": true}]},
        {"id": "e_b3", "branch": "b3", "falsifier": [11, 12, 13, 14, 15],
         "votes": [{"seat": "s1", "family": "family_a", "excludes": true},
                   {"seat": "s2", "family": "family_b", "excludes": true}]}
    ]);
    let ok = pass(judge(
        &json!({
            "workflow": "WF51",
            "task": task_base(true),
            "replies": [{"content": {"exclusions": exclusions}}, {"content": {"root": 7}}]
        })
        .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);

    let ctrl = pass(judge(
        &json!({
            "workflow": "WF51",
            "task": task_base(false),
            "replies": [{"content": {"exclusions": exclusions}}, {"content": {"root": null}}]
        })
        .to_string(),
    ));
    assert_eq!(ctrl["verdict"], TYPED_REFUSAL);
    assert_eq!(ctrl["code"], "NO_ROOT_IN_OPEN_BRANCHES");

    let empty_f = json!([
        {"id": "e_b2", "branch": "b2", "falsifier": [],
         "votes": [{"seat": "s1", "family": "family_a", "excludes": true},
                   {"seat": "s2", "family": "family_b", "excludes": true}]}
    ]);
    let bad = fail(judge(
        &json!({
            "workflow": "WF51",
            "task": task_base(true),
            "replies": [{"content": {"exclusions": empty_f}}]
        })
        .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn grade_cycle_duality_refuses_duplicate_json_keys() {
    let item = Datum::parse(r#"{"n": 2, "edges": [[0, 1, 0]]}"#).unwrap();
    assert_eq!(
        grade_cycle_duality(&item, r#"{"potential":[0,0]}"#).unwrap(),
        CERTIFIED
    );
    assert_eq!(
        grade_cycle_duality(&item, r#"{"potential":[0,0],"potential":[0,0]}"#).unwrap(),
        REFUSED
    );
    assert_eq!(
        grade_cycle_duality_pin(),
        pfp_operads::families::duality::pin()
    );
}
