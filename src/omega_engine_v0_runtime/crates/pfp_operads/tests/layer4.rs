//! Layer 4 workflow families (`WF6`, `WF8`, `WF16`, `WF17`, `WF21`, `WF23`, `WF29`, `WF44`).
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:layer4-tests:v1

use pfp_operads::datum::Datum;
use pfp_operads::families::layer4::{commitment, seal_chain, sha256_bytes};
use pfp_operads::families::{judge, next, CERTIFIED, REFUSED};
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
fn wf06_dialect_sweep_certifies_and_refuses_query_mutation() {
    let items = json!([
        {"id": "i1", "A": [[1, 2], [3, 4]], "b": [5, 6]},
        {"id": "i2", "A": [[1, 1], [2, 2]], "b": [1, 3]}
    ]);
    let plain = json!({"name": "plain"});
    let swapped = json!({"name": "swapped", "row_perm": [1, 0], "col_perm": [1, 0], "row_scale": [3, "-1/2"]});
    let st = "Solve A x = b exactly or refuse with a code.";
    let task = json!({"statement": st, "items": items, "dialects": [plain, swapped]});
    let refuse = json!({"refusal": "UNRESOLVED_INCONSISTENT"});
    let replies = json!([
        {"content": {"answer": [-4, "9/2"]}},
        {"content": {"answer": ["9/2", -4]}},
        {"content": refuse},
        {"content": refuse}
    ]);

    let turn0 = pass(next(
        &json!({"workflow": "WF6", "task": task, "replies": []}).to_string(),
    ));
    assert_eq!(turn0["ask"]["stage"], "i1:plain");

    let report = pass(judge(
        &json!({"workflow": "WF6", "task": task, "replies": replies}).to_string(),
    ));
    assert_eq!(report["verdict"], CERTIFIED);
    assert_eq!(report["code"], "SWEEP_GRADED");
    assert_eq!(report["detail"]["acceptance"]["plain"], 1);
    assert_eq!(report["detail"]["acceptance"]["swapped"], 1);

    let zero = json!({"name": "zero_row", "row_scale": [0, 1]});
    let bad_task = json!({"statement": st, "items": items, "dialects": [{"name": "plain"}, zero]});
    let turn_bad = pass(next(
        &json!({"workflow": "WF6", "task": bad_task, "replies": []}).to_string(),
    ));
    assert_eq!(turn_bad["ask"], Value::Null);
    let bad_report = fail(judge(
        &json!({"workflow": "WF6", "task": bad_task, "replies": []}).to_string(),
    ));
    assert_eq!(bad_report["verdict"], REFUSED);
    assert_eq!(bad_report["code"], "DIALECT_CHANGES_QUERY");
}

#[test]
fn wf08_staged_sealed_packets_certifies_and_detects_tamper() {
    let q = "<<Q>>Solve A x = b for x with A = [[2, 1], [1, 3]], b = [3, 5].<</Q>>";
    let task_val = json!({"statement": format!("{q} Work in three sealed stages."), "A": [[2, 1], [1, 3]], "b": [3, 5]});
    let task_datum = Datum::parse(&task_val.to_string()).unwrap();
    let payloads_json = [
        json!([[1, 0, "4/5"], [0, 1, "7/5"]]),
        json!(["4/5", "7/5"]),
        json!([0, 0]),
    ];
    let payloads_datum: Vec<Datum> = payloads_json
        .iter()
        .map(|p| Datum::parse(&p.to_string()).unwrap())
        .collect();
    let chain = seal_chain(&task_datum, &payloads_datum);
    let stages = ["eliminate", "solve", "residual"];
    let packets: Vec<Value> = stages
        .iter()
        .enumerate()
        .map(|(i, s)| {
            json!({"content": {
                "stage": s,
                "carry": q,
                "payload": payloads_json[i],
                "prev": chain[i],
                "seal": chain[i + 1],
            }})
        })
        .collect();

    let report = pass(judge(
        &json!({"workflow": "WF8", "task": task_val, "replies": packets}).to_string(),
    ));
    assert_eq!(report["verdict"], CERTIFIED);
    assert_eq!(report["code"], "SEALED_PIPELINE");

    let mut tampered = packets[..2].to_vec();
    tampered[1]["content"]["payload"] = json!(["1", "1/3"]);
    let bad = fail(judge(
        &json!({"workflow": "WF8", "task": task_val, "replies": tampered}).to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
    assert_eq!(bad["code"], "SEAL_MISMATCH");
}

#[test]
fn wf16_substrate_crosswalk_certifies_and_refuses_bad_sign() {
    let task = json!({
        "statement": "Map the graph cochain onto the incidence matrix.",
        "edges": [["a", "b"], ["b", "c"], ["c", "d"], ["d", "a"]],
        "c": [1, -1, 1, -1],
        "D": [[0, -1, 0, 1], [1, 0, -1, 0], [0, -1, 1, 0], [1, 0, 0, -1]],
        "y": [-1, 1, -1, 1]
    });
    let f1 = json!({"vertex_col": {"a": 2, "b": 0, "c": 3, "d": 1}, "edge_row": {"0": [1, 1], "1": [3, -1], "2": [0, -1], "3": [2, 1]}});
    let ok = pass(judge(
        &json!({"workflow": "WF16", "task": task, "replies": [{"content": {"crosswalks": [f1]}}]})
            .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CROSSWALK_PRESERVED");

    let bad = json!({"vertex_col": {"a": 2, "b": 0, "c": 3, "d": 1}, "edge_row": {"0": [1, 1], "1": [3, -1], "2": [0, 1], "3": [2, 1]}});
    let refused_rep = fail(judge(
        &json!({"workflow": "WF16", "task": task, "replies": [{"content": {"crosswalks": [bad]}}]})
            .to_string(),
    ));
    assert_eq!(refused_rep["verdict"], REFUSED);
}

#[test]
fn wf17_witnessed_difference_certifies_and_refuses_non_separating() {
    let tr = json!([
        ["p0", "a", "p1"],
        ["p1", "b", "p2"],
        ["p1", "c", "p3"],
        ["q0", "a", "q1"],
        ["q0", "a", "q2"],
        ["q1", "b", "q3"],
        ["q2", "c", "q4"],
        ["r0", "a", "r1"],
        ["r1", "b", "r2"],
        ["s0", "a", "s1"],
        ["s0", "a", "s2"],
        ["s1", "b", "s3"],
        ["s2", "b", "s4"]
    ]);
    let task = json!({"statement": "Claim differences and equivalences.", "transitions": tr});
    let diff = json!({"kind": "difference", "left": "p0", "right": "q0", "witness": ["dia", "a", ["and", ["dia", "b", "tt"], ["dia", "c", "tt"]]]});
    let equiv = json!({"kind": "equivalence", "left": "r0", "right": "s0", "certificate": [["r0", "s0"], ["r1", "s1"], ["r1", "s2"], ["r2", "s3"], ["r2", "s4"]]});
    let ok = pass(judge(&json!({"workflow": "WF17", "task": task, "replies": [{"content": {"claims": [diff, equiv]}}]}).to_string()));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CLAIMS_WITNESSED");

    let weak = json!({"kind": "difference", "left": "p0", "right": "q0", "witness": ["dia", "a", ["dia", "b", "tt"]]});
    let bad = fail(judge(
        &json!({"workflow": "WF17", "task": task, "replies": [{"content": {"claims": [weak]}}]})
            .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf21_structural_prompt_rewriting_certifies_and_blocks_fence_mutation_or_leak() {
    let st = "Please read the task.\n<<Q>>Compute det(M) for M = [[12, 5], [7, 263]].<</Q>>\n<<OUT>>Reply as {\"answer\": <int>}.<</OUT>>\nPlease be concise.";
    let task = json!({"statement": st, "matrix": [[12, 5], [7, 263]]});
    let sealed = json!({"answer_key": 3121});
    let tail = st.find("Please be concise.").unwrap();
    let clean = json!({"edits": [
        {"lhs": "Please read the task.", "rhs": "Read the task below.", "at": 0},
        {"lhs": "Please be concise.", "rhs": "Keep the reply short.", "at": tail}
    ]});
    let ok = pass(judge(
        &json!({
            "workflow": "WF21",
            "task": task,
            "sealed": sealed,
            "replies": [{"content": clean}, {"content": {"answer": 3121}}]
        })
        .to_string(),
    ));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "REWRITE_CERTIFIED");

    let leak =
        json!({"edits": [{"lhs": "Please be concise.", "rhs": "Hint: it is 3121.", "at": tail}]});
    let leaked_rep = fail(judge(
        &json!({
            "workflow": "WF21",
            "task": task,
            "sealed": sealed,
            "replies": [{"content": leak}]
        })
        .to_string(),
    ));
    assert_eq!(leaked_rep["verdict"], REFUSED);
    assert_eq!(leaked_rep["code"], "ANSWER_KEY_LEAK");
}

#[test]
fn wf23_custody_audit_certifies_and_catches_base64_leak() {
    let task = json!({"statement": "Submit the participant packet and the judge run record."});
    let src = "def check(answer):\r\n    return answer == det([[12, 5], [7, 263]])\r\n";
    let key = "stdout-key-wf23";
    let recorded = sha256_bytes(src.replace("\r\n", "\n").as_bytes());
    let f_task = "Compute det(M) for M = [[12, 5], [7, 263]].";
    let f_fmt = "Reply with one integer.";
    let line = "ITEM det2 PASS";
    let tag = commitment(key, &Datum::text(line));
    let manifest = json!({
        "task.txt": sha256_bytes(f_task.as_bytes()),
        "format.txt": sha256_bytes(f_fmt.as_bytes()),
    });
    let sealed = json!({
        "expected_answer": 3121,
        "checker_source": src,
        "recorded_checker_sha256": recorded,
        "stdout_key": key,
        "manifest": manifest,
    });
    let good = json!({
        "participant": {"task.txt": f_task, "format.txt": f_fmt},
        "run": {"executed_checker_sha256": recorded, "stdout": [{"line": line, "tag": tag}]}
    });
    let ok = pass(judge(&json!({"workflow": "WF23", "task": task, "sealed": sealed, "replies": [{"content": good}]}).to_string()));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CUSTODY_INTACT");

    let b64_note = "cache: MzEyMQ==";
    let mut leak_manifest = manifest.clone();
    leak_manifest["notes.txt"] = json!(sha256_bytes(b64_note.as_bytes()));
    let mut leak_sealed = sealed.clone();
    leak_sealed["manifest"] = leak_manifest;
    let leaky = json!({
        "participant": {"task.txt": f_task, "format.txt": f_fmt, "notes.txt": b64_note},
        "run": {"executed_checker_sha256": recorded, "stdout": [{"line": line, "tag": tag}]}
    });
    let bad = fail(judge(&json!({"workflow": "WF23", "task": task, "sealed": leak_sealed, "replies": [{"content": leaky}]}).to_string()));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf29_checker_synthesis_certifies_and_refuses_false_rejection() {
    let task = json!({
        "statement": "Write a checker.",
        "edges": [["a", "b"], ["b", "c"], ["c", "a"], ["c", "d"]],
        "min_kill_rate": "4/5",
        "valid": [
            {"c": [1, 2, -3, 4], "phi": {"a": 0, "b": 1, "c": 3, "d": 7}},
            {"c": [1, 2, -3, 4], "phi": {"a": 5, "b": 6, "c": 8, "d": 12}}
        ]
    });
    let sealed = json!({"mutants": [
        {"c": [1, 2, -3, 4], "phi": {"a": 0, "b": 2, "c": 3, "d": 7}},
        {"c": [1, 2, -2, 4], "phi": {"a": 0, "b": 1, "c": 3, "d": 7}},
        {"c": [1, 2, -3, 4], "phi": {"a": 0, "b": 1, "c": 3}},
        {"c": [1, 2, -3, 4, 0], "phi": {"a": 0, "b": 1, "c": 3, "d": 7}},
        {"c": [1, 2, -3, 4], "phi": {"a": 0, "b": 0, "c": 0, "d": 0}}
    ]});
    let ok = pass(judge(&json!({
        "workflow": "WF29",
        "task": task,
        "sealed": sealed,
        "replies": [{"content": {"checker": ["and", "c_length_matches", "phi_covers_vertices", "coboundary_matches"]}}]
    }).to_string()));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CHECKER_ACCEPTED");

    let bad = fail(judge(
        &json!({
            "workflow": "WF29",
            "task": task,
            "sealed": sealed,
            "replies": [{"content": {"checker": ["and", "phi_root_zero", "coboundary_matches"]}}]
        })
        .to_string(),
    ));
    assert_eq!(bad["verdict"], REFUSED);
}

#[test]
fn wf44_exact_certificate_presets_certifies_and_refuses_decimal() {
    let rat = json!({"schema": "canonical_rational", "statement": "Solve A x = b.", "A": [[2, 1], [1, 3]], "b": [3, 5]});
    let ok = pass(judge(&json!({
        "workflow": "WF44",
        "task": rat,
        "replies": [{"content": {"schema": "canonical_rational", "certificate": {"x": ["4/5", "7/5"]}}}]
    }).to_string()));
    assert_eq!(ok["verdict"], CERTIFIED);
    assert_eq!(ok["code"], "CERTIFICATE_VALID");

    let non_canon = fail(judge(&json!({
        "workflow": "WF44",
        "task": rat,
        "replies": [{"content": {"schema": "canonical_rational", "certificate": {"x": ["8/10", "7/5"]}}}]
    }).to_string()));
    assert_eq!(non_canon["verdict"], REFUSED);
}
