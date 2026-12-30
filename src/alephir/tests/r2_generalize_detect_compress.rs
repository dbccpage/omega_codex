//! Integration and CLI contract tests for Milestone 2 (`generalize`, `detect`, `compress`).
//!
//! AuthorityEffect: None.

use aleph_ir::application::corpus_ops::ingest_jsonl;
use aleph_ir::application::corpus_ops::IngestConfig;
use aleph_ir::domain::compress::{compress_under_demand, CompressInput};
use aleph_ir::domain::detect::{alias_whitelist_from_text, detect_cli_payload, DetectRecord};
use aleph_ir::domain::expr::Budget;
use aleph_ir::domain::generalize::{
    anti_unify, canonical_condition, substitute, supplied_generator_control, transport_certificate,
    AntiUnifyOutcome,
};
use aleph_ir::outcome::MathematicalOutcome;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::Cursor;
use std::path::PathBuf;
use std::process::Command;

fn aleph_ir_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_aleph-ir"))
}

fn c(name: &str) -> Value {
    json!(["c", aleph_ir::domain::detect::name_tree(name), []])
}

fn app(f: Value, a: Value) -> Value {
    json!(["@", f, a])
}

#[test]
fn generalize_cli_envelope_raw_and_max_holes_budget() {
    let left = app(app(c("f"), c("a")), c("c"));
    let right = app(app(c("f"), c("b")), c("d"));
    let l_str = serde_json::to_string(&left).unwrap();
    let r_str = serde_json::to_string(&right).unwrap();

    // Enveloped accepted (exit 0)
    let out = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "anti-unify",
            "--left-json",
            &l_str,
            "--right-json",
            &r_str,
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0));
    let env: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(env["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(env["authority_effect"], "None");
    assert_eq!(env["outcome"], "accepted");
    assert_eq!(env["payload"]["certified"], false);
    assert_eq!(env["payload"]["proof_generalization"], false);
    assert_eq!(env["payload"]["holes"].as_array().unwrap().len(), 2);

    // BudgetExhausted on --max-holes 1 (exit 13)
    let budget = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "anti-unify",
            "--left-json",
            &l_str,
            "--right-json",
            &r_str,
            "--max-holes",
            "1",
        ])
        .output()
        .unwrap();
    assert_eq!(budget.status.code(), Some(13));
    let b_env: Value = serde_json::from_slice(&budget.stdout).unwrap();
    assert_eq!(b_env["outcome"], "budget_exhausted");
    assert_eq!(b_env["payload"]["budget_kind"], "max_holes");

    // Refused on bool de Bruijn index (exit 11)
    let bool_out = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "anti-unify",
            "--left-json",
            r#"["lam",0,["c",[null,"Nat"],[]],["v",true]]"#,
            "--right-json",
            r#"["lam",0,["c",[null,"Nat"],[]],["v",1]]"#,
        ])
        .output()
        .unwrap();
    assert_eq!(bool_out.status.code(), Some(11));
    let r_env: Value = serde_json::from_slice(&bool_out.stdout).unwrap();
    assert_eq!(r_env["outcome"], "refused");
    assert_eq!(r_env["payload"]["code"], "malformed-tree");

    // Raw mode emits un-enveloped domain dict
    let raw_out = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "anti-unify",
            "--left-json",
            &l_str,
            "--right-json",
            &r_str,
            "--raw",
        ])
        .output()
        .unwrap();
    assert_eq!(raw_out.status.code(), Some(0));
    let raw_val: Value = serde_json::from_slice(&raw_out.stdout).unwrap();
    assert_eq!(raw_val["status"], "proposed");
    assert!(raw_val["reconstructs"].as_bool().unwrap());
}

#[test]
fn generalize_supplied_control_and_conditions_db_roundtrip() {
    let tmpl = json!(["lam", 0, c("Nat"), app(c("f"), json!(["hole", "h0"]))]);
    let t0 = BTreeMap::from([("h0".to_owned(), c("a"))]);
    let t1 = BTreeMap::from([("h0".to_owned(), c("b"))]);
    let orig0 = json!(["lam", 0, c("Nat"), app(c("f"), c("a"))]);
    let orig1 = json!(["lam", 0, c("Nat"), app(c("f"), c("b"))]);
    let sup = supplied_generator_control(&tmpl, &[t0.clone(), t1], &[orig0.clone(), orig1]);
    assert_eq!(sup.status, "accepted");
    assert!(!sup.discovered);
    assert!(!sup.certified);
    assert_eq!(substitute(&tmpl, &t0).unwrap(), orig0);

    // Conditions DB indexing + query round-trip
    let dir = std::env::temp_dir().join(format!("aleph_ir_r2_cond_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let db_path = dir.join("cond.sqlite");

    let eq0 = json!(["c", [null, "Eq"], [["0"]]]);
    let t_left = json!([
        "pi",
        0,
        c("Nat"),
        [
            "pi",
            0,
            c("Bool"),
            ["@", ["@", ["@", eq0, c("Bool")], ["v", 0]], ["v", 0]]
        ]
    ]);
    let t_right = json!([
        "pi",
        0,
        c("Bool"),
        [
            "pi",
            0,
            c("True"),
            [
                "pi",
                0,
                c("Nat"),
                ["@", ["@", ["@", eq0, c("Bool")], ["v", 2]], ["v", 2]]
            ]
        ]
    ]);
    assert!(canonical_condition(&t_left, 0).is_ok());
    assert!(transport_certificate(&t_left, &t_right).is_ok());

    let corpus = format!(
        "{}\n{}\n",
        json!({
            "module": "M",
            "name": "M.left",
            "kind": "theorem",
            "level_params": [],
            "type_tree": t_left,
            "body_tree": null,
        }),
        json!({
            "module": "M",
            "name": "M.right",
            "kind": "theorem",
            "level_params": [],
            "type_tree": t_right,
            "body_tree": null,
        }),
    );
    let ing = ingest_jsonl(
        Cursor::new(corpus),
        &IngestConfig {
            db_path: db_path.clone(),
            compiler_identity: "4.35.0".to_owned(),
            exporter_identity: "ExportIR".to_owned(),
            proof_body_policy: "omitted".to_owned(),
            package: "pkg".to_owned(),
            source_sha256: "s".to_owned(),
            owner: String::new(),
            batch_size: 10,
            resume: true,
            budget: Budget::unbounded(),
        },
    )
    .unwrap();
    assert!(matches!(ing, MathematicalOutcome::Accepted(_)));

    let idx_out = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "index-conditions",
            "--db",
            &db_path.to_string_lossy(),
        ])
        .output()
        .unwrap();
    assert_eq!(idx_out.status.code(), Some(0));
    let idx_env: Value = serde_json::from_slice(&idx_out.stdout).unwrap();
    assert_eq!(idx_env["payload"]["declarations_indexed"], 2);
    assert_eq!(idx_env["payload"]["transport_pairs_inserted"], 1);

    let q_out = Command::new(aleph_ir_bin())
        .args([
            "generalize",
            "--mode",
            "query-conditions",
            "--db",
            &db_path.to_string_lossy(),
            "--kind",
            "extra-true",
            "--name",
            "M.left",
        ])
        .output()
        .unwrap();
    assert_eq!(q_out.status.code(), Some(0));
    let q_env: Value = serde_json::from_slice(&q_out.stdout).unwrap();
    let hits = q_env["payload"].as_array().unwrap();
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0]["name"], "M.right");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn detect_cli_indexed_budget_and_alias_parity() {
    let dir = std::env::temp_dir().join(format!("aleph_ir_r2_detect_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let jsonl_path = dir.join("records.jsonl");
    let ty = json!(["pi", 0, c("X"), c("X")]);
    let mut lines = Vec::new();
    for i in 0..3 {
        lines.push(
            json!([
                "out/Aleph/F.lean",
                format!("Aleph.f{i}"),
                "def",
                0,
                ty,
                [
                    "lam",
                    0,
                    c("X"),
                    ["@", ["@", c("A.alias"), c(&format!("A.tag{i}"))], ["v", 0]]
                ]
            ])
            .to_string(),
        );
        lines.push(
            json!([
                "out/Math/G.lean",
                format!("Math.g{i}"),
                "def",
                0,
                ty,
                [
                    "lam",
                    0,
                    c("X"),
                    ["@", ["@", c("A.real"), c(&format!("A.tag{i}"))], ["v", 0]]
                ]
            ])
            .to_string(),
        );
    }
    std::fs::write(&jsonl_path, lines.join("\n") + "\n").unwrap();

    let alias_path = dir.join("aliases.txt");
    std::fs::write(&alias_path, "A.alias -> A.real\n").unwrap();
    let wl = alias_whitelist_from_text("A.alias -> A.real\n").unwrap();
    let recs: Vec<DetectRecord> = lines
        .iter()
        .map(|l| DetectRecord::from_json_value(&serde_json::from_str(l).unwrap()).unwrap())
        .collect();
    let direct = detect_cli_payload(&recs, "cross", Some(4), Some(&wl), 4, Some(20), None).unwrap();
    assert_eq!(direct.total_pairs, 9);
    assert_eq!(direct.emitted_pairs, 4);
    assert_eq!(direct.omitted_pairs, 5);
    assert!(direct.incomplete);
    assert!(direct.incomplete_recall);
    assert!(!direct.omitted_establishes_inequivalence);
    assert!(direct
        .candidate_pairs
        .iter()
        .any(|p| p.same_body_after_alias));

    let out_file = dir.join("detect_out.json");
    let cli = Command::new(aleph_ir_bin())
        .args([
            "detect",
            &jsonl_path.to_string_lossy(),
            "--mode",
            "cross",
            "--max-pairs-per-bucket",
            "4",
            "--aliases",
            &alias_path.to_string_lossy(),
            "--out",
            &out_file.to_string_lossy(),
            "--raw",
        ])
        .output()
        .unwrap();
    assert_eq!(cli.status.code(), Some(0));
    let written: Value =
        serde_json::from_str(&std::fs::read_to_string(&out_file).unwrap()).unwrap();
    assert_eq!(written["total_pairs"], 9);
    // Alias-expanded same-body postings retrieve the three alias-equal pairs
    // first; the fourth score unit is charged to a duplicate rare-subterm hit.
    assert_eq!(written["emitted_pairs"], 3);
    assert_eq!(written["omitted_pairs"], 6);
    let emitted = written["candidate_pairs"].as_array().unwrap();
    assert!(emitted.iter().all(|p| p["same_body_after_alias"] == true));
    assert_eq!(written["omitted_establishes_inequivalence"], false);
    assert_eq!(written["authority_effect"], "None");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn compress_cli_raw_envelope_and_strict_budget_exit_codes() {
    let dir = std::env::temp_dir().join(format!("aleph_ir_r2_compress_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let in_path = dir.join("compress.json");

    let payload = json!({
        "carrier": ["a", "b", "c"],
        "report": {"a": 0, "b": 0, "c": 1},
        "demands": {"tag": {"a": 0, "b": 0, "c": 1}},
        "transitions": {"step": {"a": "c", "b": "b", "c": "c"}},
        "allow_repair": true,
        "cost_budget": 0.0,
        "missing_policy": "reject"
    });
    std::fs::write(&in_path, serde_json::to_string(&payload).unwrap()).unwrap();

    // --raw emits CompressionReceipt directly with exit 0
    let raw = Command::new(aleph_ir_bin())
        .args(["compress", "--input", &in_path.to_string_lossy(), "--raw"])
        .output()
        .unwrap();
    assert_eq!(raw.status.code(), Some(0));
    let receipt: Value = serde_json::from_slice(&raw.stdout).unwrap();
    assert_eq!(
        receipt["schema"],
        "aleph_ir.use_cases.omega_compression_receipt/v1"
    );
    assert_eq!(receipt["outcome"], "REFUSED");
    assert_eq!(receipt["repair_cost"], 1.0);
    assert_eq!(receipt["uniqueness_claimed"], false);

    // Default envelope maps cost overrun without --strict-budget to refused (exit 11)
    let refused = Command::new(aleph_ir_bin())
        .args(["compress", "--input", &in_path.to_string_lossy()])
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(11));

    // --strict-budget maps cost overrun to budget_exhausted (exit 13)
    let strict = Command::new(aleph_ir_bin())
        .args([
            "compress",
            "--input",
            &in_path.to_string_lossy(),
            "--strict-budget",
        ])
        .output()
        .unwrap();
    assert_eq!(strict.status.code(), Some(13));
    let s_env: Value = serde_json::from_slice(&strict.stdout).unwrap();
    assert_eq!(s_env["outcome"], "budget_exhausted");

    // --cost-budget 2.0 override repairs with residual and exits 0
    let ok = Command::new(aleph_ir_bin())
        .args([
            "compress",
            "--input",
            &in_path.to_string_lossy(),
            "--cost-budget",
            "2.0",
        ])
        .output()
        .unwrap();
    assert_eq!(ok.status.code(), Some(0));
    let ok_env: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(ok_env["outcome"], "accepted");
    assert_eq!(ok_env["payload"]["outcome"], "REPAIRED_WITH_RESIDUAL");

    // Also verify library anti_unify sanity
    let AntiUnifyOutcome::Complete(au) = anti_unify(&c("Nat"), &c("Int"), false, None).unwrap()
    else {
        panic!("expected complete");
    };
    assert_eq!(au.status, "proposed");

    // Verify library compress_under_demand unresolved path
    let unres_in = CompressInput {
        carrier: vec![json!("a"), json!("b")],
        report: json!({"a": 0, "b": 0}),
        demands: BTreeMap::new(),
        transitions: Some(BTreeMap::from([("step".to_owned(), json!({"a": "b"}))])),
        allow_repair: true,
        cost_budget: None,
        missing_policy: "unresolved".to_owned(),
    };
    let unres = compress_under_demand(&unres_in).unwrap();
    assert_eq!(unres.outcome, "UNRESOLVED");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn r2_cli_exit_codes_unresolved_envelope_and_errors() {
    use std::io::Write;
    use std::process::Stdio;

    let run_stdin = |args: &[&str], stdin_data: &str| -> (i32, Value) {
        let mut child = Command::new(aleph_ir_bin())
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut stdin = child.stdin.take().unwrap();
        let owned = stdin_data.to_owned();
        let writer = std::thread::spawn(move || {
            let _ = stdin.write_all(owned.as_bytes());
            let _ = stdin.flush();
        });
        let out = child.wait_with_output().unwrap();
        writer.join().unwrap();
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        (out.status.code().unwrap(), v)
    };

    // 1. compress CLI exit 12 (unresolved) via stdin
    let unres_json = json!({
        "carrier": ["a", "b"],
        "report": {"a": 0, "b": 0},
        "demands": {},
        "transitions": {"step": {"a": "b"}},
        "allow_repair": true,
        "cost_budget": null,
        "missing_policy": "unresolved"
    })
    .to_string();
    let (code, env) = run_stdin(&["compress", "--input", "-"], &unres_json);
    assert_eq!(code, 12);
    assert_eq!(env["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(env["authority_effect"], "None");
    assert_eq!(env["outcome"], "unresolved");

    // 2. compress CLI exit 2 on malformed JSON
    let (code, err) = run_stdin(&["compress", "--input", "-"], "{not-json");
    assert_eq!(code, 2);
    assert_eq!(err["error"]["code"], "usage");

    // 3. detect CLI default EngineEnvelope (exit 0) and malformed JSONL (exit 2)
    let det_row = json!([
        "out/Aleph/F.lean",
        "Aleph.f",
        "def",
        0,
        ["pi", 0, c("X"), c("X")],
        ["lam", 0, c("X"), ["v", 0]]
    ])
    .to_string();
    let (code, env) = run_stdin(&["detect", "-", "--mode", "cross"], &(det_row + "\n"));
    assert_eq!(code, 0);
    assert_eq!(env["schema"], "aleph_ir.engine_result/v1");
    assert_eq!(env["authority_effect"], "None");
    assert_eq!(env["outcome"], "accepted");
    assert_eq!(env["payload"]["omitted_establishes_inequivalence"], false);

    let (code, err) = run_stdin(&["detect", "-"], "{not-jsonl\n");
    assert_eq!(code, 2);
    assert_eq!(err["error"]["code"], "malformed-json");

    // 4. generalize transport-cert refusal (exit 11) and unknown --mode (exit 2)
    let eq0 = json!(["c", [null, "Eq"], [["0"]]]);
    let t_left = json!([
        "pi",
        0,
        c("Nat"),
        ["@", ["@", ["@", eq0, c("Nat")], ["v", 0]], ["v", 0]]
    ]);
    let t_right = json!([
        "pi",
        0,
        c("Bool"),
        ["@", ["@", ["@", eq0, c("Bool")], ["v", 0]], ["v", 0]]
    ]);
    let (code, env) = run_stdin(
        &[
            "generalize",
            "--mode",
            "transport-cert",
            "--left-json",
            &serde_json::to_string(&t_left).unwrap(),
            "--right-json",
            &serde_json::to_string(&t_right).unwrap(),
        ],
        "",
    );
    assert_eq!(code, 11);
    assert_eq!(env["outcome"], "refused");

    let (code, err) = run_stdin(&["generalize", "--mode", "no-such-mode"], "");
    assert_eq!(code, 2);
    assert_eq!(err["error"]["code"], "usage");
}
