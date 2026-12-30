//! Adversarial boundary, error-contract, and isolation regression probes for `aleph-ir`.
//!
//! `AuthorityEffect: None`.

use aleph_ir::application::corpus_ops::query_declarations;
use aleph_ir::domain::compress::{compress_under_demand, CompressInput};
use aleph_ir::domain::detect::{detect_cli_payload, DetectRecord, ExactRational};
use aleph_ir::domain::generalize::{anti_unify, canonical_condition, AntiUnifyOutcome};
use aleph_ir::domain::inventory::{
    canon_module, decide_artifact_reuse, fingerprint_dependencies, parse_git_tree_records,
    DependencyBuild, FingerprintNode, ReuseInputs,
};
use aleph_ir::domain::ir_keys::QueryFilter;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

fn aleph_ir_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_aleph-ir"))
}

fn c(name: &str) -> Value {
    json!(["c", [null, name], []])
}

fn app(f: Value, a: Value) -> Value {
    json!(["@", f, a])
}

#[test]
fn generalize_adversarial_bool_v_binder_escape_bijective_and_budget_boundaries() {
    let nat = c("Nat");

    // 1. JSON `["v", true]` rejected in right tree and inside nested `pi` / `let` / `proj`
    let hostile_trees = [
        json!(["lam", 0, nat.clone(), ["v", true]]),
        json!(["pi", 0, nat.clone(), ["v", true]]),
        json!(["let", false, nat.clone(), ["v", true], ["v", 0]]),
        json!(["proj", [null, "S"], 0, ["v", true]]),
        json!(["lam", 0, nat.clone(), ["v", -1]]),
        json!(["lam", 0, nat.clone(), ["v", 1.5]]),
    ];
    let valid_ref = json!(["lam", 0, nat.clone(), ["v", 0]]);
    for hostile in &hostile_trees {
        let AntiUnifyOutcome::Complete(res_l) =
            anti_unify(hostile, &valid_ref, false, None).unwrap()
        else {
            panic!("expected refusal outcome for left={hostile}");
        };
        assert_eq!(res_l.status, "refused", "left={hostile} must refuse");
        assert_eq!(res_l.refusal.as_deref(), Some("malformed-tree"));
        assert!(!res_l.certified);
        assert!(!res_l.proof_generalization);

        let AntiUnifyOutcome::Complete(res_r) =
            anti_unify(&valid_ref, hostile, false, None).unwrap()
        else {
            panic!("expected refusal outcome for right={hostile}");
        };
        assert_eq!(res_r.status, "refused", "right={hostile} must refuse");
        assert_eq!(res_r.refusal.as_deref(), Some("malformed-tree"));
    }

    // 2. Huge de Bruijn index escapes binder scope cleanly without panic/truncation
    let huge_v = json!(["lam", 0, nat.clone(), ["v", u64::MAX]]);
    let AntiUnifyOutcome::Complete(res_huge) =
        anti_unify(&huge_v, &valid_ref, false, None).unwrap()
    else {
        panic!("expected refusal for u64::MAX de Bruijn index");
    };
    assert_eq!(res_huge.status, "refused");
    assert_eq!(res_huge.refusal.as_deref(), Some("out-of-scope"));

    // 3. Binder escape (`capture`) inside `let` value and `let` body
    let let_val_capture_l = json!([
        "lam",
        0,
        nat.clone(),
        ["let", false, nat.clone(), ["v", 0], c("a")]
    ]);
    let let_val_capture_r = json!([
        "lam",
        0,
        nat.clone(),
        ["let", false, nat.clone(), c("b"), c("a")]
    ]);
    let AntiUnifyOutcome::Complete(res_lvc) =
        anti_unify(&let_val_capture_l, &let_val_capture_r, false, None).unwrap()
    else {
        panic!("expected refusal on let-value binder capture");
    };
    assert_eq!(res_lvc.status, "refused");
    assert_eq!(res_lvc.refusal.as_deref(), Some("capture"));

    // 4. Symmetric `--bijective-holes` direction (`f(a, b)` vs `f(c, c)`) must also refuse
    let f_ab = app(app(c("f"), c("a")), c("b"));
    let f_cc = app(app(c("f"), c("c")), c("c"));
    let AntiUnifyOutcome::Complete(res_sym_bij) = anti_unify(&f_ab, &f_cc, true, None).unwrap()
    else {
        panic!("expected refusal on reverse non-bijective holes");
    };
    assert_eq!(res_sym_bij.status, "refused");
    assert_eq!(
        res_sym_bij.refusal.as_deref(),
        Some("inconsistent-substitution")
    );

    // 5. `--max-holes 0`: identical trees succeed with 0 holes; differing trees hit budget (exit 13)
    let AntiUnifyOutcome::Complete(same_0) = anti_unify(&f_ab, &f_ab, false, Some(0)).unwrap()
    else {
        panic!("identical trees should succeed under max_holes=0");
    };
    assert_eq!(same_0.status, "proposed");
    assert_eq!(same_0.holes.len(), 0);

    let budget_0 = anti_unify(&f_ab, &f_cc, false, Some(0)).unwrap();
    assert!(matches!(
        budget_0,
        AntiUnifyOutcome::BudgetExhausted { holes_allocated: 0 }
    ));

    // 6. `canonical_condition` handles >5 binders (permutation budget) & dependent `True` binder
    let mut six_binders = c("Prop");
    for _ in 0..6 {
        six_binders = json!(["pi", 0, nat.clone(), six_binders]);
    }
    let err_budget = canonical_condition(&six_binders, 0).expect_err("6 binders exceed cap 5");
    assert_eq!(err_budget.code, "permutation-budget");

    // Dependent `True` hypothesis referenced by a later binder must NOT be dropped
    let dep_true = json!([
        "pi",
        0,
        c("True"),
        ["pi", 0, ["@", c("P"), ["v", 0]], ["@", c("Q"), ["v", 1]]]
    ]);
    let canon = canonical_condition(&dep_true, 0).expect("dependent True stays well-scoped");
    assert_eq!(canon.mapping.len(), 2);
    assert!(
        canon.mapping[0].is_some(),
        "referenced True binder must not be dropped"
    );
}

#[test]
fn detect_exact_fraction_3_over_2_and_truncation_recall_invariants() {
    let x = c("X");
    let ty = json!(["pi", 0, x, x]);
    // Rare subterm r1 appears in 2 records (df=2 -> 1/2), rare subterm r2 appears in 1? No, shared requires both!
    // Use 3 records: r_pair appears in 2 records (df=2 -> 1/2) and r_triple appears in 3 records? Wait:
    // Make 2 shared rare subterms with df=1? No, a subterm shared by left & right has df >= 2.
    // Share two subterms: sub_df2 (in 2 records, weight 1/2) and sub_df1? Wait: if sub_a is in 2 records (df=2 -> 1/2)
    // and sub_b is in 2 records? 1/2 + 1/2 = 1. Use 2 records for sub_a (df=2 -> 1/2) and 1? Wait:
    // If left & right share sub_a (df=2 -> 1/2) and sub_b (df=2 -> 1/2) and sub_c (df=2 -> 1/2): 1/2 + 1/2 + 1/2 = 3/2!
    let s1 = app(c("A.rare1"), c("A.k1"));
    let s2 = app(c("A.rare2"), c("A.k2"));
    let s3 = app(c("A.rare3"), c("A.k3"));
    let body_l = json!([
        "lam",
        0,
        c("X"),
        app(app(s1.clone(), s2.clone()), s3.clone())
    ]);
    let body_r = json!(["lam", 0, c("X"), app(app(s3, s2), s1)]);

    let recs = vec![
        DetectRecord {
            file: "out/Aleph/F.lean".to_owned(),
            name: "Aleph.l".to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: ty.clone(),
            body: Some(body_l),
            group: None,
            module: String::new(),
        },
        DetectRecord {
            file: "out/Math/G.lean".to_owned(),
            name: "Math.r".to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: ty.clone(),
            body: Some(body_r),
            group: None,
            module: String::new(),
        },
        DetectRecord {
            file: "out/Math/G.lean".to_owned(),
            name: "Math.extra".to_owned(),
            kind: "def".to_owned(),
            universe_count: 0,
            type_tree: ty,
            body: Some(json!(["lam", 0, c("X"), ["v", 0]])),
            group: None,
            module: String::new(),
        },
    ];

    let payload = detect_cli_payload(&recs, "cross", None, None, 4, None, None).unwrap();
    let val = serde_json::to_value(&payload).unwrap();
    let pair = val["candidate_pairs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| p["left"] == "Aleph.l" && p["right"] == "Math.r")
        .expect("pair Aleph.l / Math.r present");
    // Exact Fraction string "3/2" (not float 1.5)
    assert_eq!(pair["rarity_score"], json!("3/2"));
    assert!(!payload.omitted_establishes_inequivalence);
    assert!(!payload.incomplete_recall);

    // Truncating by max_scores = 1 sets incomplete_recall=true and keeps omitted_establishes_inequivalence=false
    let trunc = detect_cli_payload(&recs, "cross", None, None, 4, Some(1), None).unwrap();
    assert!(trunc.incomplete);
    assert!(trunc.incomplete_recall);
    assert!(!trunc.omitted_establishes_inequivalence);
    assert_eq!(trunc.omitted_pairs, 1);

    // ExactRational overflow check
    let huge = ExactRational::new(i128::MAX, 2).unwrap();
    assert!(huge.checked_add(ExactRational::new(1, 3).unwrap()).is_err());
}

#[test]
fn compress_adversarial_empty_carrier_no_repair_and_negative_budget() {
    // 1. Empty carrier does not panic and sets uniqueness_claimed=false
    let empty_in = CompressInput {
        carrier: Vec::new(),
        report: json!({}),
        demands: BTreeMap::new(),
        transitions: None,
        allow_repair: true,
        cost_budget: None,
        missing_policy: "reject".to_owned(),
    };
    let empty_rec = compress_under_demand(&empty_in).unwrap();
    assert_eq!(empty_rec.outcome, "ACCEPTED");
    assert_eq!(empty_rec.carrier_size, 0);
    assert!(!empty_rec.uniqueness_claimed);

    // 2. allow_repair = false on obstructed system refuses with witness & uniqueness_claimed = false
    let no_repair_in = CompressInput {
        carrier: vec![json!("a"), json!("b")],
        report: json!({"a": 0, "b": 0}),
        demands: BTreeMap::from([("need".to_owned(), json!({"a": 0, "b": 1}))]),
        transitions: None,
        allow_repair: false,
        cost_budget: None,
        missing_policy: "reject".to_owned(),
    };
    let refused_rec = compress_under_demand(&no_repair_in).unwrap();
    assert_eq!(refused_rec.outcome, "REFUSED");
    assert!(refused_rec.witness.is_some());
    assert!(!refused_rec.uniqueness_claimed);

    // 3. Negative cost_budget on obstructed repair refuses cleanly (and --strict-budget -> exit 13)
    let neg_budget_json = json!({
        "carrier": ["a", "b"],
        "report": {"a": 0, "b": 0},
        "demands": {"need": {"a": 0, "b": 1}},
        "transitions": null,
        "allow_repair": true,
        "cost_budget": -1.0,
        "missing_policy": "reject"
    });
    let dir = std::env::temp_dir().join(format!("aleph_ir_r4_adv_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let in_path = dir.join("neg_budget.json");
    std::fs::write(&in_path, serde_json::to_string(&neg_budget_json).unwrap()).unwrap();

    let out_strict = Command::new(aleph_ir_bin())
        .args([
            "compress",
            "--input",
            &in_path.to_string_lossy(),
            "--strict-budget",
        ])
        .output()
        .unwrap();
    assert_eq!(out_strict.status.code(), Some(13));
    let env: Value = serde_json::from_slice(&out_strict.stdout).unwrap();
    assert_eq!(env["outcome"], "budget_exhausted");
    assert_eq!(env["authority_effect"], "None");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn sqlite_ffi_nul_path_and_pure_inventory_without_git() {
    // SQLite FFI NUL byte in path must return clean EngineError without panic or UB
    let bad_db = PathBuf::from("bad\0path.sqlite");
    let err = query_declarations(
        &bad_db,
        &QueryFilter {
            name: None,
            module: None,
            contains: None,
            exact_key: None,
            type_key: None,
            kind: None,
            limit: 10,
        },
    )
    .expect_err("NUL byte DB path must return EngineError");
    assert_eq!(err.code, "invalid-db-path");

    // Pure inventory functions run with zero process spawning
    assert_eq!(canon_module("A.«B.C»"), "A.«B.C»");
    let nodes = BTreeMap::from([(
        "a".to_owned(),
        FingerprintNode {
            source_digest: "sa".to_owned(),
            edges: Vec::new(),
            certifiable: true,
            incomplete_reasons: Vec::new(),
        },
    )]);
    let fp = fingerprint_dependencies(&nodes).unwrap();
    assert_eq!(fp.values["a"].status, "complete");

    let reuse_in = ReuseInputs {
        compiler_version: "lean4.35.0".to_owned(),
        source_digest: "s".to_owned(),
        artifact_compiler: "lean4.35.0".to_owned(),
        artifact_source_digest: "s".to_owned(),
        package: "Aleph".to_owned(),
        closure_status: "complete".to_owned(),
        dependency_builds: vec![Some(DependencyBuild {
            module: Some("B".to_owned()),
            compile_status: Some("ok".to_owned()),
            closure_status: Some("complete".to_owned()),
            package: Some("Aleph".to_owned()),
            import_closure_digest: Some("fp".to_owned()),
        })],
    };
    assert!(decide_artifact_reuse(&reuse_in).unwrap().reuse);

    let (manifest, inv) =
        parse_git_tree_records("rev1", b"100644 blob abcdef1234\tFoo/Bar.lean\0").unwrap();
    assert_eq!(inv.sources, 1);
    assert!(manifest.contains("Foo/Bar.lean"));
}
