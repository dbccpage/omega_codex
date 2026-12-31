//! Phase 09 (TARGET 009): `aleph-ir mine-schemas` through the CLI, on the
//! frozen Phase 08 export (train = `base.jsonl`, held-out = `use.jsonl`) and
//! on small synthetic corpora.
//!
//! AuthorityEffect: None.

use std::path::{Path, PathBuf};
use std::process::Command;

use aleph_ir::domain::schema_codec::{decode, EntryBody};
use aleph_ir::domain::schema_mine::instantiate;
use serde_json::{json, Value};

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase08")
        .join(name)
        .to_str()
        .unwrap()
        .to_owned()
}

fn tmp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alephir_r14_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run_raw(args: &[&str]) -> (i32, Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir")).args(args).output().unwrap();
    (out.status.code().unwrap_or(-1), serde_json::from_slice(&out.stdout).unwrap())
}

fn run(args: &[&str]) -> Value {
    let (code, v) = run_raw(args);
    assert_eq!(code, 0, "{args:?}: {v}");
    assert_eq!(v["outcome"], "accepted", "{v}");
    v["payload"].clone()
}

fn write_jsonl(dir: &Path, name: &str, rows: &[Value]) -> String {
    let p = dir.join(name);
    let text: String = rows.iter().map(|r| format!("{r}\n")).collect();
    std::fs::write(&p, text).unwrap();
    p.to_str().unwrap().to_owned()
}

fn c(n: &str) -> Value {
    json!(["c", [null, n], []])
}
fn app(f: Value, x: Value) -> Value {
    json!(["@", f, x])
}
fn rec(name: &str, levels: usize, ty: Value) -> Value {
    let lp: Vec<String> = (0..levels).map(|i| format!("u{i}")).collect();
    json!({"name": name, "kind": "theorem", "level_params": lp, "type_tree": ty})
}

/// `∀ x : T, P (f x) (g k)` with head symbols varied: generalizable only with
/// composite holes and differing heads.
fn family(i: usize) -> Value {
    json!(["pi", 0, c("T"), app(app(c("P"), app(c(&format!("f{}", i % 3)), json!(["v", 0]))), app(c("g"), c(&format!("k{i}"))))])
}

#[test]
fn split_is_required() {
    let (code, v) = run_raw(&["mine-schemas", "--train", &fixture("base.jsonl")]);
    assert_eq!(code, 11);
    assert_eq!(v["payload"]["code"], "split-required");
}

#[test]
fn frozen_phase08_export_reconstructs_exactly_and_archives_decode() {
    let out = tmp("p08");
    let p = run(&[
        "mine-schemas",
        "--train",
        &fixture("base.jsonl"),
        "--heldout",
        &fixture("use.jsonl"),
        "--out",
        out.to_str().unwrap(),
        "--min-weight",
        "2",
    ]);
    for split in ["train", "heldout"] {
        assert_eq!(p[split]["reconstructed_exactly"], p[split]["statements"], "{split}");
    }
    // Decode the written archives independently and rebuild every statement.
    let recs: Vec<Value> = std::fs::read_to_string(fixture("use.jsonl"))
        .unwrap()
        .lines()
        .map(|l| serde_json::from_str(l).unwrap())
        .collect();
    let a = decode(&std::fs::read(out.join("heldout.schemas.asd")).unwrap()).unwrap();
    // Review 1872 F8: held-out twins of training statements and ill-scoped
    // statements are counted, never archived.
    let h = &p["heldout"];
    let skipped = h["cross_split_twins"].as_u64().unwrap() + h["invalid_statements"].as_u64().unwrap();
    assert_eq!(a.entries.len() as u64, h["statements"].as_u64().unwrap());
    assert_eq!(a.entries.len() as u64 + skipped, recs.len() as u64);
    let by_name: std::collections::BTreeMap<&str, &Value> =
        recs.iter().map(|r| (r["name"].as_str().unwrap(), r)).collect();
    for e in &a.entries {
        let r = by_name[e.name.as_str().unwrap()];
        let t = match &e.body {
            EntryBody::Literal(t) => t.clone(),
            EntryBody::Instance { schema, subst } => instantiate(&a.schemas[*schema], subst, e.level_count).unwrap(),
        };
        assert_eq!(&t, &r["type_tree"]);
        assert_eq!(e.name, r["name"]);
    }
    // Deterministic: a second run writes byte-identical archives.
    let out2 = tmp("p08b");
    run(&["mine-schemas", "--train", &fixture("base.jsonl"), "--heldout", &fixture("use.jsonl"), "--out", out2.to_str().unwrap(), "--min-weight", "2"]);
    for f in ["train.schemas.asd", "heldout.schemas.asd", "heldout.baseline.asd"] {
        assert_eq!(std::fs::read(out.join(f)).unwrap(), std::fs::read(out2.join(f)).unwrap(), "{f}");
    }
}

#[test]
fn held_out_family_matches_mined_schema() {
    let d = tmp("fam");
    let train: Vec<Value> = (0..12).map(|i| rec(&format!("t{i}"), 0, family(i))).collect();
    let held: Vec<Value> = (12..20).map(|i| rec(&format!("h{i}"), 0, family(i))).collect();
    let t = write_jsonl(&d, "train.jsonl", &train);
    let h = write_jsonl(&d, "held.jsonl", &held);
    let p = run(&["mine-schemas", "--train", &t, "--heldout", &h, "--min-weight", "3"]);
    assert!(p["mining"]["accepted"].as_u64().unwrap() >= 1, "{p}");
    assert_eq!(p["heldout"]["encoded_by_schema"], 8, "{p}");
    assert_eq!(p["heldout"]["reconstructed_exactly"], 8);
}

#[test]
fn reserved_tags_and_open_terms_are_counted_not_archived() {
    let d = tmp("bad");
    let rows = vec![
        rec("ok1", 0, family(1)),
        rec("ok2", 0, family(2)),
        rec("hole", 0, json!(["?", 0])),
        rec("open", 0, json!(["pi", 0, c("T"), json!(["v", 3])])),
        rec("univ", 0, json!(["sort", ["u", 2]])),
    ];
    let t = write_jsonl(&d, "t.jsonl", &rows);
    let h = write_jsonl(&d, "h.jsonl", &[rec("h", 0, family(5))]);
    let p = run(&["mine-schemas", "--train", &t, "--heldout", &h, "--min-weight", "2"]);
    assert_eq!(p["train"]["invalid_statements"], 3);
    // Review 1872 F8: ill-scoped statements are not archived, so not counted
    // as reconstructed.
    assert_eq!(p["train"]["statements"], 2);
    assert_eq!(p["train"]["reconstructed_exactly"], 2);
}

#[test]
fn duplicate_names_across_splits_are_dropped_not_leaked() {
    let d = tmp("dup");
    let t = write_jsonl(&d, "t.jsonl", &[rec("same", 0, family(1)), rec("a", 0, family(2))]);
    let h = write_jsonl(&d, "h.jsonl", &[rec("same", 0, family(1)), rec("b", 0, family(3))]);
    let p = run(&["mine-schemas", "--train", &t, "--heldout", &h]);
    assert_eq!(p["duplicate_names_dropped"], 1);
    assert_eq!(p["heldout"]["statements"], 1);
}

#[test]
fn egraph_rules_come_from_theorem_records_and_cite_them() {
    let d = tmp("eg");
    let nat = c("Nat");
    let add = |a: Value, b: Value| app(app(app(app(app(app(json!(["c", [[null, "HAdd"], "hAdd"], [["0"], ["0"], ["0"]]]), nat.clone()), nat.clone()), nat.clone()), c("inst")), a), b);
    let eq = |l: Value, r: Value| app(app(app(json!(["c", [null, "Eq"], [["s", ["0"]]]]), nat.clone()), l), r);
    let comm = json!({"name": "Nat.add_comm", "kind": "theorem", "level_params": [],
        "type_tree": ["pi", 0, nat.clone(), ["pi", 0, nat.clone(), eq(add(json!(["v", 1]), json!(["v", 0])), add(json!(["v", 0]), json!(["v", 1])))]]});
    let poly = json!({"name": "id_eq", "kind": "theorem", "level_params": ["u"], "type_tree": c("True")});
    let rules = write_jsonl(&d, "rules.jsonl", &[comm, poly]);
    let s1 = rec("s1", 0, eq(add(c("a"), c("b")), c("z")));
    let s2 = rec("s2", 0, eq(add(c("b"), c("a")), c("z")));
    let s3 = rec("s3", 0, eq(add(c("a"), c("a")), c("z")));
    let t = write_jsonl(&d, "t.jsonl", &[s1, s3]);
    let h = write_jsonl(&d, "h.jsonl", &[s2]);
    let p = run(&["mine-schemas", "--train", &t, "--heldout", &h, "--rules", &rules]);
    let e = &p["egraph"];
    assert_eq!(e["stop"], "saturated");
    assert_eq!(e["clusters_modulo_rewrites"], 1, "{e}");
    assert_eq!(e["clusters"][0]["members"], json!(["s1", "s2"]));
    assert!(e["rule_unions"]["Nat.add_comm"].as_u64().unwrap() >= 1);
    assert_eq!(p["rule_refusals"][0]["code"], "universe-polymorphic-rule");
}
