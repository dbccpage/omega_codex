//! Phase 08 (TARGET 008): `aleph-ir audit` over the frozen adversarial
//! export (`tests/fixtures/phase08`), through the CLI. Lean replay is
//! replaced by small fake verifiers (a Python module root) so the gate logic
//! is tested without Lean; the live run with Lean is
//! `omega_engine/alephir/tests/test_phase08_audit_live.py`.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;
use sha2::{Digest, Sha256};

fn fixture(name: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/phase08")
        .join(name)
        .to_str()
        .unwrap()
        .to_owned()
}

fn tmp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alephir_r13_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn run(args: &[&str]) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir")).args(args).output().unwrap();
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stdout));
    serde_json::from_slice(&out.stdout).unwrap()
}

fn dossier(out: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(out.join("audit.json")).unwrap()).unwrap()
}

fn names(v: &Value) -> BTreeSet<String> {
    v.as_array().unwrap().iter().map(|e| e["name"].as_str().unwrap().to_owned()).collect()
}

fn has_python() -> bool {
    Command::new("python3").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// A module root whose `aleph_ir.entrypoints.verify_replay_cli` runs `body`
/// (Python; `cands` is the candidate list, `out` the rows path).
fn fake_verifier(tag: &str, body: &str) -> PathBuf {
    let root = tmp(&format!("fake_{tag}"));
    let ep = root.join("aleph_ir/entrypoints");
    std::fs::create_dir_all(&ep).unwrap();
    std::fs::write(root.join("aleph_ir/__init__.py"), "").unwrap();
    std::fs::write(ep.join("__init__.py"), "").unwrap();
    let script = format!(
        "import json, sys\nargs = sys.argv[1:]\ncands = json.load(open(args[0]))\nout = args[args.index('--out') + 1]\n{body}\n"
    );
    std::fs::write(ep.join("verify_replay_cli.py"), script).unwrap();
    root
}

const PROMOTE_ALL: &str = "rows = [dict(left=c['left'], right=c['right'], edge_promoted=True, class_='kernel-definitional', axioms=['propext'], left_universes=['u']*c['left_universe_count'], right_universes=['u']*c['right_universe_count']) for c in cands]\nfor r in rows: r['class'] = r.pop('class_')\njson.dump(rows, open(out, 'w'))\nprint(json.dumps({'counts': len(rows)}))";

#[test]
fn every_injected_taint_is_found_and_false_duplicate_is_not_clustered() {
    let out = tmp("census");
    let p = run(&["audit", "--out", out.to_str().unwrap(), "--jsonl", &fixture("base.jsonl"), "--jsonl", &fixture("use.jsonl")]);
    assert_eq!(p["outcome"], "accepted");
    let d = dossier(&out);
    let flagged = names(&d["axiom_census"]["flagged"]);
    let expected: BTreeSet<String> = ["nd0", "nd1", "nd2", "nd3", "nd4", "ndTop", "s0", "s1", "myAx", "usesMyAx"]
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    assert_eq!(flagged, expected);
    assert_eq!(d["axiom_census"]["axiom_status_counts"]["incomplete"], Value::Null);
    let nd_top = d["axiom_census"]["flagged"].as_array().unwrap().iter().find(|e| e["name"] == "ndTop").unwrap();
    assert_eq!(nd_top["categories"], serde_json::json!(["native-decide"]));
    assert_eq!(nd_top["witnesses"][0]["path"].as_array().unwrap().len(), 6);
    let clusters = d["clusters"].as_array().unwrap();
    let cluster_of = |n: &str| clusters.iter().find(|c| c["members"].as_array().unwrap().iter().any(|m| m == n));
    // (c) universe-specialized false duplicate: never in one cluster.
    assert!(cluster_of("idEq").is_none() && cluster_of("idEqType").is_none());
    // universe-swapped duplicates cluster with two exact type keys.
    assert_eq!(cluster_of("pairEq").unwrap()["distinct_type_keys"], 2);
    // nothing replayed: every cluster is a syntactic lead.
    assert!(clusters.iter().all(|c| c["status"] == "syntactic-lead"));
    assert_eq!(d["replay"]["status"], "not-requested");
    // corpus coverage not asserted: trim refused, nothing removable.
    assert_eq!(d["trim"]["status"], "refused:corpus-coverage");
    assert!(d["trim"]["removable_duplicates"].as_array().unwrap().is_empty());
    // receipt binds every file
    let receipt: Value = serde_json::from_slice(&std::fs::read(out.join("receipt.json")).unwrap()).unwrap();
    for (name, sha) in receipt["files"].as_object().unwrap() {
        let got = format!("{:x}", Sha256::digest(std::fs::read(out.join(name)).unwrap()));
        assert_eq!(&got, sha.as_str().unwrap(), "{name}");
    }
    assert_eq!(receipt["inputs"].as_array().unwrap().len(), 2);
    let md = std::fs::read_to_string(out.join("audit.md")).unwrap();
    assert!(md.contains("ndTop → nd4 → nd3 → nd2 → nd1 → nd0"));
    let _ = std::fs::remove_dir_all(&out);
}

#[test]
fn trim_gate_holds_even_when_the_verifier_promotes_everything() {
    if !has_python() {
        eprintln!("skipped: python3 not found");
        return;
    }
    let root = fake_verifier("all", PROMOTE_ALL);
    let out = tmp("all");
    run(&[
        "audit", "--out", out.to_str().unwrap(), "--jsonl", &fixture("base.jsonl"), "--jsonl", &fixture("use.jsonl"),
        "--whole-project", "--single-environment", "--verify-top", "50", "--verifier-root", root.to_str().unwrap(),
    ]);
    let d = dossier(&out);
    assert_eq!(d["replay"]["status"], "ran");
    assert_eq!(d["trim"]["status"], "certified");
    let removable = d["trim"]["removable_duplicates"].as_array().unwrap();
    assert!(!removable.is_empty());
    let attrs_of = |n: &str| {
        d["trim"]["removable_duplicates"].as_array().unwrap().iter().find(|c| c["name"] == n).cloned()
    };
    for c in removable {
        assert_eq!(c["reverse_dependents_in_corpus"], 0, "{c}");
        assert!(c["elaboration_attributes"].as_array().unwrap().is_empty(), "{c}");
        assert_eq!(c["attribute_status"], "queried");
        assert!(c["kept_duplicate"].is_string());
    }
    // @[simp], @[instance], @[coe] declarations and generated companions are
    // never removable; s0 has a reverse dependent (s1).
    for kept in ["double_eq", "triple_eq", "instInhabitedWrap", "Wrap.toNat", "Wrap.recOn", "Wrap.casesOn", "s0", "Wrap.ctorIdx"] {
        assert!(attrs_of(kept).is_none(), "{kept} must not be removable");
    }
    assert!(d["trim"]["closure_violations"].as_array().unwrap().is_empty());
    // the dossier records the candidates file and the rows by SHA-256
    let receipt: Value = serde_json::from_slice(&std::fs::read(out.join("receipt.json")).unwrap()).unwrap();
    assert!(receipt["files"]["replay/rows.json"].is_string());
    let _ = std::fs::remove_dir_all(&out);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn per_module_attributes_refuse_the_trim() {
    // Without --single-environment (or --project), attributes may come from
    // per-module environments: an `attribute [simp] quad_eq'` in Use.lean is
    // invisible in Base's shard. The trim must be refused, even when the
    // verifier promotes everything.
    if !has_python() {
        eprintln!("skipped: python3 not found");
        return;
    }
    let root = fake_verifier("perm", PROMOTE_ALL);
    let out = tmp("perm");
    run(&[
        "audit", "--out", out.to_str().unwrap(), "--jsonl", &fixture("base.jsonl"), "--jsonl", &fixture("use.jsonl"),
        "--whole-project", "--verify-top", "50", "--verifier-root", root.to_str().unwrap(),
    ]);
    let d = dossier(&out);
    assert_eq!(d["trim"]["status"], "refused:attribute-environment");
    assert!(d["trim"]["removable_duplicates"].as_array().unwrap().is_empty());
    assert!(d["trim"]["unreferenced_theorems"].as_array().unwrap().is_empty());
    assert_eq!(d["attribute_environment"]["final"], false);
    let _ = std::fs::remove_dir_all(&out);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn verifier_failures_and_bad_rows_promote_nothing() {
    if !has_python() {
        eprintln!("skipped: python3 not found");
        return;
    }
    let cases = [
        ("crash", "sys.exit(3)"),
        ("norows", "pass"),
        ("sorry", "json.dump([dict(left=c['left'], right=c['right'], edge_promoted=True, axioms=['sorryAx'], left_universes=[], right_universes=[], **{'class': 'kernel-definitional'}) for c in cands], open(out, 'w'))"),
        ("notpromoted", "json.dump([dict(left=c['left'], right=c['right'], edge_promoted=False, axioms=[], **{'class': 'unresolved'}) for c in cands], open(out, 'w'))"),
        ("swapped", "json.dump([dict(left=c['right'], right=c['left'], edge_promoted=True, axioms=[], **{'class': 'kernel-definitional'}) for c in cands], open(out, 'w'))"),
        ("notalist", "json.dump({'rows': []}, open(out, 'w'))"),
    ];
    for (tag, body) in cases {
        let root = fake_verifier(tag, body);
        let out = tmp(tag);
        run(&[
            "audit", "--out", out.to_str().unwrap(), "--jsonl", &fixture("base.jsonl"), "--jsonl", &fixture("use.jsonl"),
            "--whole-project", "--single-environment", "--verify-top", "50", "--verifier-root", root.to_str().unwrap(),
        ]);
        let d = dossier(&out);
        assert_eq!(d["replay"]["promoted"], 0, "{tag}");
        assert!(d["trim"]["removable_duplicates"].as_array().unwrap().is_empty(), "{tag}");
        assert!(d["clusters"].as_array().unwrap().iter().all(|c| c["status"] == "syntactic-lead"), "{tag}");
        if matches!(tag, "crash" | "norows" | "notalist") {
            assert!(d["replay"]["status"].as_str().unwrap().starts_with("unavailable"), "{tag}: {}", d["replay"]["status"]);
        }
        let _ = std::fs::remove_dir_all(&out);
        let _ = std::fs::remove_dir_all(&root);
    }
}

#[test]
fn usage_errors_and_malformed_input_fail_closed() {
    let out = tmp("usage");
    let o = Command::new(env!("CARGO_BIN_EXE_aleph-ir")).args(["audit", "--jsonl", &fixture("base.jsonl")]).output().unwrap();
    assert_eq!(o.status.code(), Some(2));
    let o = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .args(["audit", "--out", out.to_str().unwrap(), "--project", "x", "--whole-project", "--olean-root", "y", "--exporter", "z"])
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(2));
    let bad = out.join("bad.jsonl");
    std::fs::write(&bad, "{\"name\":\"x\"}\n{not json\n").unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .args(["audit", "--out", out.join("d").to_str().unwrap(), "--jsonl", bad.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(2), "{}", String::from_utf8_lossy(&o.stdout));
    assert!(!out.join("d/audit.json").exists());
    let _ = std::fs::remove_dir_all(&out);
}
