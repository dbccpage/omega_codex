//! Phase 10.1D/E regression witnesses: `aleph-ir acquire` and `aleph-ir
//! dataset` on a synthetic audit dossier (no Lean needed).
//!
//! AuthorityEffect: None.

use aleph_ir::application::acquire_op::{run_acquire, AcquireArgs};
use aleph_ir::application::dataset_op::{run_dataset, DatasetArgs};
use aleph_ir::outcome::MathematicalOutcome;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};

fn tmp(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("alephir_r17_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn sha(p: &Path) -> String {
    Sha256::digest(std::fs::read(p).unwrap()).iter().map(|b| format!("{b:02x}")).collect()
}

fn name(dotted: &str) -> Value {
    let mut v = Value::Null;
    for part in dotted.split('.') {
        v = json!([v, part]);
    }
    v
}

/// A shared record whose type is the constant `ty` and whose body is the
/// constant `body`.
fn rec(n: &str, module: &str, kind: &str, ty: &str, body: &str) -> Value {
    json!({"name": n, "module": module, "kind": kind, "level_params": [], "safety": "safe",
           "schema": "export-ir-v2", "expr_encoding": "shared-dag/v1",
           "expr_nodes": [["c", name(ty), []], ["c", name(body), []]], "type_root": 0, "body_root": 1,
           "type_tree": null, "body_tree": null, "body_status": "extracted", "extra": {},
           "decl_range": {"start_line": 1, "end_line": 1, "start_col": 0, "end_col": 1},
           "source_file": "/p/.lake/build/lib/lean/M.olean",
           "axiom_census": {"direct_axiom_deps": [], "direct_axiom_deps_status": "complete"}})
}

/// Cluster {A.t (rep), B.t, C.alias := A.t}: rep->B.t verified, rep->C.alias
/// verified; cluster {D.u, E.u} not replayed.
fn fixture(dir: &Path) -> PathBuf {
    let shard = dir.join("shard.jsonl");
    let lines = [
        rec("A.t", "M1", "theorem", "P", "pA"),
        rec("B.t", "M2", "theorem", "P", "pB"),
        rec("C.alias", "M2", "theorem", "P", "A.t"),
        rec("D.u", "M1", "theorem", "Q", "pD"),
        rec("E.u", "M1", "theorem", "Q", "pE"),
    ];
    std::fs::write(&shard, lines.iter().map(|l| l.to_string() + "\n").collect::<String>()).unwrap();
    let v = |l: &str, r: &str, i: u64| json!({"left": l, "right": r, "promoted": true, "class": "kernel-definitional", "axioms": [], "row_index": i});
    let audit = json!({
        "inputs": [{"kind": "file", "path": shard.display().to_string(), "sha256": sha(&shard)}],
        "project": {"sync_state_digest": "gen1", "exporter_sha256": "x", "root": "/p"},
        "clusters_total": 2,
        "clusters": [
            {"key": "k1", "representative": "A.t", "members": ["A.t", "B.t", "C.alias"], "class": "cross-module-theorem",
             "status": "replay-verified", "verdicts": [v("A.t", "B.t", 0), v("A.t", "C.alias", 1)]},
            {"key": "k2", "representative": "D.u", "members": ["D.u", "E.u"], "class": "same-module-theorem", "status": "syntactic-lead"}
        ],
        "replay": {"binding": {"status": "bound", "manifest_sha256": "m1", "closures": []},
                   "verifier_summary": {"toolchain": "Lean 4.35.0", "env_digest": "e"}, "request": {"nonce": "n"},
                   "imports": ["M1", "M2"], "axiom_policy": ["propext", "Quot.sound", "Classical.choice"]}
    });
    let ad = dir.join("audit");
    std::fs::create_dir_all(&ad).unwrap();
    std::fs::write(ad.join("audit.json"), audit.to_string()).unwrap();
    ad
}

fn acquire(ad: &Path, out: &Path) -> MathematicalOutcome<Value> {
    run_acquire(&AcquireArgs {
        audit_dir: ad.into(), out: out.into(), source_revision: "rev".into(), acquired_at: "2026-12-31T00:00:00Z".into(),
        license_spdx: "Apache-2.0".into(), license_file: None, independent_check: None,
    })
    .unwrap()
}

fn rels(out: &Path) -> Vec<Value> {
    std::fs::read_to_string(out.join("relationships.jsonl")).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect()
}

#[test]
fn acquire_emits_representative_edges_aliases_and_one_family() {
    let d = tmp("acq");
    let ad = fixture(&d);
    let out = d.join("acq");
    let MathematicalOutcome::Accepted(m) = acquire(&ad, &out) else { panic!("refused") };
    assert_eq!(m["relationships"], 3, "n-1 edges per cluster: 2 + 1");
    assert_eq!(m["pairs_all_against_all"], 4);
    let rs = rels(&out);
    let rel_of = |r: &str| rs.iter().find(|x| x["right"]["name"] == r).unwrap().clone();
    assert_eq!(rel_of("B.t")["relation"], "EXACT_STATEMENT");
    assert_eq!(rel_of("B.t")["admission_state"], "VERIFIED_RELATIONSHIP");
    assert_eq!(rel_of("C.alias")["relation"], "COMPATIBILITY_ALIAS");
    assert_eq!(rel_of("E.u")["relation"], "STRUCTURAL_CANDIDATE");
    assert_eq!(rel_of("E.u")["admission_state"], "VERIFICATION_PENDING");
    assert!(rel_of("B.t")["left"]["proof_ref"]["address"].as_str().unwrap().starts_with("expr-merkle/v1:"));
    assert!(rel_of("B.t")["left"].get("proof").is_none(), "no proof copy");
    let fams: Vec<Value> = serde_json::from_slice(&std::fs::read(out.join("families.json")).unwrap()).unwrap();
    assert_eq!(fams.len(), 1, "the unverified cluster forms no family");
    assert_eq!(fams[0]["members"], json!(["A.t", "B.t", "C.alias"]));
    // byte-reproducible
    let out2 = d.join("acq2");
    acquire(&ad, &out2);
    assert_eq!(sha(&out.join("relationships.jsonl")), sha(&out2.join("relationships.jsonl")));
}

#[test]
fn acquire_refuses_changed_inputs_and_partial_cluster_lists() {
    let d = tmp("refuse");
    let ad = fixture(&d);
    let mut a: Value = serde_json::from_slice(&std::fs::read(ad.join("audit.json")).unwrap()).unwrap();
    a["clusters_total"] = json!(3);
    std::fs::write(ad.join("audit.json"), a.to_string()).unwrap();
    assert!(matches!(acquire(&ad, &d.join("o1")), MathematicalOutcome::Refused(r) if r.code == "partial-cluster-list"));
    a["clusters_total"] = json!(2);
    std::fs::write(ad.join("audit.json"), a.to_string()).unwrap();
    std::fs::write(d.join("shard.jsonl"), "{}\n").unwrap();
    assert!(matches!(acquire(&ad, &d.join("o2")), MathematicalOutcome::Refused(r) if r.code == "input-changed"));
}

fn dataset(acq: &Path, out: &Path, revocations: Option<PathBuf>) -> MathematicalOutcome<Value> {
    run_dataset(&DatasetArgs {
        acquisition: acq.into(), out: out.into(), split_seed: "s".into(), source_root: None, revocations, obstructions: None,
    })
    .unwrap()
}

#[test]
fn dataset_admits_verified_tasks_keeps_families_together_and_is_reproducible() {
    let d = tmp("ds");
    let ad = fixture(&d);
    let acq = d.join("acq");
    acquire(&ad, &acq);
    let MathematicalOutcome::Accepted(m) = dataset(&acq, &d.join("ds1"), None) else { panic!("refused") };
    assert_eq!(m["task_counts"]["A-existing-theorem-recognition"]["TRAINING_ELIGIBLE"], 2);
    assert_eq!(m["task_counts"]["G-mathematical-consolidation"]["TRAINING_ELIGIBLE"], 1);
    assert_eq!(m["split"]["family_pairs_across_splits"], 0);
    assert_eq!(m["views"]["preference"]["records"], 0);
    assert!(m["empty_views"]["preference"].as_str().unwrap().contains("no justified preference criterion"));
    // the pending relationship is quarantined in the verification view
    let ver: Vec<Value> = std::fs::read_to_string(d.join("ds1/verification.jsonl")).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    let pending = ver.iter().find(|v| v["input"]["right"]["name"] == "E.u").unwrap();
    assert_eq!(pending["admission_state"], "QUARANTINED");
    assert!(pending["failed_checks"].as_array().unwrap().contains(&json!("relationship-not-verified")));
    // reproducible, and never overwritten
    let MathematicalOutcome::Accepted(m2) = dataset(&acq, &d.join("ds2"), None) else { panic!() };
    assert_eq!(m["content_hashes"], m2["content_hashes"]);
    assert!(matches!(dataset(&acq, &d.join("ds1"), None), MathematicalOutcome::Refused(r) if r.code == "dataset-exists"));
    // revoking one relationship revokes the records it supports
    let id = rels(&acq).iter().find(|r| r["right"]["name"] == "B.t").unwrap()["relationship_id"].as_str().unwrap().to_owned();
    std::fs::write(d.join("rev.txt"), format!("{id}\n")).unwrap();
    let MathematicalOutcome::Accepted(m3) = dataset(&acq, &d.join("ds3"), Some(d.join("rev.txt"))) else { panic!() };
    assert_eq!(m3["task_counts"]["A-existing-theorem-recognition"]["REVOKED"], 1);
    assert_eq!(m3["task_counts"]["G-mathematical-consolidation"]["REVOKED"], 1);
    // an edited acquisition is refused
    std::fs::write(acq.join("families.json"), "[]").unwrap();
    assert!(matches!(dataset(&acq, &d.join("ds4"), None), MathematicalOutcome::Refused(r) if r.code == "acquisition-changed"));
}

/// Phase 10.1E: an obstruction (task H) is admitted only when its log is
/// present and still hashes to the recorded digest, and it was observed on the
/// acquisition's source revision.
#[test]
fn obstruction_tasks_need_their_log_and_the_same_revision() {
    let d = tmp("obs");
    let ad = fixture(&d);
    let acq = d.join("acq");
    acquire(&ad, &acq);
    std::fs::write(d.join("log.txt"), "error: unknown module\n").unwrap();
    let good = sha(&d.join("log.txt"));
    let row = |op: &str, digest: &str, rev: &str| json!({"operation": op, "category": "missing-import", "detail": "d",
        "evidence": {"log": "log.txt", "sha256": digest, "environment": {"toolchain": "Lean 4.35.0", "source_revision": rev}}}).to_string();
    let obs = d.join("obs.jsonl");
    std::fs::write(&obs, [row("ok", &good, "rev"), row("tampered", &"0".repeat(64), "rev"), row("old", &good, "other")].join("\n")).unwrap();
    let MathematicalOutcome::Accepted(m) = run_dataset(&DatasetArgs {
        acquisition: acq.clone(), out: d.join("ds"), split_seed: "s".into(), source_root: None, revocations: None, obstructions: Some(obs),
    })
    .unwrap() else { panic!("refused") };
    assert_eq!(m["task_counts"]["H-obstruction-recognition"]["TRAINING_ELIGIBLE"], 1);
    assert_eq!(m["task_counts"]["H-obstruction-recognition"]["QUARANTINED"], 2);
    let sft: Vec<Value> = std::fs::read_to_string(d.join("ds/sft.jsonl")).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    let checks = |op: &str| sft.iter().find(|t| t["prompt"]["operation"] == op).unwrap()["failed_checks"].clone();
    assert!(checks("tampered").as_array().unwrap().contains(&json!("provenance-incomplete")));
    assert_eq!(checks("old"), json!(["evidence-stale"]));
}

/// Phase 10.1F: `normal-forms --jsonl a b` reads both files, exactly as
/// `--jsonl a --jsonl b`; `--jsonl` followed by a flag is refused.
#[test]
fn normal_forms_takes_several_files_after_one_jsonl_flag() {
    let d = tmp("nf");
    let a = d.join("a.jsonl");
    let b = d.join("b.jsonl");
    std::fs::write(&a, rec("A.t", "M1", "theorem", "P", "pA").to_string() + "\n").unwrap();
    std::fs::write(&b, rec("B.t", "M2", "theorem", "P", "pB").to_string() + "\n").unwrap();
    let bin = PathBuf::from(env!("CARGO_BIN_EXE_aleph-ir"));
    let run = |args: &[&str]| {
        let o = std::process::Command::new(&bin).arg("normal-forms").args(args).output().unwrap();
        (o.status.code(), serde_json::from_slice::<Value>(&o.stdout).unwrap_or(Value::Null))
    };
    let (a_s, b_s) = (a.to_str().unwrap(), b.to_str().unwrap());
    let (c1, one) = run(&["--jsonl", a_s, b_s]);
    let (c2, two) = run(&["--jsonl", a_s, "--jsonl", b_s]);
    assert_eq!(c1, Some(0), "{one}");
    assert_eq!(c1, c2);
    let strip = |v: &Value| { let mut v = v.clone(); v["payload"].as_object_mut().map(|m| m.remove("elapsed_us")); v };
    assert_eq!(strip(&one), strip(&two));
    assert_eq!(one["payload"]["declarations"], 2, "{one}");
    let (c3, _) = run(&["--jsonl", "--limit", "5"]);
    assert_ne!(c3, Some(0));
    let (c4, _) = run(&["--jsonl", a_s, b_s, "--bogus", "1"]);
    assert_ne!(c4, Some(0));
}

/// Phase 10.1F: the final-environment pass is reused only when nothing it
/// reads changed; add, modify, rename, remove, upstream and exporter/env
/// changes all miss.
#[test]
fn final_env_key_misses_on_every_input_change() {
    use aleph_ir::infrastructure::export_runner::final_env_key;
    let d = tmp("fek");
    let w = |n: &str, b: &[u8]| { let p = d.join(n); std::fs::write(&p, b).unwrap(); p };
    let ex = w("exporter", b"bin1");
    let (a, b, up) = (w("A.olean", b"a1"), w("B.olean", b"b1"), w("Up.olean", b"u1"));
    let pairs = |v: &[(&str, &PathBuf)]| v.iter().map(|(m, p)| (m.to_string(), (*p).clone())).collect::<Vec<_>>();
    let base = pairs(&[("Up", &up), ("A", &a), ("B", &b)]);
    let k0 = final_env_key(&ex, "/lib", &base).unwrap();
    assert_eq!(k0, final_env_key(&ex, "/lib", &base).unwrap(), "unchanged inputs reuse");
    let c = w("C.olean", b"c1");
    let mut keys = vec![
        final_env_key(&ex, "/lib", &pairs(&[("Up", &up), ("A", &a), ("B", &b), ("C", &c)])).unwrap(), // add
        final_env_key(&ex, "/lib", &pairs(&[("Up", &up), ("A", &a)])).unwrap(),                       // remove
        final_env_key(&ex, "/lib", &pairs(&[("Up", &up), ("A", &a), ("B2", &b)])).unwrap(),           // rename
        final_env_key(&ex, "/lib2", &base).unwrap(),                                                  // env path
    ];
    std::fs::write(&b, b"b2").unwrap();
    keys.push(final_env_key(&ex, "/lib", &base).unwrap()); // modify
    std::fs::write(&b, b"b1").unwrap();
    std::fs::write(&up, b"u2").unwrap();
    keys.push(final_env_key(&ex, "/lib", &base).unwrap()); // upstream
    std::fs::write(&up, b"u1").unwrap();
    std::fs::write(&ex, b"bin2").unwrap();
    keys.push(final_env_key(&ex, "/lib", &base).unwrap()); // exporter
    std::fs::write(&ex, b"bin1").unwrap();
    assert_eq!(k0, final_env_key(&ex, "/lib", &base).unwrap(), "restored inputs hit again");
    for k in &keys {
        assert_ne!(*k, k0);
    }
    keys.sort();
    keys.dedup();
    assert_eq!(keys.len(), 7);
}
