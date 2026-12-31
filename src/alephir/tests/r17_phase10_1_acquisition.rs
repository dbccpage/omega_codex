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
    std::fs::write(d.join("log.txt"), "M.ok M.tampered M.old: error: unknown identifier `x`\n").unwrap();
    let good = sha(&d.join("log.txt"));
    let row = |op: &str, digest: &str, rev: &str| json!({"operation": format!("build M.{op}"), "category": "missing-import", "detail": "d",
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
    let checks = |op: &str| sft.iter().find(|t| t["prompt"]["operation"] == format!("build M.{op}")).unwrap()["failed_checks"].clone();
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

fn edit_audit(ad: &Path, f: impl FnOnce(&mut Value)) {
    let mut a: Value = serde_json::from_slice(&std::fs::read(ad.join("audit.json")).unwrap()).unwrap();
    f(&mut a);
    std::fs::write(ad.join("audit.json"), a.to_string()).unwrap();
}

/// Rewrite the shard with extra records and re-pin it in the audit.
fn add_records(d: &Path, ad: &Path, extra: &[Value]) {
    let shard = d.join("shard.jsonl");
    let mut text = std::fs::read_to_string(&shard).unwrap();
    for r in extra {
        text.push_str(&(r.to_string() + "\n"));
    }
    std::fs::write(&shard, text).unwrap();
    let s = sha(&shard);
    edit_audit(ad, |a| a["inputs"][0]["sha256"] = json!(s));
}

/// Review of #1901 (P1, P3): two edges from one representative to two
/// theorems with the same content get different ids, and a repeated member
/// yields one edge, not two.
#[test]
fn relationship_ids_name_both_endpoints_and_members_are_deduplicated() {
    let d = tmp("ids");
    let ad = fixture(&d);
    // F.t has exactly B.t's content (same module, type, body)
    add_records(&d, &ad, &[rec("F.t", "M2", "theorem", "P", "pB")]);
    let v = |l: &str, r: &str, i: u64| json!({"left": l, "right": r, "promoted": true, "class": "kernel-definitional", "axioms": [], "row_index": i});
    edit_audit(&ad, |a| {
        a["clusters"][0]["members"] = json!(["A.t", "B.t", "F.t", "C.alias", "F.t"]);
        a["clusters"][0]["verdicts"] = json!([v("A.t", "B.t", 0), v("A.t", "C.alias", 1), v("A.t", "F.t", 2)]);
    });
    let out = d.join("acq");
    let MathematicalOutcome::Accepted(_) = acquire(&ad, &out) else { panic!("refused") };
    let rs = rels(&out);
    let edges: Vec<&str> = rs.iter().filter(|r| r["left"]["name"] == "A.t").map(|r| r["right"]["name"].as_str().unwrap()).collect();
    assert_eq!(edges, vec!["B.t", "F.t", "C.alias"], "one edge per distinct member");
    let ids: std::collections::BTreeSet<&str> = rs.iter().map(|r| r["relationship_id"].as_str().unwrap()).collect();
    assert_eq!(ids.len(), rs.len(), "relationship ids are unique");
    let fams: Vec<Value> = serde_json::from_slice(&std::fs::read(out.join("families.json")).unwrap()).unwrap();
    assert_eq!(fams[0]["members"], json!(["A.t", "B.t", "C.alias", "F.t"]), "no member twice");
}

/// Review of #1901 (P2): a partly bound audit keeps the pairs it bound and
/// promoted; only the pair whose closure failed stays pending.
#[test]
fn partly_bound_audits_keep_their_promoted_pairs() {
    let d = tmp("partly");
    let ad = fixture(&d);
    edit_audit(&ad, |a| {
        a["replay"]["binding"]["status"] = json!("partly-bound");
        a["replay"]["binding"]["closures"] = json!([{"name": "C.alias", "mismatches": ["C.alias: shard differs"]}]);
        a["clusters"][0]["verdicts"][1]["promoted"] = json!(false);
        a["clusters"][0]["verdicts"][1]["class"] = json!("not-replayed");
    });
    let out = d.join("acq");
    let MathematicalOutcome::Accepted(_) = acquire(&ad, &out) else { panic!("refused") };
    let rs = rels(&out);
    let of = |n: &str| rs.iter().find(|r| r["right"]["name"] == n).unwrap().clone();
    assert_eq!(of("B.t")["admission_state"], "VERIFIED_RELATIONSHIP");
    assert_eq!(of("B.t")["dependency_closure"]["bound"], true);
    assert_eq!(of("C.alias")["admission_state"], "VERIFICATION_PENDING");
    assert_eq!(of("C.alias")["dependency_closure"]["bound"], false);
}

/// Review of #1901 (P2): a tree-encoded record has no expression reference,
/// so acquisition refuses it instead of reading two missing references as
/// one statement.
#[test]
fn tree_encoded_members_are_refused() {
    let d = tmp("tree");
    let ad = fixture(&d);
    let mut t = rec("G.t", "M2", "theorem", "P", "pG");
    let o = t.as_object_mut().unwrap();
    for k in ["expr_encoding", "expr_nodes", "type_root", "body_root"] {
        o.remove(k);
    }
    o.insert("type_tree".into(), json!(["c", name("P"), []]));
    o.insert("body_tree".into(), json!(["c", name("pG"), []]));
    add_records(&d, &ad, &[t]);
    edit_audit(&ad, |a| a["clusters"][0]["members"] = json!(["A.t", "B.t", "C.alias", "G.t"]));
    assert!(matches!(acquire(&ad, &d.join("o")), MathematicalOutcome::Refused(r) if r.code == "expr-encoding-unsupported"));
}

/// Review of #1901 (P2): a ranking row shows both tiers, so revoking a
/// lower-tier relationship revokes the row.
#[test]
fn revoking_a_lower_tier_relationship_revokes_the_ranking_row() {
    let d = tmp("rank");
    let ad = fixture(&d);
    // C.alias not replayed: lower tier of A.t's ranking row
    edit_audit(&ad, |a| a["clusters"][0]["verdicts"] = json!([a["clusters"][0]["verdicts"][0].clone()]));
    let acq = d.join("acq");
    let MathematicalOutcome::Accepted(_) = acquire(&ad, &acq) else { panic!("refused") };
    let rank = |dir: &Path| -> Value {
        let t = std::fs::read_to_string(dir.join("ranking.jsonl")).unwrap();
        t.lines().map(|l| serde_json::from_str::<Value>(l).unwrap()).find(|r| r["query"] == "A.t").unwrap()
    };
    let MathematicalOutcome::Accepted(_) = dataset(&acq, &d.join("ds1"), None) else { panic!() };
    let r1 = rank(&d.join("ds1"));
    assert_eq!(r1["tiers"], json!([1, 1]));
    assert_eq!(r1["admission_state"], "TRAINING_ELIGIBLE");
    let id = rels(&acq).iter().find(|r| r["right"]["name"] == "C.alias").unwrap()["relationship_id"].as_str().unwrap().to_owned();
    std::fs::write(d.join("rev.txt"), format!("{id}\n")).unwrap();
    let MathematicalOutcome::Accepted(_) = dataset(&acq, &d.join("ds2"), Some(d.join("rev.txt"))) else { panic!() };
    assert_eq!(rank(&d.join("ds2"))["admission_state"], "REVOKED");
}

/// Review of #1901 (P1): a cached final-environment pass is reused only while
/// every shard its exporter loaded, or found absent, is unchanged.
#[test]
fn final_env_inputs_cover_private_companions_and_transitive_imports() {
    use aleph_ir::infrastructure::export_runner::{loaded_inputs_of, loaded_inputs_unchanged};
    let d = tmp("feinputs");
    let up = d.join("Up.olean"); // a transitive import, not listed in --pairs
    std::fs::write(&up, b"u1").unwrap();
    let private = d.join("A.olean.private");
    let art = |p: &Path, exists: bool| json!({"module": "M", "role": "r", "path": p.display().to_string(), "exists": exists,
        "loaded": exists, "sha256": if exists { json!(sha(p)) } else { Value::Null },
        "hash_status": if exists { "hashed" } else { "absent" }});
    let receipt = json!({"schema": "aleph_ir.export_receipt/v2", "kind": "export_receipt",
                         "provenance": {"artifacts": [art(&up, true), art(&private, false)]}});
    let err = d.join("final_env.stderr");
    std::fs::write(&err, format!("warning: noise\n{receipt}\n")).unwrap();
    let inputs = d.join("k.inputs.json");
    std::fs::write(&inputs, loaded_inputs_of(&err).expect("complete list")).unwrap();
    assert!(loaded_inputs_unchanged(&inputs), "nothing changed");
    std::fs::write(&private, b"p").unwrap();
    assert!(!loaded_inputs_unchanged(&inputs), "a new .olean.private companion misses");
    std::fs::remove_file(&private).unwrap();
    std::fs::write(&up, b"u2").unwrap();
    assert!(!loaded_inputs_unchanged(&inputs), "a changed transitive import misses");
    std::fs::write(&up, b"u1").unwrap();
    assert!(loaded_inputs_unchanged(&inputs));
    // a shard listed but not hashed: the pass is not cached at all
    let unhashed = json!({"kind": "export_receipt", "provenance": {"artifacts": [
        {"path": up.display().to_string(), "exists": true, "hash_status": "loaded-not-hashed", "sha256": null}]}});
    std::fs::write(&err, format!("{unhashed}\n")).unwrap();
    assert!(loaded_inputs_of(&err).is_none());
}

/// Rewrite the acquisition's relationships and re-pin them in its manifest
/// (a test stands in for an acquisition that bound source digests).
fn edit_relationships(acq: &Path, f: impl Fn(&mut Value)) {
    let p = acq.join("relationships.jsonl");
    let rows: Vec<String> = rels(acq).into_iter().map(|mut r| { f(&mut r); r.to_string() }).collect();
    std::fs::write(&p, rows.join("\n") + "\n").unwrap();
    let mp = acq.join("manifest.json");
    let mut m: Value = serde_json::from_slice(&std::fs::read(&mp).unwrap()).unwrap();
    m["outputs"]["relationships_jsonl_sha256"] = json!(sha(&p));
    std::fs::write(&mp, m.to_string()).unwrap();
}

fn sft_rows(ds: &Path) -> Vec<Value> {
    std::fs::read_to_string(ds.join("sft.jsonl")).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect()
}

/// Review of #1901 (P1): a source excerpt is quoted only from bytes equal to
/// the audited snapshot; another file at the same path gives no excerpt.
#[test]
fn source_excerpts_come_only_from_the_audited_bytes() {
    let d = tmp("excerpt");
    let ad = fixture(&d);
    let acq = d.join("acq");
    acquire(&ad, &acq);
    let m = rels(&acq);
    assert!(m.iter().all(|r| r["right"]["source"]["lean_file"].is_null()), "no sync store: no binding");
    let root = d.join("src");
    std::fs::create_dir_all(&root).unwrap();
    let audited = "theorem B.t : P := pB\n";
    std::fs::write(root.join("M2.lean"), audited).unwrap();
    let digest: String = Sha256::digest(audited.as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
    edit_relationships(&acq, |r| {
        r["right"]["source"]["lean_file"] = json!("M2.lean");
        r["right"]["source"]["lean_sha256"] = json!(digest);
    });
    let run = |out: &str| {
        let MathematicalOutcome::Accepted(_) = run_dataset(&DatasetArgs {
            acquisition: acq.clone(), out: d.join(out), split_seed: "s".into(), source_root: Some(root.clone()), revocations: None, obstructions: None,
        }).unwrap() else { panic!("refused") };
        sft_rows(&d.join(out)).into_iter().find(|t| t["prompt"]["statement"]["name"] == "B.t").unwrap()
    };
    let t = run("ds1");
    assert_eq!(t["prompt"]["statement"]["excerpt"]["text"], "theorem B.t : P");
    std::fs::write(root.join("M2.lean"), "theorem Other : Q := q\n").unwrap(); // another checkout
    let t = run("ds2");
    assert_eq!(t["prompt"]["statement"]["excerpt"], json!({"omitted": "source differs from the audited snapshot"}));
    assert_eq!(t["admission_state"], "TRAINING_ELIGIBLE", "the verified target stands; only the quote is withheld");
}

/// Review of #1901 (P1): an obstruction label counts only when its log shows
/// it; relabelling a row while keeping the log quarantines it.
#[test]
fn obstruction_labels_must_be_shown_by_their_log() {
    let d = tmp("relabel");
    let ad = fixture(&d);
    let acq = d.join("acq");
    acquire(&ad, &acq);
    std::fs::write(d.join("log.txt"), "T.lean:21:5: error: unknown namespace `OmegaCore` in M.T\n").unwrap();
    let digest = sha(&d.join("log.txt"));
    let row = |cat: &str| json!({"operation": "build M.T", "category": cat, "detail": "d",
        "evidence": {"log": "log.txt", "sha256": digest, "environment": {"toolchain": "Lean 4.35.0", "source_revision": "rev"}}}).to_string();
    let obs = d.join("obs.jsonl");
    std::fs::write(&obs, [row("missing-import"), row("type-mismatch")].join("\n")).unwrap();
    let MathematicalOutcome::Accepted(m) = run_dataset(&DatasetArgs {
        acquisition: acq, out: d.join("ds"), split_seed: "s".into(), source_root: None, revocations: None, obstructions: Some(obs),
    }).unwrap() else { panic!("refused") };
    assert_eq!(m["task_counts"]["H-obstruction-recognition"]["TRAINING_ELIGIBLE"], 1);
    assert_eq!(m["task_counts"]["H-obstruction-recognition"]["QUARANTINED"], 1);
    let bad = sft_rows(&d.join("ds")).into_iter().find(|t| t["completion"]["category"] == "type-mismatch").unwrap();
    assert_eq!(bad["failed_checks"], json!(["task-target-not-checked"]));
}

/// Review of #1901 (P2): task A names theorems only; a definition in a
/// theorem family stays a presentation in task G.
#[test]
fn theorem_recognition_names_theorems_only() {
    let d = tmp("thmonly");
    let ad = fixture(&d);
    let shard = d.join("shard.jsonl");
    let text = std::fs::read_to_string(&shard).unwrap().replace(r#""kind":"theorem","level_params":[],"module":"M2","name":"C.alias""#, r#""kind":"definition","level_params":[],"module":"M2","name":"C.alias""#);
    std::fs::write(&shard, &text).unwrap();
    assert!(text.contains(r#""kind":"definition""#), "fixture edited");
    let s = sha(&shard);
    edit_audit(&ad, |a| a["inputs"][0]["sha256"] = json!(s));
    let acq = d.join("acq");
    let MathematicalOutcome::Accepted(_) = acquire(&ad, &acq) else { panic!("refused") };
    let MathematicalOutcome::Accepted(m) = dataset(&acq, &d.join("ds"), None) else { panic!("refused") };
    assert_eq!(m["task_counts"]["A-existing-theorem-recognition"]["TRAINING_ELIGIBLE"], 1, "only B.t");
    assert_eq!(m["task_counts"]["G-mathematical-consolidation"]["TRAINING_ELIGIBLE"], 1);
    assert!(sft_rows(&d.join("ds")).iter().all(|t| t["task"] != "A-existing-theorem-recognition" || t["prompt"]["statement"]["name"] == "B.t"));
}

/// Review of #1901 (P2): two runs aimed at one directory: exactly one
/// publishes, and the files match its manifest; no staging is left behind.
#[test]
fn concurrent_dataset_runs_publish_once() {
    let d = tmp("race");
    let ad = fixture(&d);
    let acq = d.join("acq");
    acquire(&ad, &acq);
    let out = d.join("ds");
    let results: Vec<MathematicalOutcome<Value>> = std::thread::scope(|sc| {
        let hs: Vec<_> = ["seed-a", "seed-b", "seed-c", "seed-d"].iter().map(|seed| {
            let (acq, out) = (acq.clone(), out.clone());
            sc.spawn(move || run_dataset(&DatasetArgs {
                acquisition: acq, out, split_seed: (*seed).into(), source_root: None, revocations: None, obstructions: None,
            }).unwrap())
        }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let won: Vec<&Value> = results.iter().filter_map(|r| match r { MathematicalOutcome::Accepted(m) => Some(m), _ => None }).collect();
    assert_eq!(won.len(), 1, "exactly one run publishes");
    assert!(results.iter().all(|r| match r {
        MathematicalOutcome::Accepted(_) => true,
        MathematicalOutcome::Refused(x) => x.code == "dataset-exists",
        _ => false,
    }));
    let man: Value = serde_json::from_slice(&std::fs::read(out.join("manifest.json")).unwrap()).unwrap();
    assert_eq!(&man, won[0]);
    for (view, h) in man["content_hashes"].as_object().unwrap() {
        assert_eq!(sha(&out.join(format!("{view}.jsonl"))), h.as_str().unwrap(), "{view} matches the manifest");
    }
    let leftovers: Vec<_> = std::fs::read_dir(&d).unwrap().flatten().filter(|e| e.file_name().to_string_lossy().contains("staging")).collect();
    assert!(leftovers.is_empty(), "no staging directory left");
}
