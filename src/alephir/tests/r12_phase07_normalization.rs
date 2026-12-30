//! Phase 07 (TARGET 007): normal forms and axiom census over a real Lean 4.35
//! export, through the CLI, from JSONL and from an ingested database.
//!
//! AuthorityEffect: None.

use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/phase07").join(name)
}

fn run(args: &[&str]) -> Value {
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir")).args(args).output().unwrap();
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stdout));
    serde_json::from_slice(&out.stdout).unwrap()
}

fn census_summary(p: &Value) -> (Value, usize) {
    (p["payload"]["axiom_status_counts"].clone(), p["payload"]["flagged_total"].as_u64().unwrap() as usize)
}

fn flagged<'a>(p: &'a Value, name: &str) -> Option<&'a Value> {
    p["payload"]["flagged"].as_array().unwrap().iter().find(|e| e["name"] == name)
}

#[test]
fn environment_export_census_finds_every_taint_with_witnesses() {
    let env = fixture("taint_env.jsonl");
    let p = run(&["axiom-census", "--jsonl", env.to_str().unwrap()]);
    let counts = &p["payload"]["axiom_status_counts"];
    assert_eq!(counts["nonstandard"], 12);
    assert_eq!(counts["standard-only"], 10);
    assert_eq!(p["payload"]["disagreements"].as_array().unwrap().len(), 0);
    let top = flagged(&p, "top").unwrap();
    assert_eq!(top["categories"], serde_json::json!(["sorry"]));
    assert_eq!(top["witnesses"][0]["path"], serde_json::json!(["top", "h4", "h3", "h2", "h1"]));
    let ntop = flagged(&p, "ntop").unwrap();
    assert_eq!(ntop["categories"], serde_json::json!(["native-decide"]));
    assert_eq!(ntop["witnesses"][0]["path"].as_array().unwrap().len(), 5);
    let ax = flagged(&p, "usesAx").unwrap();
    assert_eq!(ax["witnesses"][0]["path"], serde_json::json!(["usesAx", "myAx"]));
    for clean in ["clean", "cl", "fstT", "a"] {
        assert!(flagged(&p, clean).is_none(), "{clean}");
    }
}

#[test]
fn scan_export_census_never_reports_clean_without_evidence() {
    let scan = fixture("taint_scan.jsonl");
    let p = run(&["axiom-census", "--jsonl", scan.to_str().unwrap()]);
    let counts = &p["payload"]["axiom_status_counts"];
    assert!(counts.get("standard-only").is_none(), "{counts}");
    // Review 1872 F7: an incomplete closure is `incomplete` even when it
    // already reaches a non-standard axiom; the taint stays flagged.
    assert!(counts.get("nonstandard").is_none(), "{counts}");
    assert_eq!(counts["incomplete"], 22);
    assert_eq!(p["payload"]["flagged_total"], 2);
}

#[test]
fn normal_forms_cluster_universe_swaps_not_projections() {
    let env = fixture("taint_env.jsonl");
    let p = run(&["normal-forms", "--jsonl", env.to_str().unwrap(), "--member-limit", "50"]);
    let clusters = p["payload"]["l2a_clusters"].as_array().unwrap();
    let names = |c: &Value| -> Vec<String> {
        let mut v: Vec<String> = c["members"].as_array().unwrap().iter().map(|m| m["name"].as_str().unwrap().to_owned()).collect();
        v.sort();
        v
    };
    let abc = clusters.iter().find(|c| names(c).contains(&"a".to_owned())).unwrap();
    assert_eq!(names(abc), vec!["a", "b", "c"]);
    assert_eq!(abc["distinct_type_keys"], 3);
    assert!(clusters.iter().all(|c| !names(c).contains(&"d".to_owned())));
    assert!(clusters.iter().all(|c| !(names(c).contains(&"fstT".to_owned()) && names(c).contains(&"sndT".to_owned()))));
    assert_eq!(p["payload"]["refused"], 0);
}

#[test]
fn database_source_agrees_with_jsonl_source() {
    let env = fixture("taint_env.jsonl");
    let dir = std::env::temp_dir().join(format!("alephir_r12_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let db = dir.join("c.sqlite");
    run(&["ingest", "--db", db.to_str().unwrap(), "--input", env.to_str().unwrap(),
          "--compiler", "4.35.0", "--exporter", "aleph-export-ir", "--package", "p07"]);
    let from_db = run(&["axiom-census", "--db", db.to_str().unwrap()]);
    let from_jsonl = run(&["axiom-census", "--jsonl", env.to_str().unwrap()]);
    assert_eq!(census_summary(&from_db), census_summary(&from_jsonl));
    let nf_db = run(&["normal-forms", "--db", db.to_str().unwrap()]);
    let nf_js = run(&["normal-forms", "--jsonl", env.to_str().unwrap()]);
    assert_eq!(nf_db["payload"]["l2a_clusters_total"], nf_js["payload"]["l2a_clusters_total"]);
    assert_eq!(nf_db["payload"]["normalized"], nf_js["payload"]["normalized"]);
    // usage: both sources at once is refused
    let out = Command::new(env!("CARGO_BIN_EXE_aleph-ir"))
        .args(["normal-forms", "--db", db.to_str().unwrap(), "--jsonl", env.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    let _ = std::fs::remove_dir_all(&dir);
}
