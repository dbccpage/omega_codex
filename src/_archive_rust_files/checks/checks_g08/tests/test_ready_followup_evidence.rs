//! Source custody for the follow-up queue. Mathematical computations run in their own targets.
#[path = "support/recorded_inputs.rs"]
mod recorded_inputs;

use codex_check_common::{repo_root, sha256_hex};
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;

const LEDGER: &str = "dag/derivations/integration/ready_intake_25/verified_results.rust-workspace.json";

fn read(path: &str) -> Vec<u8> {
    let source = match path.strip_prefix("atlas/sources/cognitive_warfare/") {
        Some(relative) => repo_root().join("atlas/papers/004_cognitive_warfare_and_limits_of_knowing").join(relative),
        Some(relative) => repo_root().join("atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS").join(relative),
        None => repo_root().join(path),
    };
    fs::read(source).unwrap_or_else(|e| panic!("{path}: {e}"))
}
fn json(path: &str) -> Value {
    serde_json::from_slice(&read(path)).unwrap()
}
fn s(v: &Value) -> &str {
    v.as_str().unwrap()
}
fn audited_file(row: &Value, name: &str) -> Vec<u8> {
    let source = read(s(&row[name]));
    assert_eq!(sha256_hex(&source), s(&row[format!("{name}_sha256")]));
    source
}
fn axioms(v: &Value) {
    for a in v.as_array().unwrap() {
        assert!(matches!(
            s(a),
            "Classical.choice" | "Quot.sound" | "propext"
        ));
    }
}

#[test]
fn original_host_proofs_match_sources_anchors_and_build_status() {
    let ledger = json(LEDGER);
    let mut found = BTreeSet::new();
    for r in ledger["results"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["method"] == "recorded_lean")
    {
        audited_file(r, "source");
        let record: Value = serde_json::from_slice(&audited_file(r, "receipt")).unwrap();
        let declarations = r["declarations"].as_array().unwrap();
        assert_eq!(declarations.len(), 2);
        found.insert(s(&r["target"]));
        match s(&r["target"]) {
            "OWE-3073" => {
                let replay = &record["lean_replay"];
                assert_eq!(replay["axiom_audit_exit_code"], 0);
                let build = replay["results"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|b| b["source"] == r["source"])
                    .unwrap();
                assert_eq!(build["exit_code"], 0);
                for key in [
                    "source_unchanged_during_build",
                    "admission_scan_passed",
                    "axiom_audit_passed",
                    "built_successfully",
                    "anchors_reported",
                ] {
                    assert_eq!(build[key], true);
                }
                assert_eq!(build["sha256"], r["source_sha256"]);
                assert_eq!(build["sha256_after_build"], r["source_sha256"]);
                for name in declarations {
                    assert!(build["anchors"].as_array().unwrap().contains(name));
                    axioms(&build["axioms"][s(name)]);
                }
            }
            "OWE-3077" => {
                assert_eq!(record["fresh_compilation"], true);
                assert_eq!(record["formalized_in_lean"], true);
                assert!(record["custom_axioms"].as_array().unwrap().is_empty());
                assert_eq!(
                    record["sources"]["lean4/Bell/CompleteQuantumUnbounded.lean"],
                    r["source_sha256"]
                );
                for name in declarations {
                    axioms(&record["declarations"][s(name)]);
                }
            }
            other => panic!("unexpected original host {other}"),
        }
    }
    assert_eq!(found, BTreeSet::from(["OWE-3073", "OWE-3077"]));
}

#[test]
fn both_censuses_preserve_bounds_class_partitions_and_sampling_scope() {
    let ledger = json(LEDGER);
    let mut found = 0;
    for r in ledger["results"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|r| r["method"] == "replayed_census")
    {
        let receipt: Value = serde_json::from_slice(&audited_file(r, "receipt")).unwrap();
        let v = &receipt["results"][s(&r["census"])];
        let (count, classes, forms, arity, insts) = match s(&r["target"]) {
            "OWE-3079" => (56020, 5698, 2, 2, 3),
            "OWE-3080" => {
                let sweep = &v["sample_sweep"];
                assert_eq!(sweep["seed"], 42);
                assert_eq!(sweep["sample_count"], 10000);
                assert_eq!(sweep["refined_class_count"], 4218);
                assert_eq!(sweep["brute_class_count"], 4218);
                assert_eq!(sweep["falsifier_count"], 0);
                (338650, 57266, 1, 3, 4)
            }
            other => panic!("unexpected census {other}"),
        };
        assert_eq!(
            v["bounds"],
            serde_json::json!({"max_data":3,"max_forms":forms,"max_arity":arity,"max_insts":insts})
        );
        assert_eq!(v["regime_count"], count);
        assert_eq!(v["refined_class_count"], classes);
        assert_eq!(v["brute_class_count"], classes);
        assert_eq!(v["falsifier_count"], 0);
        assert_eq!(v["agreement"], true);
        assert_eq!(v["general_soundness"], "OPEN");
        found += 1;
    }
    assert_eq!(found, 2);
}

#[test]
fn followup_rows_bind_queue_order_owners_and_test_sources() {
    let locations = recorded_inputs::locations();
    let ledger = json(LEDGER);
    let dag = json("dag/derivation_dag.json");
    let nodes = dag["nodes"].as_array().unwrap();
    let edges = dag["edges"].as_array().unwrap();
    let rows = ledger["results"].as_array().unwrap();
    assert_eq!(rows.len(), 25);
    assert_eq!(ledger["after"], "OWE-3068");
    assert_eq!(ledger["next"], "OWE-3095");
    assert_eq!(ledger["passed_over"].as_array().unwrap().len(), 1);
    assert_eq!(ledger["passed_over"][0]["target"], "OWE-3076");
    assert_eq!(
        sha256_hex(&read(s(&ledger["tfqm_test_file"]))),
        s(&ledger["tfqm_test_sha256"])
    );
    assert_eq!(
        sha256_hex(&read("code/rust/Cargo.lock")),
        s(&ledger["tfqm_lock_sha256"])
    );
    for ((i, id), r) in (3069..=3094).filter(|i| *i != 3076).enumerate().zip(rows) {
        assert_eq!(r["target"], format!("OWE-{id}"));
        assert_eq!(r["owner"], format!("DER-{}", 16351 + i));
        let owner = nodes.iter().find(|n| n["id"] == r["owner"]).unwrap();
        assert!(edges.iter().any(|e| e["from"] == r["owner"]
            && e["to"] == r["target"]
            && e["kind"] == "extends_to"));
        if r["method"] == "exact_rust" || r["method"] == "written_proof_and_finite_rust" {
            audited_file(r, "source");
            for (p, h) in r["other_sources"].as_object().unwrap() {
                assert_eq!(sha256_hex(&read(p)), s(h));
            }
            assert_eq!(
                owner["artifacts"]["rust_checks"][0],
                ledger["tfqm_test_file"]
            );
        } else if r["method"] == "native_lean" {
            let recorded = s(&r["receipt"]);
            let receipt = json(recorded_inputs::current(&locations, recorded));
            assert_eq!(receipt["verified"], true);
            assert_eq!(
                sha256_hex(&read(s(&receipt["source"]))),
                s(&receipt["source_sha256"])
            );
            for name in r["declarations"].as_array().unwrap() {
                axioms(&receipt["dependencies"][s(name)]);
            }
        }
    }
}
