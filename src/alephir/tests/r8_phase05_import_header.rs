//! Phase 05: Rust `parse_import_facts` against the shared cases file
//! produced by the Python oracle (`module_identity.parse_import_facts`).
//! The Python side re-checks the same file
//! (`omega_engine/alephir/tests/test_phase05_rust_corpus.py`).
//!
//! AuthorityEffect: None.

use aleph_ir::domain::import_header::{parse_import_facts, IMPORT_PARSER_VERSION};
use std::collections::BTreeMap;
use std::path::PathBuf;

fn cases_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../omega_engine/alephir/tests/fixtures/import_header_v3/cases.json")
}

#[test]
fn shared_import_header_cases_match_python_oracle() {
    let raw = std::fs::read_to_string(cases_path()).expect("cases file");
    let doc: serde_json::Value = serde_json::from_str(&raw).expect("json");
    assert_eq!(doc["parser_version"], IMPORT_PARSER_VERSION);
    let cases = doc["cases"].as_array().expect("cases");
    assert!(cases.len() >= 50, "cases file too small: {}", cases.len());
    let mut failures = Vec::new();
    for (idx, case) in cases.iter().enumerate() {
        let text = case["text"].as_str().unwrap();
        let lean = case["lean_header_only"].as_bool().unwrap();
        let got = parse_import_facts(text, lean);
        let want_targets: Vec<String> = serde_json::from_value(case["targets"].clone()).unwrap();
        let want_mods: BTreeMap<String, Vec<String>> =
            serde_json::from_value(case["modifiers"].clone()).unwrap();
        let want_anoms = case["anomalies"].as_u64().unwrap() as usize;
        if got.targets != want_targets || got.modifiers != want_mods || got.anomalies != want_anoms
        {
            failures.push(format!(
                "case {idx} {text:?} lean={lean}: got {:?} {:?} {} want {:?} {:?} {}",
                got.targets, got.modifiers, got.anomalies, want_targets, want_mods, want_anoms
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn mutation_control_moves_the_result() {
    // A parity pass must not be vacuous: changing one byte of a header
    // changes the parsed facts.
    let a = parse_import_facts("import A.B\n", true);
    let b = parse_import_facts("import A.C\n", true);
    assert_ne!(a, b);
}
