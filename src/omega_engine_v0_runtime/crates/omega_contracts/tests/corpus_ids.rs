//! Contract-id uniqueness: the live corpus has none repeated, and an injected repeat is named.
//! AuthorityEffect: None.

use omega_contracts::corpus_ids::duplicate_contract_ids;
use std::path::{Path, PathBuf};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let p = entry.unwrap().path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "yaml") {
            out.push(p);
        }
    }
}

#[test]
fn live_canonical_corpus_has_one_file_per_contract_id() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../omega_engine_governance/contracts/contract_canonical_definitions");
    let mut paths = Vec::new();
    walk(&corpus, &mut paths);
    let files: Vec<(String, String)> = paths
        .iter()
        .map(|p| (p.display().to_string(), std::fs::read_to_string(p).unwrap()))
        .collect();
    assert!(files.len() > 300);
    assert_eq!(duplicate_contract_ids(&files), Vec::new());
}

#[test]
fn injected_repeat_is_named_with_both_paths() {
    let doc = "contract_id: \"urn:omega:test:x:v1\"\nkind: k\n".to_string();
    let files = vec![("a/x.yaml".to_string(), doc.clone()), ("b/x.yaml".to_string(), doc)];
    let dup = duplicate_contract_ids(&files);
    assert_eq!(dup, vec![("urn:omega:test:x:v1".to_string(), vec!["a/x.yaml".to_string(), "b/x.yaml".to_string()])]);
}
