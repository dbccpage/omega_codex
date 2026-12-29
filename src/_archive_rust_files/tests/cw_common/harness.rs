//! Shared axiom census and node-id check for the CognitiveWarfare migration tests.
//! Each integration test includes this file with `#[path]`. Cargo does not build a
//! directory under `tests/` as its own test crate.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
}

fn word_has(needle: &str, text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
            let after = i + n.len();
            let after_ok = after == bytes.len() || !bytes[after].is_ascii_alphanumeric() && bytes[after] != b'_';
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn id_in_band(id: &str) -> bool {
    if let Some(rest) = id.strip_prefix("DER-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (10500..=10999).contains(&n);
        }
    }
    if let Some(rest) = id.strip_prefix("OWE-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (8000..=8999).contains(&n);
        }
    }
    false
}

/// Read `lean_rel`, reject forbidden tokens, require `theorem_count` theorems,
/// require the DAG codes `CW-M0N-` to be exactly `expected_ids`, and print axioms.
pub fn check_module(
    lean_rel: &str,
    import_path: &str,
    short_name: &str,
    theorem_count: usize,
    code_prefix: &str,
    expected_ids: &[&str],
) {
    let root = repo_root();
    let source = fs::read_to_string(root.join(Path::new(lean_rel))).expect("lean source");
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        assert!(!word_has(bad, &source), "forbidden token {bad}");
    }
    let mut names = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name = rest
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap();
            names.push(name.to_string());
        }
    }
    assert_eq!(names.len(), theorem_count);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = format!("\"code\": \"{code_prefix}");
    let mut search_from = 0usize;
    while let Some(rel) = dag_text[search_from..].find(&marker) {
        let at = search_from + rel;
        let prior = &dag_text[..at];
        let id_key = prior.rfind("\"id\": \"").expect("id before code");
        let id_start = id_key + "\"id\": \"".len();
        let id_end = dag_text[id_start..].find('"').expect("id end") + id_start;
        let id = &dag_text[id_start..id_end];
        assert!(id_in_band(id), "id {id} outside the allowed band");
        found.push(id.to_string());
        search_from = at + marker.len();
    }
    found.sort();
    let mut expected: Vec<&str> = expected_ids.to_vec();
    expected.sort();
    assert_eq!(found, expected, "{code_prefix}");

    let tmp = std::env::temp_dir().join(format!("cw_{short_name}_axioms.lean"));
    let mut script = format!("import {import_path}\n");
    for name in &names {
        script.push_str(&format!("#print axioms {short_name}.{name}\n"));
    }
    fs::write(&tmp, script).expect("temp lean");
    let output = Command::new("lake")
        .args(["env", "lean", tmp.to_str().expect("tmp path")])
        .current_dir(&root)
        .output()
        .expect("lake env lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "axiom print failed\n{stdout}\n{stderr}");
    for line in stdout.lines() {
        if let Some(rest) = line.split("depends on axioms:").nth(1) {
            let inside = rest.trim().trim_start_matches('[').trim_end_matches(']');
            for axiom in inside.split(',') {
                let axiom = axiom.trim();
                if axiom.is_empty() {
                    continue;
                }
                assert!(axiom == "propext" || axiom == "Quot.sound", "bad axiom {axiom} in {line}");
            }
        } else {
            assert!(line.contains("does not depend on any axioms"), "unexpected axiom line: {line}");
        }
    }
}
