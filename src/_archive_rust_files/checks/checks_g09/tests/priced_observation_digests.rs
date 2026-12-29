//! The stored statement-digest table against the current source, without Lean.
//! (The Python script had no test; this one is new.)
//!
//! It checks only that the table lists exactly the declarations found in
//! `fm/lean/Math/InformationTheory/PricedObservation.lean`, in order and with the same kinds. The digests
//! themselves need the Lean toolchain: `priced_observation_digests --check`.

use checks_g09::priced_observation_digests::{declarations, SOURCE, TABLE};
use checks_g09::pyjson::parse_bytes;
use codex_check_common::repo_path;

#[test]
fn stored_table_lists_the_declarations_of_the_source() {
    let source = std::fs::read_to_string(repo_path(SOURCE)).unwrap();
    let found = declarations(&source);
    assert!(!found.is_empty());
    let table = parse_bytes(&std::fs::read(repo_path(TABLE)).unwrap()).unwrap();
    assert_eq!(table.get("source").and_then(|s| s.as_str()), Some(SOURCE));
    let stored: Vec<(String, String)> = table
        .get("declarations")
        .and_then(|d| d.as_arr())
        .expect("declarations")
        .iter()
        .map(|row| {
            let field = |k: &str| row.get(k).and_then(|v| v.as_str()).unwrap_or_else(|| panic!("no {k}")).to_string();
            assert_eq!(field("sha256").len(), 64);
            (field("kind"), field("name"))
        })
        .collect();
    assert_eq!(stored, found);
}
