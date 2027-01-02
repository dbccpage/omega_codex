//! Census: the DDC alphabet `{E, R, C, I, Λ, D, M, T}` is listed once in the workspace.
//!
//! AuthorityEffect: None.
//!
//! A production source that quotes all eight letters within any run of
//! [`WINDOW`] consecutive lines is taken to list the alphabet again. Letters used one
//! at a time in the transition rules of an automaton are spread wider than that and are
//! not a list. The only definition is `omega_types/src/ddc_op.rs`; every other crate calls
//! `DdcOp::from_canonical_letter`, `DdcOp::from_letter` or `DdcOp::CANONICAL_LETTERS`.
//! Test code (after `#[cfg(test)]`, and the shared `tests/` tree) is out of the census.
//! The census is lexical: it catches a copied list, not a copy spelled another way.

use std::fs;
use std::path::{Path, PathBuf};

const LETTERS: [&str; 8] = ["E", "R", "C", "I", "Λ", "D", "M", "T"];

const DEFINITION: &str = "omega_types/src/ddc_op.rs";

/// Lines in which eight quoted letters count as one list. The match in the retired
/// `canonical_letter` of `omega_symbol_game/src/ddc.rs` spanned 10 lines.
const WINDOW: usize = 12;

fn rust_sources(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name();
        let name = name.to_string_lossy();
        if path.is_dir() {
            if name == "target" || name == "tests" || name.starts_with('.') {
                continue;
            }
            rust_sources(&path, out);
        } else if name.ends_with(".rs") {
            out.push(path);
        }
    }
}

fn quotes_every_letter(text: &str) -> bool {
    LETTERS
        .iter()
        .all(|letter| text.contains(&format!("\"{letter}\"")))
}

fn lists_the_alphabet(text: &str) -> bool {
    let lines: Vec<&str> = text.lines().collect();
    (0..lines.len()).any(|start| {
        let end = (start + WINDOW).min(lines.len());
        quotes_every_letter(&lines[start..end].join("\n"))
    })
}

#[test]
fn the_ddc_alphabet_is_defined_once() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    rust_sources(&root, &mut files);
    assert!(
        files.len() > 1000,
        "the census found too few sources: {}",
        files.len()
    );
    let mut defining: Vec<String> = Vec::new();
    for file in files {
        let Ok(text) = fs::read_to_string(&file) else {
            continue;
        };
        let production = text.split("#[cfg(test)]").next().unwrap_or("");
        if !lists_the_alphabet(production) {
            continue;
        }
        let relative = file
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        defining.push(relative);
    }
    defining.sort();
    assert_eq!(
        defining,
        vec![DEFINITION.to_string()],
        "a second DDC alphabet list; use omega_types::ddc_op::DdcOp instead"
    );
}

#[test]
fn the_window_tells_a_list_from_rules_that_use_letters_one_at_a_time() {
    assert!(lists_the_alphabet(
        "matches!(l,\n\"E\" | \"R\" | \"C\" | \"I\" | \"Λ\" | \"D\" | \"M\" | \"T\")"
    ));
    let spread: String = LETTERS
        .iter()
        .map(|letter| format!("if l == \"{letter}\" {{}}\n{}", "\n".repeat(WINDOW)))
        .collect();
    assert!(quotes_every_letter(&spread));
    assert!(!lists_the_alphabet(&spread));
}
