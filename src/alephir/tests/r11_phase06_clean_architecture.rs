//! ALEPHIR_REFACTOR_006 Clean Architecture fitness for the Rust layers.
//!
//! AuthorityEffect: None.
//!
//! `src/domain` is pure: no file system, clock, environment, process,
//! network, SQLite, and no import of `application` or `infrastructure`
//! (test modules excepted). `application` does not open SQLite itself.
//! The crate is its own Cargo workspace root.

use std::fs;
use std::path::{Path, PathBuf};

const DOMAIN_FORBIDDEN: &[&str] = &[
    "std::fs",
    "std::time",
    "Instant",
    "SystemTime",
    "std::env",
    "std::process",
    "std::net",
    "std::thread",
    "sqlite",
    "crate::infrastructure",
    "crate::application",
    "super::infrastructure",
    "super::application",
    "rusqlite",
    "File::",
];

fn crate_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// Source text before the first `#[cfg(test)]` that opens a test module
/// (test modules may read shared fixture files). A `#[cfg(test)]` on a
/// single item does not hide the code after it.
fn production_part(text: &str) -> &str {
    let mut at = 0;
    while let Some(i) = text[at..].find("#[cfg(test)]") {
        let start = at + i;
        let rest = text[start + "#[cfg(test)]".len()..].trim_start();
        if rest.starts_with("mod ") || rest.starts_with("pub mod ") {
            return &text[..start];
        }
        at = start + 1;
    }
    text
}

/// Grouped imports (`use std::{fs, time::Instant}`) name the module
/// without the `std::` prefix; expand them so the token scan sees them.
fn expand_grouped_std(line: &str) -> String {
    match line.find("std::{") {
        Some(i) => {
            let inner = &line[i + "std::{".len()..];
            let inner = inner.split('}').next().unwrap_or(inner);
            let mut out = line.to_owned();
            for part in inner.split(',') {
                out.push_str(" std::");
                out.push_str(part.trim());
            }
            out
        }
        None => line.to_owned(),
    }
}

fn code_lines(text: &str) -> impl Iterator<Item = (usize, &str)> {
    text.lines()
        .enumerate()
        .map(|(i, l)| (i + 1, l.trim_start()))
        .filter(|(_, l)| !l.starts_with("//"))
}

fn violations_in(path: &Path, text: &str, forbidden: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    for (n, line) in code_lines(production_part(text)) {
        let line = expand_grouped_std(line);
        for token in forbidden {
            if line.contains(token) {
                out.push(format!("{}:{n} {token}", path.display()));
            }
        }
    }
    out
}

/// Every `.rs` file under `dir`, recursively (sub-modules included).
fn rs_files(dir: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).expect("read dir") {
            let p = e.expect("entry").path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|e| e == "rs") {
                v.push(p);
            }
        }
    }
    v.sort();
    v
}

#[test]
fn domain_layer_is_pure() {
    let mut bad = Vec::new();
    for path in rs_files(&crate_dir().join("src").join("domain")) {
        let text = fs::read_to_string(&path).expect("read");
        bad.extend(violations_in(&path, &text, DOMAIN_FORBIDDEN));
    }
    assert!(bad.is_empty(), "domain leaks: {bad:#?}");
}

#[test]
fn application_layer_opens_no_sqlite_directly() {
    let mut bad = Vec::new();
    for path in rs_files(&crate_dir().join("src").join("application")) {
        let text = fs::read_to_string(&path).expect("read");
        bad.extend(violations_in(
            &path,
            &text,
            &["sqlite3_", "libsqlite3_sys", "prepare(\""],
        ));
    }
    assert!(bad.is_empty(), "application leaks: {bad:#?}");
}

#[test]
fn scanner_catches_each_leak_and_ignores_comments_and_tests() {
    let p = Path::new("x.rs");
    for leak in [
        "use std::fs;",
        "let t = std::time::Instant::now();",
        "use crate::infrastructure::store::CorpusStore;",
        "let v = std::env::var(\"X\");",
        "use std::{collections::HashMap, fs};",
        "use std::{time::Instant};",
        "use super::super::infrastructure::clock;",
        "#[cfg(test)]\nfn helper() {}\nuse std::fs;",
    ] {
        assert!(
            !violations_in(p, leak, DOMAIN_FORBIDDEN).is_empty(),
            "{leak}"
        );
    }
    assert!(violations_in(p, "// std::fs in a comment", DOMAIN_FORBIDDEN).is_empty());
    assert!(violations_in(
        p,
        "fn f() {}\n#[cfg(test)]\nmod t { use std::fs; }",
        DOMAIN_FORBIDDEN
    )
    .is_empty());
}

#[test]
fn crate_is_its_own_workspace_root() {
    let manifest = fs::read_to_string(crate_dir().join("Cargo.toml")).expect("Cargo.toml");
    assert!(
        manifest.lines().any(|l| l.trim() == "[workspace]"),
        "no [workspace] table"
    );
}
