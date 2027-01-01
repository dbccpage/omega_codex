//! Pins for the one operad colour catalog.
//!
//! - The catalog bytes are pinned by SHA-256, so an admission is a reviewed change.
//! - Each family equals the code its `owner` names.
//! - Every colour in the skill/anti-skill pattern files is in the `pattern` family,
//!   and the family holds nothing the patterns do not use.
//! - Every declared extension is used, verbatim, in each file it names.
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use omega_operad_theory::applications::OEAS_ADMITTED_PORT_COLOURS;
use omega_operad_theory::{colour_catalog, colour_catalog_sha256, ADMITTED_FINITE_COLOURS};

/// Repin only when the catalog's colour set changes on purpose.
const PINNED_CATALOG_SHA256: &str =
    "22f2fe3f2963c758916f926bc1a60094e087c4beecc4e471f2650b7feb786b1f";

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").join("..")
}

fn family(name: &str) -> Vec<String> {
    colour_catalog()
        .expect("embedded catalog")
        .family(name)
        .unwrap_or_else(|| panic!("family '{name}' missing"))
        .to_vec()
}

#[test]
fn catalog_digest_is_pinned() {
    assert_eq!(colour_catalog_sha256(), PINNED_CATALOG_SHA256);
}

#[test]
fn span_sort_family_is_admitted_finite_colours() {
    let consts: Vec<String> = ADMITTED_FINITE_COLOURS
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    assert_eq!(family("span_sort"), consts);
}

#[test]
fn oeas_port_family_is_oeas_admitted_port_colours() {
    let consts: Vec<String> = OEAS_ADMITTED_PORT_COLOURS
        .iter()
        .map(|s| (*s).to_owned())
        .collect();
    assert_eq!(family("oeas_port"), consts);
}

fn markdown_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|e| e.expect("dir entry").path())
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            markdown_files(&path, out);
        } else if path.extension().is_some_and(|x| x == "md") {
            out.push(path);
        }
    }
}

/// Colour names on the two frontmatter keys, ignoring a trailing `# comment`.
fn frontmatter_colours(text: &str) -> Vec<String> {
    let Some(rest) = text.strip_prefix("---\n") else {
        return Vec::new();
    };
    let Some(end) = rest.find("\n---") else {
        return Vec::new();
    };
    let mut names = Vec::new();
    for line in rest[..end].lines() {
        let value = if let Some(v) = line.strip_prefix("operad_source_colours:") {
            v
        } else if let Some(v) = line.strip_prefix("operad_target_colour:") {
            v
        } else {
            continue;
        };
        let value = value.split('#').next().unwrap_or("");
        for part in value.split(',') {
            let name = part
                .trim()
                .trim_matches(|c| c == '[' || c == ']')
                .trim()
                .trim_matches('"');
            if !name.is_empty() {
                names.push(name.to_owned());
            }
        }
    }
    names
}

#[test]
fn pattern_family_is_exactly_the_colours_the_patterns_use() {
    let root = repo_root().join("omega_engine_operads/patterns");
    let mut files = Vec::new();
    markdown_files(&root, &mut files);
    let mut used = BTreeSet::new();
    let mut with_colours = 0usize;
    for file in &files {
        let text = std::fs::read_to_string(file).expect("pattern file");
        let names = frontmatter_colours(&text);
        if !names.is_empty() {
            with_colours += 1;
        }
        used.extend(names);
    }
    // 155 of the 200 pattern files declared colours on 2026-11-09; the math patterns declare none.
    assert!(
        with_colours >= 155,
        "only {with_colours} pattern files declare colours"
    );
    let declared: BTreeSet<String> = family("pattern").into_iter().collect();
    assert_eq!(
        used, declared,
        "pattern colours differ from the catalog's pattern family"
    );
}

#[test]
fn every_declared_extension_is_used_where_it_says() {
    let catalog = colour_catalog().expect("embedded catalog");
    let root = repo_root();
    for ext in &catalog.declared_extensions {
        for rel in &ext.used_in {
            let text = std::fs::read_to_string(root.join(rel))
                .unwrap_or_else(|e| panic!("extension '{}': {rel}: {e}", ext.id));
            let used = text
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .any(|w| w == ext.id);
            assert!(used, "extension '{}' is not used in {rel}", ext.id);
        }
    }
}
