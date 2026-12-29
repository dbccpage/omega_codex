//! Audit the Milestone 4 derivation papers in dag/derivations/03_finite_obstruction/.
//!
//! Checks, per paper: none of the forbidden terms occurs (whole words, any case); every
//! required numbered section heading is present; the front matter has the required keys, the
//! expected stage and claim-hygiene value; the oracle file, the four test-tier files and the
//! Lean file it names exist. Across papers: there are exactly 31, every expected id is
//! present, and each child named by a paper that is itself one of the 31 lists that paper as
//! a parent. Links to nodes outside the 31 papers, and the DAG file, are not read.
//!
//! The front matter is read with the small parser in `frontmatter`, not a full YAML reader.

use crate::frontmatter;
use crate::pyjson::J;
use codex_check_common::repo_path;
use std::path::Path;

pub const PAPERS_DIR: &str = "dag/derivations/03_finite_obstruction";
pub const EXPECTED_PAPERS: usize = 31;

pub const FORBIDDEN_PHRASES: [&str; 21] = [
    "proves", "prove", "proved", "proving", "guarantees", "mathematically verifies", "fundamentally",
    "true intelligence", "impossible", "universal", "flawless", "perfectly", "clearly", "obviously",
    "simply", "merely", "weaponized", "metaphysics", "ontology", "philosophy", "philosophical",
];

pub const REQUIRED_SECTIONS: [&str; 19] = [
    "## §1. Mathematical Statement",
    "### 1.1 Context & Scope",
    "### 1.2 Formal Mathematical Statement",
    "### 1.3 Admitted Structural Imports",
    "### 1.4 Governing Obligation",
    "### 1.5 Claim Hygiene Scope",
    "## §2. Formal Proof Correspondence",
    "### 2.1 Lean 4 Module",
    "### 2.2 Primary Declarations & Theorems",
    "### 2.3 Axiom Audit & Proof Tactics",
    "## §3. Computational Complexity / Mechanics",
    "### 3.1 Implementation",
    "### 3.2 Algorithmic Complexity",
    "### 3.3 Exact Arithmetic & Refusal Semantics",
    "## §4. Falsification Criteria / Negative Controls",
    "### 4.1 Epistemic Falsification Boundary",
    "### 4.2 Concrete Negative Controls & Countermodels",
    "### 4.3 Test Suite Integration",
    "### 4.4 DAG Dependency Linkages",
];

pub const EXPECTED_IDS: [&str; 31] = [
    "TFQ-0003", "TFQ-0319", "TFQ-0320", "TFQ-0321", "TFQ-0322", "TFQ-0323", "TFQ-0324", "TFQ-0325", "TFQ-0326",
    "TFQ-0600", "TFQ-0601", "TFQ-0602", "TFQ-0603", "TFQ-0604", "TFQ-0605", "TFQ-0606", "TFQ-0607", "TFQ-0608",
    "TFQ-0609", "TFQ-0610", "TFQ-0611", "TFQ-0612", "TFQ-0613", "TFQ-0614",
    "TFQ-0679", "TFQ-0680", "TFQ-0681", "TFQ-0682", "TFQ-0683", "TFQ-0684", "TFQ-0685",
];

pub const REQUIRED_KEYS: [&str; 14] = [
    "id", "code", "title", "stage", "status", "uuid", "parents", "children", "ledger_rows", "lean_module",
    "lean_theorems", "rust_oracle", "test_tiers", "claim_hygiene",
];

/// The first forbidden phrase in the text, as written there: leftmost position, and at one
/// position the first phrase of the list that sits between word boundaries.
pub fn first_forbidden(text: &str) -> Option<&str> {
    let lower = text.to_ascii_lowercase();
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut best: Option<(usize, usize)> = None;
    for phrase in FORBIDDEN_PHRASES {
        for (i, _) in lower.match_indices(phrase) {
            let end = i + phrase.len();
            let bounded =
                !text[..i].chars().next_back().is_some_and(is_word) && !text[end..].chars().next().is_some_and(is_word);
            if bounded {
                if best.map(|(b, _)| i < b).unwrap_or(true) {
                    best = Some((i, end));
                }
                break;
            }
        }
    }
    best.map(|(i, end)| &text[i..end])
}

fn text_of<'a>(fm: &'a J, key: &str, name: &str) -> Result<&'a str, String> {
    fm[key].as_str().ok_or_else(|| format!("front-matter {key} is not text in {name}"))
}

/// Audit one paper against the files under `root`; returns its front matter.
pub fn audit_paper(paper_path: &Path, root: &Path) -> Result<J, String> {
    let name = paper_path.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
    let text = std::fs::read_to_string(paper_path).map_err(|e| format!("{name}: {e}"))?.replace("\r\n", "\n");

    if let Some(found) = first_forbidden(&text) {
        return Err(format!("Claim Hygiene violation in {name}: found {found:?}"));
    }
    for sec in REQUIRED_SECTIONS {
        if !text.contains(sec) {
            return Err(format!("Missing section {sec:?} in {name}"));
        }
    }
    if text.splitn(3, "---").count() < 3 {
        return Err(format!("Malformed frontmatter in {name}"));
    }
    let fm = frontmatter::of_document(&text).map_err(|e| format!("Malformed frontmatter in {name}: {e}"))?;
    let mut missing: Vec<&str> = REQUIRED_KEYS.iter().copied().filter(|k| !fm.has(k)).collect();
    missing.sort();
    if !missing.is_empty() {
        return Err(format!("Missing frontmatter keys in {name}: {missing:?}"));
    }
    if fm["stage"].as_str() != Some("03_finite_obstruction") {
        return Err(format!("Unexpected stage {:?} in {name}", fm["stage"].as_str().unwrap_or("")));
    }
    if fm["claim_hygiene"].as_str() != Some("STRICT_COMPLIANT") {
        return Err(format!("Invalid claim_hygiene value {:?} in {name}", fm["claim_hygiene"].as_str().unwrap_or("")));
    }
    // the oracle is the Rust port of the former Python oracle (`rust_oracle`, written by
    // checks_g05 migrate_papers_to_rust)
    let oracle = text_of(&fm, "rust_oracle", &name)?;
    if !root.join(oracle).is_file() {
        return Err(format!("Missing rust_oracle file {oracle:?} referenced in {name}"));
    }
    for tier in ["unit", "integration", "e2e", "mutation"] {
        let Some(rel) = fm["test_tiers"].get(tier) else {
            return Err(format!("Missing test tier {tier:?} in {name}"));
        };
        let rel = rel.as_str().ok_or_else(|| format!("test tier {tier} is not text in {name}"))?;
        if !root.join(rel).is_file() {
            return Err(format!("Missing test file {rel:?} in {name}"));
        }
    }
    let lean_rel = format!("{}.lean", text_of(&fm, "lean_module", &name)?.replace('.', "/"));
    if !root.join("lean4").join(&lean_rel).is_file() {
        return Err(format!("Missing Lean file lean4/{lean_rel} referenced in {name}"));
    }
    Ok(fm)
}

/// Each child named by a paper that is itself among the papers must list that paper as a parent.
pub fn reciprocity_problem(papers: &[(String, J)]) -> Option<String> {
    for (nid, fm) in papers {
        for ch in fm["children"].as_arr().unwrap_or(&[]) {
            let Some(ch) = ch.as_str() else { continue };
            if let Some((_, child)) = papers.iter().find(|(id, _)| id == ch) {
                if !child["parents"].as_arr().unwrap_or(&[]).iter().any(|p| p.as_str() == Some(nid)) {
                    return Some(format!(
                        "Parent-child mismatch: {nid} lists {ch} as child, but {ch} parents do not include {nid}"
                    ));
                }
            }
        }
    }
    None
}

/// The paper files, sorted by name.
pub fn paper_files() -> Result<Vec<std::path::PathBuf>, String> {
    let dir = repo_path(PAPERS_DIR);
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .map_err(|e| format!("{}: {e}", dir.display()))?
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            let n = p.file_name().map(|n| n.to_string_lossy().to_string()).unwrap_or_default();
            n.starts_with("tfq_") && n.ends_with(".md")
        })
        .collect();
    files.sort();
    Ok(files)
}

pub fn run() -> Result<(), String> {
    let paper_files = paper_files()?;
    if paper_files.len() != EXPECTED_PAPERS {
        return Err(format!("Expected {EXPECTED_PAPERS} papers in {PAPERS_DIR}, found {}", paper_files.len()));
    }
    let mut papers: Vec<(String, J)> = Vec::new();
    println!("Auditing {} Milestone 4 derivation papers...", paper_files.len());
    for pf in &paper_files {
        let fm = audit_paper(pf, &codex_check_common::repo_root())?;
        let nid = fm["id"].as_str().unwrap_or("").to_string();
        println!("  [PASS] {} -> {nid} ({})", pf.file_name().unwrap().to_string_lossy(), fm["code"].as_str().unwrap_or(""));
        // a repeated id keeps its last paper, as a mapping does
        papers.retain(|(id, _)| *id != nid);
        papers.push((nid, fm));
    }
    let mut missing_ids: Vec<&str> =
        EXPECTED_IDS.iter().copied().filter(|id| !papers.iter().any(|(n, _)| n == id)).collect();
    missing_ids.sort();
    if !missing_ids.is_empty() {
        return Err(format!("Missing expected paper IDs: {missing_ids:?}"));
    }
    println!("\nAuditing DAG connectivity among M4 papers...");
    if let Some(problem) = reciprocity_problem(&papers) {
        return Err(problem);
    }
    println!("\nAll {} Milestone 4 derivation papers passed audit cleanly!", paper_files.len());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forbidden_phrases_are_whole_words_in_any_case() {
        assert_eq!(first_forbidden("This Proves it"), Some("Proves"));
        assert_eq!(first_forbidden("it is proved, clearly"), Some("proved"));
        assert_eq!(first_forbidden("improves, approved, universally, simply-typed"), Some("simply"));
        assert_eq!(first_forbidden("an improvement of the universality class"), None);
    }

    #[test]
    fn reciprocity_is_checked_only_among_the_given_papers() {
        let a = crate::jobj! { "children" => vec!["B", "OUTSIDE"], "parents" => Vec::<String>::new() };
        let b_ok = crate::jobj! { "children" => Vec::<String>::new(), "parents" => vec!["A"] };
        let b_bad = crate::jobj! { "children" => Vec::<String>::new(), "parents" => vec!["Z"] };
        assert_eq!(reciprocity_problem(&[("A".into(), a.clone()), ("B".into(), b_ok)]), None);
        assert!(reciprocity_problem(&[("A".into(), a), ("B".into(), b_bad)]).unwrap().starts_with("Parent-child mismatch: A lists B"));
    }

    #[test]
    fn the_papers_on_disk_have_front_matter_this_parser_reads() {
        let files = paper_files().unwrap();
        assert_eq!(files.len(), EXPECTED_PAPERS);
        for f in files {
            let text = std::fs::read_to_string(&f).unwrap();
            let fm = frontmatter::of_document(&text).unwrap_or_else(|e| panic!("{}: {e}", f.display()));
            assert!(REQUIRED_KEYS.iter().all(|k| fm.has(k)), "{}", f.display());
        }
    }
}
