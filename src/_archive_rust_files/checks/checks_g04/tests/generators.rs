//! Tests for the derivation-paper generators (the Python scripts had none). They render
//! without writing into the repository; one test writes into a temporary directory.

use checks_g04::hygiene::uuid5_dns;
use checks_g04::papers::{self, Paper};
use std::collections::BTreeSet;

fn front_matter_value<'a>(paper: &'a Paper, key: &str) -> &'a str {
    let line = paper.content.lines().find(|l| l.starts_with(&format!("{key}: "))).unwrap_or_else(|| panic!("{} has no {key}", paper.rel_path));
    line[key.len() + 2..].trim_matches('"')
}

fn check_shape(papers: &[Paper], dir: &str) {
    let mut paths = BTreeSet::new();
    for p in papers {
        assert!(p.rel_path.starts_with(dir) && p.rel_path.ends_with(".md"), "{}", p.rel_path);
        assert!(paths.insert(&p.rel_path), "{} rendered twice", p.rel_path);
        assert!(p.content.starts_with("---\nid: \""), "{}", p.rel_path);
        for section in ["## §1. Mathematical Statement", "## §2. Formal Proof Correspondence", "## §3. Computational Complexity / Mechanics", "## §4. Falsification Criteria / Negative Controls"] {
            assert_eq!(p.content.matches(section).count(), 1, "{}: {section}", p.rel_path);
        }
        assert_eq!(papers::wave_forbidden_word(&p.content), None, "{}", p.rel_path);
    }
}

#[test]
fn milestone4_papers_render() {
    let papers = papers::author_m4().unwrap();
    assert_eq!(papers.len(), 24);
    check_shape(&papers, "dag/derivations/03_finite_obstruction/");
    let first = &papers[0];
    assert_eq!(front_matter_value(first, "id"), "TFQ-0003");
    assert_eq!(front_matter_value(first, "code"), "PGW-FO-CARRIER-SIGNATURE");
}

#[test]
fn wave_papers_render() {
    let (w1, w2) = (papers::wdp_wave1().unwrap(), papers::wdp_wave2().unwrap());
    assert_eq!((w1.len(), w2.len()), (35, 24));
    check_shape(&w1, "dag/derivations/06_wdp/");
    check_shape(&w2, "dag/derivations/06_wdp/");
    assert!(w1.iter().chain(&w2).all(|p| {
        !matches!(front_matter_value(p, "id"), "TFQ-0536" | "TFQ-0537")
    }));
    // the two waves name different files
    let names: BTreeSet<&String> = w1.iter().chain(&w2).map(|p| &p.rel_path).collect();
    assert_eq!(names.len(), 59);
}

/// KNOWN DEFECT of the source tables, carried over unchanged: in the Python scripts some
/// LaTeX commands sat in non-raw strings, so `\rho`, `\rangle`, `\begin`, `\times`, `\to`
/// and `\tau` became a carriage return, backspace or tab followed by the rest of the word
/// (and `\ne` a line break). This test pins which papers carry such a character, so that a
/// repair of the tables is a visible change here.
#[test]
fn wave_tables_carry_control_characters_from_the_python_sources() {
    let affected = |papers: &[Paper]| -> Vec<String> {
        papers.iter().filter(|p| p.content.contains(['\r', '\t', '\u{8}'])).map(|p| front_matter_value(p, "id").to_string()).collect()
    };
    assert_eq!(affected(&papers::wdp_wave1().unwrap()), ["TFQ-0579", "TFQ-0580", "TFQ-0391", "TFQ-0516", "TFQ-1027"]);
    assert_eq!(affected(&papers::wdp_wave2().unwrap()), ["TFQ-0551", "TFQ-0595"]);
    assert!(affected(&papers::author_m4().unwrap()).is_empty());
}

#[test]
fn der_and_tfq_papers_render_from_the_dag() {
    let root = codex_check_common::repo_root();
    let papers = papers::all_missing(&root).unwrap();
    let der: Vec<&Paper> = papers.iter().filter(|p| p.rel_path.contains("/der_")).collect();
    let tfq: Vec<&Paper> = papers.iter().filter(|p| p.rel_path.contains("/tfq_")).collect();
    assert_eq!(tfq.len(), 24);
    assert!(der.iter().all(|p| front_matter_value(p, "id") != "DER-20"));
    assert!(der.len() >= 80 && der.len() <= 86, "{}", der.len());
    check_shape(&papers, "dag/derivations/");
    for p in &papers {
        // the UUID is the version-5 name UUID of the node id
        assert_eq!(front_matter_value(p, "uuid"), uuid5_dns(&format!("omega_codex.{}", front_matter_value(p, "id"))));
        // sanitizing left no forbidden phrase
        assert_eq!(papers::sanitize_hygiene(&p.content).as_deref(), Ok(p.content.as_str()), "{}", p.rel_path);
    }
    // DER-01..30 and DER-86 are pregenesis papers, the rest WDP papers
    assert!(der.iter().any(|p| p.rel_path.starts_with("dag/derivations/01_pregenesis/der_01_")));
    assert!(der.iter().any(|p| p.rel_path.starts_with("dag/derivations/06_wdp/der_31_")));
    // the TFQ chain: first paper of each stage hangs off the fixed parent
    let first_po = tfq.iter().find(|p| front_matter_value(p, "id") == "TFQ-0679").unwrap();
    assert!(first_po.content.contains("parents:\n  - \"DER-09\"\n"));
}

#[test]
fn sanitize_replaces_and_keeps_capitals() {
    assert_eq!(papers::sanitize_hygiene("This proves it. Clearly, a universal law; it improves.").unwrap(), "This establishes it. Explicitly, a general law; it improves.");
    assert_eq!(papers::sanitize_hygiene("Guaranteed").unwrap(), "Ensured under declared assumptions");
    assert_eq!(papers::slugify("N03/N09 -- Primitive Difference!"), "n03_n09_primitive_difference");
}

#[test]
fn write_papers_writes_under_the_given_root_only() {
    let root = std::env::temp_dir().join(format!("checks_g04_generators_{}", std::process::id()));
    let papers = papers::author_m4().unwrap();
    papers::write_papers(&root, &papers[..2]).unwrap();
    for p in &papers[..2] {
        assert_eq!(std::fs::read_to_string(root.join(&p.rel_path)).unwrap(), p.content);
    }
    std::fs::remove_dir_all(&root).unwrap();
}
