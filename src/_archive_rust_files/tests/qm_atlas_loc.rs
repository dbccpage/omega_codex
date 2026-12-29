//! Line-range and symbol verifier for dag/derivations/qm_problem_and_proof_atlas.md and the 65-question atlas.
//! AuthorityEffect: None.
//!
//! Checks, all on the repository as checked out:
//! 1. rows **Q01**..**Q65** appear in the atlas document;
//! 2. every `[label](path#Lstart-Lend)` link names a file that exists and a line range inside it;
//! 3. every `[label](path#Ls-Le) (`symbol`` link has `symbol` inside lines s..e;
//! 4. every `build_qm_question_atlas()` row names a Lean and a Rust file that contain its symbol,
//!    and `run_textbook_atlas()` reports all 65 questions verified;
//! 5. the claim-hygiene word list does not occur in the document.
//! Replaces scripts/verify_qm_atlas_loc.py and code/python/tests/test_qm_atlas_loc.py (removed).

use std::path::{Path, PathBuf};
use engine_quantum_physics::qm::textbook_problems::{build_qm_question_atlas, run_textbook_atlas};

const FORBIDDEN_CLAIM_WORDS: [&str; 14] = [
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
];

/// Floors on the number of checked links and symbol windows, so a parser regression that
/// silently matches nothing cannot pass.
const MIN_LINKS: usize = 300;
const MIN_WINDOW_SYMBOLS: usize = 130;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../..").canonicalize().expect("repository root")
}

/// One `[label](path#Lstart[-Lend])` link, with the backticked symbol that follows a ranged link.
#[derive(Debug, PartialEq)]
struct Link {
    label: String,
    path: String,
    start: usize,
    end: Option<usize>,
    symbol: Option<String>,
}

fn digits(s: &str) -> (Option<usize>, &str) {
    let n = s.bytes().take_while(u8::is_ascii_digit).count();
    (s[..n].parse().ok(), &s[n..])
}

/// Parse a link whose `[` is at the start of `s`; returns the link and the bytes consumed.
fn parse_link(s: &str) -> Option<(Link, usize)> {
    let close = s.find(']')?;
    let label = &s[1..close];
    if label.is_empty() {
        return None;
    }
    let rest = s[close + 1..].strip_prefix('(')?;
    let stop = rest.find([')', '#'])?;
    let path = &rest[..stop];
    if path.is_empty() {
        return None;
    }
    let after = rest[stop..].strip_prefix("#L")?;
    let (start, after) = digits(after);
    let start = start?;
    let (end, after) = match after.strip_prefix("-L") {
        Some(tail) => {
            let (end, tail) = digits(tail);
            (Some(end?), tail)
        }
        None => (None, after),
    };
    let after = after.strip_prefix(')')?;
    let consumed = s.len() - after.len();
    let symbol = end.and_then(|_| {
        let t = after.trim_start().strip_prefix("(`")?;
        let stop = t.find('`')?;
        Some(t[..stop].to_string()).filter(|sym| !sym.is_empty())
    });
    Some((Link { label: label.into(), path: path.into(), start, end, symbol }, consumed))
}

fn links(text: &str) -> Vec<Link> {
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(off) = text[i..].find('[') {
        let at = i + off;
        match parse_link(&text[at..]) {
            Some((link, used)) => {
                out.push(link);
                i = at + used;
            }
            None => i = at + 1,
        }
    }
    out
}

fn resolve(root: &Path, doc_dir: &Path, rel: &str) -> PathBuf {
    if let Some(abs) = rel.strip_prefix("file:///") {
        return PathBuf::from(abs);
    }
    let candidate = doc_dir.join(rel);
    if candidate.exists() {
        candidate
    } else {
        root.join(rel)
    }
}

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

fn has_word(haystack: &str, phrase: &str) -> bool {
    haystack.match_indices(phrase).any(|(at, _)| {
        let before = haystack[..at].chars().next_back().is_none_or(|c| !is_word(c));
        let after = haystack[at + phrase.len()..].chars().next().is_none_or(|c| !is_word(c));
        before && after
    })
}

struct Report {
    missing_q_ids: Vec<String>,
    loc_errors: Vec<String>,
    window_errors: Vec<String>,
    symbol_errors: Vec<String>,
    forbidden_hits: Vec<&'static str>,
    verified_links: usize,
    verified_windows: usize,
}

fn verify(root: &Path) -> Report {
    let doc = root.join("dag/derivations/qm_problem_and_proof_atlas.md");
    let doc_dir = doc.parent().expect("docs directory").to_path_buf();
    let text = std::fs::read_to_string(&doc).expect("atlas document is readable");
    let mut r = Report {
        missing_q_ids: (1..=65).map(|i| format!("Q{i:02}")).filter(|q| !text.contains(&format!("**{q}**"))).collect(),
        loc_errors: Vec::new(),
        window_errors: Vec::new(),
        symbol_errors: Vec::new(),
        forbidden_hits: Vec::new(),
        verified_links: 0,
        verified_windows: 0,
    };
    for link in links(&text) {
        let target = resolve(root, &doc_dir, &link.path);
        let Ok(body) = std::fs::read_to_string(&target) else {
            r.loc_errors.push(format!("{}: missing file {}", link.label, link.path));
            continue;
        };
        let lines: Vec<&str> = body.lines().collect();
        let end = link.end.unwrap_or(link.start);
        if !(1 <= link.start && link.start <= end && end <= lines.len()) {
            r.loc_errors.push(format!(
                "{} ({}): invalid line range #L{}-L{end} (file has {} lines)",
                link.label,
                link.path,
                link.start,
                lines.len()
            ));
            continue;
        }
        r.verified_links += 1;
        if let Some(sym) = link.symbol.as_deref().filter(|s| !s.starts_with("--")) {
            if lines[link.start - 1..end].join("\n").contains(sym) {
                r.verified_windows += 1;
            } else {
                r.window_errors.push(format!(
                    "{} ({}#L{}-L{end}): symbol '{sym}' not found in line window",
                    link.label, link.path, link.start
                ));
            }
        }
    }
    for entry in build_qm_question_atlas() {
        for (lang, file, sym) in [("lean", &entry.lean_file, &entry.lean_symbol), ("rust", &entry.rust_file, &entry.rust_symbol)] {
            match std::fs::read_to_string(root.join(file)) {
                Err(_) => r.symbol_errors.push(format!("{} ({lang}): missing file {file}", entry.id)),
                Ok(body) if !body.contains(sym.as_str()) => {
                    r.symbol_errors.push(format!("{} ({lang}): symbol '{sym}' not found in {file}", entry.id))
                }
                Ok(_) => {}
            }
        }
    }
    let lower = text.to_lowercase();
    r.forbidden_hits = FORBIDDEN_CLAIM_WORDS.iter().copied().filter(|w| has_word(&lower, w)).collect();
    r
}

#[test]
fn atlas_document_bindings_hold() {
    let r = verify(&repo_root());
    assert!(r.missing_q_ids.is_empty(), "missing rows: {:?}", r.missing_q_ids);
    assert!(r.loc_errors.is_empty(), "line-range errors: {:#?}", r.loc_errors);
    assert!(r.window_errors.is_empty(), "symbol-window errors: {:#?}", r.window_errors);
    assert!(r.symbol_errors.is_empty(), "atlas binding errors: {:#?}", r.symbol_errors);
    assert!(r.forbidden_hits.is_empty(), "claim-hygiene words: {:?}", r.forbidden_hits);
    assert!(r.verified_links >= MIN_LINKS, "only {} links checked", r.verified_links);
    assert!(r.verified_windows >= MIN_WINDOW_SYMBOLS, "only {} symbol windows checked", r.verified_windows);
    println!("QM_ATLAS_LOC links={} windows={}", r.verified_links, r.verified_windows);
}

#[test]
fn atlas_has_65_verified_questions() {
    let atlas = build_qm_question_atlas();
    assert_eq!(atlas.len(), 65);
    let ids: Vec<String> = atlas.iter().map(|e| e.id.clone()).collect();
    let expected: Vec<String> = (1..=65).map(|i| format!("Q{i:02}")).collect();
    assert_eq!(ids, expected);
    let report = run_textbook_atlas().expect("textbook atlas runs");
    assert_eq!(report["total_questions"], 65);
    assert_eq!(report["all_textbook_problems_verified"], true);
    assert_eq!(report["all_65_verified"], true);
}

#[test]
fn link_parser_reads_ranges_and_symbols() {
    let text = "see [a.rs](../x/a.rs#L3-L9) (`foo`, `bar`) and [b](y.md#L4) then [c](z.rs#L1-L2)(`--flag`) [bad](q.rs#Lx)";
    let got = links(text);
    assert_eq!(got.len(), 3);
    assert_eq!(got[0], Link { label: "a.rs".into(), path: "../x/a.rs".into(), start: 3, end: Some(9), symbol: Some("foo".into()) });
    assert_eq!(got[1], Link { label: "b".into(), path: "y.md".into(), start: 4, end: None, symbol: None });
    assert_eq!(got[2].symbol.as_deref(), Some("--flag"));
    assert!(links("[x](no_anchor.rs)").is_empty());
}

#[test]
fn verifier_rejects_a_shifted_range_and_a_missing_symbol() {
    let dir = std::env::temp_dir().join(format!("qm_atlas_loc_{}", std::process::id()));
    std::fs::create_dir_all(dir.join("dag/derivations")).unwrap();
    std::fs::write(dir.join("t.rs"), "one\nfn alpha() {}\nthree\n").unwrap();
    let rows: String = (1..=65).map(|i| format!("**Q{i:02}**\n")).collect();
    let doc = format!("{rows}[t](../../t.rs#L1-L2) (`alpha`)\n[t](../../t.rs#L2-L9)\n[t](../../t.rs#L1-L1) (`alpha`)\nThis simply works.\n");
    std::fs::write(dir.join("dag/derivations/qm_problem_and_proof_atlas.md"), doc).unwrap();
    let r = verify(&dir);
    std::fs::remove_dir_all(&dir).ok();
    assert!(r.missing_q_ids.is_empty());
    assert_eq!(r.verified_links, 2);
    assert_eq!(r.verified_windows, 1);
    assert_eq!(r.loc_errors.len(), 1, "{:?}", r.loc_errors);
    assert_eq!(r.window_errors.len(), 1, "{:?}", r.window_errors);
    assert_eq!(r.forbidden_hits, vec!["simply"]);
    assert!(has_word("it proves x", "proves") && !has_word("improves", "proves"));
}
