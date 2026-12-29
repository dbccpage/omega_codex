//! Text audit of a Lean file for `sorry` tokens and named axioms.
//!
//! Port of `code/python/src/wdp/standalone_calculi/axiom_auditor.py`.
//! Reconstructed from the Python.
//!
//! What it checks, and no more:
//! - `sorries_found` counts lines that, after trimming, do not start with
//!   `--`, `/-` or `*` and contain the word `sorry`. A `sorry` inside the body
//!   of a multi-line block comment on a line not starting with `*` is counted;
//!   a line-start `--` hides a real `sorry` later on that line.
//! - `axioms_found` collects every occurrence of the words `propext`,
//!   `Quot.sound` and `Classical.choice` anywhere in the text (including
//!   comments), plus the comma-separated names inside each
//!   `depends on axioms: [...]` on one line (the format of `#print axioms`
//!   output pasted into the text).
//! - The file is accepted when no sorry is counted and every collected name is
//!   in `ALLOWED_AXIOMS`.
//!
//! It does not detect `axiom` declarations in the source: a file declaring
//! `axiom cheat : False` and using it passes. For that check use the receipt
//! verifier's source scan (`receipt_verifiers.rs`). It also allows
//! `Classical.choice`, which the receipt verifier does not; the repository
//! script `scripts/check_claim_scope_receipts.py` reads `ALLOWED_AXIOMS` from
//! the Python file and reports this as `AUDITOR_WIDER_THAN_CLAIM`.

use super::lean_text::{has_word, splitlines};
use super::outcome::{refuse, Outcome, RefusalCode};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

/// Axiom names this audit accepts.
pub const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Quot.sound", "Classical.choice"];

/// Audit report for one file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AxiomAuditReport {
    pub module_name: String,
    pub allowed_axioms_only: bool,
    pub sorries_found: usize,
    pub axioms_found: Vec<String>,
}

/// Python `Path.read_text(encoding="utf-8", errors="ignore")`: invalid bytes
/// dropped, universal newlines.
fn read_text_ignore(path: &Path) -> Option<String> {
    let raw = std::fs::read(path).ok()?;
    let text: String = String::from_utf8_lossy(&raw)
        .chars()
        .filter(|&c| c != '\u{fffd}')
        .collect();
    Some(text.replace("\r\n", "\n").replace('\r', "\n"))
}

/// Names inside each single-line `depends on axioms:\s*[ ... ]`.
fn depends_on_axioms(text: &str) -> Vec<String> {
    let marker = "depends on axioms:";
    let mut out = Vec::new();
    for (i, _) in text.match_indices(marker) {
        let rest = text[i + marker.len()..].trim_start();
        let Some(body) = rest.strip_prefix('[') else {
            continue;
        };
        let line = body.split('\n').next().unwrap_or("");
        if let Some(close) = line.find(']') {
            out.extend(
                line[..close]
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(str::to_string),
            );
        }
    }
    out
}

/// Audit one Lean file (see the module docs). Refuses with `InvalidInput` for
/// a missing file and `CertificateMismatch` when a sorry or other axiom is found.
pub fn audit_lean_axiom_file(file_path: &Path) -> Outcome<AxiomAuditReport> {
    if !file_path.is_file() {
        return refuse(
            RefusalCode::InvalidInput,
            format!("File not found: {}", file_path.display()),
        );
    }
    let Some(text) = read_text_ignore(file_path) else {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Cannot read {}", file_path.display()),
        );
    };

    let sorries = splitlines(&text)
        .iter()
        .map(|line| line.trim())
        .filter(|s| !s.starts_with("--") && !s.starts_with("/-") && !s.starts_with('*'))
        .filter(|s| has_word(s, "sorry"))
        .count();

    let mut axioms: BTreeSet<String> = ALLOWED_AXIOMS
        .iter()
        .filter(|ax| has_word(&text, ax))
        .map(|ax| ax.to_string())
        .collect();
    axioms.extend(depends_on_axioms(&text));

    let disallowed: Vec<String> = axioms
        .iter()
        .filter(|ax| !ALLOWED_AXIOMS.contains(&ax.as_str()))
        .cloned()
        .collect();
    let allowed_only = disallowed.is_empty() && sorries == 0;
    let name = file_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    if !allowed_only {
        let shown: Vec<String> = disallowed.iter().map(|d| format!("'{d}'")).collect();
        return refuse(
            RefusalCode::CertificateMismatch,
            format!(
                "Disallowed axioms [{}] or {sorries} sorries in {name}",
                shown.join(", ")
            ),
        );
    }
    Ok(AxiomAuditReport {
        module_name: file_path
            .file_stem()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default(),
        allowed_axioms_only: true,
        sorries_found: sorries,
        axioms_found: axioms.into_iter().collect(),
    })
}

/// Audit every `*.lean` file directly in `directory`, in sorted path order;
/// refuse at the first failing file.
pub fn audit_all_wdp_axioms(directory: &Path) -> Outcome<BTreeMap<String, AxiomAuditReport>> {
    if !directory.is_dir() {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Directory not found: {}", directory.display()),
        );
    }
    let mut files: Vec<_> = std::fs::read_dir(directory)
        .map_err(|e| {
            super::outcome::Refused::new(RefusalCode::InvalidInput, format!("Cannot list directory: {e}"))
        })?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("lean"))
        .collect();
    files.sort();
    let mut reports = BTreeMap::new();
    for f in files {
        match audit_lean_axiom_file(&f) {
            Ok(rep) => {
                reports.insert(rep.module_name.clone(), rep);
            }
            Err(e) => {
                let name = f.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
                return refuse(
                    RefusalCode::CertificateMismatch,
                    format!("Module {name} failed audit: {}", e.message),
                );
            }
        }
    }
    Ok(reports)
}
