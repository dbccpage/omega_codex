//! The optional `claim_alignment` field of a DAG node: whether someone has compared the
//! node's statement with what its recorded evidence establishes, and what they found.
//!
//! Compilation, receipt validity and executed checks do not settle this; a node can pass
//! every facet while its statement says something its Lean theorems do not. The field keeps
//! that comparison separately visible (external review of 2026-11-17, finding 2).
//!
//! Shape: `{"status": S, "reviewed": "YYYY-MM-DD", "note": "..."}` with S one of
//! `MATCHED` (statement compared with the recorded theorems and restated or found to agree),
//! `MISMATCH` (the statement says more than, or other than, the evidence; the note says
//! what), `STALE` (an earlier comparison no longer covers a rebuilt claim), or
//! `UNREVIEWED`. A node without the field is `UNREVIEWED`.
//! When a `MATCHED` review includes a statement fingerprint, it hashes the current
//! UTF-8 statement. A stale review can retain the fingerprint of its earlier text.

use crate::pyjson::{py_repr_list, J};

pub const MATCHED: &str = "MATCHED";
pub const MISMATCH: &str = "MISMATCH";
pub const STALE: &str = "STALE";
pub const UNREVIEWED: &str = "UNREVIEWED";
pub const ALLOWED: [&str; 4] = [MATCHED, MISMATCH, STALE, UNREVIEWED];
const KEYS: [&str; 4] = ["status", "reviewed", "note", "reviewed_statement_sha256"];

fn is_date(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() != 10
        || b[4] != b'-'
        || b[7] != b'-'
        || !b.iter().enumerate().all(|(i, c)| i == 4 || i == 7 || c.is_ascii_digit())
    {
        return false;
    }
    let (Ok(year), Ok(month), Ok(day)) = (
        s[0..4].parse::<u16>(),
        s[5..7].parse::<u8>(),
        s[8..10].parse::<u8>(),
    ) else {
        return false;
    };
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return false,
    };
    year != 0 && day >= 1 && day <= days
}

/// The node's alignment status: the declared one, or `UNREVIEWED` when the field is absent.
/// A malformed field reads as `UNREVIEWED` here; `problems` reports it.
pub fn status(node: &J) -> &str {
    node.get("claim_alignment")
        .and_then(|a| a.get("status"))
        .and_then(J::as_str)
        .filter(|s| ALLOWED.contains(s))
        .unwrap_or(UNREVIEWED)
}

/// Why the node's `claim_alignment` field is malformed (empty when it is absent or well formed).
pub fn problems(node: &J) -> Vec<String> {
    let Some(field) = node.get("claim_alignment") else {
        return Vec::new();
    };
    let nid = node.g("id").as_str().unwrap_or("?");
    let J::Obj(members) = field else {
        return vec![format!("{nid}: claim_alignment must be an object")];
    };
    let mut out = Vec::new();
    for (k, _) in members {
        if !KEYS.contains(&k.as_str()) {
            out.push(format!("{nid}: claim_alignment has unknown key {k:?}"));
        }
    }
    let st = match field.get("status").and_then(J::as_str) {
        Some(s) if ALLOWED.contains(&s) => s,
        _ => {
            out.push(format!(
                "{nid}: claim_alignment.status {} is not one of {}",
                field.g("status").repr(),
                py_repr_list(&ALLOWED)
            ));
            return out;
        }
    };
    if st == MATCHED || st == MISMATCH {
        match field.get("reviewed").and_then(J::as_str) {
            Some(d) if is_date(d) => {}
            _ => out.push(format!("{nid}: claim_alignment {st} needs a reviewed date YYYY-MM-DD")),
        }
    }
    if st != UNREVIEWED {
        match field.get("note").and_then(J::as_str) {
            Some(n) if !n.trim().is_empty() => {}
            _ => out.push(format!("{nid}: claim_alignment {st} needs a non-empty note")),
        }
    }
    if let Some(recorded) = field.get("reviewed_statement_sha256") {
        let digest = recorded.as_str().unwrap_or("");
        if digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
            out.push(format!("{nid}: claim_alignment.reviewed_statement_sha256 must be a lowercase SHA-256"));
        } else if st == MATCHED && !node.get("statement").and_then(J::as_str).is_some_and(|s| {
            codex_check_common::sha256_hex(s.as_bytes()) == digest
        }) {
            out.push(format!("{nid}: claim_alignment fingerprint differs from the current statement"));
        }
    }
    if st == MISMATCH && node.get("evidence_class").and_then(J::as_str) == Some("FORMALLY_CORRESPONDENT") {
        out.push(format!("{nid}: a FORMALLY_CORRESPONDENT node cannot have claim_alignment MISMATCH"));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(field: &str) -> J {
        J::parse(&format!("{{\"id\": \"DER-1\", \"bucket\": \"DERIVED\"{field}}}")).unwrap()
    }

    #[test]
    fn absent_is_unreviewed_and_clean() {
        let n = node("");
        assert_eq!(status(&n), UNREVIEWED);
        assert!(problems(&n).is_empty());
    }

    #[test]
    fn matched_fingerprint_binds_the_reviewed_statement() {
        let digest = codex_check_common::sha256_hex(b"Reviewed statement.");
        let fields = format!(r#", "statement": "Reviewed statement.", "claim_alignment": {{"status":"MATCHED","reviewed":"2026-11-17","note":"compared","reviewed_statement_sha256":"{digest}"}}"#);
        assert!(problems(&node(&fields)).is_empty());
        let changed = fields.replace("Reviewed statement.", "Changed statement.");
        assert!(!problems(&node(&changed)).is_empty());
        assert!(problems(&node(&changed.replace("MATCHED", "STALE"))).is_empty());
        assert!(!problems(&node(&fields.replace(&digest, "invalid"))).is_empty());
    }

    #[test]
    fn well_formed_values_pass() {
        for st in [MATCHED, MISMATCH] {
            let n = node(&format!(", \"claim_alignment\": {{\"status\": \"{st}\", \"reviewed\": \"2026-11-17\", \"note\": \"x\"}}"));
            assert_eq!(status(&n), st);
            assert!(problems(&n).is_empty(), "{:?}", problems(&n));
        }
        let n = node(", \"claim_alignment\": {\"status\": \"UNREVIEWED\"}");
        assert!(problems(&n).is_empty());
        let stale = node(", \"claim_alignment\": {\"status\": \"STALE\", \"note\": \"prior review no longer applies\"}");
        assert_eq!(status(&stale), STALE);
        assert!(problems(&stale).is_empty());
    }

    #[test]
    fn comparison_dates_must_be_calendar_dates() {
        for valid in ["2024-02-29", "2000-02-29", "2026-11-17"] {
            assert!(is_date(valid), "{valid}");
        }
        for invalid in ["0000-01-01", "1900-02-29", "2026-02-29", "2026-04-31", "2026-13-01", "2026-00-01", "2026-01-00", "2026-11-32", "2026-2-1"] {
            assert!(!is_date(invalid), "{invalid}");
        }
    }

    #[test]
    fn malformed_values_are_refused() {
        let bad = [
            ", \"claim_alignment\": \"MATCHED\"",
            ", \"claim_alignment\": {\"status\": \"OK\"}",
            ", \"claim_alignment\": {\"status\": \"MATCHED\", \"note\": \"x\"}",
            ", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"2026-11-17\"}",
            ", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"17-11-2026\", \"note\": \"x\"}",
            ", \"claim_alignment\": {\"status\": \"MATCHED\", \"reviewed\": \"2026-11-17\", \"note\": \"x\", \"by\": \"y\"}",
            ", \"claim_alignment\": {\"status\": \"STALE\"}",
            ", \"claim_alignment\": {\"status\": \"STALE\", \"note\": \"  \"}",
            ", \"evidence_class\": \"FORMALLY_CORRESPONDENT\", \"claim_alignment\": {\"status\": \"MISMATCH\", \"reviewed\": \"2026-11-17\", \"note\": \"x\"}",
        ];
        for b in bad {
            assert!(!problems(&node(b)).is_empty(), "accepted {b}");
        }
        assert_eq!(status(&node(", \"claim_alignment\": {\"status\": \"OK\"}")), UNREVIEWED);
    }
}
