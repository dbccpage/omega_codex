//! Blind opposition parsing, host witness replay, and adjudication.
//!
//! Ported from `experiments/nvidia/omega_engine/opposition.py` (Stage 3 + R12).
//! Requires >= 2 blind opposers. Only a host-replayed `ValidCounterexample`
//! moves `effective_reject`; `AssertionOnly` rejects have zero effect.
//! Woland's `DISPOSITION` is recorded and compared, never authoritative.

use std::collections::BTreeSet;
use std::fmt;

use crate::domain::gate::{gate, Disposition, GateInput, HarnessVerdict, Terminal};
use crate::domain::state::{AntibodyRule, MAX_FIELD_BYTES, MAX_ITEMS};
use crate::domain::status::RejectionClass;
use crate::domain::verification::{check_rational_claim_str, norm_stmt};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OppositionVerdict {
    Keep,
    Reject,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OppositionItem {
    pub n: usize,
    pub verdict: OppositionVerdict,
    pub text: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessKind {
    Rational,
    Crucible,
    SignedGraph,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessSpec {
    pub kind: WitnessKind,
    pub payload: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OppositionRefusal {
    Parse(String),
    DuplicateItem(usize),
    InputTooLarge(&'static str),
    WitnessAmbiguous,
    BlindViewLeak(String),
    TooFewOpposers(usize),
    DispositionParse,
}

impl OppositionRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            OppositionRefusal::Parse(_) => "OPPOSITION_PARSE",
            OppositionRefusal::DuplicateItem(_) => "OPPOSITION_DUPLICATE",
            OppositionRefusal::InputTooLarge(_) => "INPUT_TOO_LARGE",
            OppositionRefusal::WitnessAmbiguous => "WITNESS_AMBIGUOUS",
            OppositionRefusal::BlindViewLeak(_) => "BLIND_VIEW_LEAK",
            OppositionRefusal::TooFewOpposers(_) => "TOO_FEW_OPPOSERS",
            OppositionRefusal::DispositionParse => "DISPOSITION_PARSE",
        }
    }
}

impl fmt::Display for OppositionRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

/// Parse numbered `1. Keep` / `1) **Reject**` lines.
pub fn parse_opposition(text: &str) -> Result<Vec<OppositionItem>, OppositionRefusal> {
    if text.len() > MAX_FIELD_BYTES {
        return Err(OppositionRefusal::InputTooLarge("opposition text"));
    }
    let mut items = Vec::new();
    let mut seen = BTreeSet::new();
    for raw_line in text.lines() {
        let line = raw_line.trim();
        let digit_end = line.bytes().take_while(|b| b.is_ascii_digit()).count();
        if digit_end == 0 {
            continue;
        }
        let after_num = &line[digit_end..];
        let Some(rest) = after_num
            .strip_prefix('.')
            .or_else(|| after_num.strip_prefix(')'))
        else {
            continue;
        };
        if !rest.bytes().next().is_some_and(|b| b.is_ascii_whitespace()) {
            continue;
        }
        let cleaned = rest.trim_start().trim_start_matches('*').trim_start();
        let lower = cleaned.to_lowercase();
        let verdict = if starts_with_word(&lower, "keep") {
            OppositionVerdict::Keep
        } else if starts_with_word(&lower, "reject") {
            OppositionVerdict::Reject
        } else {
            continue;
        };
        let n: usize = line[..digit_end]
            .parse()
            .map_err(|_| OppositionRefusal::Parse("bad item index".into()))?;
        if !seen.insert(n) {
            return Err(OppositionRefusal::DuplicateItem(n));
        }
        items.push(OppositionItem {
            n,
            verdict,
            text: line.to_string(),
        });
    }
    if items.is_empty() {
        return Err(OppositionRefusal::Parse(
            "no numbered Keep/Reject lines".into(),
        ));
    }
    if items.len() > MAX_ITEMS {
        return Err(OppositionRefusal::InputTooLarge("opposition items"));
    }
    Ok(items)
}

fn starts_with_word(lower: &str, word: &str) -> bool {
    if !lower.starts_with(word) {
        return false;
    }
    match lower[word.len()..].chars().next() {
        None => true,
        Some(c) => !c.is_alphanumeric() && c != '_',
    }
}

/// Extract at most one `WITNESS: rational|crucible|signed: <payload>` line.
pub fn extract_witness(text: &str) -> Result<Option<WitnessSpec>, OppositionRefusal> {
    if text.len() > MAX_FIELD_BYTES {
        return Err(OppositionRefusal::InputTooLarge("opposition text"));
    }
    let mut hits = Vec::new();
    for line in text.lines() {
        if let Some(idx) = line.find("WITNESS:") {
            let after = line[idx + "WITNESS:".len()..].trim_start();
            let parsed = if let Some(p) = after.strip_prefix("rational:") {
                Some((WitnessKind::Rational, p.trim()))
            } else if let Some(p) = after.strip_prefix("crucible:") {
                Some((WitnessKind::Crucible, p.trim()))
            } else if let Some(p) = after.strip_prefix("signed:") {
                Some((WitnessKind::SignedGraph, p.trim()))
            } else {
                None
            };
            if let Some((kind, payload)) = parsed {
                if !payload.is_empty() {
                    hits.push(WitnessSpec {
                        kind,
                        payload: payload.to_string(),
                    });
                }
            }
        }
    }
    if hits.len() > 1 {
        return Err(OppositionRefusal::WitnessAmbiguous);
    }
    Ok(hits.into_iter().next())
}

fn split_claim_id_prefix(payload: &str) -> Option<(&str, &str)> {
    let rest = payload.trim_start().strip_prefix("CLAIM_ID:")?;
    let (id_part, body) = rest.split_once(';')?;
    let id = id_part.trim();
    if id.is_empty() || id.contains(char::is_whitespace) {
        return None;
    }
    Some((id, body.trim()))
}

/// Host witness classification (R12 & §05). Only `ValidCounterexample` returns `true`.
pub fn classify_witness<F>(
    witness: Option<&WitnessSpec>,
    intended_claim_id: Option<&str>,
    intended_statement: Option<&str>,
    external_replay: Option<&F>,
) -> (RejectionClass, bool)
where
    F: Fn(WitnessKind, &str) -> Result<HarnessVerdict, ()>,
{
    let Some(w) = witness else {
        return (RejectionClass::AssertionOnly, false);
    };
    let mut payload = w.payload.as_str();
    let has_claim_binding = if let Some((cid, body)) = split_claim_id_prefix(payload) {
        if let Some(want) = intended_claim_id {
            if cid != want {
                return (RejectionClass::InvalidWitness, false);
            }
        }
        payload = body;
        true
    } else {
        false
    };

    if w.kind == WitnessKind::Rational {
        // R12: CLAIM_ID assertion alone without an intended statement binds nothing.
        if intended_claim_id.is_some() && intended_statement.is_none() {
            return (RejectionClass::InvalidWitness, false);
        }
        if let Some(stmt) = intended_statement {
            if !has_claim_binding {
                let base = payload.split(" with ").next().unwrap_or(payload);
                if norm_stmt(payload) != norm_stmt(stmt) && norm_stmt(base) != norm_stmt(stmt) {
                    return (RejectionClass::InvalidWitness, false);
                }
            }
        }
        return match check_rational_claim_str(payload) {
            Ok(true) => (RejectionClass::ValidCounterexample, true),
            Ok(false) => (RejectionClass::InvalidWitness, false),
            Err(_) => (RejectionClass::MalformedWitness, false),
        };
    }

    let Some(replayer) = external_replay else {
        return (RejectionClass::CheckerFailure, false);
    };
    match replayer(w.kind, payload) {
        Ok(HarnessVerdict::Fail) => (RejectionClass::ValidCounterexample, true),
        Ok(HarnessVerdict::Pass) => (RejectionClass::InvalidWitness, false),
        Ok(HarnessVerdict::Inconclusive | HarnessVerdict::None) | Err(()) => {
            (RejectionClass::CheckerFailure, false)
        }
    }
}

/// Parse advisory `DISPOSITION: ACCEPT|REJECT` from Woland output.
pub fn parse_disposition(text: &str) -> Result<Disposition, OppositionRefusal> {
    for line in text.lines() {
        let upper = line.to_uppercase();
        if let Some(idx) = upper.find("DISPOSITION") {
            let after = &upper[idx + "DISPOSITION".len()..];
            let Some((_, rhs)) = after.split_once(':') else {
                continue;
            };
            let cleaned = rhs.trim_start().trim_start_matches('*').trim_start();
            if starts_with_word(cleaned, "ACCEPT") {
                return Ok(Disposition::Accept);
            }
            if starts_with_word(cleaned, "REJECT") {
                return Ok(Disposition::Reject);
            }
        }
    }
    Err(OppositionRefusal::DispositionParse)
}

/// Build an Opposer blind view with at most `max_antibodies` full definitions
/// and fail closed if any forbidden secret leaks into the assembled view.
pub fn blind_view(
    candidate_text: &str,
    harness_summary: &str,
    antibodies: &[AntibodyRule],
    max_antibodies: usize,
    forbidden: &[&str],
) -> Result<String, OppositionRefusal> {
    let mut parts = vec![
        "## Candidate".to_string(),
        candidate_text.to_string(),
        "## Harness receipt".to_string(),
        harness_summary.to_string(),
        "## Antibodies (definitions)".to_string(),
    ];
    for ab in antibodies.iter().take(max_antibodies) {
        parts.push(format!("- {}: {}", ab.id, ab.definition));
    }
    let view = parts.join("\n");
    if view.len() > MAX_FIELD_BYTES {
        return Err(OppositionRefusal::InputTooLarge("blind view"));
    }
    for &secret in forbidden {
        if !secret.is_empty() && view.contains(secret) {
            return Err(OppositionRefusal::BlindViewLeak(secret.to_string()));
        }
    }
    Ok(view)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpposerAudit {
    pub items: Vec<OppositionItem>,
    pub witness: Option<WitnessSpec>,
    pub rejection_class: Option<RejectionClass>,
    pub effective_reject: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Adjudication {
    /// Number of opposition responses received. Responses are advisory
    /// only (R06): agreement among them is not mathematical evidence and
    /// no independence claim is made, however many responses agree. Only a
    /// host-replayed valid counter-witness sets `effective_reject`.
    pub opposition_calls: usize,
    pub opposers: Vec<OpposerAudit>,
    pub effective_reject: bool,
    pub rejection_classes: Vec<Option<RejectionClass>>,
    pub assertion_only_rejects: usize,
    pub host_disposition: Disposition,
    pub terminal: Terminal,
    pub woland_disposition: Option<Disposition>,
    pub disagreement: bool,
    pub authority_effect: Option<()>,
}

pub fn adjudicate<F>(
    opposer_texts: &[&str],
    harness_verdict: HarnessVerdict,
    intended_claim_id: Option<&str>,
    intended_statement: Option<&str>,
    woland_text: Option<&str>,
    external_replay: Option<&F>,
) -> Result<Adjudication, OppositionRefusal>
where
    F: Fn(WitnessKind, &str) -> Result<HarnessVerdict, ()>,
{
    if opposer_texts.len() < 2 {
        return Err(OppositionRefusal::TooFewOpposers(opposer_texts.len()));
    }
    let mut opposers = Vec::with_capacity(opposer_texts.len());
    let mut effective_reject = false;
    let mut assertion_only_rejects = 0usize;

    for &text in opposer_texts {
        let items = parse_opposition(text)?;
        let witness = extract_witness(text)?;
        let reject_count = items
            .iter()
            .filter(|i| i.verdict == OppositionVerdict::Reject)
            .count();
        let (cls, eff) = if reject_count > 0 {
            let (c, e) = classify_witness(
                witness.as_ref(),
                intended_claim_id,
                intended_statement,
                external_replay,
            );
            (Some(c), e)
        } else {
            (None, false)
        };
        if cls == Some(RejectionClass::AssertionOnly) {
            assertion_only_rejects += reject_count;
        }
        effective_reject |= eff;
        opposers.push(OpposerAudit {
            items,
            witness,
            rejection_class: cls,
            effective_reject: eff,
        });
    }

    let g = gate(GateInput {
        harness_verdict,
        effective_reject,
        budget_exhausted: false,
        open_obligation: false,
        stalled: false,
    });
    let woland_disposition = match woland_text {
        Some(w) => Some(parse_disposition(w)?),
        None => None,
    };
    let disagreement = woland_disposition.is_some_and(|w| w != g.host_disposition);
    let rejection_classes = opposers.iter().map(|o| o.rejection_class).collect();

    Ok(Adjudication {
        opposition_calls: opposer_texts.len(),
        opposers,
        effective_reject,
        rejection_classes,
        assertion_only_rejects,
        host_disposition: g.host_disposition,
        terminal: g.terminal,
        woland_disposition,
        disagreement,
        authority_effect: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    type NoReplay = fn(WitnessKind, &str) -> Result<HarnessVerdict, ()>;

    #[test]
    fn assertion_only_has_zero_effect_and_true_witness_obstructs() {
        let assert_only = "1. **Reject.** Obviously a lookup table.\n2. **Keep.** Rest is fine.";
        let keep = "1. **Keep.** No defect found.";
        let r = adjudicate::<NoReplay>(
            &[assert_only, keep],
            HarnessVerdict::Pass,
            None,
            None,
            None,
            None,
        )
        .unwrap();
        assert!(!r.effective_reject);
        assert_eq!(r.terminal, Terminal::Verified);
        assert_eq!(r.assertion_only_rejects, 1);

        let true_wit = "1. **Reject.** Arithmetic defect.\nWITNESS: rational: (1/2 + 1/3) == 5/6";
        let r2 = adjudicate::<NoReplay>(
            &[true_wit, keep],
            HarnessVerdict::Pass,
            None,
            None,
            Some("DISPOSITION: ACCEPT"),
            None,
        )
        .unwrap();
        assert!(r2.effective_reject);
        assert_eq!(r2.terminal, Terminal::OpenObstruction);
        assert_eq!(r2.host_disposition, Disposition::Reject);
        assert_eq!(r2.woland_disposition, Some(Disposition::Accept));
        assert!(r2.disagreement);
        assert_eq!(r2.authority_effect, None);
    }

    #[test]
    fn blind_view_leak_guard_fails_closed() {
        let abs = vec![AntibodyRule {
            id: "AB001".into(),
            definition: "no lookup tables".into(),
        }];
        let ok = blind_view("candidate", "summary", &abs, 5, &["SECRET"]).unwrap();
        assert!(ok.contains("no lookup tables"));
        let err = blind_view("candidate SECRET", "summary", &abs, 5, &["SECRET"]).unwrap_err();
        assert!(matches!(err, OppositionRefusal::BlindViewLeak(_)));
        // Antibody definitions beyond the cap are not shown to the opposer.
        let capped = blind_view("candidate", "summary", &abs, 0, &[]).unwrap();
        assert!(!capped.contains("no lookup tables"));
    }

    #[test]
    fn r12_claim_id_without_statement_cannot_obstruct() {
        let w = WitnessSpec {
            kind: WitnessKind::Rational,
            payload: "CLAIM_ID: C1; 1 == 1".into(),
        };
        let (cls, eff) = classify_witness::<NoReplay>(Some(&w), Some("C1"), None, None);
        assert_eq!(cls, RejectionClass::InvalidWitness);
        assert!(!eff);
    }
}
