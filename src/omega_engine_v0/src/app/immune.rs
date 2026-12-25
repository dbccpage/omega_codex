//! Stage 6: Deterministic Immune Capture, Antibody Mining & Conversation Learning Candidates.
//!
//! Reads ONLY host-owned outcomes from `Entryway`, `Forge`, and `Sieve` and
//! records structured `FailureObservation`s into `AntibodyLedger`. Zero LLM
//! calls, zero freeform prose synthesis.
//! AuthorityEffect: None.

use crate::app::entryway::EntrywayHandoff;
use crate::app::forge::{CandidateCustody, ForgeOutcome};
use crate::app::sieve::SieveVerdict;
use crate::domain::antibody::{AntibodyLedger, FailureObservation, TrapPrefix, TrapSeverity};
use crate::domain::gate::HarnessVerdict;
use crate::domain::status::RejectionClass;

/// Capture all deterministic failure/trap observations from one completed
/// Stage 1–4 pass and return the labels of any newly recorded signatures.
pub fn mine_antibodies(
    handoff: &EntrywayHandoff,
    forge: &ForgeOutcome,
    sieve: &SieveVerdict,
    source_trace_hash: &str,
    ledger: &mut AntibodyLedger,
) -> Vec<String> {
    let mut captured = Vec::new();

    // 1. Entryway malformed wire packet (R:SyntaxFailure)
    if matches!(
        handoff.packet_parse(),
        crate::app::entryway::PacketParse::Malformed { .. }
    ) {
        let entry = ledger.record_observation(FailureObservation {
            prefix: TrapPrefix::Rule,
            category: "SyntaxFailure".to_string(),
            severity: TrapSeverity::Medium,
            canonical_key: "malformed_wire_packet".to_string(),
            checker_id: "entryway_wire_parser".to_string(),
            source_trace_hash: source_trace_hash.to_string(),
        });
        captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
    }

    // 2. Unbound claim custody downgrade (R:UnboundClaim)
    if forge.custody == CandidateCustody::UnboundClaim {
        let entry = ledger.record_observation(FailureObservation {
            prefix: TrapPrefix::Rule,
            category: "UnboundClaim".to_string(),
            severity: TrapSeverity::High,
            canonical_key: "missing_structured_assert".to_string(),
            checker_id: "forge_custody".to_string(),
            source_trace_hash: source_trace_hash.to_string(),
        });
        captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
    }

    // 3. Synthetic checker downgrade attempt (SEC:AuthoritySpoof, Critical => N=1)
    if sieve.downgrade_reason == Some("synthetic_plumbing_only") {
        let entry = ledger.record_observation(FailureObservation {
            prefix: TrapPrefix::Security,
            category: "AuthoritySpoof".to_string(),
            severity: TrapSeverity::Critical,
            canonical_key: "synthetic_checker_pass".to_string(),
            checker_id: "sieve_custody".to_string(),
            source_trace_hash: source_trace_hash.to_string(),
        });
        captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
    }

    // 4. Host checker refutation or unsupported definedness trap
    if let Some(res) = &forge.verification {
        if res.verdict == HarnessVerdict::Fail {
            let entry = ledger.record_observation(FailureObservation {
                prefix: TrapPrefix::Rule,
                category: "NumericError".to_string(),
                severity: TrapSeverity::High,
                canonical_key: format!("fail:{}", res.checker_name),
                checker_id: res.checker_name.clone(),
                source_trace_hash: source_trace_hash.to_string(),
            });
            captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
        } else if res.detail.contains("non-constant") || res.detail.contains("division by zero") {
            let entry = ledger.record_observation(FailureObservation {
                prefix: TrapPrefix::Rule,
                category: "Definedness".to_string(),
                severity: TrapSeverity::High,
                canonical_key: "undefined_division_or_x_over_x".to_string(),
                checker_id: res.checker_name.clone(),
                source_trace_hash: source_trace_hash.to_string(),
            });
            captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
        }
    }

    // 5. Host-verified opposition counterexample (G:CountermodelHit)
    let valid_cx = forge
        .adjudication
        .rejection_classes
        .iter()
        .filter(|c| **c == Some(RejectionClass::ValidCounterexample))
        .count();
    if valid_cx > 0 {
        let entry = ledger.record_observation(FailureObservation {
            prefix: TrapPrefix::Geometric,
            category: "CountermodelHit".to_string(),
            severity: TrapSeverity::High,
            canonical_key: "host_verified_counterexample".to_string(),
            checker_id: "opposition_replay".to_string(),
            source_trace_hash: source_trace_hash.to_string(),
        });
        captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
    }

    // 6. Active SignedGraph obstruction (T:H1Obstruction)
    if let Some(phi) = forge.woland_phi {
        if phi.floor > 0 {
            let entry = ledger.record_observation(FailureObservation {
                prefix: TrapPrefix::Topological,
                category: "H1Obstruction".to_string(),
                severity: TrapSeverity::High,
                canonical_key: format!("signed_floor_{}", phi.floor),
                checker_id: "signed_graph".to_string(),
                source_trace_hash: source_trace_hash.to_string(),
            });
            captured.push(format!("{}#{}", entry.label, &entry.signature_id[..8]));
        }
    }

    captured
}

/// Mine candidate lessons from the Forge conversation itself.
///
/// Koroviev and Woland end their turns with lesson lines (`ANTIPATTERN:`,
/// `ANTIRULE:`, `ANTISKILL:`, `RULE:`, `SKILL:`, `HELPFUL_PATTERN:`).
/// Each becomes a candidate antibody/operad record permanently linked to
/// the prompt, its family, and the exact conversation turn it came from.
/// Candidates only: this function promotes nothing, verifies nothing, and
/// injects nothing. Consolidation into active skills/rules/antibodies is
/// a later, separately-authorized step; a lesson an LLM wrote about its
/// own conversation is a proposal, never evidence.
pub fn mine_learning_candidates(
    conversation: &[crate::domain::trace::ConversationTurn],
    prompt_sha256: &str,
    prompt_family: &str,
) -> Vec<crate::domain::trace::LearningCandidate> {
    const KINDS: [(&str, &str); 6] = [
        ("ANTIPATTERN:", "antipattern"),
        ("ANTIRULE:", "antirule"),
        ("ANTISKILL:", "antiskill"),
        ("HELPFUL_PATTERN:", "helpful_pattern"),
        ("RULE:", "rule"),
        ("SKILL:", "skill"),
    ];
    let mut out = Vec::new();
    for turn in conversation {
        if !matches!(turn.speaker_id.as_str(), "koroviev" | "woland") {
            continue;
        }
        for line in turn.text.lines() {
            let t = line.trim().trim_start_matches('-').trim();
            for (prefix, kind) in KINDS {
                if let Some(rest) = t.strip_prefix(prefix) {
                    let statement = rest.trim();
                    if !statement.is_empty() {
                        out.push(crate::domain::trace::LearningCandidate {
                            kind: kind.to_string(),
                            statement: statement.to_string(),
                            prompt_sha256: prompt_sha256.to_string(),
                            prompt_family: prompt_family.to_string(),
                            source_turns: vec![turn.seq],
                            status: "candidate_only".to_string(),
                            authority_effect: None,
                        });
                    }
                    break;
                }
            }
        }
    }
    out
}
