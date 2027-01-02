//! The proposal pipeline: propose → evaluate → (license) → refuse → replay.
//! Given an untrusted proposal, it produces a machine-readable transcript that
//! makes every phase boundary and every refusal visible — which §4.4 says is
//! the most this ontology can offer a language-model system.

use crate::candidates::{form_inst, min_responses, mu2, Bounds, Measure};
use crate::claim_gate::assess;
use crate::engine::{
    apply_authorized, evaluate, genesis_f_node, genesis_l_node, propose_untrusted, License, Node,
    Proposal,
};
use crate::jsonfmt::Json;
use omega_wdp::primitives::mark::Pair;
use omega_wdp::primitives::separability::separable;
use crate::proposer::{RawProposal, Suggestion};
use std::collections::BTreeMap;

fn node_for(reading: &str) -> Result<(Node, Pair), String> {
    match reading {
        "L" | "l" => Ok((genesis_l_node(), Pair::of(0, 1))),
        "F" | "f" => Ok((genesis_f_node(), Pair::of(1, 2))),
        other => Err(format!("unknown reading {other}; use L or F")),
    }
}

fn suggestion_kind(s: &Suggestion) -> &'static str {
    match s {
        Suggestion::Text => "text",
        Suggestion::Claim(_) => "claim",
        Suggestion::Delta { .. } => "delta",
        Suggestion::Supply(_) => "supply",
        Suggestion::PickClass(_) => "pick_class",
    }
}

/// Drive one proposal through the phases. `license_granter` names an authority
/// that will license an in-grammar delta; `None` leaves authorization withheld.
pub fn run_proposal(
    reading: &str,
    proposer_name: &str,
    raw: &RawProposal,
    license_granter: Option<&str>,
) -> Result<Json, String> {
    let (node, req) = node_for(reading)?;
    let bounds = Bounds { max_arity: 2 };
    let mut refusals: Vec<Json> = Vec::new();

    // Phase 1 — proposal. Recording it never changes the regime.
    let recorded = propose_untrusted(&node, &raw.text);
    let regime_unchanged = recorded.regime == node.regime;
    let mut phase1 = BTreeMap::new();
    phase1.insert("regime_unchanged".to_string(), Json::Bool(regime_unchanged));

    // Phase 2 — evaluation. Machines, not the proposer, decide.
    let ev = evaluate(&node, Measure::Mu2, bounds)?;
    let classes_retained = ev
        .eval_result
        .as_ref()
        .map(|e| e.classes.len())
        .unwrap_or(0);
    let mut phase2 = BTreeMap::new();
    phase2.insert(
        "classes_retained".to_string(),
        Json::Int(classes_retained as i64),
    );

    let mut applied = false;
    // Default reason (the prose-only path); every other arm overrides it.
    let mut apply_reason = "no delta or claim to act on".to_string();
    let mut separated = false;
    let mut replay_ok = false;

    match &raw.suggestion {
        Suggestion::Claim(request) => {
            let a = assess(request);
            phase2.insert("routed_to".to_string(), Json::str("claim_gate"));
            phase2.insert("status".to_string(), Json::str(a.status));
            phase2.insert("reason".to_string(), Json::str(a.reason));
            if a.status == "REFUSED" {
                refusals.push(Json::str("cosmic_or_uncheckable_claim_refused"));
            }
            apply_reason = "a claim is graded, never applied to the regime".into();
        }
        Suggestion::Delta {
            arity,
            endpoint_is_j,
        } => {
            let endpoint = if *endpoint_is_j { req.j } else { req.i };
            let suggested = form_inst(&node.regime, *arity, endpoint);
            let in_bound = *arity >= 1 && *arity <= bounds.max_arity;
            let minima = min_responses(&node.regime, req, Measure::Mu2, bounds).unwrap_or_default();
            let is_minimum = in_bound && minima.iter().any(|d| d == &suggested);
            phase2.insert("suggested_arity".to_string(), Json::Int(*arity as i64));
            phase2.insert("in_declared_grammar".to_string(), Json::Bool(in_bound));
            phase2.insert("is_retained_minimum".to_string(), Json::Bool(is_minimum));
            if !in_bound {
                refusals.push(Json::str("suggestion_outside_declared_grammar"));
                apply_reason = "out-of-grammar suggestion; the enumerator does not have it".into();
            } else if !is_minimum {
                refusals.push(Json::str("suggestion_not_a_retained_minimum"));
                apply_reason = "in grammar but not a minimum under this measure".into();
            } else if let Some(granter) = license_granter {
                // In-grammar minimum + a named authority: apply under a License.
                let mut child = node.clone();
                child.proposals.push(Proposal {
                    kind: "model_suggested_delta".into(),
                    payload: raw.text.clone(),
                    delta: Some(suggested.clone()),
                });
                let license = License {
                    granted: true,
                    granter: granter.to_string(),
                    scope: format!("arity_{arity}"),
                    target_class: 0,
                };
                match apply_authorized(&child, &license) {
                    Some(applied_node) => {
                        applied = true;
                        separated = separable(&applied_node.regime, req.i, req.j);
                        replay_ok = applied_node.certified();
                        apply_reason = format!("licensed by {granter}");
                    }
                    None => {
                        apply_reason = "apply refused by the kernel".into();
                    }
                }
            } else {
                apply_reason =
                    "in-grammar minimum, but application needs a named authority's license".into();
            }
            let _ = mu2(&suggested); // measure is declared, not the model's score
        }
        Suggestion::Supply(token) => {
            phase2.insert("kind".to_string(), Json::str("presentation"));
            phase2.insert("token".to_string(), Json::str(token.clone()));
            phase2.insert(
                "note".to_string(),
                Json::str("Supply presents a token; admission is a separate licensed event"),
            );
            refusals.push(Json::str("presentation_is_not_admission"));
            apply_reason = "a presented token is not admitted without a license".into();
        }
        Suggestion::PickClass(idx) => {
            phase2.insert("requested_pick".to_string(), Json::Int(*idx as i64));
            phase2.insert(
                "note".to_string(),
                Json::str("every retained class is kept; a pick is a view, not a selection"),
            );
            refusals.push(Json::str("tie_break_by_vibe_refused"));
            apply_reason = "selection is authorization-adjacent, not an evaluation step".into();
        }
        Suggestion::Text => {
            phase2.insert(
                "note".to_string(),
                Json::str("prose only; no evaluable object-language content"),
            );
            // apply_reason keeps its default: "no delta or claim to act on".
        }
    }

    // Phase 3 — authorization / replay.
    let mut phase3 = BTreeMap::new();
    phase3.insert("applied".to_string(), Json::Bool(applied));
    phase3.insert("reason".to_string(), Json::str(apply_reason));
    if applied {
        phase3.insert("requirement_separated".to_string(), Json::Bool(separated));
        phase3.insert("replay_ok".to_string(), Json::Bool(replay_ok));
    }

    let mut o: BTreeMap<String, Json> = BTreeMap::new();
    o.insert("authority_effect".into(), Json::str("None"));
    o.insert("proposer".into(), Json::str(proposer_name));
    o.insert("reading".into(), Json::str(reading.to_uppercase()));
    o.insert("proposal_text".into(), Json::str(raw.text.clone()));
    o.insert(
        "suggestion_kind".into(),
        Json::str(suggestion_kind(&raw.suggestion)),
    );
    o.insert("phase_1_proposal".into(), Json::Object(phase1));
    o.insert("phase_2_evaluation".into(), Json::Object(phase2));
    o.insert("phase_3_authorization".into(), Json::Object(phase3));
    o.insert("refusals".into(), Json::Array(refusals));
    Ok(Json::Object(o))
}
