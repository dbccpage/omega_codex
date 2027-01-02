//! The deterministic demonstration receipt. Reproduces, from independent Rust,
//! the field values of `src/receipts/alpha_engine_receipt.json` (AE-INDEP). The
//! byte-for-byte cross-check lives in `crates_rs/tests/alpha_engine/crosscheck.rs`.

use crate::candidates::{Bounds, Measure};
use crate::claim_gate::examples as claim_examples;
use crate::engine::{
    apply_authorized, attach_branches, evaluate, genesis_f_node, genesis_l_node, propose_untrusted,
    record_supply, License,
};
use crate::jsonfmt::Json;
use omega_wdp::primitives::admission::step;
use omega_wdp::primitives::certification::certifies;
use omega_wdp::primitives::event::Event;
use omega_wdp::primitives::mark::{Mark, Pair};
use omega_wdp::primitives::regime::Regime;
use omega_wdp::primitives::replay::replay;
use omega_wdp::primitives::separability::{collapsed_pairs, separable};
use omega_wdp::primitives::token::Token;
use std::collections::BTreeMap;

fn license(granted: bool) -> License {
    License {
        granted,
        granter: "demo".into(),
        scope: "unary".into(),
        target_class: 0,
    }
}

fn pairs_json(pairs: &[Pair]) -> Json {
    Json::Array(pairs.iter().map(|p| Json::pair(p.i.0, p.j.0)).collect())
}

/// Build the demonstration payload as a JSON object with sorted keys.
pub fn demonstration() -> Result<Json, String> {
    let empty = Regime::genesis();
    let bounds = Bounds { max_arity: 2 };

    // Inertia: a Supply on the empty regime changes nothing.
    let inertia = step(&empty, &Event::Supply(Token::new("<>"))).map_err(|e| e.to_string())? == empty;

    // Reading L.
    let node = genesis_l_node();
    let collapsed = collapsed_pairs(&node.regime);
    let ev_mu1 = evaluate(&node, Measure::Mu1, bounds)?;
    let base_unchanged = ev_mu1.regime == node.regime;
    let branched = attach_branches(&ev_mu1)?;
    let n_classes_mu1 = branched.children.len();
    let ev_mu2 = evaluate(&node, Measure::Mu2, bounds)?;
    let n_classes_mu2 = ev_mu2
        .eval_result
        .as_ref()
        .map(|e| e.classes.len())
        .unwrap_or(0);

    let child0 = &branched.children[0];
    let denied = apply_authorized(child0, &license(false));
    let granted = apply_authorized(child0, &license(true)).ok_or("L license should grant")?;
    let separated = granted.regime != child0.regime && separable(&granted.regime, Mark(0), Mark(1));
    let replay_ok = certifies(&granted.history, &granted.regime);
    let leftover = collapsed_pairs(&granted.regime);

    // Reading F.
    let f_node = genesis_f_node();
    let f_collapsed = collapsed_pairs(&f_node.regime);
    let f_ev_mu1 = evaluate(&f_node, Measure::Mu1, bounds)?;
    let f_base_unchanged = f_ev_mu1.regime == f_node.regime;
    let f_n_mu1 = f_ev_mu1
        .eval_result
        .as_ref()
        .map(|e| e.classes.len())
        .unwrap_or(0);
    let f_ev_mu2 = evaluate(&f_node, Measure::Mu2, bounds)?;
    let f_n_mu2 = f_ev_mu2
        .eval_result
        .as_ref()
        .map(|e| e.classes.len())
        .unwrap_or(0);
    let f_branched = attach_branches(&f_ev_mu2)?;
    let f_child = &f_branched.children[0];
    let f_denied = apply_authorized(f_child, &license(false));
    let f_granted = apply_authorized(f_child, &license(true)).ok_or("F license should grant")?;
    let f_sep = separable(&f_granted.regime, Mark(1), Mark(2));
    let f_leftover = collapsed_pairs(&f_granted.regime);
    let f_impose_count = f_granted
        .history
        .iter()
        .filter(|e| matches!(e, Event::Impose(_)))
        .count();
    let f_req: Vec<usize> = match f_granted.requirement {
        Some(p) => vec![p.i.0, p.j.0],
        None => vec![],
    };

    // Untrusted proposal and supply are inert on the regime.
    let polluted = propose_untrusted(&node, "all physical reality follows from the seed");
    let proposal_inert = polluted.regime == node.regime;
    let supplied = record_supply(&node, "<fresh>")?;
    let supply_inert =
        supplied.regime == node.regime && supplied.history.len() == node.history.len() + 1;

    // Claim gate examples.
    let mut claim_gate = BTreeMap::new();
    for (name, assessment) in claim_examples() {
        let mut entry = BTreeMap::new();
        entry.insert("reason".to_string(), Json::str(assessment.reason));
        entry.insert("status".to_string(), Json::str(assessment.status));
        claim_gate.insert(name.to_string(), Json::Object(entry));
    }

    let mut o: BTreeMap<String, Json> = BTreeMap::new();
    o.insert("authority_effect".into(), Json::str("None"));
    o.insert("claim_gate".into(), Json::Object(claim_gate));
    o.insert(
        "empty_replay".into(),
        Json::Bool(replay(&[]).map_err(|e| e.to_string())? == empty),
    );
    o.insert(
        "enumerator_grammar".into(),
        Json::str("two_item_NewForm_NewInst"),
    );
    o.insert("evaluation_leaves_base".into(), Json::Bool(base_unchanged));
    o.insert(
        "genesis_replay_ok".into(),
        Json::Bool(certifies(&node.history, &node.regime)),
    );
    o.insert("inertia_supply_noop".into(), Json::Bool(inertia));
    o.insert("licensed_replay_ok".into(), Json::Bool(replay_ok));
    o.insert("licensed_unary_separates".into(), Json::Bool(separated));
    o.insert(
        "mu1_class_count_arity2".into(),
        Json::Int(n_classes_mu1 as i64),
    );
    o.insert(
        "mu2_class_count_arity2".into(),
        Json::Int(n_classes_mu2 as i64),
    );
    o.insert(
        "post_separation_collapsed_pairs".into(),
        pairs_json(&leftover),
    );
    o.insert("reading_F_collapsed_pairs".into(), pairs_json(&f_collapsed));
    o.insert(
        "reading_F_evaluation_leaves_base".into(),
        Json::Bool(f_base_unchanged),
    );
    o.insert(
        "reading_F_impose_count".into(),
        Json::Int(f_impose_count as i64),
    );
    o.insert(
        "reading_F_leftover_pairs_need_not_be_empty".into(),
        Json::Bool(!f_leftover.is_empty()),
    );
    o.insert(
        "reading_F_licensed_replay_ok".into(),
        Json::Bool(certifies(&f_granted.history, &f_granted.regime)),
    );
    o.insert(
        "reading_F_licensed_unary_separates_requirement".into(),
        Json::Bool(f_sep),
    );
    o.insert(
        "reading_F_mu1_class_count_local_grammar".into(),
        Json::Int(f_n_mu1 as i64),
    );
    o.insert(
        "reading_F_mu2_class_count_local_grammar".into(),
        Json::Int(f_n_mu2 as i64),
    );
    o.insert(
        "reading_F_post_license_leftover_pairs".into(),
        pairs_json(&f_leftover),
    );
    o.insert(
        "reading_F_requirement_after_license".into(),
        Json::Array(f_req.iter().map(|x| Json::Int(*x as i64)).collect()),
    );
    o.insert(
        "reading_F_unauthorized_apply_is_none".into(),
        Json::Bool(f_denied.is_none()),
    );
    o.insert("reading_L_collapsed_pairs".into(), pairs_json(&collapsed));
    o.insert(
        "reading_L_mu1_class_count_local_grammar".into(),
        Json::Int(n_classes_mu1 as i64),
    );
    o.insert(
        "reading_L_mu2_class_count_local_grammar".into(),
        Json::Int(n_classes_mu2 as i64),
    );
    o.insert("record_supply_inert".into(), Json::Bool(supply_inert));
    o.insert(
        "unauthorized_apply_is_none".into(),
        Json::Bool(denied.is_none()),
    );
    o.insert(
        "untrusted_proposal_inert".into(),
        Json::Bool(proposal_inert),
    );

    Ok(Json::Object(o))
}
