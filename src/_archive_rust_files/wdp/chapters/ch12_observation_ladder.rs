//! Chapter 12: the five-stage observation-ladder receipt.
//!
//! Port of `ch12_observation_ladder.py` (reconstructed from the Python). The check is
//! structural: each stage key is present and truthy, and the evaluator status is one
//! of ACCEPT, REFUSE, REJECT. Stage contents are not otherwise validated.
//!
//! Dropped: `verify_no_auth_standing_coercion` built a literal dict and checked that
//! it had no `executive_grant` key. In this port the ladder result type carries no
//! authority field beyond [`AuthorityEffect::None`].
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, AuthorityEffect, Outcome, RefusalCode, Refused, Value};

/// The five stage keys, in order.
pub const LADDER_STAGES: [&str; 5] = [
    "1_interaction",
    "2_registration",
    "3_typed_witness",
    "4_recomparison",
    "5_evaluator_result",
];

/// Result of a validated receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LadderValidation {
    pub ladder_stages_verified: usize,
    pub evaluator_status: String,
    pub authority_effect: AuthorityEffect,
}

/// Refuses `SCOPE_VIOLATION` for a missing or falsy stage and `INVALID_INPUT` for an
/// evaluator result that is not a map with a valid `status`.
pub fn validate_observation_receipt(receipt: &BTreeMap<String, Value>) -> Outcome<LadderValidation> {
    for lvl in LADDER_STAGES {
        if !receipt.get(lvl).is_some_and(Value::is_truthy) {
            return Err(Refused::new(
                RefusalCode::ScopeViolation,
                format!("Receipt missing required ladder stage: {lvl}"),
            ));
        }
    }
    let Value::Map(ev) = &receipt["5_evaluator_result"] else {
        return Err(invalid("Evaluator result must be a map"));
    };
    let status = ev.get("status").and_then(Value::as_str);
    match status {
        Some(s @ ("ACCEPT" | "REFUSE" | "REJECT")) => Ok(LadderValidation {
            ladder_stages_verified: 5,
            evaluator_status: s.to_owned(),
            authority_effect: AuthorityEffect::None,
        }),
        other => Err(invalid(format!("Invalid evaluator status: {other:?}"))),
    }
}

fn stage(entries: &[(&str, Value)]) -> Value {
    Value::Map(entries.iter().map(|(k, v)| ((*k).to_owned(), v.clone())).collect())
}

/// The Python fixture receipt.
pub fn sample_ladder_receipt() -> BTreeMap<String, Value> {
    [
        ("1_interaction", stage(&[("sensor", "probe_0".into()), ("timestamp", 100i64.into())])),
        ("2_registration", stage(&[("mark", "omega_1".into()), ("carrier", "cell_0".into())])),
        ("3_typed_witness", stage(&[("role", "Observation".into()), ("digest", "a".repeat(64).into())])),
        ("4_recomparison", stage(&[("matched", true.into()), ("tolerance", 0i64.into())])),
        ("5_evaluator_result", stage(&[("status", "ACCEPT".into()), ("invariant_checked", true.into())])),
    ]
    .into_iter()
    .map(|(k, v)| (k.to_owned(), v))
    .collect()
}

/// The fixture receipt is accepted; with stage 3 set to null it is refused.
pub fn evaluate_ch12() -> Outcome<ChapterReport> {
    let good = sample_ladder_receipt();
    validate_observation_receipt(&good)?;
    let mut bad = good.clone();
    bad.insert("3_typed_witness".to_owned(), Value::Null);
    if validate_observation_receipt(&bad).is_ok() {
        return Err(mismatch(
            "Receipt missing ladder stage 3 was erroneously accepted",
        ));
    }
    Ok(report([
        ("chapter", Value::from(12i64)),
        ("ladder_all_5_stages_verified", Value::from(true)),
        ("incomplete_receipt_refused", Value::from(true)),
    ]))
}
