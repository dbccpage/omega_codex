//! Wire form of the OEGOV003 decision rule and its defenses.
//!
//! AuthorityEffect: None. This module decodes JSON, calls
//! [`council_standard_decision`](crate::council_standard_decision) and
//! [`defend_decision`]/[`reassess`], and encodes the result. It decides nothing itself.
//!
//! The wire form is the one the frozen Python capture
//! (`tests/engine_contracts/fixtures/python_council_standard_decision_v1.json`) uses, so the
//! parity test and the runtime actions `council_standard_decision` and
//! `council_decision_defend` run this same code. Decoding applies the checks in the
//! order the Python constructors applied them, so a refusal code is part of the parity
//! claim. A malformed request is refused with a typed code; nothing here panics.
//!
//! * Weights are `[numerator, denominator]` integer pairs. No float is read or written.
//! * Every result is `{"ok": ...}` or `{"error": {"code": ..., "detail": ...}}`.

use num_bigint::BigInt;
use num_rational::BigRational;
use serde_json::{json, Map, Value};

use crate::council_standard_decision::{
    require_identifier, weight_from_pair, Ballot, CouncilSeat, DecisionRefusal, SeatRole,
    StandardDecision, VoteChoice,
};
use crate::enforcement::governance::blackrod::{
    defend_decision, reassess, DefendedRecord, DefenseReason, DefenseRefusal, EvidenceBasis,
    EvidenceItemRef, EvidenceMember, StalenessVerdict,
};

fn pair(value: &BigRational) -> Value {
    json!([value.numer().to_string(), value.denom().to_string()])
}

fn big(value: &Value) -> Option<BigInt> {
    if let Some(number) = value.as_i64() {
        return Some(BigInt::from(number));
    }
    value.as_u64().map(BigInt::from)
}

/// The weight as the wire gives it: an exact pair, or a value Python would have
/// received as a non-`Fraction` and refused.
enum WireWeight {
    Exact(BigRational),
    NotExact,
}

fn wire_weight(value: &Value) -> Result<WireWeight, DecisionRefusal> {
    if let Some([numerator, denominator]) = value.as_array().map(Vec::as_slice) {
        if let (Some(numerator), Some(denominator)) = (big(numerator), big(denominator)) {
            return weight_from_pair(numerator, denominator).map(WireWeight::Exact);
        }
    }
    Ok(WireWeight::NotExact)
}

fn wire_seat(spec: &Value) -> Result<CouncilSeat, DecisionRefusal> {
    let weight = wire_weight(&spec["weight"])?;
    let role = match spec["role"].as_str() {
        Some(text) => SeatRole::parse(text)?,
        None => return Err(DecisionRefusal::InvalidSeatRole),
    };
    let seat_id = match spec["seat_id"].as_str() {
        Some(text) => text,
        None => return Err(DecisionRefusal::InvalidDecisionIdentifier),
    };
    require_identifier(seat_id)?;
    let recused = spec["recused"]
        .as_bool()
        .ok_or(DecisionRefusal::InvalidSeatRole)?;
    match weight {
        WireWeight::NotExact => Err(DecisionRefusal::ExactWeightRequired),
        WireWeight::Exact(weight) => CouncilSeat::new(seat_id, weight, role, recused),
    }
}

fn wire_ballot(spec: &Value) -> Result<(String, VoteChoice), DecisionRefusal> {
    let seat_id = match spec["seat_id"].as_str() {
        Some(text) => text,
        None => return Err(DecisionRefusal::InvalidDecisionIdentifier),
    };
    require_identifier(seat_id)?;
    let choice = match spec["choice"].as_str() {
        Some(text) => VoteChoice::parse(text)?,
        None => return Err(DecisionRefusal::InvalidVoteChoice),
    };
    Ok((seat_id.to_string(), choice))
}

fn wire_seats(value: &Value) -> Result<Vec<CouncilSeat>, DecisionRefusal> {
    let specs = value
        .as_array()
        .ok_or(DecisionRefusal::FrozenElectorateRequired)?;
    specs.iter().map(wire_seat).collect()
}

fn wire_ballots(value: &Value) -> Result<Vec<(String, VoteChoice)>, DecisionRefusal> {
    let specs = value
        .as_array()
        .ok_or(DecisionRefusal::InvalidDecisionIdentifier)?;
    specs.iter().map(wire_ballot).collect()
}

fn as_ballots(owned: &[(String, VoteChoice)]) -> Vec<Ballot<'_>> {
    owned
        .iter()
        .map(|(seat_id, choice)| Ballot {
            seat_id,
            choice: *choice,
        })
        .collect()
}

fn decide(input: &Value) -> Result<StandardDecision, DecisionRefusal> {
    let seats = wire_seats(&input["seats"])?;
    let policy = input["policy_id"]
        .as_str()
        .ok_or(DecisionRefusal::UnsupportedDecisionPolicy)?;
    // Python builds the context (policy, roster) before any ballot, so a roster
    // refusal outranks a ballot refusal; `new` reports ballots last.
    StandardDecision::new(policy, seats.clone(), &[])?;
    let owned = wire_ballots(&input["ballots"])?;
    StandardDecision::new(policy, seats, &as_ballots(&owned))
}

fn error(code: &str, detail: &str) -> Value {
    json!({ "error": { "code": code, "detail": detail } })
}

/// Decide `standard-proposal-v1` for `{policy_id, seats, ballots}`.
///
/// `{"ok": {electorate, participating, aye, outcome, pivotal_seats}}` or
/// `{"error": {"code"}}`; the code is the Python `DomainInvariantError` code.
pub fn evaluate_decision(input: &Value) -> Value {
    match decide(input) {
        Ok(decision) => {
            let tally = decision.tally();
            json!({
                "ok": {
                    "electorate": pair(&tally.electorate),
                    "participating": pair(&tally.participating),
                    "aye": pair(&tally.aye),
                    "outcome": tally.outcome.as_str(),
                    "pivotal_seats": decision.pivotal_seats(),
                }
            })
        }
        Err(refusal) => json!({ "error": { "code": refusal.code() } }),
    }
}

fn naturals(value: &Value, code: &str) -> Result<Vec<u64>, DefenseRefusal> {
    let refuse = || DefenseRefusal {
        code: code.to_string(),
        detail: String::new(),
    };
    value
        .as_array()
        .ok_or_else(refuse)?
        .iter()
        .map(|n| n.as_u64().ok_or_else(refuse))
        .collect()
}

fn texts(value: &Value, code: &str) -> Result<Vec<String>, DefenseRefusal> {
    let refuse = || DefenseRefusal {
        code: code.to_string(),
        detail: String::new(),
    };
    value
        .as_array()
        .ok_or_else(refuse)?
        .iter()
        .map(|s| s.as_str().map(str::to_string).ok_or_else(refuse))
        .collect()
}

fn text(value: &Value, code: &str) -> Result<String, DefenseRefusal> {
    value.as_str().map(str::to_string).ok_or(DefenseRefusal {
        code: code.to_string(),
        detail: String::new(),
    })
}

fn wire_basis(spec: &Value) -> Result<EvidenceBasis, DefenseRefusal> {
    let refuse = |code: &str| DefenseRefusal {
        code: code.to_string(),
        detail: String::new(),
    };
    let mut members = Vec::new();
    for m in spec["members"]
        .as_array()
        .ok_or_else(|| refuse("INVALID_EVIDENCE_MEMBERS"))?
    {
        members.push(EvidenceMember {
            seat_id: text(&m["seat_id"], "INVALID_DECISION_IDENTIFIER")?,
            values: naturals(&m["values"], "INVALID_EVIDENCE_TABLE")?,
            cites: texts(&m["cites"], "INVALID_EVIDENCE_CITATION")?,
        });
    }
    let mut items = Vec::new();
    for i in spec["items"]
        .as_array()
        .ok_or_else(|| refuse("INVALID_EVIDENCE_ITEMS"))?
    {
        items.push(EvidenceItemRef {
            item_id: text(&i["item_id"], "INVALID_DECISION_IDENTIFIER")?,
            digest: text(&i["digest"], "SHA256_REQUIRED")?,
        });
    }
    let target = if spec["target"].is_null() {
        None
    } else {
        Some(naturals(&spec["target"], "INVALID_EVIDENCE_TABLE")?)
    };
    EvidenceBasis::new(
        naturals(&spec["carrier"], "INVALID_EVIDENCE_CARRIER")?,
        naturals(&spec["question"], "INVALID_EVIDENCE_TABLE")?,
        members,
        items,
        target,
    )
}

fn reasons_json(reasons: &[DefenseReason]) -> Value {
    Value::Array(reasons.iter().map(|r| json!([r.code, r.detail])).collect())
}

fn record_json(record: &DefendedRecord) -> Value {
    json!({
        "vote_outcome": record.vote_outcome,
        "status": record.status,
        "reasons": reasons_json(&record.reasons),
        "citations": record.citations.iter().map(|(seat, items)| json!([seat, items])).collect::<Vec<_>>(),
        "pivotal_seats": record.pivotal_seats,
        "min_redundancy": record.min_redundancy,
        "required_redundancy": record.required_redundancy,
        "target_checked": record.target_checked,
    })
}

fn verdict_json(verdict: &StalenessVerdict) -> Value {
    json!({
        "status": verdict.status,
        "forces": verdict.forces,
        "triggers": verdict.triggers,
        "rechecked": verdict.rechecked,
        "reasons": reasons_json(&verdict.reasons),
        "record": verdict.record.as_ref().map(record_json),
    })
}

fn refusal_json(refusal: &DefenseRefusal) -> Value {
    error(&refusal.code, &refusal.detail)
}

fn decision_refusal_json(refusal: &DecisionRefusal) -> Value {
    error(refusal.code(), "")
}

/// Apply the decision defenses to `{seats, ballots, k, prior}` and, when `current` is
/// present, re-assess the stored decision on it (`current_ballots`: the ballots now in
/// force, or absent for the same ballots).
///
/// Returns `{"defend": {"ok"|"error"}, "reassess"?: {"ok"|"error"}}`.
pub fn evaluate_defense(input: &Value) -> Value {
    let mut result = Map::new();
    let seats = match wire_seats(&input["seats"]) {
        Ok(seats) => seats,
        Err(refusal) => {
            result.insert("defend".into(), decision_refusal_json(&refusal));
            return Value::Object(result);
        }
    };
    let owned = match wire_ballots(&input["ballots"]) {
        Ok(owned) => owned,
        Err(refusal) => {
            result.insert("defend".into(), decision_refusal_json(&refusal));
            return Value::Object(result);
        }
    };
    let ballots = as_ballots(&owned);
    let Some(k) = input["k"].as_u64() else {
        result.insert("defend".into(), error("INVALID_REDUNDANCY_FLOOR", ""));
        return Value::Object(result);
    };
    let prior = match wire_basis(&input["prior"]) {
        Ok(prior) => prior,
        Err(refusal) => {
            result.insert("defend".into(), refusal_json(&refusal));
            return Value::Object(result);
        }
    };
    match defend_decision(&seats, &ballots, &prior, k) {
        Ok(record) => {
            result.insert("defend".into(), json!({ "ok": record_json(&record) }));
        }
        Err(refusal) => {
            result.insert("defend".into(), refusal_json(&refusal));
            return Value::Object(result);
        }
    }
    if input["current"].is_null() {
        return Value::Object(result);
    }
    let current = match wire_basis(&input["current"]) {
        Ok(current) => current,
        Err(refusal) => {
            result.insert("reassess".into(), refusal_json(&refusal));
            return Value::Object(result);
        }
    };
    let later = if input["current_ballots"].is_null() {
        None
    } else {
        match wire_ballots(&input["current_ballots"]) {
            Ok(owned) => Some(owned),
            Err(refusal) => {
                result.insert("reassess".into(), decision_refusal_json(&refusal));
                return Value::Object(result);
            }
        }
    };
    let later_ballots = later.as_ref().map(|owned| as_ballots(owned));
    let verdict = reassess(
        &seats,
        &ballots,
        later_ballots.as_deref(),
        k,
        &prior,
        &current,
    );
    result.insert("reassess".into(), json!({ "ok": verdict_json(&verdict) }));
    Value::Object(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_malformed_request_is_refused_not_panicked() {
        assert_eq!(
            evaluate_decision(&json!({})),
            json!({ "error": { "code": "FROZEN_ELECTORATE_REQUIRED" } })
        );
        assert_eq!(
            evaluate_defense(&json!({ "seats": [], "ballots": [] })),
            json!({ "defend": { "error": { "code": "INVALID_REDUNDANCY_FLOOR", "detail": "" } } })
        );
        let seat = json!({ "seat_id": "a", "weight": [1, 1], "role": "VOTER", "recused": false });
        let out = evaluate_defense(&json!({ "seats": [seat], "ballots": [], "k": 0, "prior": 7 }));
        assert_eq!(out["defend"]["error"]["code"], "INVALID_EVIDENCE_MEMBERS");
    }

    #[test]
    fn a_float_weight_is_refused_as_not_exact() {
        // The non-integer weight arrives as JSON text, so no float literal is written here.
        let seat: Value = serde_json::from_str(
            r#"{"seat_id": "a", "weight": [5e-1, 1], "role": "VOTER", "recused": false}"#,
        )
        .unwrap();
        let out = evaluate_decision(&json!({
            "policy_id": "standard-proposal-v1", "seats": [seat], "ballots": []
        }));
        assert_eq!(out["error"]["code"], "EXACT_WEIGHT_REQUIRED");
    }
}
