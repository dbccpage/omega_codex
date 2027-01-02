//! Parity of the Rust `standard-proposal-v1` rule with its frozen Python capture.
//!
//! AuthorityEffect: None.
//!
//! `fixtures/python_council_standard_decision_v1.json` holds decision inputs and the
//! outputs of the Python rule (`decision.py`, `decision_pivotality.py`), written by
//! `omega_engine_governance/tests/generate_council_standard_decision_fixture.py` (the Python
//! rule and its generator were retired on 2026-11-08 and can be read at git `7616a1e03`).
//! Every vector, every generated roster and every row of the exhaustive small sweep
//! must give the same outcome, tallies, pivotal seats or refusal code here.
//!
//! The decoder reads the same wire form Python received and applies the same checks
//! in the same order (weight pair, role, identifier, recusal flag, weight exactness,
//! weight value; then per ballot identifier and choice), so a refusal's code is part of
//! the parity claim. The decoder is `omega_contracts::council_decision_wire`, the code the
//! runtime actions `council_standard_decision` and `council_decision_defend` run, so this
//! test holds the production path, not a test-only copy, to the capture.

use num_bigint::BigInt;
use num_rational::BigRational;
use omega_contracts::council_decision_wire::{evaluate_decision, evaluate_defense};
use omega_contracts::council_standard_decision::{
    weight_from_pair, Ballot, CouncilSeat, DecisionRefusal, Outcome, SeatRole, StandardDecision,
    VoteChoice, STANDARD_POLICY,
};
use serde_json::Value;

const FIXTURE: &str = include_str!("fixtures/python_council_standard_decision_v1.json");

fn fixture() -> Value {
    let fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    assert_eq!(fixture["freeze"], "python-oegov003-standard-proposal-v1");
    assert_eq!(fixture["policy_id"], STANDARD_POLICY);
    fixture
}

/// The production decoder: the same code the `council_standard_decision` runtime action runs.
fn evaluate(input: &Value) -> Value {
    evaluate_decision(input)
}

fn assert_cases(cases: &Value, label: &str) -> usize {
    let cases = cases.as_array().unwrap();
    for case in cases {
        assert_eq!(
            evaluate(&case["input"]),
            case["expected"],
            "{label} case {}",
            case["name"]
        );
    }
    cases.len()
}

#[test]
fn named_vectors_match_the_python_capture() {
    let fixture = fixture();
    let count = assert_cases(&fixture["vectors"], "vectors");
    assert!(count >= 60, "the capture lost its named vectors: {count}");
}

#[test]
fn the_named_vectors_cover_every_outcome_and_every_refusal_code() {
    let fixture = fixture();
    let mut outcomes = std::collections::BTreeSet::new();
    let mut codes = std::collections::BTreeSet::new();
    for case in fixture["vectors"].as_array().unwrap() {
        if let Some(ok) = case["expected"].get("ok") {
            outcomes.insert(ok["outcome"].as_str().unwrap().to_string());
        } else {
            codes.insert(
                case["expected"]["error"]["code"]
                    .as_str()
                    .unwrap()
                    .to_string(),
            );
        }
    }
    for outcome in [
        Outcome::NoQuorum,
        Outcome::Rejected,
        Outcome::SupportedProposal,
    ] {
        assert!(
            outcomes.contains(outcome.as_str()),
            "{outcome:?} is not exercised"
        );
    }
    for refusal in [
        DecisionRefusal::InvalidDecisionIdentifier,
        DecisionRefusal::EmptyIdentifier,
        DecisionRefusal::InvalidIdentifierPattern,
        DecisionRefusal::InvalidSeatRole,
        DecisionRefusal::ExactWeightRequired,
        DecisionRefusal::InvalidStoredWeight,
        DecisionRefusal::InvalidSeatWeight,
        DecisionRefusal::UnsupportedDecisionPolicy,
        DecisionRefusal::FrozenElectorateRequired,
        DecisionRefusal::DuplicateSeat,
        DecisionRefusal::EmptyElectorate,
        DecisionRefusal::InvalidVoteChoice,
        DecisionRefusal::IneligibleVoter,
        DecisionRefusal::DuplicateVote,
    ] {
        assert!(
            codes.contains(refusal.code()),
            "{} is not exercised",
            refusal.code()
        );
    }
}

#[test]
fn generated_rosters_match_the_python_capture() {
    let fixture = fixture();
    let count = assert_cases(&fixture["generated"], "generated");
    assert_eq!(count, 300);
}

fn parse_weight(text: &str) -> BigRational {
    let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
    weight_from_pair(
        numerator.parse::<BigInt>().unwrap(),
        denominator.parse::<BigInt>().unwrap(),
    )
    .unwrap()
}

#[test]
fn the_exhaustive_small_sweep_matches_the_python_capture() {
    let fixture = fixture();
    let rows = fixture["sweep"].as_array().unwrap();
    // 34 weight rosters of one to four seats; 5^n position vectors each.
    assert_eq!(rows.len(), 10_790);
    let mut seen = std::collections::BTreeSet::new();
    for row in rows {
        let row = row.as_str().unwrap();
        assert!(seen.insert(row.to_string()), "duplicate sweep row {row}");
        let fields: Vec<&str> = row.split('|').collect();
        assert_eq!(fields.len(), 4, "{row}");
        let weights: Vec<BigRational> = fields[0].split(',').map(parse_weight).collect();
        assert_eq!(fields[1].chars().count(), weights.len(), "{row}");

        let ids: Vec<String> = (0..weights.len())
            .map(|index| format!("s{index}"))
            .collect();
        let mut seats = Vec::new();
        let mut owned = Vec::new();
        for ((id, weight), state) in ids.iter().zip(&weights).zip(fields[1].chars()) {
            seats
                .push(CouncilSeat::new(id, weight.clone(), SeatRole::Voter, state == 'R').unwrap());
            let choice = match state {
                'A' => Some(VoteChoice::Aye),
                'N' => Some(VoteChoice::Nay),
                'B' => Some(VoteChoice::Abstain),
                '-' | 'R' => None,
                other => panic!("unknown position {other} in {row}"),
            };
            if let Some(choice) = choice {
                owned.push((id.as_str(), choice));
            }
        }
        let ballots: Vec<Ballot<'_>> = owned
            .iter()
            .map(|(seat_id, choice)| Ballot {
                seat_id,
                choice: *choice,
            })
            .collect();
        let decision = StandardDecision::new(STANDARD_POLICY, seats, &ballots).unwrap();
        assert_eq!(decision.outcome().as_str(), fields[2], "outcome of {row}");
        let pivotal: Vec<String> = decision
            .pivotal_seats()
            .iter()
            .map(|id| id.trim_start_matches('s').to_string())
            .collect();
        assert_eq!(pivotal.join(","), fields[3], "pivotal seats of {row}");
    }
}

#[test]
fn the_sweep_exercises_every_outcome_and_pivotal_and_dummy_seats() {
    let fixture = fixture();
    let rows: Vec<&str> = fixture["sweep"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| row.as_str().unwrap())
        .collect();
    for outcome in ["NO_QUORUM", "REJECTED", "SUPPORTED_PROPOSAL"] {
        assert!(rows
            .iter()
            .any(|row| row.split('|').nth(2) == Some(outcome)));
    }
    assert!(rows.iter().any(|row| row.split('|').nth(3) == Some("")));
    assert!(rows
        .iter()
        .any(|row| row.split('|').nth(3).is_some_and(|p| p.contains(','))));
}

#[test]
fn no_float_reaches_the_decision_path() {
    let source = include_str!("../../omega_contracts/src/council_standard_decision.rs");
    let production = source.split("#[cfg(test)]").next().unwrap();
    for token in ["f64", "f32", "as f", "EPSILON", "from_float", "to_f64"] {
        assert!(
            !production.contains(token),
            "float token {token:?} in the decision rule"
        );
    }
}

// ---- OEGOV003 decision defenses (enforcement_governance_blackrod.rs) -----------------------

#[test]
fn decision_defenses_match_the_python_capture() {
    let fixture = fixture();
    let cases = fixture["defense"].as_array().unwrap();
    assert!(
        cases.len() >= 400,
        "the capture lost its defense vectors: {}",
        cases.len()
    );
    for case in cases {
        assert_eq!(
            evaluate_defense(&case["input"]),
            case["expected"],
            "defense case {}",
            case["name"]
        );
    }
}

#[test]
fn the_defense_capture_exercises_every_status_reason_and_refusal() {
    let fixture = fixture();
    let mut seen = std::collections::BTreeSet::new();
    for case in fixture["defense"].as_array().unwrap() {
        let expected = &case["expected"];
        match expected["defend"].get("ok") {
            Some(ok) => {
                seen.insert(ok["status"].as_str().unwrap().to_string());
                for reason in ok["reasons"].as_array().unwrap() {
                    seen.insert(reason[0].as_str().unwrap().to_string());
                }
            }
            None => {
                seen.insert(
                    expected["defend"]["error"]["code"]
                        .as_str()
                        .unwrap()
                        .to_string(),
                );
            }
        }
        if let Some(reassess) = expected.get("reassess") {
            match reassess.get("ok") {
                Some(ok) => {
                    seen.insert(ok["status"].as_str().unwrap().to_string());
                    for reason in ok["reasons"].as_array().unwrap() {
                        seen.insert(reason[0].as_str().unwrap().to_string());
                    }
                    for force in ok["forces"].as_array().unwrap() {
                        seen.insert(
                            force
                                .as_str()
                                .unwrap()
                                .split(':')
                                .next()
                                .unwrap()
                                .to_string(),
                        );
                    }
                }
                None => {
                    seen.insert(reassess["error"]["code"].as_str().unwrap().to_string());
                }
            }
        }
    }
    for needed in [
        "SUPPORTED_PROPOSAL",
        "NOT_SUPPORTED",
        "CURRENT",
        "CONFIRMED_AFTER_RECHECK",
        "REOPENED",
        "REDUNDANCY_BELOW_FLOOR",
        "TARGET_NOT_CORRESPONDENT",
        "VOTE_NOT_SUPPORTED",
        "UNCITED_SUPPORT",
        "UNKNOWN_EVIDENCE_ITEM",
        "EVIDENCE_SEAT_UNKNOWN",
        "EVIDENCE_TABLE_MISALIGNED",
        "INVALID_EVIDENCE_CARRIER",
        "DUPLICATE_EVIDENCE_MEMBER",
        "DUPLICATE_EVIDENCE_ITEM",
        "F1_MEMBER_REMOVED",
        "F2_MEMBER_ADDED",
        "F3_MEMBER_REPLACED",
        "F7_CARRIER_EXTENDED",
        "CARRIER_REVISED",
        "QUESTION_REVISED",
        "CITATION_CHANGED",
        "ITEM_REMOVED",
        "ITEM_ADDED",
        "ITEM_REPLACED",
        "TARGET_ADMITTED",
        "TARGET_CHANGED",
    ] {
        assert!(seen.contains(needed), "{needed} is not exercised");
    }
}
