//! BS-05 acceptance: the ContextOutcome sum, exact prices and the outcome map.
//!
//! (1) every row of outcome_map.md matches OUTCOME_MAP and parses to a class;
//! (2) a JSON number, decimal or exponent price is refused;
//! (3) p/q text round-trips and a non-reduced fraction is refused;
//! (4) Unknown round-trips as "unknown" and "0" stays an exact zero;
//! (5) the golden fixtures match; set OMEGA_REGEN_GOLDENS=1 to rewrite them.
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::path::PathBuf;

use omega_types::context_outcome::{
    classify, ContextOutcome, OutcomeClass, Price, PriceError, PriceUnit, Residual, ResidualCause,
    OUTCOME_MAP, SOURCE_MULTIPATH, SOURCE_P1, SOURCE_P4, SOURCE_WOLAND,
};
use omega_types::exact_domain::{
    DomainError, MaxDenominator, DOMAINS, FLOAT_SHAPED_MIN_DENOMINATOR,
};
use serde_json::{json, Value};

fn fixtures() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_types/fixtures/context_outcome")
}

/// Rows of outcome_map.md as (section, label, variant), read from its tables.
fn doc_rows() -> Vec<(String, String, String)> {
    let path = fixtures().join("outcome_map.md");
    let text = std::fs::read_to_string(&path).expect("outcome_map.md is readable");
    let mut section = String::new();
    let mut rows = Vec::new();
    for line in text.lines() {
        if let Some(heading) = line.strip_prefix("## ") {
            section = heading.to_string();
            continue;
        }
        let source = [SOURCE_P4, SOURCE_WOLAND, SOURCE_P1, SOURCE_MULTIPATH]
            .into_iter()
            .find(|s| section.starts_with(s));
        let Some(source) = source else { continue };
        let cells: Vec<&str> = line
            .trim()
            .trim_matches('|')
            .split('|')
            .map(str::trim)
            .collect();
        if cells.len() != 2 || cells[0] == "label" || cells[0].starts_with("---") {
            continue;
        }
        let label = cells[0].split(" (").next().unwrap().trim().to_string();
        let variant = match cells[1].find('{') {
            Some(open) => cells[1][..=open + cells[1][open..].find('}').unwrap()].to_string(),
            None => cells[1].split([',', ' ']).next().unwrap().to_string(),
        };
        rows.push((source.to_string(), label, variant));
    }
    rows
}

#[test]
fn outcome_map_matches_the_document_row_by_row() {
    let doc: BTreeSet<(String, String, String)> = doc_rows().into_iter().collect();
    let code: BTreeSet<(String, String, String)> = OUTCOME_MAP
        .iter()
        .map(|r| {
            (
                r.source.to_string(),
                r.label.to_string(),
                r.variant.to_string(),
            )
        })
        .collect();
    assert_eq!(doc.len(), 38, "outcome_map.md row count changed: {doc:#?}");
    assert_eq!(doc, code);
}

#[test]
fn every_label_maps_to_exactly_one_parseable_class() {
    let mut seen = BTreeSet::new();
    for row in OUTCOME_MAP {
        assert!(
            seen.insert((row.source, row.label)),
            "duplicate label {}/{}",
            row.source,
            row.label
        );
        assert!(
            OutcomeClass::parse_map_variant(row.variant).is_some(),
            "unparseable variant {}",
            row.variant
        );
    }
    assert_eq!(
        classify(SOURCE_P4, "infeasible"),
        Some(OutcomeClass::Resolved)
    );
    assert_eq!(
        classify(SOURCE_WOLAND, "TimeExhausted"),
        Some(OutcomeClass::Residual(ResidualCause::Time))
    );
    assert_eq!(
        classify(SOURCE_WOLAND, "HumanStopped"),
        Some(OutcomeClass::Stopped)
    );
    assert_eq!(classify(SOURCE_WOLAND, "NotALabel"), None);
}

#[test]
fn no_outcome_corresponds_to_authorization() {
    assert!(OUTCOME_MAP
        .iter()
        .all(|r| !r.label.contains("Authorized") && !r.variant.contains("Authorized")));
    assert_eq!(OutcomeClass::parse_map_variant("Authorized"), None);
}

#[test]
fn json_number_decimal_and_exponent_prices_are_refused() {
    for bad in [
        json!({"unit": "microusd", "value": 5}),
        // A JSON decimal number, read from text so the test holds no float literal.
        serde_json::from_str(r#"{"unit": "microusd", "value": 5.0}"#).unwrap(),
        json!({"unit": "microusd", "value": "1.5"}),
        json!({"unit": "microusd", "value": "1e3"}),
        json!({"unit": "microusd", "value": "-1"}),
        json!({"unit": "microusd", "value": "+1"}),
        json!({"unit": "microusd", "value": "01"}),
        json!({"unit": "microusd", "value": "1/2"}),
        json!({"unit": "work_units", "value": "3/1"}),
        json!({"unit": "microusd", "value": "1", "extra": true}),
        json!("UNKNOWN"),
        json!(0),
        json!(null),
    ] {
        assert!(
            serde_json::from_value::<Price>(bad.clone()).is_err(),
            "accepted {bad}"
        );
    }
}

#[test]
fn rational_text_round_trips_and_non_reduced_is_refused() {
    let price = Price::exact(PriceUnit::InstrumentCost, "7/3").unwrap();
    let wire = serde_json::to_value(&price).unwrap();
    assert_eq!(wire, json!({"unit": "instrument_cost", "value": "7/3"}));
    assert_eq!(serde_json::from_value::<Price>(wire).unwrap(), price);
    for bad in ["2/4", "3/1", "0/5", "1/0", "1/01", "1.5", "1e3", "-1/2", ""] {
        assert_eq!(
            Price::exact(PriceUnit::InstrumentCost, bad),
            Err(PriceError::NotCanonicalRational),
            "{bad}"
        );
    }
    assert!(Price::exact(PriceUnit::InstrumentCost, "4").is_ok());
    assert_eq!(
        Price::exact(PriceUnit::Microusd, &"9".repeat(4097)),
        Err(PriceError::TooLong)
    );
}

#[test]
fn unknown_is_never_zero() {
    assert_eq!(
        serde_json::to_value(Price::Unknown).unwrap(),
        json!("unknown")
    );
    assert_eq!(
        serde_json::from_value::<Price>(json!("unknown")).unwrap(),
        Price::Unknown
    );
    let zero = serde_json::from_value::<Price>(json!({"unit": "microusd", "value": "0"})).unwrap();
    assert!(!zero.is_unknown());
    assert_eq!(zero, Price::exact(PriceUnit::Microusd, "0").unwrap());
}

#[test]
fn directly_constructed_prices_cannot_emit_invalid_wire_values() {
    for (unit, value) in [
        (PriceUnit::Microusd, "1.5"),
        (PriceUnit::Microusd, "-1"),
        (PriceUnit::WorkUnits, "01"),
        (PriceUnit::WorkUnits, "1/2"),
        (PriceUnit::InstrumentCost, "2/4"),
        (PriceUnit::InstrumentCost, "1/0"),
    ] {
        let price = Price::Exact {
            unit,
            value: value.into(),
        };
        assert!(serde_json::to_value(&price).is_err(), "{price:?}");
        let outcome: ContextOutcome<Value> = ContextOutcome::Residual {
            residual: Residual {
                cause: ResidualCause::Compute,
                scope_refused: vec![],
                scope_not_refused: vec![],
                price,
                replay_ref: None,
                would_change: vec![],
            },
        };
        assert!(serde_json::to_value(outcome).is_err());
    }
    let overlong = Price::Exact {
        unit: PriceUnit::Microusd,
        value: "9".repeat(4097),
    };
    assert!(serde_json::to_value(overlong).is_err());
    for (unit, value) in [
        (PriceUnit::Microusd, "0"),
        (PriceUnit::InstrumentCost, "7/3"),
    ] {
        let price = Price::Exact {
            unit,
            value: value.into(),
        };
        let wire = serde_json::to_value(&price).unwrap();
        assert_eq!(serde_json::from_value::<Price>(wire).unwrap(), price);
    }
}

#[test]
fn outcome_wire_refuses_unknown_fields_and_kinds() {
    let ok: ContextOutcome<Value> = serde_json::from_value(
        json!({"kind": "refused", "code": "CapExceeded", "scope": "states"}),
    )
    .unwrap();
    assert_eq!(ok.class(), OutcomeClass::Refused);
    for bad in [
        json!({"kind": "refused", "code": "X", "scope": "s", "operator": "u"}),
        json!({"kind": "authorized"}),
        json!({"kind": "stopped", "by": "operator", "at_step": -1}),
        serde_json::from_str(r#"{"kind": "stopped", "by": "operator", "at_step": 1.0}"#).unwrap(),
    ] {
        assert!(
            serde_json::from_value::<ContextOutcome<Value>>(bad.clone()).is_err(),
            "accepted {bad}"
        );
    }
}

fn golden_cases() -> Vec<(&'static str, ContextOutcome<Value>)> {
    let residual = |cause, price| Residual {
        cause,
        scope_refused: vec![],
        scope_not_refused: vec!["fixed_suite".into()],
        price,
        replay_ref: None,
        would_change: vec!["a larger state cap".into()],
    };
    vec![
        (
            "resolved_feasible",
            ContextOutcome::Resolved {
                result: json!({"fixed": "7", "adaptive": "4"}),
            },
        ),
        (
            "resolved_infeasible",
            ContextOutcome::Resolved {
                result: json!({"infeasible": {"witness_pair": ["s1", "s2"]}}),
            },
        ),
        (
            "residual_compute_unknown",
            ContextOutcome::Residual {
                residual: residual(ResidualCause::Compute, Price::Unknown),
            },
        ),
        (
            "residual_time_microusd",
            ContextOutcome::Residual {
                residual: residual(
                    ResidualCause::Time,
                    Price::exact(PriceUnit::Microusd, "1250").unwrap(),
                ),
            },
        ),
        (
            "residual_no_known_answer_work_units",
            ContextOutcome::Residual {
                residual: residual(
                    ResidualCause::NoKnownAnswer,
                    Price::exact(PriceUnit::WorkUnits, "1040").unwrap(),
                ),
            },
        ),
        (
            "refused_cap_exceeded",
            ContextOutcome::Refused {
                code: "CapExceeded".into(),
                scope: "states".into(),
            },
        ),
        (
            "stopped_operator",
            ContextOutcome::Stopped {
                by: "operator".into(),
                at_step: 3,
            },
        ),
    ]
}

#[test]
fn golden_fixtures_match() {
    let regen = std::env::var("OMEGA_REGEN_GOLDENS").as_deref() == Ok("1");
    let dir = fixtures();
    if regen {
        std::fs::create_dir_all(&dir).unwrap();
    }
    for (name, outcome) in golden_cases() {
        let bytes = serde_json::to_string_pretty(&outcome).unwrap() + "\n";
        let path = dir.join(format!("{name}.json"));
        if regen {
            std::fs::write(&path, &bytes).unwrap();
        }
        let stored = std::fs::read_to_string(&path)
            .unwrap_or_else(|_| panic!("missing golden {}", path.display()));
        assert_eq!(
            stored, bytes,
            "golden {name} drifted; rerun with OMEGA_REGEN_GOLDENS=1 only for a deliberate change"
        );
        let back: ContextOutcome<Value> = serde_json::from_str(&stored).unwrap();
        assert_eq!(back, outcome);
    }
}

#[test]
fn float_shaped_and_over_long_inputs_are_refused_by_name() {
    // A long decimal and an f64's exact binary expansion are reduced p/q
    // text, so only the input admission domain stops them.
    let over_long = format!("1/{}", "9".repeat(78)); // 10^78 - 1 needs 260 bits
    for (bad, shaped) in [
        ("33333333333333333333/100000000000000000000", true),
        ("6004799503160661/18014398509481984", true),
        ("1/16777216", true),
        ("1/10000000", true),
        (over_long.as_str(), false),
    ] {
        match Price::admit(PriceUnit::InstrumentCost, bad) {
            Err(PriceError::Domain(DomainError::FloatShaped { field, .. })) => {
                assert!(shaped, "{bad}");
                assert_eq!(field, "instrument_cost");
            }
            Err(PriceError::Domain(DomainError::OutOfDomain { max, .. })) => {
                assert!(!shaped, "{bad}");
                assert_eq!(max, MaxDenominator::Bits(256));
            }
            other => panic!("{bad} gave {other:?}"),
        }
    }
    // Exact rationals whose denominator is not float-shaped are admitted,
    // including ones a float cannot represent.
    for ok in ["1/9999999", "1/3000000", "1/1048576", "7/3", "1/2", "1/30000000"] {
        assert!(Price::admit(PriceUnit::InstrumentCost, ok).is_ok(), "{ok}");
    }
}

#[test]
fn an_exact_result_is_never_refused_by_the_input_policy() {
    // 1/50331648 + 1/25165824 = 1/16777216: two admitted inputs, one exact
    // sum outside the admission domain. The result keeps the representation
    // contract only, and serialises and reads back.
    assert!(Price::admit(PriceUnit::InstrumentCost, "1/50331648").is_ok());
    assert!(Price::admit(PriceUnit::InstrumentCost, "1/25165824").is_ok());
    assert!(Price::admit(PriceUnit::InstrumentCost, "1/16777216").is_err());
    let sum = Price::exact(PriceUnit::InstrumentCost, "1/16777216").unwrap();
    let wire = serde_json::to_value(&sum).unwrap();
    assert_eq!(wire, json!({"unit": "instrument_cost", "value": "1/16777216"}));
    assert_eq!(serde_json::from_value::<Price>(wire).unwrap(), sum);
    // The representation contract still refuses non-canonical text.
    assert!(Price::exact(PriceUnit::InstrumentCost, "2/33554432").is_err());
}

#[test]
fn declared_domains_are_pinned() {
    // Widening a domain, or allowing float-shaped denominators anywhere, must
    // change this test: it is the census of exact rational fields.
    let pinned: Vec<(&str, MaxDenominator, bool)> = DOMAINS
        .iter()
        .map(|d| (d.field, d.max_denominator, d.float_shaped_allowed))
        .collect();
    assert_eq!(
        pinned,
        vec![
            ("instrument_cost", MaxDenominator::Bits(256), false),
            ("microusd", MaxDenominator::One, false),
            ("work_units", MaxDenominator::One, false),
        ]
    );
    assert_eq!(FLOAT_SHAPED_MIN_DENOMINATOR, 10_000_000);
}
