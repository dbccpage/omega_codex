//! REFUTE: replay a frozen control bank. AuthorityEffect: None.
//!
//! Port of `control_replay.py` and `RefuteReplayEvaluator`. Each control's
//! observation must carry the expectation's exact custody binding; outputs are
//! compared as sorted, unique, non-zero SHA-256 digest lists. The disposition
//! is SURVIVED only when every control matched, and a bank must hold both
//! polarities. Refusal codes and their order are the Python ones.

use super::wire::{exact_object, is_lower_hex};
use super::PrAuditRefusal;
use serde_json::{json, Map, Value};

pub const MAX_CONTROL_ITEMS: usize = 128;
pub const REFUTE_ASSESSMENT_SCHEMA: &str = "omega.policy.pr_audit.refute_assessment.v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlPolarity {
    Positive,
    Negative,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ControlExpectation {
    pub control_id: String,
    pub control_sha256: String,
    pub polarity: ControlPolarity,
    pub implementation_sha256: String,
    pub fixture_sha256: String,
    pub expected_output_sha256s: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ControlObservation {
    pub control_id: String,
    pub control_sha256: String,
    pub implementation_sha256: String,
    pub fixture_sha256: String,
    pub observed_output_sha256s: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ControlReplay {
    pub control_id: String,
    pub matched: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefuteAssessment {
    pub replays: Vec<ControlReplay>,
    pub survived: bool,
}

fn refuse<T>(code: &'static str) -> Result<T, PrAuditRefusal> {
    Err(PrAuditRefusal::code(code))
}

/// Lowercase 64-hex digest that is not all zeros.
pub fn require_sha256(value: Option<&Value>, code: &'static str) -> Result<String, PrAuditRefusal> {
    match value.and_then(Value::as_str) {
        Some(text) if is_lower_hex(text, 64) && text.bytes().any(|b| b != b'0') => {
            Ok(text.to_owned())
        }
        _ => refuse(code),
    }
}

/// 1..=128 digests, each valid, strictly ascending.
pub fn require_digest_list(
    value: Option<&Value>,
    code: &'static str,
) -> Result<Vec<String>, PrAuditRefusal> {
    let Some(Value::Array(items)) = value else {
        return refuse(code);
    };
    if items.is_empty() || items.len() > MAX_CONTROL_ITEMS {
        return refuse(code);
    }
    let digests = items
        .iter()
        .map(|item| require_sha256(Some(item), code))
        .collect::<Result<Vec<_>, _>>()?;
    if digests.windows(2).any(|pair| pair[0] >= pair[1]) {
        return refuse(code);
    }
    Ok(digests)
}

fn control_map<'a>(
    value: &'a Value,
    keys: &[&str],
    code: &'static str,
) -> Result<&'a Map<String, Value>, PrAuditRefusal> {
    exact_object(value, keys, code)
}

pub fn parse_expectation(value: &Value) -> Result<ControlExpectation, PrAuditRefusal> {
    let map = control_map(
        value,
        &[
            "control_id",
            "control_sha256",
            "polarity",
            "implementation_sha256",
            "fixture_sha256",
            "expected_output_sha256s",
        ],
        "CONTROL_EXPECTATION_WIRE_REFUSED",
    )?;
    let control_id = require_sha256(map.get("control_id"), "CONTROL_ID_REFUSED")?;
    let control_sha256 = require_sha256(map.get("control_sha256"), "CONTROL_DIGEST_REFUSED")?;
    let polarity = match map.get("polarity").and_then(Value::as_str) {
        Some("POSITIVE") => ControlPolarity::Positive,
        Some("NEGATIVE") => ControlPolarity::Negative,
        _ => return refuse("CONTROL_POLARITY_REFUSED"),
    };
    Ok(ControlExpectation {
        control_id,
        control_sha256,
        polarity,
        implementation_sha256: require_sha256(
            map.get("implementation_sha256"),
            "IMPLEMENTATION_DIGEST_REFUSED",
        )?,
        fixture_sha256: require_sha256(map.get("fixture_sha256"), "FIXTURE_DIGEST_REFUSED")?,
        expected_output_sha256s: require_digest_list(
            map.get("expected_output_sha256s"),
            "OUTPUT_DIGESTS_REFUSED",
        )?,
    })
}

pub fn parse_observation(value: &Value) -> Result<ControlObservation, PrAuditRefusal> {
    let map = control_map(
        value,
        &[
            "control_id",
            "control_sha256",
            "implementation_sha256",
            "fixture_sha256",
            "observed_output_sha256s",
        ],
        "CONTROL_OBSERVATION_WIRE_REFUSED",
    )?;
    Ok(ControlObservation {
        control_id: require_sha256(map.get("control_id"), "CONTROL_ID_REFUSED")?,
        control_sha256: require_sha256(map.get("control_sha256"), "CONTROL_DIGEST_REFUSED")?,
        implementation_sha256: require_sha256(
            map.get("implementation_sha256"),
            "IMPLEMENTATION_DIGEST_REFUSED",
        )?,
        fixture_sha256: require_sha256(map.get("fixture_sha256"), "FIXTURE_DIGEST_REFUSED")?,
        observed_output_sha256s: require_digest_list(
            map.get("observed_output_sha256s"),
            "OUTPUT_DIGESTS_REFUSED",
        )?,
    })
}

fn bounded(len: usize) -> bool {
    (2..=MAX_CONTROL_ITEMS).contains(&len)
}

fn has_duplicate_ids<'a>(ids: impl Iterator<Item = &'a String>) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    ids.into_iter().any(|id| !seen.insert(id))
}

/// Join the control plan to its observations and derive one disposition.
pub fn assess(
    expectations: &[ControlExpectation],
    observations: &[ControlObservation],
) -> Result<RefuteAssessment, PrAuditRefusal> {
    if !bounded(expectations.len()) {
        return refuse("CONTROL_EXPECTATIONS_REFUSED");
    }
    let mut ordered: Vec<&ControlExpectation> = expectations.iter().collect();
    ordered.sort_by(|a, b| a.control_id.cmp(&b.control_id));
    if has_duplicate_ids(ordered.iter().map(|e| &e.control_id)) {
        return refuse("CONTROL_EXPECTATION_DUPLICATE");
    }
    if !bounded(observations.len()) {
        return refuse("CONTROL_OBSERVATIONS_REFUSED");
    }
    if has_duplicate_ids(observations.iter().map(|o| &o.control_id)) {
        return refuse("CONTROL_OBSERVATION_DUPLICATE");
    }
    let mut observed_ids: Vec<&String> = observations.iter().map(|o| &o.control_id).collect();
    observed_ids.sort();
    let expected_ids: Vec<&String> = ordered.iter().map(|e| &e.control_id).collect();
    if observed_ids != expected_ids {
        return refuse("CONTROL_COVERAGE_MISMATCH");
    }
    let mut replays = Vec::with_capacity(ordered.len());
    for expectation in &ordered {
        let Some(observation) = observations
            .iter()
            .find(|o| o.control_id == expectation.control_id)
        else {
            return refuse("CONTROL_COVERAGE_MISMATCH");
        };
        let bound = observation.control_sha256 == expectation.control_sha256
            && observation.implementation_sha256 == expectation.implementation_sha256
            && observation.fixture_sha256 == expectation.fixture_sha256;
        if !bound {
            return refuse("CONTROL_BINDING_MISMATCH");
        }
        replays.push(ControlReplay {
            control_id: expectation.control_id.clone(),
            matched: observation.observed_output_sha256s == expectation.expected_output_sha256s,
        });
    }
    let has = |p: ControlPolarity| ordered.iter().any(|e| e.polarity == p);
    if !(has(ControlPolarity::Positive) && has(ControlPolarity::Negative)) {
        return refuse("CONTROL_POLARITY_COVERAGE_REFUSED");
    }
    let survived = replays.iter().all(|r| r.matched);
    Ok(RefuteAssessment { replays, survived })
}

fn parse_list<T>(
    value: Option<&Value>,
    code: &'static str,
    parse: fn(&Value) -> Result<T, PrAuditRefusal>,
) -> Result<Vec<T>, PrAuditRefusal> {
    let Some(Value::Array(items)) = value else {
        return refuse(code);
    };
    items.iter().map(parse).collect()
}

fn decide(payload: &Value) -> Result<RefuteAssessment, PrAuditRefusal> {
    let map = exact_object(
        payload,
        &["expectations", "observations"],
        "REFUTE_REQUEST_REFUSED",
    )?;
    let expectations = parse_list(
        map.get("expectations"),
        "CONTROL_EXPECTATIONS_REFUSED",
        parse_expectation,
    )?;
    let observations = parse_list(
        map.get("observations"),
        "CONTROL_OBSERVATIONS_REFUSED",
        parse_observation,
    )?;
    assess(&expectations, &observations)
}

/// Wire entry: `{"expectations": [...], "observations": [...]}`.
///
/// A refusal is a decided answer (`status` REFUSED with its code), not a
/// transport failure.
pub fn assess_wire(payload: &Value) -> Value {
    match decide(payload) {
        Ok(assessment) => json!({
            "schema_version": REFUTE_ASSESSMENT_SCHEMA,
            "status": "DECIDED",
            "disposition": if assessment.survived { "SURVIVED" } else { "REFUTED" },
            "replays": assessment.replays.iter().map(|r| json!({
                "control_id": r.control_id,
                "outcome": if r.matched { "MATCHED" } else { "DEVIATED" },
            })).collect::<Vec<_>>(),
            "authority_effect": "None",
        }),
        Err(refusal) => json!({
            "schema_version": REFUTE_ASSESSMENT_SCHEMA,
            "status": "REFUSED",
            "code": refusal.code,
            "authority_effect": "None",
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(c: char) -> String {
        c.to_string().repeat(64)
    }

    fn exp(id: char, polarity: ControlPolarity, out: char) -> ControlExpectation {
        ControlExpectation {
            control_id: d(id),
            control_sha256: d('a'),
            polarity,
            implementation_sha256: d('b'),
            fixture_sha256: d('c'),
            expected_output_sha256s: vec![d(out)],
        }
    }

    fn obs(e: &ControlExpectation, out: char) -> ControlObservation {
        ControlObservation {
            control_id: e.control_id.clone(),
            control_sha256: e.control_sha256.clone(),
            implementation_sha256: e.implementation_sha256.clone(),
            fixture_sha256: e.fixture_sha256.clone(),
            observed_output_sha256s: vec![d(out)],
        }
    }

    #[test]
    fn one_deviation_refutes_and_caller_cannot_pick_the_disposition() {
        let p = exp('1', ControlPolarity::Positive, 'e');
        let n = exp('2', ControlPolarity::Negative, 'f');
        let ok = assess(&[n.clone(), p.clone()], &[obs(&p, 'e'), obs(&n, 'f')]).unwrap();
        assert!(ok.survived);
        assert_eq!(ok.replays[0].control_id, d('1'));
        let bad = assess(&[p.clone(), n.clone()], &[obs(&p, 'e'), obs(&n, 'e')]).unwrap();
        assert!(!bad.survived);
    }

    #[test]
    fn zero_digest_and_unsorted_outputs_refuse() {
        assert_eq!(
            require_sha256(Some(&json!(d('0'))), "X").unwrap_err().code,
            "X"
        );
        let unsorted = json!([d('f'), d('e')]);
        assert_eq!(
            require_digest_list(Some(&unsorted), "Y").unwrap_err().code,
            "Y"
        );
    }
}
