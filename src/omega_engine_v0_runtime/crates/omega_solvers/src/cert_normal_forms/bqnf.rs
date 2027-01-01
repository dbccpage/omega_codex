//! Boundary-quotient normal form (BQNF) decisions for one change event
//! against a declared query boundary. AuthorityEffect: None.
//!
//! Amounts are exact rationals (integers, `p/q` or finite decimal text); the
//! retired Python evaluator used floats here. The verdict never authorizes.

use super::micnf::{fraction_text, parse_rational};
use super::pyrepr::{list_repr, value_str};
use super::{Outcome, Refusal};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use serde_json::{json, Map, Value};

#[derive(Debug, Clone, Default)]
pub struct Boundary {
    pub relations: Vec<String>,
    pub attributes: Vec<String>,
    pub predicates: Vec<String>,
    pub groups: Vec<String>,
    pub aggregates: Vec<String>,
    pub retained_structure: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct Event {
    pub op: String,
    pub relation: String,
    pub old: Map<String, Value>,
    pub new: Map<String, Value>,
}

fn result(
    decision: &str,
    obstruction: &str,
    repair: Option<Value>,
    evidence: bool,
    certified: bool,
    reason: Option<&str>,
) -> Value {
    let mut out = json!({
        "normal_form": "BQNF",
        "decision": decision,
        "terminal_route": decision,
        "obstruction_class": obstruction,
        "repair": repair,
        "evidence_sufficient": evidence,
        "certified": certified,
        "authorized": false,
    });
    if let Some(reason) = reason {
        out["reason"] = json!(reason);
    }
    out
}

fn amount(value: Option<&Value>, default_zero: bool) -> Outcome<BigRational> {
    match value {
        None if default_zero => Ok(BigRational::zero()),
        None => Err(Refusal::new(
            "BQNF_MISSING_VALUE",
            "a required amount is missing",
        )),
        Some(v) => parse_rational(v).ok_or_else(|| {
            Refusal::new(
                "BQNF_NOT_EXACT",
                format!("could not read {} as an exact amount", value_str(v)),
            )
        }),
    }
}

fn count(value: &Value) -> Outcome<BigInt> {
    let exact = parse_rational(value).filter(BigRational::is_integer);
    exact
        .map(|r| r.to_integer())
        .ok_or_else(|| Refusal::new("BQNF_NOT_EXACT", "count must be an integer"))
}

fn rational_value(value: &BigRational) -> Value {
    json!(fraction_text(value))
}

fn value_attribute<'a>(
    boundary: &'a Boundary,
    preferred: &'a str,
    fallback: &'a str,
) -> Outcome<&'a str> {
    if boundary.attributes.iter().any(|a| a == preferred) {
        return Ok(preferred);
    }
    if boundary.attributes.iter().any(|a| a == fallback) {
        return Ok(fallback);
    }
    boundary
        .attributes
        .first()
        .map(String::as_str)
        .ok_or_else(|| Refusal::new("BQNF_NO_ATTRIBUTES", "tuple index out of range"))
}

fn group_value(event: &Event, attribute: &str) -> Value {
    event
        .new
        .get(attribute)
        .or_else(|| event.old.get(attribute))
        .cloned()
        .unwrap_or(Value::Null)
}

fn evidence_failure(boundary: &Boundary, event: &Event) -> Option<Value> {
    let missing = |image: &Map<String, Value>| -> Vec<String> {
        boundary
            .attributes
            .iter()
            .filter(|a| !image.contains_key(*a))
            .cloned()
            .collect()
    };
    let (m_old, m_new) = (missing(&event.old), missing(&event.new));
    let reason = match event.op.as_str() {
        "INSERT" if !m_new.is_empty() => format!(
            "INSERT event missing required attributes: {}",
            list_repr(&m_new)
        ),
        "DELETE" if !m_old.is_empty() => format!(
            "DELETE event missing required attributes: {}",
            list_repr(&m_old)
        ),
        "INSERT" | "DELETE" => return None,
        _ if !m_old.is_empty() || !m_new.is_empty() => format!(
            "Missing required columns in event. Old missing: {}, New missing: {}",
            list_repr(&m_old),
            list_repr(&m_new)
        ),
        _ => return None,
    };
    Some(result(
        "Invalidate",
        "[NonZero - MissingEvidence]",
        None,
        false,
        false,
        Some(&reason),
    ))
}

fn evaluate_average(
    boundary: &Boundary,
    event: &Event,
    initial: Option<&Map<String, Value>>,
) -> Outcome<Value> {
    let retained_count = boundary
        .retained_structure
        .iter()
        .any(|r| r.contains("COUNT"));
    let state_pair = initial.is_some_and(|s| s.contains_key("count") && s.contains_key("sum"));
    if !(retained_count || state_pair) {
        return Ok(result(
            "Unsupported",
            "[NonZero - LimitOfSubstrate]",
            None,
            true,
            false,
            Some("Aggregate AVG requires auxiliary state (SUM, COUNT) to maintain incrementally; scalar mean alone suffers from report insufficiency."),
        ));
    }
    let attr = value_attribute(boundary, "value", "amount")?;
    let group_attr = boundary
        .groups
        .first()
        .map(String::as_str)
        .unwrap_or("dataset_id");
    let (delta_sum, delta_count) = match event.op.as_str() {
        "INSERT" => (amount(event.new.get(attr), false)?, 1i64),
        "DELETE" => (-amount(event.old.get(attr), false)?, -1),
        _ => (
            amount(event.new.get(attr), false)? - amount(event.old.get(attr), false)?,
            0,
        ),
    };
    let mut repair = Map::new();
    repair.insert("group_key".to_owned(), group_value(event, group_attr));
    repair.insert("delta_sum".to_owned(), rational_value(&delta_sum));
    repair.insert("delta_count".to_owned(), json!(delta_count));
    if let Some(state) = initial.filter(|s| s.contains_key("sum") && s.contains_key("count")) {
        let new_sum = amount(state.get("sum"), false)? + &delta_sum;
        let new_count = count(&state["count"])? + BigInt::from(delta_count);
        let mean = if new_count.is_positive() {
            &new_sum / BigRational::from_integer(new_count.clone())
        } else {
            BigRational::zero()
        };
        repair.insert("new_sum".to_owned(), rational_value(&new_sum));
        repair.insert(
            "new_count".to_owned(),
            json!(new_count.to_string().parse::<i64>().ok()),
        );
        repair.insert("new_mean".to_owned(), rational_value(&mean));
    }
    Ok(result(
        "Repair",
        "[0]",
        Some(Value::Object(repair)),
        true,
        true,
        None,
    ))
}

fn predicate_holds(predicate: &str, record: &Map<String, Value>) -> bool {
    let Some((left, right)) = predicate.split_once('=') else {
        return true;
    };
    let right = right.trim().trim_matches(|c| c == '\'' || c == '"');
    let value = record.get(left.trim()).map(value_str).unwrap_or_default();
    value == right
}

fn evaluate_sum(boundary: &Boundary, event: &Event) -> Outcome<Value> {
    let (was, is) = match boundary.predicates.first() {
        None => (true, true),
        Some(p) => match event.op.as_str() {
            "INSERT" => (false, predicate_holds(p, &event.new)),
            "DELETE" => (predicate_holds(p, &event.old), false),
            _ => (
                predicate_holds(p, &event.old),
                predicate_holds(p, &event.new),
            ),
        },
    };
    let attr = value_attribute(boundary, "amount", "value")?;
    let old = amount(event.old.get(attr), true)?;
    let new = amount(event.new.get(attr), true)?;
    let delta = match (was, is) {
        (true, true) => new - old,
        (false, true) => new,
        (true, false) => -old,
        (false, false) => BigRational::zero(),
    };
    if !(was || is) {
        return Ok(result("Preserve", "[0]", None, true, true, None));
    }
    let group_attr = boundary
        .groups
        .first()
        .map(String::as_str)
        .unwrap_or("customer_id");
    let repair = json!({"customer_id": group_value(event, group_attr), "delta_revenue": fraction_text(&delta)});
    Ok(result("Repair", "[0]", Some(repair), true, true, None))
}

pub fn evaluate(
    boundary: &Boundary,
    event: &Event,
    initial: Option<&Map<String, Value>>,
) -> Outcome<Value> {
    if let Some(failure) = evidence_failure(boundary, event) {
        return Ok(failure);
    }
    let unchanged = event.op == "UPDATE"
        && boundary
            .attributes
            .iter()
            .all(|a| event.old.get(a) == event.new.get(a));
    if unchanged {
        return Ok(result(
            "Preserve",
            "[0]",
            None,
            true,
            true,
            Some("No columns tracked by the boundary were modified."),
        ));
    }
    if boundary
        .aggregates
        .iter()
        .any(|a| a.starts_with("MAX") || a.starts_with("MIN"))
    {
        return Ok(result(
            "Unsupported",
            "[NonZero - LimitOfSubstrate]",
            None,
            true,
            false,
            Some("Aggregate functions MAX/MIN without extremum witness require auxiliary state or full table recomputation."),
        ));
    }
    if boundary.aggregates.iter().any(|a| a.starts_with("AVG")) {
        return evaluate_average(boundary, event, initial);
    }
    evaluate_sum(boundary, event)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn object(value: Value) -> Map<String, Value> {
        value.as_object().cloned().unwrap()
    }

    #[test]
    fn unchanged_update_preserves() {
        let boundary = Boundary {
            attributes: vec!["a".into()],
            ..Default::default()
        };
        let event = Event {
            op: "UPDATE".into(),
            relation: "t".into(),
            old: object(json!({"a": "x"})),
            new: object(json!({"a": "x"})),
        };
        assert_eq!(
            evaluate(&boundary, &event, None).unwrap()["decision"],
            "Preserve"
        );
    }

    #[test]
    fn average_repair_is_exact() {
        let boundary = Boundary {
            attributes: vec!["dataset_id".into(), "value".into()],
            groups: vec!["dataset_id".into()],
            aggregates: vec!["AVG(value)".into()],
            retained_structure: vec!["SUM".into(), "COUNT".into()],
            ..Default::default()
        };
        let event = Event {
            op: "INSERT".into(),
            relation: "m".into(),
            old: Map::new(),
            new: object(json!({"dataset_id": "d1", "value": 9})),
        };
        let state = object(json!({"sum": 6, "count": 2}));
        let res = evaluate(&boundary, &event, Some(&state)).unwrap();
        assert_eq!(res["repair"]["new_mean"], "5");
        assert_eq!(res["repair"]["new_count"], 3);
    }

    #[test]
    fn missing_evidence_invalidates() {
        let boundary = Boundary {
            attributes: vec!["a".into()],
            ..Default::default()
        };
        let event = Event {
            op: "INSERT".into(),
            relation: "t".into(),
            old: Map::new(),
            new: Map::new(),
        };
        let res = evaluate(&boundary, &event, None).unwrap();
        assert_eq!(res["decision"], "Invalidate");
        assert_eq!(
            res["reason"],
            "INSERT event missing required attributes: ['a']"
        );
    }
}
