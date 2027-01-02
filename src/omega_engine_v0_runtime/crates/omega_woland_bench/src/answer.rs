//! The typed answer every arm returns. AuthorityEffect: None.
//!
//! The answer travels as a strict JSON object inside the PFP `answer` string.
//! Parsing refuses duplicate keys, unknown keys, non-integer numbers and bits
//! other than 0 or 1. A refused parse is graded `Malformed`; nothing is coerced.
use crate::instance::{BenchRefusal, SignEdge, SignGraph};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Relation {
    #[serde(rename = "same")]
    Same,
    #[serde(rename = "flipped")]
    Flipped,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnswerEdge {
    pub a: String,
    pub b: String,
    pub relation: Relation,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AnswerCarrier {
    pub vertices: Vec<String>,
    pub edges: Vec<AnswerEdge>,
}

impl AnswerCarrier {
    pub fn to_sign_graph(&self) -> SignGraph {
        SignGraph {
            vertices: self.vertices.clone(),
            edges: self
                .edges
                .iter()
                .map(|e| SignEdge {
                    a: e.a.clone(),
                    b: e.b.clone(),
                    flipped: e.relation == Relation::Flipped,
                })
                .collect(),
        }
    }

    pub fn from_sign_graph(graph: &SignGraph) -> Self {
        Self {
            vertices: graph.vertices.clone(),
            edges: graph
                .edges
                .iter()
                .map(|e| AnswerEdge {
                    a: e.a.clone(),
                    b: e.b.clone(),
                    relation: if e.flipped {
                        Relation::Flipped
                    } else {
                        Relation::Same
                    },
                })
                .collect(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict {
    #[serde(rename = "GAUGE")]
    Gauge,
    #[serde(rename = "OBSTRUCTED")]
    Obstructed,
    #[serde(rename = "WINNER")]
    Winner,
    #[serde(rename = "NO_WINNER")]
    NoWinner,
    #[serde(rename = "REFUSED")]
    Refused,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BenchAnswer {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub carrier: Option<AnswerCarrier>,
    pub verdict: Verdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gauge: Option<BTreeMap<String, u8>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cycle: Option<Vec<[String; 2]>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub winner: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub beaten_by: Option<BTreeMap<String, String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<BenchRefusal>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
}

impl BenchAnswer {
    pub fn verdict_only(verdict: Verdict) -> Self {
        Self {
            carrier: None,
            verdict,
            gauge: None,
            cycle: None,
            winner: None,
            beaten_by: None,
            reason: None,
            detail: None,
        }
    }
}

/// Why an answer string was not a bench answer.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Malformed {
    pub reason: String,
}

fn malformed(reason: impl Into<String>) -> Malformed {
    Malformed {
        reason: reason.into(),
    }
}

fn integers_only(value: &Value) -> bool {
    match value {
        Value::Number(n) => n.is_u64() || n.is_i64(),
        Value::Array(items) => items.iter().all(integers_only),
        Value::Object(map) => map.values().all(integers_only),
        _ => true,
    }
}

pub fn parse_answer(answer: &str) -> Result<BenchAnswer, Malformed> {
    let value = omega_symbol_game_runtime::strict_json::parse(answer.as_bytes())
        .map_err(|e| malformed(format!("not strict JSON: {e}")))?;
    if !value.is_object() {
        return Err(malformed("answer must be a JSON object"));
    }
    if !integers_only(&value) {
        return Err(malformed("answer holds a non-integer number"));
    }
    let parsed: BenchAnswer = serde_json::from_value(value)
        .map_err(|e| malformed(format!("not a bench answer: {e}")))?;
    if parsed
        .gauge
        .as_ref()
        .is_some_and(|g| g.values().any(|bit| *bit > 1))
    {
        return Err(malformed("gauge bits must be 0 or 1"));
    }
    Ok(parsed)
}

/// The answer contract shown to every arm, verbatim.
pub const ANSWER_SCHEMA_TEXT: &str = r#"Answer with one JSON object and nothing else:
{
  "carrier": {"vertices": [<name>, ...], "edges": [{"a": <name>, "b": <name>, "relation": "same" | "flipped"}, ...]},
  "verdict": "GAUGE" | "OBSTRUCTED" | "WINNER" | "NO_WINNER" | "REFUSED",
  "gauge": {<name>: 0 | 1, ...},
  "cycle": [[<name>, <name>], ...],
  "winner": <name>,
  "beaten_by": {<name>: <name>, ...},
  "reason": "MISSING_SIGN" | "CONTRADICTORY_SIGN" | "DANGLING_REFERENCE" | "NOT_Z2_FAMILY",
  "detail": <text>
}
Use the names exactly as written in the task. "same" means the two must take equal values; "flipped" means opposite values.
GAUGE: give "gauge", one 0 or 1 per vertex, so that every same pair is equal and every flipped pair differs.
OBSTRUCTED: give "cycle", a closed loop of listed pairs with an odd number of flipped pairs.
WINNER / NO_WINNER: for preference tasks; give "winner", or "beaten_by" naming for every candidate one candidate a majority prefers over it.
REFUSED: give "reason" when the task text itself is defective (a pair with no stated relation, a pair stated both ways, or a name that is not in the list), and "detail".
Leave out fields that do not apply. Include "carrier" for every pairwise same/flipped task."#;
