//! Canonical JSONL wire protocol shared between `aleph-check` (Rust) and `aleph-lean-check` (Lean 4).

use crate::{
    auth, dual, fence, finite_models, minus_one, obstruction, refinement, relation,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

#[derive(Debug, Clone, Deserialize)]
pub struct RequestEnvelope {
    pub id: String,
    pub op: String,
    pub payload: Value,
}

#[derive(Debug, Clone, Serialize)]
pub struct ResponseEnvelope {
    pub id: String,
    pub op: String,
    pub ok: bool,
    pub result: Value,
    pub authority_effect: fence::AuthorityEffect,
}

#[derive(Debug, Deserialize)]
struct FencePayload {
    encoding: fence::Encoding,
}

#[derive(Debug, Deserialize)]
struct MinusOnePayload {
    verdicts: Vec<minus_one::Polarity>,
    glue: Vec<(minus_one::Port, minus_one::Port)>,
}

#[derive(Debug, Deserialize)]
struct RelationPayload {
    rel: Vec<Vec<bool>>,
    left: Option<usize>,
    right: Option<usize>,
}

#[derive(Debug, Deserialize)]
struct ObstructionPayload {
    pi: Vec<i64>,
    need: Vec<i64>,
}

#[derive(Debug, Deserialize)]
struct FinDecodePayload {
    c: Vec<i64>,
    d: Vec<bool>,
    y: i64,
}

#[derive(Debug, Deserialize)]
struct RefinementPayload {
    pi: Vec<i64>,
    need: Vec<i64>,
}

#[derive(Debug, Deserialize)]
struct AuthPayload {
    report: Vec<i64>,
    valid: Vec<bool>,
    authorize_map: Option<Vec<[i64; 2]>>,
}

#[derive(Debug, Deserialize)]
struct WordsNormPayload {
    ops: Vec<dual::Op>,
}

#[derive(Debug, Deserialize)]
struct CyclePayload {
    g: [i64; 3],
    f: Option<[i64; 3]>,
}

#[derive(Debug, Deserialize)]
struct FiniteModelsPayload {
    left: Option<u64>,
    right: Option<u64>,
    mem_values: Option<Vec<bool>>,
    removed_index: Option<usize>,
    history: Option<Vec<finite_models::HistoryEvent>>,
    target: Option<String>,
}

pub fn handle_request(req: &RequestEnvelope) -> ResponseEnvelope {
    let outcome: Result<Value, String> = match req.op.as_str() {
        "fence_exposed" => serde_json::from_value::<FencePayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .map(|p| {
                let tags = fence::exposed(p.encoding);
                json!({
                    "exposed": tags,
                    "length": tags.len(),
                    "min_exposure": fence::MIN_EXPOSURE,
                    "meets_min": tags.len() >= fence::MIN_EXPOSURE
                })
            }),
        "minus_one_check" => serde_json::from_value::<MinusOnePayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| minus_one::check_confrontation(&p.verdicts, &p.glue))
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        "relation_wir" => serde_json::from_value::<RelationPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| relation::check_wir(&p.rel, p.left, p.right))
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        "obstruction_check" => serde_json::from_value::<ObstructionPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| obstruction::check_obstruction(&p.pi, &p.need))
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        "fin_decode" => serde_json::from_value::<FinDecodePayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| obstruction::fin_decode(&p.c, &p.d, p.y))
            .map(|b| json!({ "decoded": b })),
        "refinement_joint" => serde_json::from_value::<RefinementPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| refinement::check_joint(&p.pi, &p.need))
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        "auth_check" => serde_json::from_value::<AuthPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| auth::check_auth(&p.report, &p.valid, p.authorize_map.as_deref()))
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        "words_norm" => serde_json::from_value::<WordsNormPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .map(|p| {
                let (up, down) = dual::words_norm(&p.ops);
                json!({ "up": up, "down": down })
            }),
        "cycle_certify_gluing" => serde_json::from_value::<CyclePayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .map(|p| serde_json::to_value(dual::check_cycle(p.g, p.f)).unwrap_or(Value::Null)),
        "finite_models_control" => serde_json::from_value::<FiniteModelsPayload>(req.payload.clone())
            .map_err(|e| e.to_string())
            .and_then(|p| {
                finite_models::check_controls(
                    p.left,
                    p.right,
                    p.mem_values.as_deref(),
                    p.removed_index,
                    p.history.as_deref(),
                    p.target.as_deref(),
                )
            })
            .map(|v| serde_json::to_value(v).unwrap_or(Value::Null)),
        other => Err(format!("unknown op: {other}")),
    };

    match outcome {
        Ok(result) => ResponseEnvelope {
            id: req.id.clone(),
            op: req.op.clone(),
            ok: true,
            result,
            authority_effect: fence::AuthorityEffect::None,
        },
        Err(msg) => ResponseEnvelope {
            id: req.id.clone(),
            op: req.op.clone(),
            ok: false,
            result: json!({ "error": msg }),
            authority_effect: fence::AuthorityEffect::None,
        },
    }
}

pub fn handle_jsonl_line(line: &str) -> Result<String, String> {
    let req: RequestEnvelope =
        serde_json::from_str(line).map_err(|e| format!("invalid request JSON: {e}"))?;
    let resp = handle_request(&req);
    serde_json::to_string(&resp).map_err(|e| format!("serialization error: {e}"))
}

