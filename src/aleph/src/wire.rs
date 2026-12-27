//! Canonical JSONL wire protocol shared between `aleph-check` (Rust) and `aleph-lean-check` (Lean 4).

use crate::{
    auth, dual, error::AlephError, fence, finite_models, minus_one, obstruction, refinement,
    relation, stage024,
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

#[derive(Debug, Deserialize)]
struct Stage024Payload {
    packet: String,
}

pub fn encode_result<T: Serialize>(res: Result<T, AlephError>) -> Result<Value, AlephError> {
    let val = res?;
    serde_json::to_value(val).map_err(|e| AlephError::SerializationFailed(e.to_string()))
}

pub fn envelope_from_outcome(
    id: impl Into<String>,
    op: impl Into<String>,
    outcome: Result<Value, AlephError>,
) -> ResponseEnvelope {
    let id = id.into();
    let op = op.into();
    match outcome {
        Ok(result) => ResponseEnvelope {
            id,
            op,
            ok: true,
            result,
            authority_effect: fence::AuthorityEffect::None,
        },
        Err(err) => ResponseEnvelope {
            id,
            op,
            ok: false,
            result: json!({ "error": err.to_string() }),
            authority_effect: fence::AuthorityEffect::None,
        },
    }
}

pub fn handle_request(req: &RequestEnvelope) -> ResponseEnvelope {
    let outcome: Result<Value, AlephError> = match req.op.as_str() {
        "fence_exposed" => serde_json::from_value::<FencePayload>(req.payload.clone())
            .map_err(|e| AlephError::MalformedInput(e.to_string()))
            .map(|p| {
                let tags = fence::exposed(p.encoding);
                json!({
                    "exposed": tags,
                    "length": tags.len(),
                    "min_exposure": fence::MIN_EXPOSURE,
                    "meets_min": tags.len() >= fence::MIN_EXPOSURE
                })
            }),
        "minus_one_check" => encode_result(
            serde_json::from_value::<MinusOnePayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| minus_one::check_confrontation(&p.verdicts, &p.glue)),
        ),
        "relation_wir" => encode_result(
            serde_json::from_value::<RelationPayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| relation::check_wir(&p.rel, p.left, p.right)),
        ),
        "obstruction_check" => encode_result(
            serde_json::from_value::<ObstructionPayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| obstruction::check_obstruction(&p.pi, &p.need)),
        ),
        "fin_decode" => serde_json::from_value::<FinDecodePayload>(req.payload.clone())
            .map_err(|e| AlephError::MalformedInput(e.to_string()))
            .and_then(|p| obstruction::fin_decode(&p.c, &p.d, p.y))
            .map(|b| json!({ "decoded": b })),
        "refinement_joint" => encode_result(
            serde_json::from_value::<RefinementPayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| refinement::check_joint(&p.pi, &p.need)),
        ),
        "auth_check" => encode_result(
            serde_json::from_value::<AuthPayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| auth::check_auth(&p.report, &p.valid, p.authorize_map.as_deref())),
        ),
        "words_norm" => serde_json::from_value::<WordsNormPayload>(req.payload.clone())
            .map_err(|e| AlephError::MalformedInput(e.to_string()))
            .map(|p| {
                let (up, down) = dual::words_norm(&p.ops);
                json!({ "up": up, "down": down })
            }),
        "cycle_certify_gluing" => encode_result(
            serde_json::from_value::<CyclePayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .map(|p| dual::check_cycle(p.g, p.f)),
        ),
        "finite_models_control" => encode_result(
            serde_json::from_value::<FiniteModelsPayload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| {
                    finite_models::check_controls(
                        p.left,
                        p.right,
                        p.mem_values.as_deref(),
                        p.removed_index,
                        p.history.as_deref(),
                        p.target.as_deref(),
                    )
                }),
        ),
        "stage024" => encode_result(
            serde_json::from_value::<Stage024Payload>(req.payload.clone())
                .map_err(|e| AlephError::MalformedInput(e.to_string()))
                .and_then(|p| stage024::Stage024Candidate::parse_boundary_packet(&p.packet))
                .and_then(|cand| cand.verify()),
        ),
        other => Err(AlephError::MalformedInput(format!("unknown op: {other}"))),
    };

    envelope_from_outcome(req.id.clone(), req.op.clone(), outcome)
}

pub fn handle_jsonl_line(line: &str) -> Result<String, AlephError> {
    let req: RequestEnvelope = serde_json::from_str(line)
        .map_err(|e| AlephError::MalformedInput(format!("invalid request JSON: {e}")))?;
    let resp = handle_request(&req);
    serde_json::to_string(&resp)
        .map_err(|e| AlephError::SerializationFailed(format!("serialization error: {e}")))
}

