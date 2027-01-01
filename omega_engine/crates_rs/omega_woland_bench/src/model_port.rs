//! The one door to a model: a live direct router or a scripted stand-in.
//!
//! AuthorityEffect: None. A port returns raw HTTP bytes only; it parses,
//! prices and grades nothing. Keys are held by the transport and never logged.
use omega_symbol_game_runtime::pfp_task_turn::REPAIR_GUIDANCE_PREFIX;
use omega_woland::providers::credentials::ApiKey;
use omega_woland::providers::direct::{DirectRouter, DirectTransport};
use omega_woland::providers::request::{CandidateRequest, DecodingParams};
use omega_woland::providers::transport::{HttpReply, VerifiedHttpClient};
use omega_woland::providers::Refusal;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::time::Duration;

/// One prepared model call.
#[derive(Debug, Clone, PartialEq)]
pub struct ModelCall {
    pub attempt_id: String,
    pub system: String,
    pub user: String,
    pub response_format: Option<Value>,
    pub max_output_tokens: u64,
    pub seed: Option<i64>,
    pub reasoning_effort: Option<String>,
}

pub trait ModelPort {
    /// Send one call. `Err` is a transport failure whose outcome is unknown:
    /// the caller must keep its reservation and never resend.
    fn send(&mut self, model: &str, call: &ModelCall) -> Result<HttpReply, Refusal>;
    /// True for a port that spends money.
    fn is_live(&self) -> bool;
}

pub struct LivePort {
    transport: DirectTransport<VerifiedHttpClient>,
}

impl LivePort {
    pub fn new(router: DirectRouter, key: ApiKey, timeout: Duration) -> Result<Self, Refusal> {
        Ok(Self {
            transport: DirectTransport::new(router, key, VerifiedHttpClient::new(timeout)?),
        })
    }
}

impl ModelPort for LivePort {
    fn send(&mut self, model: &str, call: &ModelCall) -> Result<HttpReply, Refusal> {
        let request = CandidateRequest {
            system: call.system.clone(),
            user: call.user.clone(),
            messages: Vec::new(),
            decoding: Some(DecodingParams {
                seed: call.seed,
                response_format: call.response_format.clone(),
                reasoning_effort: call.reasoning_effort.clone(),
                ..DecodingParams::default()
            }),
        };
        self.transport.send_with_status(model, &request, call.max_output_tokens)
    }

    fn is_live(&self) -> bool {
        true
    }
}

/// What a scripted model sees: the parsed PFP envelope.
#[derive(Debug, Clone, PartialEq)]
pub struct Envelope {
    pub task_id: String,
    pub attempt_id: String,
    pub input_sha256: String,
    pub prompt: String,
    pub context: Value,
    pub guidance: Option<String>,
    pub system: String,
}

fn envelope_refusal(message: &str) -> Refusal {
    Refusal::new("SCRIPT_ENVELOPE_INVALID", message)
}

/// Read the prepared envelope at the head of a user message.
pub fn parse_envelope(system: &str, user: &str) -> Result<Envelope, Refusal> {
    let mut stream = serde_json::Deserializer::from_str(user).into_iter::<Value>();
    let head = stream
        .next()
        .ok_or_else(|| envelope_refusal("empty user message"))?
        .map_err(|_| envelope_refusal("user message does not start with a JSON envelope"))?;
    let rest = &user[stream.byte_offset()..];
    let guidance = if rest.is_empty() {
        None
    } else {
        Some(
            rest.strip_prefix(REPAIR_GUIDANCE_PREFIX)
                .ok_or_else(|| envelope_refusal("text after the envelope is not repair guidance"))?
                .to_string(),
        )
    };
    let text = |key: &str| -> Result<String, Refusal> {
        head[key].as_str().map(str::to_string).ok_or_else(|| envelope_refusal(key))
    };
    Ok(Envelope {
        task_id: text("task_id")?,
        attempt_id: text("attempt_id")?,
        input_sha256: text("input_sha256")?,
        prompt: head["input"]["prompt"].as_str().ok_or_else(|| envelope_refusal("input.prompt"))?.to_string(),
        context: head["input"]["context"].clone(),
        guidance,
        system: system.to_string(),
    })
}

/// One scripted reply. `answer` is wrapped in the bound PFP envelope; `content`
/// replaces the whole message content (to script a broken envelope).
#[derive(Debug, Clone, Default, PartialEq)]
pub struct ScriptReply {
    pub answer: Option<String>,
    pub content: Option<String>,
    pub status: Option<u16>,
    pub finish: Option<String>,
    pub model: Option<String>,
    pub omit_usage: bool,
    pub transport_error: bool,
    /// Mark the reply as cut off by the transport (an oversize body).
    pub truncated: Option<String>,
}

impl ScriptReply {
    pub fn answer(text: impl Into<String>) -> Self {
        Self { answer: Some(text.into()), ..Self::default() }
    }
}

pub type Responder = Box<dyn FnMut(&Envelope) -> Option<ScriptReply>>;

/// A model stand-in for dry runs and tests. It spends nothing.
pub struct ScriptedPort {
    responder: Responder,
    calls: Vec<ModelCall>,
}

impl ScriptedPort {
    pub fn new(responder: Responder) -> Self {
        Self { responder, calls: Vec::new() }
    }

    /// Answer by attempt id; an unscripted attempt is a typed miss.
    pub fn from_map(script: BTreeMap<String, ScriptReply>) -> Self {
        Self::new(Box::new(move |e: &Envelope| script.get(&e.attempt_id).cloned()))
    }

    /// Every call received, in order.
    pub fn calls(&self) -> &[ModelCall] {
        &self.calls
    }
}

fn tokens(bytes: usize) -> u64 {
    (bytes as u64).div_ceil(4)
}

impl ModelPort for ScriptedPort {
    fn send(&mut self, model: &str, call: &ModelCall) -> Result<HttpReply, Refusal> {
        self.calls.push(call.clone());
        let envelope = parse_envelope(&call.system, &call.user)?;
        let reply = (self.responder)(&envelope)
            .ok_or_else(|| Refusal::new("SCRIPT_MISS", format!("no scripted reply for {}", envelope.attempt_id)))?;
        if reply.transport_error {
            return Err(Refusal::new("TRANSPORT_ERROR", "scripted transport failure"));
        }
        let status = reply.status.unwrap_or(200);
        if !(200..300).contains(&status) {
            let body = json!({"error": {"message": "scripted provider error", "code": status}});
            return Ok(HttpReply { status, body: body.to_string().into_bytes(), truncated: None });
        }
        let content = match (&reply.content, &reply.answer) {
            (Some(content), _) => content.clone(),
            (None, Some(answer)) => json!({
                "task_id": envelope.task_id,
                "attempt_id": envelope.attempt_id,
                "input_sha256": envelope.input_sha256,
                "answer": answer,
            })
            .to_string(),
            (None, None) => String::new(),
        };
        let mut body = json!({
            "model": reply.model.clone().unwrap_or_else(|| model.to_string()),
            "choices": [{"message": {"role": "assistant", "content": content}, "finish_reason": reply.finish.clone().unwrap_or_else(|| "stop".into())}],
        });
        if !reply.omit_usage {
            body["usage"] = json!({
                "prompt_tokens": tokens(call.system.len() + call.user.len()),
                "completion_tokens": tokens(content.len()),
            });
        }
        Ok(HttpReply { status, body: body.to_string().into_bytes(), truncated: reply.truncated.clone() })
    }

    fn is_live(&self) -> bool {
        false
    }
}
