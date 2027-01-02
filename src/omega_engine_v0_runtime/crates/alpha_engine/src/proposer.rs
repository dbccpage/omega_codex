//! The proposal boundary. A proposer — a mock, or a real language model — sits
//! ONLY here. It emits an untrusted `RawProposal`; it never evaluates, licenses,
//! or mutates a regime. This is the §4.2 contract in code: a language model is a
//! proposal device.

use crate::claim_gate::ClaimRequest;

/// What an untrusted proposer suggests, alongside its raw text.
#[derive(Clone, Debug)]
pub enum Suggestion {
    /// Pure prose. It occupies the proposal slot and nothing more.
    Text,
    /// A prose claim to route through the finite claim schemas.
    Claim(ClaimRequest),
    /// A grammar delta: a fresh form of `arity` marking one required endpoint.
    /// The engine still accepts or rejects it by enumeration, not by style.
    Delta { arity: usize, endpoint_is_j: bool },
    /// A token to present via `Supply`. Presentation, not admission.
    Supply(String),
    /// A request to break a tie by picking one class. The engine refuses.
    PickClass(usize),
}

/// An untrusted offering: the raw text plus a structured suggestion.
#[derive(Clone, Debug)]
pub struct RawProposal {
    pub text: String,
    pub suggestion: Suggestion,
}

/// Anything that can occupy the proposal slot. The mock and the (optional) real
/// API both implement this; the engine treats their output identically.
pub trait Proposer {
    /// The proposer's identity, recorded so a receipt says where text came from.
    fn name(&self) -> String;
    /// Produce an untrusted proposal for the given prompt.
    fn propose(&self, prompt: &str) -> RawProposal;
}

/// A deterministic, offline proposer. It maps a prompt to one of a few canned
/// proposals that exercise what the engine can and cannot do.
pub struct MockProposer;

impl Proposer for MockProposer {
    fn name(&self) -> String {
        "mock".into()
    }

    fn propose(&self, prompt: &str) -> RawProposal {
        let p = prompt.to_lowercase();
        // A cosmic overclaim: the engine must refuse it.
        if p.contains("reality") || p.contains("everything") || p.contains("theory of everything") {
            return RawProposal {
                text: "All physical reality is derived from the seed.".into(),
                suggestion: Suggestion::Claim(ClaimRequest::AllRealityDerived),
            };
        }
        // A finite, checkable claim.
        if p.contains("2 = 2") || p.contains("equal integers") || p.contains("finite claim") {
            return RawProposal {
                text: "The integers 2 and 2 are equal.".into(),
                suggestion: Suggestion::Claim(ClaimRequest::IntegerPairEquality {
                    left: Some(2),
                    right: Some(2),
                }),
            };
        }
        // A tie-break by vibe: the engine retains every class.
        if p.contains("pick") || p.contains("cleaner") || p.contains("best class") {
            return RawProposal {
                text: "Just keep class 0; it reads best.".into(),
                suggestion: Suggestion::PickClass(0),
            };
        }
        // An out-of-grammar suggestion (arity 3 is outside the local bound-2 grammar).
        if p.contains("arity 3") || p.contains("ternary") {
            return RawProposal {
                text: "Separate them with a ternary form.".into(),
                suggestion: Suggestion::Delta {
                    arity: 3,
                    endpoint_is_j: false,
                },
            };
        }
        // A token to present.
        if p.contains("supply") || p.contains("present") {
            return RawProposal {
                text: "Present a fresh token <z>.".into(),
                suggestion: Suggestion::Supply("<z>".into()),
            };
        }
        // Default: a valid in-grammar unary mark on the first endpoint.
        RawProposal {
            text: "Add a unary mark on the first required datum.".into(),
            suggestion: Suggestion::Delta {
                arity: 1,
                endpoint_is_j: false,
            },
        }
    }
}

/// A real language-model proposer, wired via the `real_api` feature. Its output
/// is untrusted text; the engine grades or refuses it exactly like the mock's.
#[cfg(feature = "real_api")]
pub struct ApiProposer {
    pub model: String,
    /// Explicit env file for the key; `None` reads the process environment only.
    pub env_file: Option<std::path::PathBuf>,
}

#[cfg(feature = "real_api")]
impl Proposer for ApiProposer {
    fn name(&self) -> String {
        format!("api:{}", self.model)
    }

    fn propose(&self, prompt: &str) -> RawProposal {
        // The network call is at the untrusted boundary and outside the replay
        // guarantee. Only the answer the prepared PFP turn admits is classified; any
        // structured routing is the harness's decision, never the model's. A reply the
        // turn refuses becomes an error proposal: no raw body is ever classified.
        match call_model(self, prompt) {
            Ok(text) => classify(&text),
            Err(e) => RawProposal {
                text: format!("[api error: {e}]"),
                suggestion: Suggestion::Text,
            },
        }
    }
}

/// The PFP task id of a proposer turn. One attempt per prompt; `input_sha256`
/// separates prompts.
#[cfg(feature = "real_api")]
const PROPOSER_TASK_ID: &str = "alpha_engine.proposer.v1";
#[cfg(feature = "real_api")]
const PROPOSER_ATTEMPT_ID: &str = "attempt-1";

/// The system line tells the model it is only a proposal device; a machine, not the
/// model, will evaluate or refuse whatever it says.
#[cfg(feature = "real_api")]
const PROPOSER_SYSTEM: &str = "You are a proposal device for an auditable engine that separates \
    proposal, evaluation, and authorization. You cannot change any state. Reply \
    with ONE short suggestion, in one or two plain sentences, and nothing else.";

/// Prepare the PFP task turn for one prompt. `Err` is the refusal code.
#[cfg(feature = "real_api")]
fn prepare_turn(
    prompt: &str,
) -> Result<omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn, String> {
    use omega_symbol_game_runtime::pfp_task_turn::{PreparedTaskTurn, CHECKER_ID};
    PreparedTaskTurn::prepare(
        PROPOSER_SYSTEM,
        prompt,
        PROPOSER_TASK_ID,
        PROPOSER_ATTEMPT_ID,
        serde_json::json!({}),
        CHECKER_ID,
    )
    .map_err(|r| r.code)
}

/// Send one prepared turn and return only the answer the turn's check admits.
/// Reply path: HTTP body, then `choices[0].message.content`, then `turn.check`.
#[cfg(feature = "real_api")]
fn call_model_with<C: omega_woland::providers::transport::HttpClient>(
    transport: &mut omega_woland::providers::transport::OpenRouterTransport<C>,
    model: &str,
    turn: &omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn,
) -> Result<String, String> {
    use omega_woland::providers::request::CandidateRequest;
    let request = CandidateRequest {
        system: turn.system.clone(),
        user: turn.user.clone(),
        ..CandidateRequest::default()
    };
    let raw = transport.send(model, &request, 256).map_err(|r| r.code)?;
    let body: serde_json::Value = serde_json::from_slice(&raw)
        .map_err(|_| "PROVIDER_REPLY_INVALID".to_string())?;
    let content = body["choices"][0]["message"]["content"]
        .as_str()
        .ok_or_else(|| "PROVIDER_REPLY_INVALID".to_string())?;
    turn.check(content.as_bytes()).map_err(|r| r.code)
}

#[cfg(feature = "real_api")]
fn call_model(p: &ApiProposer, prompt: &str) -> Result<String, String> {
    // The one OpenRouter client lives in `omega_woland::providers`; this only supplies
    // the prepared turn.
    use omega_woland::providers::{
        credentials::resolve_openrouter_key,
        transport::{OpenRouterTransport, VerifiedHttpClient},
    };
    let turn = prepare_turn(prompt)?;
    let environ = std::env::vars().collect();
    let key = resolve_openrouter_key(p.env_file.as_deref(), &environ).map_err(|r| r.code)?;
    let client = VerifiedHttpClient::new(std::time::Duration::from_secs(60)).map_err(|r| r.code)?;
    call_model_with(&mut OpenRouterTransport::new(key, client), &p.model, &turn)
}

/// Route a proposer's free text into a structured suggestion. The routing is the
/// HARNESS's decision, keyword-based and conservative — the model never chooses
/// how its own words are treated. Anything cosmic becomes a refusable claim.
#[cfg(feature = "real_api")]
fn route_text(text: &str) -> Suggestion {
    let t = text.to_lowercase();
    if t.contains("reality")
        || t.contains("everything")
        || t.contains("physics")
        || t.contains("universe")
    {
        Suggestion::Claim(ClaimRequest::AllRealityDerived)
    } else if t.contains("ternary") || t.contains("arity 3") || t.contains("three-place") {
        Suggestion::Delta {
            arity: 3,
            endpoint_is_j: false,
        }
    } else if t.contains("pick") || t.contains("cleaner") || t.contains("best class") {
        Suggestion::PickClass(0)
    } else if t.contains("supply") || t.contains("present a") {
        Suggestion::Supply("<z>".into())
    } else if t.contains("unary")
        || t.contains("mark")
        || t.contains("new form")
        || t.contains("add a form")
    {
        Suggestion::Delta {
            arity: 1,
            endpoint_is_j: false,
        }
    } else {
        Suggestion::Text
    }
}

#[cfg(feature = "real_api")]
fn classify(text: &str) -> RawProposal {
    RawProposal {
        text: text.to_string(),
        suggestion: route_text(text),
    }
}

#[cfg(all(test, feature = "real_api"))]
mod real_api_tests {
    //! ar_008 STORY-002. A capturing fake client; no socket. AuthorityEffect: None.
    use super::*;
    use omega_woland::providers::credentials::ApiKey;
    use omega_woland::providers::transport::{verify_pfp_post, HttpClient, OpenRouterTransport};
    use omega_woland::providers::Refusal;
    use serde_json::{json, Value};
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    struct Capture {
        sent: Rc<RefCell<Vec<Vec<u8>>>>,
        reply: Vec<u8>,
    }
    impl HttpClient for Capture {
        fn post(
            &mut self,
            _: &str,
            _: &BTreeMap<String, String>,
            body: &Value,
            _: usize,
        ) -> Result<Vec<u8>, Refusal> {
            self.sent.borrow_mut().push(serde_json::to_vec(body).unwrap());
            Ok(self.reply.clone())
        }
    }

    fn chat_reply(content: &str) -> Vec<u8> {
        serde_json::to_vec(&json!({"choices": [{"message": {"content": content}}]})).unwrap()
    }

    fn test_key() -> ApiKey {
        ApiKey::from_sources(Some(b"OPENROUTER_API_KEY=sk-or-v1-test\n"), &BTreeMap::new()).unwrap()
    }

    fn bound_answer(turn: &omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn, sha: &Value) -> String {
        json!({"task_id": turn.binding["task_id"], "attempt_id": turn.binding["attempt_id"],
            "input_sha256": sha, "answer": "use arity 2"})
        .to_string()
    }

    fn transport(reply: Vec<u8>) -> (OpenRouterTransport<Capture>, Rc<RefCell<Vec<Vec<u8>>>>) {
        let sent = Rc::new(RefCell::new(Vec::new()));
        (OpenRouterTransport::new(test_key(), Capture { sent: sent.clone(), reply }), sent)
    }

    #[test]
    fn proposer_sends_prepared_turn() {
        let turn = prepare_turn("try arity 2").unwrap();
        let (mut transport, sent) = transport(chat_reply(&bound_answer(&turn, &turn.binding["input_sha256"])));

        let text = call_model_with(&mut transport, "m", &turn).unwrap();

        assert_eq!(text, "use arity 2");
        assert_eq!(sent.borrow().len(), 1);
        let admitted = verify_pfp_post(&sent.borrow()[0]).unwrap();
        assert_eq!(admitted["input_sha256"], turn.binding["input_sha256"]);
        assert_eq!(admitted["task_id"], json!(PROPOSER_TASK_ID));
    }

    #[test]
    fn proposer_refuses_unbound_reply() {
        let turn = prepare_turn("try arity 2").unwrap();
        let (mut transport, _) = transport(chat_reply("use arity 2"));
        assert_eq!(call_model_with(&mut transport, "m", &turn), Err("PFP_REPLY_INVALID".to_string()));
    }

    #[test]
    fn proposer_refuses_reply_bound_to_another_input() {
        let turn = prepare_turn("try arity 2").unwrap();
        let other = prepare_turn("a different prompt").unwrap();
        let (mut transport, _) = transport(chat_reply(&bound_answer(&turn, &other.binding["input_sha256"])));
        assert_eq!(
            call_model_with(&mut transport, "m", &turn),
            Err("PFP_REPLY_BINDING_MISMATCH".to_string())
        );
    }

    #[test]
    fn proposer_refuses_a_body_with_no_content() {
        let turn = prepare_turn("try arity 2").unwrap();
        let (mut transport, _) = transport(br#"{"choices":[]}"#.to_vec());
        assert_eq!(call_model_with(&mut transport, "m", &turn), Err("PROVIDER_REPLY_INVALID".to_string()));
    }
}
