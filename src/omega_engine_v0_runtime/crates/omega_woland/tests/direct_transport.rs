//! Direct OpenAI / Groq / Cerebras seat transport. AuthorityEffect: None.
use omega_woland::providers::credentials::{resolve_named_key, ApiKey};
use omega_woland::providers::direct::{build_direct_body, DirectRouter, DirectTransport};
use omega_woland::providers::request::{CandidateRequest, DecodingParams};
use omega_woland::providers::transport::HttpClient;
use omega_woland::providers::Refusal;
use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Default)]
struct Recorder {
    calls: Vec<(String, BTreeMap<String, String>, Value)>,
}

impl HttpClient for Recorder {
    fn post(
        &mut self,
        url: &str,
        headers: &BTreeMap<String, String>,
        body: &Value,
        _max_reply_bytes: usize,
    ) -> Result<Vec<u8>, Refusal> {
        self.calls.push((url.into(), headers.clone(), body.clone()));
        Ok(br#"{"choices":[]}"#.to_vec())
    }
}

fn req() -> CandidateRequest {
    CandidateRequest {
        system: "s".into(),
        user: "u".into(),
        ..CandidateRequest::default()
    }
}

fn key(value: &str) -> ApiKey {
    let environ = BTreeMap::from([("OPENAI_API_KEY".to_string(), value.to_string())]);
    resolve_named_key("OPENAI_API_KEY", None, &environ).expect("key")
}

#[test]
fn direct_body_has_no_openrouter_fields() {
    let body = build_direct_body(&req(), "gpt-4o-mini-2024-07-18", 512).expect("body");
    assert_eq!(body["max_completion_tokens"], json!(512));
    assert_eq!(body["model"], json!("gpt-4o-mini-2024-07-18"));
    for field in ["max_tokens", "usage", "provider", "grammar"] {
        assert!(body.get(field).is_none(), "{field} must be absent");
    }
    assert_eq!(body["messages"][0]["role"], "system");
    assert_eq!(body["messages"][1]["content"], "u");
}

#[test]
fn decoding_fields_pass_through() {
    let mut request = req();
    request.decoding = Some(DecodingParams {
        seed: Some(7),
        logit_bias: Some(BTreeMap::from([("42".to_string(), -100)])),
        ..DecodingParams::default()
    });
    let body = build_direct_body(&request, "m", 8).expect("body");
    assert_eq!(body["seed"], json!(7));
    assert_eq!(body["logit_bias"]["42"], json!(-100));
    assert!(body.get("provider").is_none());
}

#[test]
fn grammar_decoding_is_refused_not_dropped() {
    let mut request = req();
    request.decoding = Some(DecodingParams {
        grammar: Some("root ::= \"x\"".into()),
        ..DecodingParams::default()
    });
    let error = build_direct_body(&request, "m", 8).expect_err("grammar refused");
    assert_eq!(error.code, "PROVIDER_CONFIG_INVALID");
}

#[test]
fn empty_model_and_zero_tokens_are_refused() {
    assert_eq!(build_direct_body(&req(), " ", 8).unwrap_err().code, "PROVIDER_CONFIG_INVALID");
    assert_eq!(build_direct_body(&req(), "m", 0).unwrap_err().code, "PROVIDER_CONFIG_INVALID");
}

#[test]
fn transport_posts_to_router_url_with_two_headers_only() {
    for (router, url) in [
        (DirectRouter::OpenAi, "https://api.openai.com/v1/chat/completions"),
        (DirectRouter::Groq, "https://api.groq.com/openai/v1/chat/completions"),
        (DirectRouter::Cerebras, "https://api.cerebras.ai/v1/chat/completions"),
    ] {
        let mut transport = DirectTransport::new(router, key("k"), Recorder::default());
        let reply = transport.send_with_status("m", &req(), 64).expect("send");
        assert_eq!(reply.status, 200);
        let (sent_url, headers, body) = transport.client().calls[0].clone();
        assert_eq!(sent_url, url);
        assert_eq!(
            headers.keys().cloned().collect::<Vec<_>>(),
            ["Authorization", "Content-Type"]
        );
        assert_eq!(headers["Authorization"], "Bearer k");
        assert_eq!(body["max_completion_tokens"], json!(64));
        assert_eq!(transport.router(), router);
    }
}

#[test]
fn router_ids_and_key_names_round_trip() {
    for (id, name) in [
        ("openai", "OPENAI_API_KEY"),
        ("groq", "GROQ_API_KEY"),
        ("cerebras", "CEREBRAS_API_KEY"),
    ] {
        let router = DirectRouter::from_id(id).expect("router");
        assert_eq!(router.id(), id);
        assert_eq!(router.key_name(), name);
    }
    assert_eq!(DirectRouter::from_id("openrouter").unwrap_err().code, "ROUTER_UNKNOWN");
}

#[test]
fn named_key_missing_names_variable_not_value() {
    let environ = BTreeMap::from([("GROQ_API_KEY".to_string(), "secret-value".to_string())]);
    let error = resolve_named_key("OPENAI_API_KEY", None, &environ).err().expect("missing");
    assert_eq!(error.code, "DIRECT_KEY_MISSING");
    assert!(error.message.contains("OPENAI_API_KEY"));
    assert!(!error.message.contains("secret-value"));
}

#[test]
fn named_key_prefers_explicit_file() {
    let dir = std::env::temp_dir().join(format!("direct_key_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("dir");
    let path = dir.join(".env");
    std::fs::write(&path, "# comment\nOPENAI_API_KEY=from-file\n").expect("write");
    let environ = BTreeMap::from([("OPENAI_API_KEY".to_string(), "from-env".to_string())]);
    let key = resolve_named_key("OPENAI_API_KEY", Some(&path), &environ).expect("key");
    let mut transport = DirectTransport::new(DirectRouter::OpenAi, key, Recorder::default());
    transport.send_with_status("m", &req(), 1).expect("send");
    assert_eq!(transport.client().calls[0].1["Authorization"], "Bearer from-file");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn openrouter_key_resolution_is_unchanged() {
    let environ = BTreeMap::from([("OPENROUTER_API_KEY".to_string(), "or".to_string())]);
    assert!(ApiKey::from_sources(None, &environ).is_ok());
    let error = ApiKey::from_sources(None, &BTreeMap::new()).err().expect("missing");
    assert_eq!(error.code, "OPENROUTER_KEY_MISSING");
}

#[test]
fn reasoning_effort_is_sent_and_unknown_values_are_refused() {
    let mut request = req();
    request.decoding = Some(DecodingParams { reasoning_effort: Some("low".into()), ..DecodingParams::default() });
    assert_eq!(build_direct_body(&request, "m", 8).expect("body")["reasoning_effort"], json!("low"));
    request.decoding = Some(DecodingParams { reasoning_effort: Some("lots".into()), ..DecodingParams::default() });
    assert_eq!(build_direct_body(&request, "m", 8).unwrap_err().code, "PROVIDER_CONFIG_INVALID");
    assert!(build_direct_body(&req(), "m", 8).expect("body").get("reasoning_effort").is_none());
}

/// Live 400 on 2026-11-17: OpenAI answered "you must provide a model parameter"
/// to a body that held the model. The wire is what the provider parses, so this
/// sends through the real reqwest client to a local socket and reads the raw
/// request: exactly one Content-Type, and a body that parses with the model.
#[test]
fn verified_client_sends_one_content_type_and_a_parseable_body() {
    use omega_woland::providers::transport::VerifiedHttpClient;
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::time::Duration;

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}/v1/chat/completions", listener.local_addr().unwrap());
    let server = std::thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let mut raw = Vec::new();
        let mut buf = [0u8; 4096];
        loop {
            let n = stream.read(&mut buf).unwrap_or(0);
            if n == 0 {
                break;
            }
            raw.extend_from_slice(&buf[..n]);
            let text = String::from_utf8_lossy(&raw);
            if let Some(split) = text.find("\r\n\r\n") {
                let length: usize = text[..split]
                    .lines()
                    .find_map(|l| l.to_ascii_lowercase().strip_prefix("content-length:").map(|v| v.trim().parse().unwrap()))
                    .unwrap_or(0);
                if raw.len() >= split + 4 + length {
                    break;
                }
            }
        }
        stream.write_all(b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\n{}").unwrap();
        String::from_utf8(raw).unwrap()
    });

    let mut client = VerifiedHttpClient::new(Duration::from_secs(5)).unwrap();
    // ar_008: the verified client sends only a prepared PFP turn.
    let turn = omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn::prepare(
        "s", "u", "t1", "a1", json!({}),
        omega_symbol_game_runtime::pfp_task_turn::CHECKER_ID,
    )
    .unwrap();
    let prepared = CandidateRequest { system: turn.system, user: turn.user, ..CandidateRequest::default() };
    let body = build_direct_body(&prepared, "gpt-5-mini-2025-08-07", 64).unwrap();
    let headers = BTreeMap::from([
        ("Authorization".to_string(), "Bearer test".to_string()),
        ("Content-Type".to_string(), "application/json".to_string()),
    ]);
    let reply = client.post_with_status(&url, &headers, &body, 1024).unwrap();
    assert_eq!(reply.status, 200);

    let raw = server.join().unwrap();
    let (head, payload) = raw.split_once("\r\n\r\n").unwrap();
    let content_types: Vec<&str> = head
        .lines()
        .filter(|l| l.to_ascii_lowercase().starts_with("content-type:"))
        .collect();
    assert_eq!(content_types.len(), 1, "content-type headers on the wire: {content_types:?}");
    let sent: Value = serde_json::from_str(payload).unwrap();
    assert_eq!(sent["model"], "gpt-5-mini-2025-08-07");
}
