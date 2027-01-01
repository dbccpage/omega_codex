//! Shared test rig: a provider spy that counts dispatches and a host-key spy
//! that counts reads, plugged into the real `App` through `Deps`.
#![allow(dead_code)]

use omega_symbol_game::policy::{ManualClock, PolicyConfig, DAY_SECS};
use omega_symbol_game::server::{App, Config, Deps, Headers};
use omega_woland::providers::credentials::{AnthropicApiKey, ApiKey};
use omega_woland::providers::transport::{HttpClient, HttpReply};
use omega_woland::providers::Refusal;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

pub const TOKEN: &str = "test-engine-token-0123456789abcdef";
pub const USER_KEY: &str = "sk-or-v1-USERKEY-SECRET-0001";
pub const HOST_KEY: &str = "sk-or-v1-HOSTKEY-SECRET-0002";
/// A planted Anthropic key. It must reach the provider's header and nowhere else.
pub const WORK_KEY: &str = "sk-ant-api03-PLANTEDWORKKEY-0003-abcdefghij";
/// 2026-11-06T12:00:00Z: inside the price catalog's window.
pub const WORK_NOW: u64 = 1_793_966_400;

/// An Anthropic Messages reply with plain usage (priceable exactly).
pub fn anthropic_reply(text: &str, input: u64, output: u64) -> Mode {
    Mode::Reply(
        200,
        json!({"id": "msg_01", "type": "message", "role": "assistant",
               "model": "claude-sonnet-5-5", "stop_reason": "end_turn",
               "content": [{"type": "text", "text": text}],
               "usage": {"input_tokens": input, "output_tokens": output}}),
    )
}

#[derive(Clone)]
pub enum Mode {
    /// The provider answers with this status and body.
    Reply(u16, Value),
    /// The send itself fails (the transport cannot say whether it left).
    SendFails,
    /// The status line arrives and the body read fails.
    ReadFails,
}

pub fn good_reply(content: &str) -> Mode {
    Mode::Reply(
        200,
        json!({"model": "x/y:free", "choices": [{"message": {"content": content}}],
               "usage": {"prompt_tokens": 12, "completion_tokens": 7, "total_tokens": 19}}),
    )
}

#[derive(Clone)]
pub struct Spy {
    pub sends: Arc<AtomicUsize>,
    pub host_key_reads: Arc<AtomicUsize>,
    pub mode: Arc<Mutex<Mode>>,
    pub delay_ms: Arc<AtomicUsize>,
    pub seen_bodies: Arc<Mutex<Vec<String>>>,
    /// How the Anthropic endpoint answers; OpenRouter uses `mode`.
    pub anthropic_mode: Arc<Mutex<Mode>>,
    pub anthropic_sends: Arc<AtomicUsize>,
    pub anthropic_key_reads: Arc<AtomicUsize>,
    /// (url, headers) of every request, so a test can see where a key went.
    pub seen_requests: Arc<Mutex<Vec<(String, BTreeMap<String, String>)>>>,
}

impl Spy {
    pub fn new(mode: Mode) -> Self {
        Self {
            sends: Arc::new(AtomicUsize::new(0)),
            host_key_reads: Arc::new(AtomicUsize::new(0)),
            mode: Arc::new(Mutex::new(mode)),
            delay_ms: Arc::new(AtomicUsize::new(0)),
            seen_bodies: Arc::new(Mutex::new(Vec::new())),
            anthropic_mode: Arc::new(Mutex::new(anthropic_reply("hello", 1200, 300))),
            anthropic_sends: Arc::new(AtomicUsize::new(0)),
            anthropic_key_reads: Arc::new(AtomicUsize::new(0)),
            seen_requests: Arc::new(Mutex::new(Vec::new())),
        }
    }
    pub fn anthropic_sends(&self) -> usize {
        self.anthropic_sends.load(Ordering::SeqCst)
    }
    pub fn anthropic_key_reads(&self) -> usize {
        self.anthropic_key_reads.load(Ordering::SeqCst)
    }
    pub fn set_anthropic(&self, m: Mode) {
        *self.anthropic_mode.lock().unwrap() = m;
    }
    pub fn sends(&self) -> usize {
        self.sends.load(Ordering::SeqCst)
    }
    pub fn host_reads(&self) -> usize {
        self.host_key_reads.load(Ordering::SeqCst)
    }
    pub fn set_mode(&self, m: Mode) {
        *self.mode.lock().unwrap() = m;
    }
}

struct SpyClient(Spy);

impl HttpClient for SpyClient {
    fn post(
        &mut self,
        url: &str,
        headers: &BTreeMap<String, String>,
        body: &Value,
        limit: usize,
    ) -> Result<Vec<u8>, Refusal> {
        self.post_with_status(url, headers, body, limit)
            .map(|r| r.body)
    }
    fn post_with_status(
        &mut self,
        url: &str,
        headers: &BTreeMap<String, String>,
        body: &Value,
        _: usize,
    ) -> Result<HttpReply, Refusal> {
        let spy = &self.0;
        spy.sends.fetch_add(1, Ordering::SeqCst);
        spy.seen_bodies.lock().unwrap().push(body.to_string());
        spy.seen_requests
            .lock()
            .unwrap()
            .push((url.to_owned(), headers.clone()));
        let ms = spy.delay_ms.load(Ordering::SeqCst);
        if ms > 0 {
            std::thread::sleep(std::time::Duration::from_millis(ms as u64));
        }
        let mode = if url.contains("api.anthropic.com") {
            spy.anthropic_sends.fetch_add(1, Ordering::SeqCst);
            spy.anthropic_mode.lock().unwrap().clone()
        } else {
            spy.mode.lock().unwrap().clone()
        };
        match mode {
            Mode::Reply(status, v) => Ok(HttpReply {
                status,
                body: v.to_string().into_bytes(),
                truncated: None,
            }),
            Mode::SendFails => Err(Refusal::new("TRANSPORT_ERROR", "HTTP request failed")),
            Mode::ReadFails => Ok(HttpReply {
                status: 200,
                body: Vec::new(),
                truncated: Some("TRANSPORT_ERROR".into()),
            }),
        }
    }
}

pub struct Rig {
    pub app: Arc<App>,
    pub spy: Spy,
    pub clock: Arc<ManualClock>,
}

pub fn rig_with(policy: PolicyConfig, spy: Spy, host_key: bool) -> Rig {
    rig_full(policy, spy, host_key, false, 20 * DAY_SECS + 100)
}

/// The full rig: `anthropic_key` says whether the host holds an Anthropic key
/// (the planted [`WORK_KEY`]); `now` sets the clock.
pub fn rig_full(
    policy: PolicyConfig,
    spy: Spy,
    host_key: bool,
    anthropic_key: bool,
    now: u64,
) -> Rig {
    let clock = ManualClock::new(now);
    let (client_spy, key_spy, work_spy) = (spy.clone(), spy.clone(), spy.clone());
    let deps = Deps {
        clock: clock.clone(),
        client: Arc::new(move || {
            Ok(Box::new(SpyClient(client_spy.clone())) as Box<dyn HttpClient + Send>)
        }),
        anthropic_key: Arc::new(move || {
            work_spy.anthropic_key_reads.fetch_add(1, Ordering::SeqCst);
            anthropic_key.then(|| {
                AnthropicApiKey::from_environ(&BTreeMap::from([(
                    "ANTHROPIC_API_KEY".to_owned(),
                    WORK_KEY.to_owned(),
                )]))
                .unwrap()
            })
        }),
        host_key: Arc::new(move || {
            key_spy.host_key_reads.fetch_add(1, Ordering::SeqCst);
            host_key.then(|| {
                ApiKey::from_sources(
                    None,
                    &BTreeMap::from([("OPENROUTER_API_KEY".to_owned(), HOST_KEY.to_owned())]),
                )
                .unwrap()
            })
        }),
    };
    let cfg = Config::new(TOKEN, "openrouter/free", policy).unwrap();
    Rig {
        app: Arc::new(App::new(cfg, deps)),
        spy,
        clock,
    }
}

pub fn rig(policy: PolicyConfig) -> Rig {
    rig_with(policy, Spy::new(good_reply("hello")), true)
}

/// A policy with the work lane on for `users` (raw sign-in ids), a daily cap in
/// cents and the default model.
pub fn work(users: &[&str], cents: u64) -> PolicyConfig {
    PolicyConfig {
        work_on: true,
        work_users: omega_symbol_game::policy::work_user_set(&users.join(",")),
        work_cents_per_day: cents,
        ..PolicyConfig::default()
    }
}

/// The work-lane rig at [`WORK_NOW`] with the host Anthropic key present.
pub fn work_rig(policy: PolicyConfig) -> Rig {
    rig_full(policy, Spy::new(good_reply("hello")), false, true, WORK_NOW)
}

pub fn sponsor(per_user: u64, global: u64) -> PolicyConfig {
    PolicyConfig {
        sponsor_on: true,
        sponsor_per_user_day: per_user,
        sponsor_global_day: global,
        ..PolicyConfig::default()
    }
}

pub fn headers(user: Option<&str>, key: Option<&str>) -> Headers {
    Headers {
        authorization: Some(format!("Bearer {TOKEN}")),
        user_key: key.map(str::to_owned),
        user: user.map(str::to_owned),
        request_key: None,
    }
}

impl Rig {
    pub fn post(&self, path: &str, h: &Headers, body: &Value) -> (u16, Value) {
        self.app.route("POST", path, h, body.to_string().as_bytes())
    }
}

/// Every string in a JSON value, for scanning bodies for secrets.
pub fn contains_secret(v: &Value, secrets: &[&str]) -> bool {
    let text = v.to_string();
    secrets.iter().any(|s| text.contains(s))
}
