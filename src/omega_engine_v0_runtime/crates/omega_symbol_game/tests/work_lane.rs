//! The two funded lanes, through the real `App`. The mining lane: sponsored
//! calls dispatch free OpenRouter models only. The work lane: `provider:
//! "anthropic"` is served for allowlisted users, with the host's Anthropic key,
//! under a hard daily spend cap. Every provider is a spy that counts requests;
//! nothing here reaches a network, and the keys are planted fakes.

mod common;
use common::*;
use omega_symbol_game::policy::{
    Begin, Clock, Funding, PolicyConfig, Reservation, UserId, DAY_SECS,
};
use omega_symbol_game::server::{App, Guarded};
use omega_symbol_game_runtime::pfp_task_turn::PreparedTaskTurn;
use serde_json::{json, Value};

const SUPPLIER: &str = "Recommend the best supplier for 100 laptops. A costs $900 each and can deliver in 20 days. B costs $970 each and can deliver in 10 days. The budget is $100,000 and we need them in 14 days. Keep the answer short and don't make up missing details.";
const PREPARE: &str = "/v1/workbench/prepare";
const CALL: &str = "/v1/workbench/call";
const CHECK: &str = "/v1/workbench/check";
const PACKAGE: &str = "/v1/workbench/package";
const CANCEL: &str = "/v1/workbench/cancel";

fn prepare(r: &Rig, h: &omega_symbol_game::server::Headers, mode: &str) -> Value {
    let (s, v) = r.post(PREPARE, h, &json!({"seed": SUPPLIER, "mode": mode}));
    assert_eq!(s, 200, "{v}");
    v
}

fn run_id(v: &Value) -> String {
    v["run_id"].as_str().unwrap().to_owned()
}

fn code(v: &Value) -> &str {
    v["refusal"]["code"].as_str().unwrap_or_default()
}

fn call_work(r: &Rig, h: &omega_symbol_game::server::Headers, id: &str, key: &str) -> (u16, Value) {
    r.post(
        CALL,
        h,
        &json!({"run_id": id, "idempotency_key": key, "provider": "anthropic"}),
    )
}

fn uid(raw: &str) -> UserId {
    UserId::parse(Some(raw)).unwrap()
}

/// The worst case the engine reserves for this run's prompt on the default model.
fn reservation_for(r: &Rig, prepared: &Value) -> u64 {
    let w = &prepared["wire"];
    r.app
        .work_quote(
            w["system"].as_str().unwrap(),
            w["user"].as_str().unwrap(),
            "claude-sonnet-5-5",
        )
        .unwrap()
}

/// Smallest whole-cent cap that fits one reservation, and the cap one cent below it.
fn cap_cents_for(reserve: u64) -> u64 {
    reserve.div_ceil(10_000)
}

/// Plain base64 decoder, so the tests need no new dependency.
fn b64(text: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let (mut acc, mut bits) = (0u32, 0u32);
    for c in text.bytes().filter(|c| *c != b'=') {
        let v = match c {
            b'A'..=b'Z' => c - b'A',
            b'a'..=b'z' => c - b'a' + 26,
            b'0'..=b'9' => c - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => panic!("not base64"),
        } as u32;
        acc = (acc << 6) | v;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((acc >> bits) as u8);
            acc &= (1 << bits) - 1;
        }
    }
    out
}

fn zip_files(package: &Value) -> Vec<(String, Vec<u8>)> {
    omega_prompt_workbench::zip::read(&b64(package["zip_base64"].as_str().unwrap())).unwrap()
}

// ------------------------------------------------------- mining lane (1)

fn turn() -> PreparedTaskTurn {
    PreparedTaskTurn {
        system: "system text".to_owned(),
        user: "{\"input\":{\"prompt\":\"hello\"}}".to_owned(),
        binding: json!({}),
    }
}

#[test]
fn sponsorship_refuses_every_non_free_model_before_any_dispatch() {
    let r = rig(sponsor(5, 5));
    let user = uid("alice");
    for paid in [
        "openai/gpt-5",
        "anthropic/claude-sonnet-5-5",
        "x/y",
        ":free",
        "openrouter/free-plus",
        "claude-sonnet-5-5",
    ] {
        let out = r
            .app
            .guarded_openrouter(&user, None, None, &turn(), paid, |_| Value::Null);
        match out {
            Guarded::Denied(d) => assert_eq!(d.code, "SPONSOR_FREE_ONLY", "{paid}"),
            _ => panic!("{paid} was not refused"),
        }
    }
    // Refused before the host key was read, before a count was taken and before any send.
    assert_eq!((r.spy.sends(), r.spy.host_reads()), (0, 0));
    assert_eq!(r.app.ledger.usage(&user, Funding::Sponsor), (0, 0));
    assert_eq!(r.app.ledger.global_calls(Funding::Sponsor), 0);
}

#[test]
fn sponsorship_dispatches_openrouter_free_and_colon_free_ids() {
    for free in ["openrouter/free", "meta-llama/llama-3.3-70b-instruct:free"] {
        let r = rig(sponsor(5, 5));
        let out = r
            .app
            .guarded_openrouter(&uid("alice"), None, None, &turn(), free, |_| Value::Null);
        match out {
            Guarded::Done(o) => {
                assert_eq!(o.funding_lane, Some("sponsor_free"));
                assert_eq!(o.provider, Some("openrouter"));
            }
            _ => panic!("{free} was not dispatched"),
        }
        assert_eq!((r.spy.sends(), r.spy.host_reads()), (1, 1));
    }
}

#[test]
fn the_sponsored_host_key_never_funds_anthropic() {
    // Sponsor mode with the host's OpenRouter key present and no work lane:
    // an anthropic call is refused as the work lane, and nothing is sent.
    let r = rig_full(
        sponsor(5, 5),
        Spy::new(good_reply("hello")),
        true,
        true,
        WORK_NOW,
    );
    let h = headers(Some("alice"), None);
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!((s, code(&v)), (403, "WORK_MODE_OFF"), "{v}");
    assert_eq!(
        (
            r.spy.sends(),
            r.spy.host_reads(),
            r.spy.anthropic_key_reads()
        ),
        (0, 0, 0)
    );
}

#[test]
fn code_defaults_fund_nothing() {
    let none = PolicyConfig::from_lookup(|_| None);
    assert!(!none.sponsor_on && none.sponsor_per_user_day == 0 && none.sponsor_global_day == 0);
    assert!(!none.work_on && none.work_users.is_empty() && none.work_cents_per_day == 0);
    assert_eq!(none.work_model, "claude-sonnet-5-5");
    assert_eq!(none, PolicyConfig::default());
}

#[test]
fn render_yaml_turns_the_mining_lane_on_and_leaves_the_work_lane_off() {
    let yaml = include_str!(
        "../../../../omega_engine_pfp/tests/fixtures/deployment/symbol_game.render.yaml"
    );
    let value_of = |key: &str| -> String {
        let at = yaml
            .find(&format!("- key: {key}\n"))
            .unwrap_or_else(|| panic!("{key} missing"));
        let rest = &yaml[at..];
        let end = rest[1..].find("- key:").map_or(rest.len(), |i| i + 1);
        rest[..end].to_owned()
    };
    for (k, v) in [
        ("PFP_SPONSOR_MODE", "\"on\""),
        ("PFP_SPONSOR_CALLS_PER_USER_DAY", "\"20\""),
        ("PFP_SPONSOR_CALLS_GLOBAL_DAY", "\"500\""),
        ("PFP_WORK_MODE", "\"off\""),
        ("PFP_WORK_CENTS_PER_DAY", "\"0\""),
        ("PFP_WORK_USERS", "\"\""),
    ] {
        assert!(
            value_of(k).contains(&format!("value: {v}")),
            "{k}: {}",
            value_of(k)
        );
    }
    let key = value_of("ANTHROPIC_API_KEY");
    assert!(
        key.contains("sync: false") && !key.contains("value:"),
        "{key}"
    );
}

// ----------------------------------------------------- work lane gates (2)

#[test]
fn work_mode_off_refuses_and_reads_no_key() {
    let r = rig_full(
        PolicyConfig::default(),
        Spy::new(good_reply("hello")),
        false,
        true,
        WORK_NOW,
    );
    let h = headers(Some("alice"), Some(USER_KEY));
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!((s, code(&v)), (403, "WORK_MODE_OFF"), "{v}");
    assert_eq!((r.spy.sends(), r.spy.anthropic_key_reads()), (0, 0));
    assert_eq!(r.app.ledger.work_spent_microusd(), 0);
}

#[test]
fn only_allowlisted_users_are_served_and_empty_means_nobody() {
    for policy in [work(&["bob_123"], 100), work(&[], 100)] {
        let r = work_rig(policy);
        let h = headers(Some("alice"), None);
        let p = prepare(&r, &h, "live");
        let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
        assert_eq!((s, code(&v)), (403, "WORK_USER_NOT_ALLOWED"), "{v}");
        assert_eq!((r.spy.sends(), r.spy.anthropic_sends()), (0, 0));
        // The key is not read for a user the allowlist refuses.
        assert_eq!(r.spy.anthropic_key_reads(), 0);
        assert_eq!(r.app.ledger.work_spent_microusd(), 0);
    }
    // And the listed user is served.
    let r = work_rig(work(&["alice", "bob_123"], 100));
    let h = headers(Some("alice"), None);
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!(s, 200, "{v}");
    assert_eq!(r.spy.anthropic_sends(), 1);
}

#[test]
fn an_allowlist_entry_that_is_a_prefix_or_a_case_variant_does_not_match() {
    let r = work_rig(work(&["alice_long", "Bob"], 100));
    for who in ["alice", "bob", "alice_long2"] {
        let h = headers(Some(who), None);
        let p = prepare(&r, &h, "live");
        let (_, v) = call_work(&r, &h, &run_id(&p), "k1");
        assert_eq!(code(&v), "WORK_USER_NOT_ALLOWED", "{who}");
    }
    assert_eq!(r.spy.anthropic_sends(), 0);
}

#[test]
fn a_missing_host_key_refuses_before_any_reservation_or_send() {
    let r = rig_full(
        work(&["alice"], 100),
        Spy::new(good_reply("hello")),
        false,
        false,
        WORK_NOW,
    );
    let h = headers(Some("alice"), None);
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!((s, code(&v)), (503, "WORK_KEY_MISSING"), "{v}");
    assert_eq!(r.spy.sends(), 0);
    assert_eq!(r.app.ledger.work_spent_microusd(), 0);
    assert_eq!(r.app.ledger.usage(&uid("alice"), Funding::Work), (0, 0));
}

#[test]
fn a_model_missing_from_the_price_catalog_is_refused() {
    let mut policy = work(&["alice"], 100);
    policy.work_model = "claude-unlisted-9".to_owned();
    let r = work_rig(policy);
    let h = headers(Some("alice"), None);
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!((s, code(&v)), (422, "WORK_MODEL_UNPRICED"), "{v}");
    assert_eq!(r.spy.sends(), 0);
    assert_eq!(r.app.ledger.work_spent_microusd(), 0);
}

#[test]
fn the_catalog_is_checked_against_the_clock_and_a_stale_price_is_refused() {
    // Before the observation was effective, and after the engine's review date.
    for now in [1_700_000_000u64, 1_900_000_000u64] {
        let r = rig_full(
            work(&["alice"], 100),
            Spy::new(good_reply("hello")),
            false,
            true,
            now,
        );
        let h = headers(Some("alice"), None);
        let p = prepare(&r, &h, "live");
        let (_, v) = call_work(&r, &h, &run_id(&p), "k1");
        assert_eq!(code(&v), "WORK_MODEL_UNPRICED", "{now}: {v}");
        assert_eq!(r.spy.sends(), 0);
    }
}

#[test]
fn an_unknown_provider_value_is_refused() {
    let r = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let p = prepare(&r, &h, "live");
    let (s, v) = r.post(
        CALL,
        &h,
        &json!({"run_id": run_id(&p), "idempotency_key": "k1", "provider": "openai"}),
    );
    assert_eq!((s, code(&v)), (400, "REQUEST_INVALID"), "{v}");
    assert_eq!(r.spy.sends(), 0);
}

// ------------------------------------------------ spend accounting (2)

#[test]
fn the_worst_case_is_reserved_before_dispatch_and_a_call_over_the_cap_is_never_sent() {
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    // The reply below would cost far less than the cap, but the worst case is
    // what is compared with it: one cent under the worst case refuses.
    let cap = cap_cents_for(reserve);
    assert!(reserve > 20_000 && cap >= 3, "reserve {reserve}");
    let r = work_rig(work(&["alice"], cap - 1));
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!((s, code(&v)), (429, "WORK_DAILY_CAP"), "{v}");
    assert_eq!(r.spy.sends(), 0);
    assert_eq!(r.app.ledger.work_spent_microusd(), 0);
    // A cap of zero (the default) refuses every call.
    let r0 = work_rig(work(&["alice"], 0));
    let p0 = prepare(&r0, &h, "live");
    assert_eq!(
        code(&call_work(&r0, &h, &run_id(&p0), "k1").1),
        "WORK_DAILY_CAP"
    );
    assert_eq!(r0.spy.sends(), 0);
}

#[test]
fn a_reply_settles_the_reservation_down_to_the_reported_usage() {
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    // Room for one worst case plus the settled cost of a first call, and not for two worst cases.
    let cap = cap_cents_for(reserve + 5_400);
    assert!(cap * 10_000 < 2 * reserve, "cap {cap} reserve {reserve}");
    let r = work_rig(work(&["alice"], cap));
    r.spy.set_anthropic(anthropic_reply("hello", 1200, 300));
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!(s, 200, "{v}");
    // 1200 input tokens at 2 USD per million, 300 output tokens at 10 USD per million:
    // 2400 + 3000 micro-USD, all integers.
    assert_eq!(r.app.ledger.work_spent_microusd(), 5_400);
    assert_eq!(v["receipt"]["funding"]["reserved_microusd"], reserve);
    assert_eq!(v["receipt"]["funding"]["settled_microusd"], 5_400);
    assert!(5_400 < reserve);
    // The room freed by settling lets a second run through under the same cap.
    let p2 = prepare(&r, &h, "live");
    let (s2, v2) = call_work(&r, &h, &run_id(&p2), "k2");
    assert_eq!(s2, 200, "{v2}");
    assert_eq!(r.app.ledger.work_spent_microusd(), 10_800);
}

#[test]
fn without_settling_down_the_same_cap_would_have_refused_the_second_run() {
    // Usage that cannot be priced exactly (cache tokens) keeps the whole
    // reservation, so a cap that fits exactly one worst case admits one call.
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    let cap = cap_cents_for(reserve);
    assert!(cap * 10_000 < 2 * reserve, "cap {cap} reserve {reserve}");
    let r = work_rig(work(&["alice"], cap));
    r.spy.set_anthropic(Mode::Reply(
        200,
        json!({"id": "msg_01", "type": "message", "role": "assistant", "model": "claude-sonnet-5-5",
               "stop_reason": "end_turn", "content": [{"type": "text", "text": "hello"}],
               "usage": {"input_tokens": 10, "output_tokens": 5, "cache_read_input_tokens": 4}}),
    ));
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!(s, 200, "{v}");
    assert_eq!(r.app.ledger.work_spent_microusd(), reserve);
    assert_eq!(v["receipt"]["funding"]["settled_microusd"], reserve);
    let p2 = prepare(&r, &h, "live");
    let (s2, v2) = call_work(&r, &h, &run_id(&p2), "k2");
    assert_eq!((s2, code(&v2)), (429, "WORK_DAILY_CAP"), "{v2}");
    assert_eq!(r.spy.anthropic_sends(), 1);
}

#[test]
fn an_unknown_outcome_keeps_the_full_reservation_and_is_never_retried() {
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    let r = work_rig(work(&["alice"], 100));
    r.spy.set_anthropic(Mode::SendFails);
    let p = prepare(&r, &h, "live");
    let id = run_id(&p);
    let (s, v) = call_work(&r, &h, &id, "k1");
    assert_eq!(s, 200, "{v}");
    assert_eq!(v["status"], "OUTCOME_UNKNOWN");
    assert_eq!(v["terminal"], "InfrastructureFailure");
    assert_eq!(v["detail_code"], "PFP_OUTCOME_UNKNOWN");
    assert_eq!(r.app.ledger.work_spent_microusd(), reserve);
    assert_eq!(v["receipt"]["funding"]["lane"], "work_anthropic");
    assert_eq!(v["receipt"]["funding"]["settled_microusd"], reserve);
    assert_eq!(v["receipt"]["usage"]["outcome_unknown_calls"], 1);
    // Same key replays the stored result; a different key is the run's one call, already used.
    let (_, again) = call_work(&r, &h, &id, "k1");
    assert_eq!(again["replayed"], true);
    let (_, other) = call_work(&r, &h, &id, "k2");
    assert_eq!(code(&other), "RUN_ALREADY_CALLED");
    assert_eq!(r.spy.anthropic_sends(), 1);
    assert_eq!(r.app.ledger.work_spent_microusd(), reserve);
}

#[test]
fn a_provider_error_reply_keeps_the_reservation_because_nothing_priced_it() {
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    let r = work_rig(work(&["alice"], 100));
    r.spy.set_anthropic(Mode::Reply(
        529,
        json!({"type": "error", "error": {"type": "overloaded_error", "message": "busy"}}),
    ));
    let p = prepare(&r, &h, "live");
    let (s, v) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!(s, 200, "{v}");
    assert_eq!(v["outcome"]["status"], "HTTP_ERROR");
    assert_eq!(r.app.ledger.work_spent_microusd(), reserve);
}

#[test]
fn a_call_that_never_left_gives_its_reservation_back() {
    // The price goes stale between the quote and the send: nothing is sent.
    let probe = work_rig(work(&["alice"], 100));
    let user = uid("alice");
    let b = probe
        .app
        .ledger
        .begin_spend(&user, Funding::Work, None, 30_000);
    let Begin::Reserved(resv) = b else {
        panic!("not reserved")
    };
    assert_eq!(probe.app.ledger.work_spent_microusd(), 30_000);
    resv.settle_spend(omega_symbol_game::model::Dispatched::NotSent, None, None);
    assert_eq!(probe.app.ledger.work_spent_microusd(), 0);
}

#[test]
fn the_spend_count_rolls_over_at_midnight_utc() {
    let probe = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), None);
    let reserve = reservation_for(&probe, &prepare(&probe, &h, "live"));
    let r = work_rig(work(&["alice"], cap_cents_for(reserve)));
    r.spy.set_anthropic(Mode::SendFails);
    let p = prepare(&r, &h, "live");
    assert_eq!(call_work(&r, &h, &run_id(&p), "k1").0, 200);
    let p2 = prepare(&r, &h, "live");
    assert_eq!(
        code(&call_work(&r, &h, &run_id(&p2), "k2").1),
        "WORK_DAILY_CAP"
    );
    r.clock.advance(DAY_SECS);
    let p3 = prepare(&r, &h, "live");
    assert_eq!(call_work(&r, &h, &run_id(&p3), "k3").0, 200);
    assert_eq!(r.app.ledger.work_spent_microusd(), reserve);
}

#[test]
fn a_dropped_work_reservation_stays_charged() {
    let r = work_rig(work(&["alice"], 100));
    let user = uid("alice");
    let resv: Reservation = match r.app.ledger.begin_spend(&user, Funding::Work, None, 12_345) {
        Begin::Reserved(x) => x,
        _ => panic!("not reserved"),
    };
    drop(resv);
    assert_eq!(r.app.ledger.work_spent_microusd(), 12_345);
}

#[test]
fn racing_work_calls_cannot_pass_the_cap() {
    let r = work_rig(work(&["alice", "bob"], 1));
    let a = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..8)
            .map(|i| {
                let app: &App = &r.app;
                sc.spawn(move || {
                    let user = uid(if i % 2 == 0 { "alice" } else { "bob" });
                    match app.ledger.begin_spend(&user, Funding::Work, None, 4_000) {
                        Begin::Reserved(x) => {
                            std::mem::forget(x);
                            true
                        }
                        _ => false,
                    }
                })
            })
            .collect();
        hs.into_iter()
            .filter_map(|h| h.join().ok())
            .filter(|ok| *ok)
            .count()
    });
    // 1 cent = 10 000 micro-USD: two 4 000 reservations fit, a third does not;
    // each user also holds at most one call in flight.
    assert!(a <= 2, "{a}");
}

// --------------------------------------------- request shape and keys

#[test]
fn the_anthropic_request_has_the_catalog_model_a_token_bound_and_no_tools() {
    let r = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), Some(USER_KEY));
    let p = prepare(&r, &h, "live");
    let (s, _) = call_work(&r, &h, &run_id(&p), "k1");
    assert_eq!(s, 200);
    let bodies = r.spy.seen_bodies.lock().unwrap();
    let body: Value = serde_json::from_str(bodies.last().unwrap()).unwrap();
    assert_eq!(body["model"], "claude-sonnet-5-5");
    assert_eq!(body["max_tokens"], 2048);
    assert!(body.get("tools").is_none());
    let reqs = r.spy.seen_requests.lock().unwrap();
    let (url, headers) = reqs.last().unwrap();
    assert_eq!(url, "https://api.anthropic.com/v1/messages");
    // The host's key is the one sent; the caller's OpenRouter key is not.
    assert_eq!(headers.get("x-api-key").map(String::as_str), Some(WORK_KEY));
    assert!(headers.values().all(|v| !v.contains(USER_KEY)));
    assert_eq!(r.spy.sends(), 1);
}

#[test]
fn the_planted_anthropic_key_appears_nowhere_a_user_or_a_file_can_see() {
    let r = work_rig(work(&["alice"], 100));
    let h = headers(Some("alice"), Some(USER_KEY));
    // The provider tries to echo the key in its reply text and in its error body.
    let echo = format!("the key is {WORK_KEY} and also x-api-key: {WORK_KEY}");
    r.spy.set_anthropic(anthropic_reply(&echo, 1200, 300));
    let mut seen: Vec<Value> = Vec::new();
    let p = prepare(&r, &h, "live");
    seen.push(p.clone());
    let id = run_id(&p);
    let (_, c) = call_work(&r, &h, &id, "k1");
    seen.push(c.clone());
    let raw = c["outcome"]["raw_reply"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    assert!(
        raw.contains("[redacted]"),
        "the echo should be scrubbed: {raw}"
    );
    let (_, ck) = r.post(CHECK, &h, &json!({"run_id": id, "raw_reply": raw}));
    seen.push(ck);
    let (_, pk) = r.post(PACKAGE, &h, &json!({"run_id": id}));
    let files = zip_files(&pk);
    seen.push(pk);
    let (_, cn) = r.post(CANCEL, &h, &json!({"run_id": id}));
    seen.push(cn);
    // An error body that carries the key, on a second run.
    r.spy.set_anthropic(Mode::Reply(
        401,
        json!({"type": "error", "error": {"type": "authentication_error", "message": format!("invalid x-api-key {WORK_KEY}")}}),
    ));
    let p2 = prepare(&r, &h, "live");
    let (_, c2) = call_work(&r, &h, &run_id(&p2), "k2");
    seen.push(p2);
    seen.push(c2);
    // A refusal body.
    let (_, rf) = call_work(&r, &h, &id, "k3");
    seen.push(rf);
    for v in &seen {
        assert!(
            !contains_secret(v, &[WORK_KEY, USER_KEY, HOST_KEY, TOKEN]),
            "{v}"
        );
    }
    for (name, bytes) in &files {
        let text = String::from_utf8_lossy(bytes);
        assert!(
            !text.contains(WORK_KEY) && !text.contains("sk-ant-"),
            "{name}"
        );
    }
    // Not vacuous: the key did reach the provider, in its header only.
    let reqs = r.spy.seen_requests.lock().unwrap();
    assert!(reqs
        .iter()
        .any(|(_, h)| h.get("x-api-key").map(String::as_str) == Some(WORK_KEY)));
    assert!(r
        .spy
        .seen_bodies
        .lock()
        .unwrap()
        .iter()
        .all(|b| !b.contains(WORK_KEY)));
    assert!(reqs.iter().all(|(url, _)| !url.contains(WORK_KEY)));
}

// ------------------------------------------- lane in the receipt (3)

#[test]
fn the_receipt_and_run_record_the_lane_provider_and_model_that_served_the_call() {
    // An offline run: nothing sent.
    let r = rig_full(
        PolicyConfig {
            work_on: true,
            ..sponsor(5, 5)
        },
        Spy::new(good_reply("hello")),
        true,
        true,
        WORK_NOW,
    );
    let off = headers(Some("alice"), None);
    let p = prepare(&r, &off, "offline");
    assert_eq!(p["receipt"]["funding"]["lane"], "offline");
    assert_eq!(p["receipt"]["funding"]["provider"], Value::Null);
    let (_, pk) = r.post(PACKAGE, &off, &json!({"run_id": run_id(&p)}));
    let receipt = zip_files(&pk)
        .into_iter()
        .find(|(n, _)| n == "receipt.json")
        .map(|(_, b)| serde_json::from_slice::<Value>(&b).unwrap())
        .unwrap();
    assert_eq!(receipt["funding"]["lane"], "offline");

    // BYOK.
    let byok = headers(Some("bob"), Some(USER_KEY));
    let p = prepare(&r, &byok, "live");
    let (_, v) = r.post(
        CALL,
        &byok,
        &json!({"run_id": run_id(&p), "idempotency_key": "b1"}),
    );
    assert_eq!(v["receipt"]["funding"]["lane"], "byok");
    assert_eq!(v["receipt"]["funding"]["provider"], "openrouter");
    assert_eq!(v["receipt"]["funding"]["served_by"], "x/y:free");
    assert_eq!(
        v["receipt"]["funding"]["requested_model"],
        "openrouter/free"
    );

    // Sponsor.
    let spons = headers(Some("carol"), None);
    let p = prepare(&r, &spons, "live");
    let (_, v) = r.post(
        CALL,
        &spons,
        &json!({"run_id": run_id(&p), "idempotency_key": "s1"}),
    );
    assert_eq!(v["receipt"]["funding"]["lane"], "sponsor_free");
    assert_eq!(v["receipt"]["funding"]["provider"], "openrouter");
    assert_eq!(v["receipt"]["funding"]["served_by"], "x/y:free");

    // Work, and the same record in the package's receipt.json and the check reply.
    let r2 = work_rig(work(&["dave"], 100));
    let w = headers(Some("dave"), None);
    let p = prepare(&r2, &w, "live");
    let id = run_id(&p);
    let (_, v) = call_work(&r2, &w, &id, "w1");
    let f = &v["receipt"]["funding"];
    assert_eq!(f["lane"], "work_anthropic");
    assert_eq!(f["provider"], "anthropic");
    assert_eq!(f["requested_model"], "claude-sonnet-5-5");
    assert_eq!(f["served_by"], "claude-sonnet-5-5");
    let (_, ck) = r2.post(
        CHECK,
        &w,
        &json!({"run_id": id, "raw_reply": v["outcome"]["raw_reply"]}),
    );
    assert_eq!(ck["receipt"]["funding"]["lane"], "work_anthropic");
    let (_, pk) = r2.post(PACKAGE, &w, &json!({"run_id": id}));
    let receipt = zip_files(&pk)
        .into_iter()
        .find(|(n, _)| n == "receipt.json")
        .map(|(_, b)| serde_json::from_slice::<Value>(&b).unwrap())
        .unwrap();
    assert_eq!(receipt["funding"]["lane"], "work_anthropic");
    assert_eq!(receipt["funding"]["provider"], "anthropic");
    assert_eq!(receipt["funding"]["served_by"], "claude-sonnet-5-5");
    // A refused call leaves the lane offline.
    let r3 = work_rig(work(&["dave"], 0));
    let p = prepare(&r3, &w, "live");
    let (_, refused) = call_work(&r3, &w, &run_id(&p), "w1");
    assert_eq!(code(&refused), "WORK_DAILY_CAP");
    let (_, ck) = r3.post(
        CHECK,
        &w,
        &json!({"run_id": run_id(&p), "fixture": "recorded_correct"}),
    );
    assert_eq!(ck["receipt"]["funding"]["lane"], "offline");
}

#[test]
fn analyze_names_the_sponsor_lane_when_the_host_paid() {
    let r = rig(sponsor(5, 5));
    let (s, out) = r.post(
        "/v1/analyze",
        &headers(Some("alice"), None),
        &json!({"seed": "Explain why the sky is blue."}),
    );
    assert_eq!(s, 200);
    assert_eq!(out["proposal"]["funding_lane"], "sponsor_free");
    // An offline analyze names no lane.
    let (_, off) = r.post(
        "/v1/analyze",
        &headers(Some("alice"), None),
        &json!({"seed": "Explain why the sky is blue.", "offline": true}),
    );
    assert!(off["proposal"].get("funding_lane").is_none());
}

// ------------------------------------------- eligibility on prepare (3)

fn lane<'a>(p: &'a Value, name: &str) -> &'a Value {
    p["funding_lanes"]["lanes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|l| l["lane"] == name)
        .unwrap()
}

#[test]
fn prepare_reports_which_lane_would_pay_and_whether_the_work_lane_is_open() {
    let r = work_rig(work(&["alice"], 100));
    // Allowed user with no key of their own: the work lane is open, the default is offline,
    // and live is still granted (to be spent through the work lane).
    let p = prepare(&r, &headers(Some("alice"), None), "live");
    assert_eq!(p["funding_lanes"]["default"], "offline");
    assert_eq!(lane(&p, "work_anthropic")["available"], true);
    assert_eq!(lane(&p, "work_anthropic")["reason_code"], "WORK_AVAILABLE");
    assert_eq!(lane(&p, "work_anthropic")["model"], "claude-sonnet-5-5");
    assert_eq!(lane(&p, "byok")["available"], false);
    assert_eq!(p["mode_granted"], "live");
    assert_eq!(p["mode_reason_code"], "LIVE_GRANTED_WORK");
    // With a key of their own the default is byok and the work lane is still offered.
    let p = prepare(&r, &headers(Some("alice"), Some(USER_KEY)), "live");
    assert_eq!(p["funding_lanes"]["default"], "byok");
    assert_eq!(p["mode_reason_code"], "LIVE_GRANTED_BYOK");
    assert_eq!(lane(&p, "work_anthropic")["available"], true);
    // A user off the allowlist is told only that the lane is not open to them.
    let p = prepare(&r, &headers(Some("mallory"), None), "live");
    assert_eq!(lane(&p, "work_anthropic")["available"], false);
    assert_eq!(
        lane(&p, "work_anthropic")["reason_code"],
        "WORK_USER_NOT_ALLOWED"
    );
    assert_eq!(p["mode_granted"], "offline");
    // The response never carries the allowlist: neither the raw id nor its digest.
    let text = p.to_string();
    let digest = format!("{:?}", uid("alice"));
    let digest = digest
        .trim_start_matches("UserId(\"")
        .trim_end_matches("\")")
        .to_owned();
    assert!(!text.contains("alice") && !text.contains(&digest));
    // The key is not read for a user the allowlist refuses.
    assert_eq!(
        r.spy.anthropic_key_reads(),
        3,
        "alice: grant+lanes, then lanes only (byok grants first); mallory: none"
    );
}

#[test]
fn prepare_reports_why_the_work_lane_is_closed() {
    let off = rig_full(
        PolicyConfig::default(),
        Spy::new(good_reply("x")),
        false,
        true,
        WORK_NOW,
    );
    let p = prepare(&off, &headers(Some("alice"), None), "live");
    assert_eq!(lane(&p, "work_anthropic")["reason_code"], "WORK_MODE_OFF");
    let nokey = rig_full(
        work(&["alice"], 100),
        Spy::new(good_reply("x")),
        false,
        false,
        WORK_NOW,
    );
    let p = prepare(&nokey, &headers(Some("alice"), None), "live");
    assert_eq!(
        lane(&p, "work_anthropic")["reason_code"],
        "WORK_KEY_MISSING"
    );
    let capped = work_rig(work(&["alice"], 0));
    let p = prepare(&capped, &headers(Some("alice"), None), "live");
    assert_eq!(lane(&p, "work_anthropic")["reason_code"], "WORK_DAILY_CAP");
    // Offline preparation reads nothing and reports the same lanes.
    assert_eq!(p["mode_granted"], "offline");
}

#[test]
fn the_sponsor_lane_shows_up_as_the_default_when_it_has_room() {
    let r = rig(sponsor(2, 5));
    let p = prepare(&r, &headers(Some("alice"), None), "live");
    assert_eq!(p["funding_lanes"]["default"], "sponsor_free");
    assert_eq!(lane(&p, "sponsor_free")["available"], true);
    assert_eq!(lane(&p, "work_anthropic")["reason_code"], "WORK_MODE_OFF");
    let none = rig(PolicyConfig::default());
    let p = prepare(&none, &headers(Some("alice"), None), "live");
    assert_eq!(p["funding_lanes"]["default"], "offline");
    assert_eq!(lane(&p, "sponsor_free")["reason_code"], "SPONSOR_MODE_OFF");
}

#[test]
fn the_clock_in_the_fixture_is_the_one_the_catalog_expects() {
    // WORK_NOW is inside the catalog window (2026-10-15 .. 2027-02-06).
    let r = work_rig(work(&["alice"], 1));
    assert_eq!(r.clock.now_secs(), WORK_NOW);
}
