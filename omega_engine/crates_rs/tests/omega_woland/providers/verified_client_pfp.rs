//! ar_008 STORY-001: the one production HTTP client refuses a POST body that is not a
//! verified PFP turn before any socket opens, and sends exactly the verified bytes.
//! Loopback only; no provider is contacted. AuthorityEffect: None.
use omega_symbol_game_runtime::pfp_task_turn::{PreparedTaskTurn, CHECKER_ID};
use omega_woland::providers::transport::{HttpClient, VerifiedHttpClient};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{ErrorKind, Read, Write};
use std::net::TcpListener;
use std::thread;
use std::time::Duration;

fn quiet_listener() -> (TcpListener, String) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}/v1/chat/completions", listener.local_addr().unwrap());
    (listener, url)
}

fn nothing_connected(listener: &TcpListener) -> Result<(), ErrorKind> {
    listener.accept().map(|_| ()).map_err(|e| e.kind())
}

fn prepared_body() -> (PreparedTaskTurn, Value) {
    let turn = PreparedTaskTurn::prepare("Review.", "diff", "t1", "a1", json!({}), CHECKER_ID).unwrap();
    let body = json!({"model": "m", "messages": [
        {"role": "system", "content": turn.system}, {"role": "user", "content": turn.user}]});
    (turn, body)
}

/// Accept one request, answer `200 {}` and return the request body bytes.
fn body_capturing_server() -> (String, thread::JoinHandle<Vec<u8>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}/v1/chat/completions", listener.local_addr().unwrap());
    let handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let mut head = Vec::new();
        let mut byte = [0];
        while !head.ends_with(b"\r\n\r\n") {
            stream.read_exact(&mut byte).unwrap();
            head.push(byte[0]);
            assert!(head.len() < 8192);
        }
        let header = String::from_utf8_lossy(&head).to_ascii_lowercase();
        let length: usize = header
            .lines()
            .find_map(|line| line.strip_prefix("content-length: "))
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        let mut body = vec![0; length];
        stream.read_exact(&mut body).unwrap();
        stream
            .write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\n{}")
            .unwrap();
        body
    });
    (url, handle)
}

#[test]
fn verified_client_refuses_non_pfp_before_socket() {
    let (listener, url) = quiet_listener();
    let mut client = VerifiedHttpClient::new(Duration::from_secs(2)).unwrap();
    let plain = json!({"model": "m", "messages": [{"role": "user", "content": "Write a poem."}]});

    let refusal = client.post(&url, &BTreeMap::new(), &plain, 1024).unwrap_err();

    assert_eq!(refusal.code, "PROVIDER_RELAY_NOT_PFP");
    assert_eq!(nothing_connected(&listener), Err(ErrorKind::WouldBlock));
}

#[test]
fn verified_client_refuses_non_pfp_through_post_with_status() {
    let (listener, url) = quiet_listener();
    let mut client = VerifiedHttpClient::new(Duration::from_secs(2)).unwrap();
    let plain = json!({"model": "m", "messages": [{"role": "user", "content": "Write a poem."}]});

    let refusal = client.post_with_status(&url, &BTreeMap::new(), &plain, 1024).unwrap_err();

    assert_eq!(refusal.code, "PROVIDER_RELAY_NOT_PFP");
    assert_eq!(nothing_connected(&listener), Err(ErrorKind::WouldBlock));
}

#[test]
fn verified_client_refuses_a_prepared_user_after_an_earlier_turn() {
    let (listener, url) = quiet_listener();
    let (turn, _) = prepared_body();
    let mut client = VerifiedHttpClient::new(Duration::from_secs(2)).unwrap();
    let body = json!({"model": "m", "messages": [
        {"role": "user", "content": "earlier"},
        {"role": "assistant", "content": "ok"},
        {"role": "user", "content": turn.user}]});

    let refusal = client.post_with_status(&url, &BTreeMap::new(), &body, 1024).unwrap_err();

    assert_eq!(refusal.code, "PROVIDER_RELAY_NOT_PFP");
    assert_eq!(nothing_connected(&listener), Err(ErrorKind::WouldBlock));
}

#[test]
fn verified_client_refuses_a_prepared_turn_that_also_carries_tools() {
    let (listener, url) = quiet_listener();
    let (_, mut body) = prepared_body();
    body["tools"] = json!([{"type": "function", "function": {"name": "f"}}]);
    let mut client = VerifiedHttpClient::new(Duration::from_secs(2)).unwrap();

    let refusal = client.post(&url, &BTreeMap::new(), &body, 1024).unwrap_err();

    assert_eq!(refusal.code, "PROVIDER_RELAY_NOT_PFP");
    assert_eq!(nothing_connected(&listener), Err(ErrorKind::WouldBlock));
}

#[test]
fn verified_client_sends_exactly_the_verified_bytes() {
    let (_turn, body) = prepared_body();
    let (url, received) = body_capturing_server();
    let mut client = VerifiedHttpClient::new(Duration::from_secs(5)).unwrap();

    let reply = client.post_with_status(&url, &BTreeMap::new(), &body, 1024).unwrap();

    assert_eq!(reply.status, 200);
    assert_eq!(received.join().unwrap(), serde_json::to_vec(&body).unwrap());
}
