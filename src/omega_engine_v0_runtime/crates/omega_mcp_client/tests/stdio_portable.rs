//! Portable MCP transport acceptance checks. AuthorityEffect: None.
#[path = "../../../../../../omega_engine/crates_rs/tests/common/process_fixture.rs"]
mod process_fixture;
use omega_mcp_client::StdioServer;
use std::time::Duration;

#[test]
fn crlf_frames_are_accepted() {
    let mut server = StdioServer::spawn(
        process_fixture::binary(),
        &["mcp-crlf".into()],
        Duration::from_secs(2),
    )
    .unwrap();
    assert!(server.list_tools().unwrap().0.is_empty());
}

#[test]
fn notifications_do_not_reset_the_request_deadline() {
    let mut server = StdioServer::spawn(
        process_fixture::binary(),
        &["mcp-noise".into()],
        Duration::from_millis(300),
    )
    .unwrap();
    assert_eq!(
        server.list_tools().err().expect("deadline").code,
        "MCP_TIMEOUT"
    );
}

#[test]
fn a_server_not_reading_the_next_request_times_out() {
    let mut server = StdioServer::spawn(
        process_fixture::binary(),
        &["mcp-block-write".into()],
        Duration::from_millis(500),
    )
    .unwrap();
    assert_eq!(
        server.list_tools().err().expect("deadline").code,
        "MCP_TIMEOUT"
    );
}

#[test]
fn paging_server_requests_and_cache_notification_work() {
    let mut server = StdioServer::spawn(
        process_fixture::binary(),
        &["mcp-pages".into()],
        Duration::from_secs(2),
    )
    .unwrap();
    let (tools, ttl) = server.list_tools().unwrap();
    assert_eq!(
        tools
            .iter()
            .map(|t| t.listing.name.as_str())
            .collect::<Vec<_>>(),
        ["a", "b"]
    );
    assert_eq!(ttl, Some(30_000));
    assert!(server.take_list_changed());
    assert!(!server.take_list_changed());
}

#[test]
fn unsupported_protocol_is_refused() {
    let err = StdioServer::spawn(
        process_fixture::binary(),
        &["mcp-unsupported".into()],
        Duration::from_secs(2),
    )
    .err()
    .expect("unsupported version");
    assert_eq!(err.code, "MCP_PROTOCOL_UNSUPPORTED");
}

#[test]
fn float_and_cursor_loop_refusals_are_preserved() {
    for (mode, code) in [
        ("mcp-float", "FLOAT_FORBIDDEN"),
        ("mcp-cursor-loop", "MCP_CURSOR_LOOP"),
    ] {
        let mut server = StdioServer::spawn(
            process_fixture::binary(),
            &[mode.into()],
            Duration::from_secs(2),
        )
        .unwrap();
        assert_eq!(server.list_tools().err().expect("refusal").code, code);
    }
}
