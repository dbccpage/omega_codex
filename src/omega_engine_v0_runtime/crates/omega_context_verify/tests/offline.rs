//! RPL-01 crate-level checks that need no implementation binary.
//! AuthorityEffect: None.

use omega_context_verify::{verify, Bundle, Ed25519RecordKey, Mode, Request};
use std::path::Path;
use std::time::Duration;

#[path = "../../../../../../omega_engine/crates_rs/tests/common/process_fixture.rs"]
mod process_fixture;

fn record_key() -> Ed25519RecordKey {
    let key = ed25519_dalek::SigningKey::from_bytes(&[7; 32]).verifying_key();
    Ed25519RecordKey::from_hex("k", &hex::encode(key.as_bytes())).unwrap()
}

#[test]
fn small_order_record_keys_are_refused() {
    for hex in ["00".repeat(32), format!("01{}", "00".repeat(31))] {
        assert!(Ed25519RecordKey::from_hex("k", &hex).is_err());
    }
}

#[test]
fn replay_drains_stderr() {
    omega_context_verify::run_replay(
        process_fixture::binary(),
        "replay-stderr",
        b"",
        Duration::from_secs(2),
    )
    .unwrap();
}

#[test]
fn replay_deadline_includes_inherited_open_pipes() {
    let err = omega_context_verify::run_replay(
        process_fixture::binary(),
        "replay-open-pipe",
        b"",
        Duration::from_millis(300),
    )
    .unwrap_err();
    assert_eq!(err.0, "REPLAY_TIMEOUT");
}

#[test]
fn replay_stdout_is_bounded_before_process_exit() {
    let err = omega_context_verify::run_replay(
        process_fixture::binary(),
        "replay-output-flood",
        b"",
        Duration::from_secs(1),
    )
    .unwrap_err();
    assert_eq!(err.0, "REPLAY_OUTPUT_TOO_LARGE");
}

#[test]
fn the_verifier_crate_names_no_network_api_and_no_network_dependency() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut sources = vec![
        root.join("src/lib.rs"),
        root.join("src/bin/omega_context_verify.rs"),
    ];
    sources.push(root.join("Cargo.toml"));
    for path in sources {
        let text = std::fs::read_to_string(&path).unwrap();
        for word in [
            "std::net",
            "TcpStream",
            "UdpSocket",
            "TcpListener",
            "reqwest",
            "ureq",
            "hyper",
            "tiny_http",
            "omega_symbol_game =",
        ] {
            assert!(!text.contains(word), "{} names {word}", path.display());
        }
    }
}

#[test]
fn historical_without_a_binary_is_a_usage_refusal() {
    let key = record_key();
    let request = Request {
        bundle: Bundle {
            root: "missing".into(),
            pin_dir: "missing-pins".into(),
            log_run: "r".into(),
        },
        record_verifier: &key,
        mode: Mode::Historical,
        binary: None,
        attestation: None,
        manifest: None,
        timeout: Duration::from_secs(1),
    };
    assert_eq!(verify(&request).unwrap_err().code, "USAGE");
}

#[test]
fn a_missing_log_is_named_not_treated_as_empty() {
    let key = record_key();
    let dir = std::env::temp_dir().join(format!("rpl01-empty-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let request = Request {
        bundle: Bundle {
            root: dir.clone(),
            pin_dir: dir.join("pins"),
            log_run: "r".into(),
        },
        record_verifier: &key,
        mode: Mode::Evidence,
        binary: None,
        attestation: None,
        manifest: None,
        timeout: Duration::from_secs(1),
    };
    let report = verify(&request).unwrap();
    assert_eq!(report.chain.status, "LOG_MISSING");
    assert!(report.records.is_empty());
    assert_eq!(report.failed, 1);
}
