//! EXE-03 acceptance: the build attestation at the context seam.
//!
//! A real rebuild is not run here. A rebuilt binary with one changed source
//! line is simulated by changing bytes of an attested copy of this test
//! executable; the host compares bytes, so the two cases are the same to it.
//! AuthorityEffect: None.

mod common;
use common::*;
use omega_contracts::build_attestation::{
    self, check, sidecar_path, write_sidecar, BuildAttestation, BuildEvidence, Unbound,
};
use omega_symbol_game::context::{attestation, handle_with_evidence};
use omega_symbol_game::policy::PolicyConfig;
use serde_json::Value;
use std::path::{Path, PathBuf};

const SOLVE: &str = "/v1/context/observation-cost/solve";
const BODY: &str = r#"{"instance":{"states":["1","2"],"visible":["v","v"],"query":["a","b"],"instruments":[{"name":"A","outcomes":["0","1"],"cost":"1"}]}}"#;

fn manifest() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../omega_contracts/evidence/observation_cost_pilot.evidence_manifest.json")
}

/// A fresh directory holding a copy of this test executable, attested.
fn attested_copy(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("exe03-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("pfp-engine");
    std::fs::copy(std::env::current_exe().unwrap(), &exe).unwrap();
    write_sidecar(&exe, &manifest(), "rustc test", "x86_64-unknown-linux-gnu", vec![], "release")
        .unwrap();
    exe
}

/// One changed byte stands in for one changed source line.
fn rebuild_with_one_change(exe: &Path) {
    let mut bytes = std::fs::read(exe).unwrap();
    let mid = bytes.len() / 2;
    bytes[mid] ^= 0x01;
    std::fs::write(exe, bytes).unwrap();
}

fn post(build: &BuildEvidence, release: bool) -> (u16, Value) {
    let r = rig(PolicyConfig::default());
    handle_with_evidence(&r.app, SOLVE, &headers(Some("alice"), None), BODY.as_bytes(), build, release)
}

#[test]
fn attested_binary_is_bound() {
    let exe = attested_copy("bound");
    let evidence = check(&exe);
    let BuildEvidence::Bound { attestation_sha256, manifest_sha256, .. } = &evidence else {
        panic!("{evidence:?}");
    };
    let sidecar = std::fs::read(sidecar_path(&exe)).unwrap();
    assert_eq!(attestation_sha256, &build_attestation::sha256_ref(&sidecar));
    assert_eq!(
        manifest_sha256,
        &build_attestation::sha256_ref(&std::fs::read(manifest()).unwrap())
    );
    let (status, v) = post(&evidence, true);
    assert_eq!(status, 200, "{v}");
    assert_eq!(v["evidence"]["status"], "BOUND");
    assert_eq!(v["evidence"]["manifest_sha256"].as_str(), Some(manifest_sha256.as_str()));
}

#[test]
fn rebuilt_binary_release_refuses() {
    let exe = attested_copy("release");
    rebuild_with_one_change(&exe);
    let evidence = check(&exe);
    assert!(matches!(evidence, BuildEvidence::Unbound(Unbound::ExecutableMismatch { .. })), "{evidence:?}");
    let (status, v) = post(&evidence, true);
    assert_eq!(status, 503, "{v}");
    assert_eq!(v["outcome"]["kind"], "refused");
    assert_eq!(v["outcome"]["code"], "BUILD_UNBOUND");
    assert_eq!(v["outcome"]["scope"], "BUILD_EXECUTABLE_MISMATCH");
    assert_eq!(v["evidence"]["status"], "UNBOUND");
    assert!(v["outcome"].get("result").is_none(), "no answer is served: {v}");
}

#[test]
fn rebuilt_binary_dev_records_unbound() {
    let exe = attested_copy("dev");
    rebuild_with_one_change(&exe);
    let (status, v) = post(&check(&exe), false);
    assert_eq!(status, 200, "{v}");
    assert_eq!(v["outcome"]["kind"], "resolved");
    assert_eq!(v["evidence"]["status"], "UNBOUND");
    assert_eq!(v["evidence"]["reason"], "BUILD_EXECUTABLE_MISMATCH");
}

#[test]
fn missing_and_malformed_sidecars_are_unbound() {
    let exe = attested_copy("sidecar");
    let path = sidecar_path(&exe);
    let canonical = std::fs::read(&path).unwrap();
    let mut spaced = String::from_utf8(canonical.clone()).unwrap();
    spaced = spaced.replacen(':', ": ", 1);
    std::fs::write(&path, spaced).unwrap();
    assert!(matches!(check(&exe), BuildEvidence::Unbound(Unbound::AttestationMalformed(_))));
    std::fs::remove_file(&path).unwrap();
    assert_eq!(check(&exe), BuildEvidence::Unbound(Unbound::AttestationMissing));
    let (status, _) = post(&check(&exe), true);
    assert_eq!(status, 503);
}

#[test]
fn sidecar_round_trips_and_rejects_unknown_fields() {
    let exe = attested_copy("roundtrip");
    let bytes = std::fs::read(sidecar_path(&exe)).unwrap();
    let parsed = BuildAttestation::from_bytes(&bytes).unwrap();
    assert_eq!(parsed.to_bytes().unwrap(), bytes);
    assert_eq!(parsed.schema, build_attestation::SCHEMA);
    let extra = String::from_utf8(bytes).unwrap().replacen('{', r#"{"extra":1,"#, 1);
    assert!(BuildAttestation::from_bytes(extra.as_bytes()).is_err());
}

#[test]
fn unattested_dev_route_carries_unbound() {
    // This test executable has no sidecar, and test builds are dev builds.
    assert!(!attestation::RELEASE);
    let r = rig(PolicyConfig::default());
    let (status, v) = r.app.route("POST", SOLVE, &headers(Some("alice"), None), BODY.as_bytes());
    assert_eq!(status, 200, "{v}");
    assert_eq!(v["evidence"]["status"], "UNBOUND");
    assert_eq!(v["evidence"]["reason"], "BUILD_ATTESTATION_MISSING");
}
