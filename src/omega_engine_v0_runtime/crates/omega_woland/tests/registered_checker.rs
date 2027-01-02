//! ENV-02 in Woland: checkers admitted through the signed registry, and the
//! C20 key-isolation census over every seat, model and step source file.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::{Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{
    seal_registry, verify_registry, CapabilityEntry, CapabilityKind, Registry, Tier, VerifiedRegistry,
    REGISTRY_PREDICATE,
};
use omega_woland::checker_ports::{
    CandidateCheckRequest, CandidateCheckerPort, NullCandidateChecker, RegisteredChecker,
};
use std::path::Path;

const NOW: u64 = 1_700_000_000;

fn entry(id: &str, revoked: bool, not_after: u64) -> CapabilityEntry {
    CapabilityEntry {
        capability_id: id.into(),
        kind: CapabilityKind::Checker,
        source_revision: "rev-1".into(),
        capability_digest: format!("omegaCanonJcsUtf16v1_sha256:{}", "ab".repeat(32)),
        tier: Tier::ReadOnly,
        scopes: vec![],
        predicate_types: vec![],
        signer_key_id: None,
        public_key_hex: None,
        max_calls_per_run: 1,
        not_before: NOW - 100,
        not_after,
        revoked,
    }
}

fn registry() -> VerifiedRegistry {
    verified(vec![
        entry("checker.expired", false, NOW - 1),
        entry("checker.revoked", true, NOW + 100),
        entry("null_checker", false, NOW + 100),
    ])
}

fn verified(entries: Vec<CapabilityEntry>) -> VerifiedRegistry {
    let reg = Registry::new(1, entries, vec![]).unwrap();
    let held = TestKeySigner::new("test-only/registry", [7; 32]).unwrap();
    let policy = TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: "test-only/registry".into(),
            public_key_hex: held.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    };
    let bytes = seal_registry(&reg, &held).unwrap().to_bytes().unwrap();
    verify_registry(&bytes, &policy, NOW).unwrap()
}

fn request() -> CandidateCheckRequest<'static> {
    CandidateCheckRequest {
        run_key: "run",
        objective: "objective",
        candidate_id: "c1",
        candidate_bytes: b"candidate",
        carrier_context: None,
    }
}

#[test]
fn registered_checker_runs_and_unregistered_ones_are_refused() {
    let reg = registry();
    let mut ok = RegisteredChecker::new(NullCandidateChecker, "null_checker", &reg, NOW);
    assert!(ok.check_candidate(&request()).is_ok());
    assert!(ok.registry_digest().starts_with("omegaCanonJcsUtf16v1_sha256:"));
    for (id, code) in [
        ("checker.unknown", "CAPABILITY_UNKNOWN"),
        ("checker.revoked", "CAPABILITY_REVOKED"),
        ("checker.expired", "CAPABILITY_EXPIRED"),
    ] {
        let mut c = RegisteredChecker::new(NullCandidateChecker, id, &reg, NOW);
        assert_eq!(c.check_candidate(&request()).unwrap_err().code, code, "{id}");
    }
}

#[test]
fn a_result_naming_another_checker_is_refused() {
    // The null checker reports itself as `null_checker`; registering it under
    // another id must not let its verdict through under that id.
    let reg = verified(vec![entry("checker.other", false, NOW + 100)]);
    let mut c = RegisteredChecker::new(NullCandidateChecker, "checker.other", &reg, NOW);
    assert_eq!(c.check_candidate(&request()).unwrap_err().code, "CAPABILITY_CHECKER_ID");
}

const SIGNING_TOKENS: [&str; 7] = [
    "SigningKey",
    "TestKeySigner",
    "DsseSigner",
    "seal_registry",
    "sign_authorization",
    "ed25519_dalek",
    "receipt_envelope::seal",
];

fn walk(dir: &Path, hits: &mut Vec<String>, files: &mut usize) {
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            walk(&path, hits, files);
        } else if path.extension().is_some_and(|e| e == "rs") {
            *files += 1;
            let text = std::fs::read_to_string(&path).unwrap();
            for token in SIGNING_TOKENS {
                if text.contains(token) {
                    hits.push(format!("{}: {token}", path.display()));
                }
            }
        }
    }
}

/// C20: no signing or authorization key is reachable from any seat, model or
/// step process. Seats, providers, stages and bouts all live in omega_woland
/// and omega_symbol_game_runtime; neither names a signing type, and neither
/// depends on an Ed25519 crate outside its dev-dependencies.
#[test]
fn no_signing_key_handle_reachable_from_seats_models_or_steps() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut hits = Vec::new();
    let mut files = 0;
    for krate in ["omega_woland", "omega_symbol_game_runtime"] {
        walk(&root.join(krate).join("src"), &mut hits, &mut files);
        let manifest = std::fs::read_to_string(root.join(krate).join("Cargo.toml")).unwrap();
        let deps = manifest
            .split("\n[")
            .find(|section| section.starts_with("dependencies]"))
            .unwrap_or_default();
        assert!(!deps.contains("ed25519"), "{krate} depends on an Ed25519 crate");
    }
    assert!(files > 50, "census walked only {files} files");
    assert!(hits.is_empty(), "signing handles reachable: {hits:?}");
}
