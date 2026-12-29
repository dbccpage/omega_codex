//! ENV-02 follow-up: the production registry signer (`sign_capability_registry`).
//! The held key is read from a file or an environment variable, never
//! written or echoed, and nothing is written unless the envelope verifies
//! under the operator trust policy. AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::{
    Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA,
};
use omega_epistemic_immune_system::capability_registry::{
    verify_registry, CapabilityEntry, CapabilityKind, Registry, Tier, REGISTRY_PREDICATE,
};
use engine_kernel::receipt_envelope::CANON_DIGEST_NAME;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const NOW: u64 = 1_700_000_000;
const KEY_ID: &str = "operator/registry-2026";
/// Seed `[7; 32]` as 64 hex digits and as the PKCS#8 PEM block that
/// `openssl genpkey -algorithm ed25519` writes (same 16-byte DER prefix).
const SEED_HEX: &str = "0707070707070707070707070707070707070707070707070707070707070707";
const SEED_PEM: &str = "-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VwBCIEIAcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcH\n-----END PRIVATE KEY-----\n";
const OTHER_HEX: &str = "0808080808080808080808080808080808080808080808080808080808080808";

fn public_hex(seed: u8) -> String {
    hex::encode(
        ed25519_dalek::SigningKey::from_bytes(&[seed; 32])
            .verifying_key()
            .to_bytes(),
    )
}

fn dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("env02-sign-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn private_file(path: &Path, text: &str) {
    std::fs::write(path, text).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600)).unwrap();
    }
}

fn registry() -> Registry {
    let entry = CapabilityEntry {
        capability_id: "checker.alpha".into(),
        kind: CapabilityKind::Checker,
        source_revision: "rev-1".into(),
        capability_digest: format!("{CANON_DIGEST_NAME}:{}", "ab".repeat(32)),
        tier: Tier::ReadOnly,
        scopes: vec!["context".into()],
        predicate_types: vec![],
        signer_key_id: None,
        public_key_hex: None,
        max_calls_per_run: 4,
        not_before: NOW - 100,
        not_after: NOW + 100,
        revoked: false,
    };
    Registry::new(3, vec![entry], vec![]).unwrap()
}

fn policy(public: &str, revoked: bool) -> TrustPolicy {
    TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.operator".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: KEY_ID.into(),
            public_key_hex: public.into(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked,
            observer_source_digest: None,
        }],
    }
}

struct Rig {
    root: PathBuf,
    registry: PathBuf,
    policy: PathBuf,
    key: PathBuf,
    out: PathBuf,
}

fn rig(tag: &str, key_text: &str, policy_value: &TrustPolicy) -> Rig {
    let root = dir(tag);
    let r = Rig {
        registry: root.join("registry.json"),
        policy: root.join("policy.json"),
        key: root.join("held.key"),
        out: root.join("registry.dsse.json"),
        root,
    };
    std::fs::write(&r.registry, serde_json::to_vec(&registry()).unwrap()).unwrap();
    std::fs::write(&r.policy, serde_json::to_vec(policy_value).unwrap()).unwrap();
    private_file(&r.key, key_text);
    r
}

fn cli(args: &[&str], env: &[(&str, &str)]) -> Output {
    let mut c = Command::new(env!("CARGO_BIN_EXE_sign_capability_registry"));
    c.args(args);
    for (k, v) in env {
        c.env(k, v);
    }
    c.output().unwrap()
}

fn sign_args<'a>(r: &'a Rig, key: &'a [&'a str], key_id: &'a str) -> Vec<&'a str> {
    let mut v = vec![
        "sign",
        "--registry",
        r.registry.to_str().unwrap(),
        "--policy",
        r.policy.to_str().unwrap(),
        "--key-id",
        key_id,
        "--out",
        r.out.to_str().unwrap(),
        "--now",
        "1700000000",
    ];
    v.extend_from_slice(key);
    v
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// No output of the CLI ever carries the key material in any form we gave it.
fn assert_no_key_material(o: &Output) {
    let all = text(o);
    for secret in [SEED_HEX, OTHER_HEX, "MC4CAQAwBQYDK2VwBCIEI", "BwcHBwcH"] {
        assert!(!all.contains(secret), "output carries key material: {all}");
    }
}

#[test]
fn a_held_key_file_signs_a_registry_that_the_run_verifier_accepts() {
    let r = rig("file", SEED_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[]);
    assert!(o.status.success(), "{}", text(&o));
    assert_no_key_material(&o);
    let summary: serde_json::Value = serde_json::from_slice(&o.stdout).unwrap();
    let bytes = std::fs::read(&r.out).unwrap();
    let verified = verify_registry(&bytes, &policy(&public_hex(7), false), NOW).unwrap();
    assert_eq!(verified.registry, registry());
    assert_eq!(summary["set_digest"], verified.set_digest);
    assert_eq!(summary["version"], 3);
    assert_eq!(summary["key_id"], KEY_ID);
    assert_eq!(summary["authority_effect"], "None");
    // The key file is read, never rewritten, and nothing else lands beside it.
    assert_eq!(std::fs::read_to_string(&r.key).unwrap(), SEED_HEX);
    let mut names: Vec<_> = std::fs::read_dir(&r.root)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    names.sort();
    assert_eq!(
        names,
        [
            "held.key",
            "policy.json",
            "registry.dsse.json",
            "registry.json"
        ]
    );
}

#[test]
fn a_pem_key_in_the_environment_gives_the_same_envelope_as_the_hex_file() {
    let r = rig("env", SEED_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    assert!(cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[])
        .status
        .success());
    let from_file = std::fs::read(&r.out).unwrap();
    std::fs::remove_file(&r.out).unwrap();
    let o = cli(
        &sign_args(&r, &["--key-env", "OMEGA_TEST_HELD_KEY"], KEY_ID),
        &[("OMEGA_TEST_HELD_KEY", SEED_PEM)],
    );
    assert!(o.status.success(), "{}", text(&o));
    assert_no_key_material(&o);
    // Ed25519 is deterministic: same key, same registry, same bytes.
    assert_eq!(std::fs::read(&r.out).unwrap(), from_file);
}

#[test]
fn public_key_prints_only_the_public_key() {
    let o = cli(
        &["public-key", "--key-env", "OMEGA_TEST_HELD_KEY"],
        &[("OMEGA_TEST_HELD_KEY", SEED_PEM)],
    );
    assert!(o.status.success(), "{}", text(&o));
    assert_eq!(
        String::from_utf8(o.stdout.clone()).unwrap().trim(),
        public_hex(7)
    );
    assert_no_key_material(&o);
}

#[test]
fn a_key_that_is_not_the_policy_key_writes_nothing() {
    let r = rig("other", OTHER_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[]);
    assert!(!o.status.success());
    assert!(
        text(&o).contains("not the held key's public key"),
        "{}",
        text(&o)
    );
    assert_no_key_material(&o);
    assert!(!r.out.exists());
}

#[test]
fn an_unknown_key_id_and_a_test_only_key_id_are_refused() {
    let r = rig("ids", SEED_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(
        &sign_args(&r, &["--key-file", &key], "operator/absent"),
        &[],
    );
    assert!(
        text(&o).contains("has no key operator/absent"),
        "{}",
        text(&o)
    );
    let o = cli(
        &sign_args(&r, &["--key-file", &key], "test-only/registry-held"),
        &[],
    );
    assert!(text(&o).contains("test-only key id"), "{}", text(&o));
    assert!(!r.out.exists());
}

#[test]
fn a_revoked_policy_key_fails_the_self_check_and_writes_nothing() {
    let r = rig("revoked", SEED_HEX, &policy(&public_hex(7), true));
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[]);
    assert!(!o.status.success());
    let all = text(&o);
    assert!(
        all.contains("self-check refused") && all.contains("CAPABILITY_REGISTRY_KEY_REVOKED"),
        "{all}"
    );
    assert!(!r.out.exists());
    assert_eq!(
        std::fs::read_dir(&r.root).unwrap().count(),
        3,
        "no temp file is left behind"
    );
}

#[test]
fn an_existing_output_is_never_overwritten() {
    let r = rig("exists", SEED_HEX, &policy(&public_hex(7), false));
    std::fs::write(&r.out, b"earlier").unwrap();
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[]);
    assert!(text(&o).contains("never overwritten"), "{}", text(&o));
    assert_eq!(std::fs::read(&r.out).unwrap(), b"earlier");
}

#[test]
fn malformed_keys_are_refused_without_quoting_them() {
    let r = rig("malformed", SEED_HEX, &policy(&public_hex(7), false));
    for bad in [
        &SEED_HEX[..62],
        "zz07070707070707070707070707070707070707070707070707070707070707",
        "-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VwBCIEIAcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwc!\n-----END PRIVATE KEY-----",
        // A PKCS#8 block for another algorithm OID (one byte changed).
        "-----BEGIN PRIVATE KEY-----\nMC4CAQAwBQYDK2VxBCIEIAcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcHBwcH\n-----END PRIVATE KEY-----",
    ] {
        let o = cli(&sign_args(&r, &["--key-env", "OMEGA_TEST_HELD_KEY"], KEY_ID), &[("OMEGA_TEST_HELD_KEY", bad)]);
        assert!(!o.status.success(), "{bad}");
        assert!(!text(&o).contains(bad), "the refusal quotes the key: {}", text(&o));
        assert_no_key_material(&o);
    }
    assert!(!r.out.exists());
}

#[test]
fn both_or_neither_key_source_is_refused() {
    let r = rig("sources", SEED_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    let both = cli(
        &sign_args(&r, &["--key-file", &key, "--key-env", "X"], KEY_ID),
        &[("X", SEED_HEX)],
    );
    assert!(
        text(&both).contains("exactly one of --key-file and --key-env"),
        "{}",
        text(&both)
    );
    let neither = cli(&sign_args(&r, &[], KEY_ID), &[]);
    assert!(
        text(&neither).contains("exactly one of --key-file and --key-env"),
        "{}",
        text(&neither)
    );
}

#[cfg(unix)]
#[test]
fn a_key_file_readable_by_others_is_refused() {
    use std::os::unix::fs::PermissionsExt;
    let r = rig("perm", SEED_HEX, &policy(&public_hex(7), false));
    std::fs::set_permissions(&r.key, std::fs::Permissions::from_mode(0o644)).unwrap();
    let key = r.key.to_str().unwrap().to_owned();
    let o = cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[]);
    assert!(
        text(&o).contains("readable by group or others"),
        "{}",
        text(&o)
    );
    assert!(!r.out.exists());
}

#[test]
fn verify_accepts_the_envelope_and_refuses_one_flipped_byte() {
    let r = rig("verify", SEED_HEX, &policy(&public_hex(7), false));
    let key = r.key.to_str().unwrap().to_owned();
    assert!(cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[])
        .status
        .success());
    let args = [
        "verify",
        "--envelope",
        r.out.to_str().unwrap(),
        "--policy",
        r.policy.to_str().unwrap(),
        "--now",
        "1700000000",
    ];
    let ok = cli(&args, &[]);
    assert!(ok.status.success(), "{}", text(&ok));
    let mut bytes = std::fs::read(&r.out).unwrap();
    let at = bytes.iter().position(|b| *b == b'"').unwrap() + 2;
    bytes[at] ^= 1;
    std::fs::write(&r.out, &bytes).unwrap();
    assert!(!cli(&args, &[]).status.success());
    // Outside the key's validity window the same good envelope is refused.
    std::fs::remove_file(&r.out).unwrap();
    assert!(cli(&sign_args(&r, &["--key-file", &key], KEY_ID), &[])
        .status
        .success());
    let late = [
        "verify",
        "--envelope",
        r.out.to_str().unwrap(),
        "--policy",
        r.policy.to_str().unwrap(),
        "--now",
        "1700000010",
    ];
    assert!(text(&cli(&late, &[])).contains("CAPABILITY_REGISTRY_KEY_EXPIRED"));
}
