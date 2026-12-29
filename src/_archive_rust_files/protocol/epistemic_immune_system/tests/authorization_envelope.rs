//! ENV-03 acceptance: Ed25519 DSSE for omega-authorization/v1 under the
//! operator trust policy, with the TEST_ONLY ceiling on every signature.

use omega_epistemic_immune_system::authenticated::{
    Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA,
};
use omega_epistemic_immune_system::authorization_envelope::{
    sign_authorization, verify_authorization, AuthorityCeiling, TestKeySigner,
    AUTHORIZATION_PREDICATE, CAVEAT,
};
use engine_kernel::receipt_envelope::{
    pae, DigestSet, DsseSigner, Envelope, EnvelopeSignature, Predicate, ResourceDescriptor,
    Statement, CANON_DIGEST_NAME,
};

const NOW: u64 = 1_700_000_000;

fn signer(seed: u8) -> TestKeySigner {
    TestKeySigner::new(format!("test-only/key-{seed}"), [seed; 32]).unwrap()
}

fn trusted(signer: &TestKeySigner, key_id: &str) -> TrustedKey {
    TrustedKey {
        issuer: "operator".into(),
        key_id: key_id.into(),
        public_key_hex: signer.public_key_hex(),
        purposes: vec![Purpose::Admission],
        scopes: vec![AUTHORIZATION_PREDICATE.into()],
        not_before: NOW - 10,
        not_after: NOW + 10,
        max_lifetime_seconds: 60,
        revoked: false,
        observer_source_digest: None,
    }
}

fn policy(keys: Vec<TrustedKey>) -> TrustPolicy {
    TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys,
    }
}

fn statement() -> Statement {
    let subject = ResourceDescriptor::new(
        "decision/apply-patch",
        DigestSet::of(CANON_DIGEST_NAME, b"{\"patch\":1}").unwrap(),
    );
    let predicate =
        Predicate::from_json_bytes(br#"{"decision":"APPLY","tier":"REVERSIBLE"}"#).unwrap();
    Statement::new(vec![subject], AUTHORIZATION_PREDICATE, predicate).unwrap()
}

fn refusal_text(bytes: &[u8], policy: &TrustPolicy) -> String {
    let refusal = verify_authorization(bytes, policy, NOW).expect_err("must be refused");
    format!("{} | {}", refusal.code, refusal.message)
}

#[test]
fn round_trip_with_a_test_key_carries_the_test_only_ceiling() {
    let key = signer(1);
    let envelope = sign_authorization(&statement(), &key).unwrap();
    let verified = verify_authorization(
        &envelope.to_bytes().unwrap(),
        &policy(vec![trusted(&key, "test-only/key-1")]),
        NOW,
    )
    .unwrap();
    assert_eq!(verified.ceiling, AuthorityCeiling::TestOnly);
    assert_eq!(verified.ceiling.as_str(), "TEST_ONLY");
    assert_eq!(verified.caveat, CAVEAT);
    assert_eq!(verified.receipt.statement, statement());
}

#[test]
fn a_flipped_payload_byte_is_refused() {
    let key = signer(1);
    let mut envelope = sign_authorization(&statement(), &key).unwrap();
    envelope.payload[20] ^= 0x01;
    let text = refusal_text(
        &envelope.to_bytes().unwrap(),
        &policy(vec![trusted(&key, "test-only/key-1")]),
    );
    assert!(
        text.starts_with("SIGNATURE_REFUSED") && text.contains("EIS_AUTHZ_BAD_SIGNATURE"),
        "{text}"
    );
}

fn sealed_raw(key: &TestKeySigner, payload_type: &str, payload: &[u8]) -> Vec<u8> {
    Envelope {
        payload_type: payload_type.into(),
        payload: payload.to_vec(),
        signatures: vec![EnvelopeSignature {
            keyid: key.keyid().into(),
            sig: key.sign(&pae(payload_type, payload)),
        }],
    }
    .to_bytes()
    .unwrap()
}

#[test]
fn a_wrong_payload_type_is_refused() {
    let key = signer(1);
    let trust = policy(vec![trusted(&key, "test-only/key-1")]);
    // Changed after signing: the signature covers the type.
    let mut envelope = sign_authorization(&statement(), &key).unwrap();
    envelope.payload_type = "application/json".into();
    assert!(refusal_text(&envelope.to_bytes().unwrap(), &trust).starts_with("SIGNATURE_REFUSED"));
    // Signed under the wrong type by a trusted key: the type check refuses it.
    let payload = statement().canonical_bytes().unwrap();
    let text = refusal_text(&sealed_raw(&key, "application/json", &payload), &trust);
    assert!(text.starts_with("PAYLOAD_TYPE_REFUSED"), "{text}");
}

#[test]
fn a_key_absent_from_the_trust_policy_is_refused() {
    let (key, other) = (signer(1), signer(2));
    let envelope = sign_authorization(&statement(), &key).unwrap();
    let text = refusal_text(
        &envelope.to_bytes().unwrap(),
        &policy(vec![trusted(&other, "test-only/key-2")]),
    );
    assert!(text.contains("EIS_AUTHZ_UNKNOWN_KEY"), "{text}");
    // Same key id, different public key: the signature does not verify.
    let text = refusal_text(
        &envelope.to_bytes().unwrap(),
        &policy(vec![trusted(&other, "test-only/key-1")]),
    );
    assert!(text.contains("EIS_AUTHZ_BAD_SIGNATURE"), "{text}");
}

#[test]
fn revoked_expired_and_out_of_scope_keys_are_refused() {
    let key = signer(1);
    let bytes = sign_authorization(&statement(), &key)
        .unwrap()
        .to_bytes()
        .unwrap();
    let mut revoked = trusted(&key, "test-only/key-1");
    revoked.revoked = true;
    assert!(refusal_text(&bytes, &policy(vec![revoked])).contains("EIS_AUTHZ_KEY_REVOKED"));
    let mut expired = trusted(&key, "test-only/key-1");
    expired.not_after = NOW;
    assert!(refusal_text(&bytes, &policy(vec![expired])).contains("EIS_AUTHZ_KEY_EXPIRED"));
    let mut scoped = trusted(&key, "test-only/key-1");
    scoped.scopes = vec!["woland.host-process.v1".into()];
    assert!(refusal_text(&bytes, &policy(vec![scoped])).contains("EIS_AUTHZ_SCOPE"));
}

#[test]
fn no_production_key_is_admitted_under_d7() {
    assert_eq!(
        TestKeySigner::new("operator/prod-1", [1; 32])
            .err()
            .map(|r| r.code),
        Some("EIS_AUTHZ_PRODUCTION_KEY".to_owned())
    );
    let key = signer(1);
    let envelope = sign_authorization(&statement(), &key).unwrap();
    let mut renamed = envelope.clone();
    renamed.signatures[0].keyid = "operator/prod-1".into();
    let text = refusal_text(
        &renamed.to_bytes().unwrap(),
        &policy(vec![trusted(&key, "operator/prod-1")]),
    );
    assert!(text.contains("EIS_AUTHZ_PRODUCTION_KEY"), "{text}");
}

#[test]
fn only_authorization_statements_are_signed_or_admitted() {
    let key = signer(1);
    let other = Statement::new(
        statement().subjects().to_vec(),
        "omega-evidence/v1",
        Predicate::from_json_bytes(b"{}").unwrap(),
    )
    .unwrap();
    assert!(sign_authorization(&other, &key).is_err());
    let payload = other.canonical_bytes().unwrap();
    let text = refusal_text(
        &sealed_raw(&key, engine_kernel::receipt_envelope::PAYLOAD_TYPE, &payload),
        &policy(vec![trusted(&key, "test-only/key-1")]),
    );
    assert!(text.starts_with("EIS_AUTHZ_PREDICATE"), "{text}");
}
