//! ENV-01 acceptance: the envelope refuses what the ticket names, by name.
//! The signer is a test Ed25519 key; a valid signature shows a key signed,
//! never that anyone authorized anything.

use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use omega_kernel::receipt_envelope::{
    CANON_DIGEST_NAME, DigestSet, DsseSigner, DsseVerifier, Envelope, EnvelopeRefusal,
    EnvelopeSignature, IdentityKind, PAYLOAD_TYPE, Predicate, RAW_SHA256, ResourceDescriptor,
    Statement, base64_encode, pae, seal, verify,
};

struct TestKey {
    id: String,
    key: SigningKey,
}

impl TestKey {
    fn new(seed: u8) -> Self {
        Self {
            id: format!("test-only/{seed}"),
            key: SigningKey::from_bytes(&[seed; 32]),
        }
    }
}

impl DsseSigner for TestKey {
    fn keyid(&self) -> &str {
        &self.id
    }
    fn sign(&self, pae: &[u8]) -> Vec<u8> {
        self.key.sign(pae).to_bytes().to_vec()
    }
}

struct Trusted(Vec<(String, VerifyingKey)>);

impl DsseVerifier for Trusted {
    fn verify(&self, keyid: &str, pae: &[u8], signature: &[u8]) -> Result<(), EnvelopeRefusal> {
        let refuse = |d: &str| EnvelopeRefusal {
            code: "SIGNATURE_REFUSED",
            detail: d.into(),
        };
        let key = self
            .0
            .iter()
            .find(|(id, _)| id == keyid)
            .ok_or_else(|| refuse("unknown key"))?;
        let sig = Signature::from_slice(signature).map_err(|_| refuse("bad signature bytes"))?;
        key.1
            .verify(pae, &sig)
            .map_err(|_| refuse("signature does not verify"))
    }
}

fn trust(keys: &[&TestKey]) -> Trusted {
    Trusted(
        keys.iter()
            .map(|k| (k.id.clone(), k.key.verifying_key()))
            .collect(),
    )
}

fn subject() -> ResourceDescriptor {
    ResourceDescriptor::new(
        "p4/instance.json",
        DigestSet::of(CANON_DIGEST_NAME, b"{\"n\":3}").unwrap(),
    )
}

fn statement() -> Statement {
    let predicate = Predicate::from_json_bytes(br#"{"outcome":"RESOLVED","cost":7}"#).unwrap();
    Statement::new(vec![subject()], "omega-evidence/v1", predicate).unwrap()
}

/// Sign arbitrary payload bytes, bypassing the Statement constructor.
fn signed_raw(key: &TestKey, payload_type: &str, payload: &[u8]) -> Vec<u8> {
    let sig = key.sign(&pae(payload_type, payload));
    Envelope {
        payload_type: payload_type.into(),
        payload: payload.to_vec(),
        signatures: vec![EnvelopeSignature {
            keyid: key.id.clone(),
            sig,
        }],
    }
    .to_bytes()
    .unwrap()
}

fn code<T: std::fmt::Debug>(r: Result<T, EnvelopeRefusal>) -> &'static str {
    r.expect_err("must be refused").code
}

#[test]
fn a_sealed_statement_verifies_and_round_trips() {
    let key = TestKey::new(1);
    let envelope = seal(&statement(), &key).unwrap();
    let verified = verify(&envelope.to_bytes().unwrap(), &trust(&[&key])).unwrap();
    assert_eq!(verified.statement, statement());
    assert_eq!(verified.keyids, vec!["test-only/1".to_owned()]);
}

#[test]
fn a_payload_re_encoded_with_a_different_key_order_is_refused() {
    let key = TestKey::new(1);
    let canonical = statement().canonical_bytes().unwrap();
    let text = String::from_utf8(canonical.clone()).unwrap();
    // Same members, predicate keys swapped: valid JSON, validly signed, not canonical.
    let reordered = text.replace(
        r#"{"cost":7,"outcome":"RESOLVED"}"#,
        r#"{"outcome":"RESOLVED","cost":7}"#,
    );
    assert_ne!(reordered.as_bytes(), canonical.as_slice());
    let bytes = signed_raw(&key, PAYLOAD_TYPE, reordered.as_bytes());
    assert_eq!(
        code(verify(&bytes, &trust(&[&key]))),
        "NON_CANONICAL_PAYLOAD"
    );
}

#[test]
fn a_duplicate_key_inside_the_payload_is_refused_before_any_field_is_read() {
    let key = TestKey::new(1);
    // `_type` is wrong and duplicated: the duplicate must be the refusal,
    // which shows no field was read first.
    let payload = br#"{"_type":"x","_type":"y","predicate":{},"predicateType":"omega-evidence/v1","subject":[]}"#;
    let refusal = verify(&signed_raw(&key, PAYLOAD_TYPE, payload), &trust(&[&key])).unwrap_err();
    assert_eq!(refusal.code, "PAYLOAD_NOT_ADMITTED");
    assert!(
        refusal.detail.starts_with("DUPLICATE_KEY"),
        "{}",
        refusal.detail
    );
}

#[test]
fn a_wrong_payload_type_is_refused_before_parsing() {
    let key = TestKey::new(1);
    // The payload is not JSON at all; the refusal must be about the type.
    let bytes = signed_raw(&key, "application/json", b"not json {");
    assert_eq!(
        code(verify(&bytes, &trust(&[&key]))),
        "PAYLOAD_TYPE_REFUSED"
    );
}

#[test]
fn signature_is_checked_before_payload_type() {
    let key = TestKey::new(1);
    let stranger = TestKey::new(2);
    let bytes = signed_raw(&stranger, "application/json", b"not json {");
    assert_eq!(code(verify(&bytes, &trust(&[&key]))), "SIGNATURE_REFUSED");
    let mut tampered =
        Envelope::from_bytes(&seal(&statement(), &key).unwrap().to_bytes().unwrap()).unwrap();
    tampered.payload[10] ^= 1;
    assert_eq!(
        code(verify(&tampered.to_bytes().unwrap(), &trust(&[&key]))),
        "SIGNATURE_REFUSED"
    );
    let mut unsigned = seal(&statement(), &key).unwrap();
    unsigned.signatures.clear();
    assert_eq!(
        code(verify(&unsigned.to_bytes().unwrap(), &trust(&[&key]))),
        "NO_SIGNATURES"
    );
}

fn digest_payload(digest_hex: &str) -> Vec<u8> {
    format!(
        r#"{{"_type":"https://in-toto.io/Statement/v1","predicate":{{}},"predicateType":"omega-evidence/v1","subject":[{{"digest":{{"sha256":"{digest_hex}"}},"name":"s"}}]}}"#
    )
    .into_bytes()
}

#[test]
fn empty_subjects_zero_and_placeholder_digests_are_refused_at_construction() {
    let predicate = Predicate::from_json_bytes(b"{}").unwrap();
    assert_eq!(
        code(Statement::new(vec![], "omega-evidence/v1", predicate)),
        "EMPTY_SUBJECTS"
    );
    let set = |hex: String| DigestSet::new([(RAW_SHA256.to_owned(), hex)]);
    assert_eq!(code(set("0".repeat(64))), "ZERO_DIGEST");
    assert_eq!(code(set("ab".repeat(32))), "PLACEHOLDER_DIGEST");
    assert_eq!(
        code(DigestSet::new(Vec::<(String, String)>::new())),
        "MISSING_DIGEST"
    );
}

#[test]
fn empty_subjects_zero_and_placeholder_digests_are_refused_at_verification() {
    let key = TestKey::new(1);
    let trusted = trust(&[&key]);
    let empty = br#"{"_type":"https://in-toto.io/Statement/v1","predicate":{},"predicateType":"omega-evidence/v1","subject":[]}"#;
    assert_eq!(
        code(verify(&signed_raw(&key, PAYLOAD_TYPE, empty), &trusted)),
        "EMPTY_SUBJECTS"
    );
    let zero = digest_payload(&"0".repeat(64));
    assert_eq!(
        code(verify(&signed_raw(&key, PAYLOAD_TYPE, &zero), &trusted)),
        "ZERO_DIGEST"
    );
    let placeholder = digest_payload(&"deadbeef".repeat(8));
    assert_eq!(
        code(verify(
            &signed_raw(&key, PAYLOAD_TYPE, &placeholder),
            &trusted
        )),
        "PLACEHOLDER_DIGEST"
    );
    let no_digest = br#"{"_type":"https://in-toto.io/Statement/v1","predicate":{},"predicateType":"omega-evidence/v1","subject":[{"digest":{},"name":"s"}]}"#;
    assert_eq!(
        code(verify(&signed_raw(&key, PAYLOAD_TYPE, no_digest), &trusted)),
        "MISSING_DIGEST"
    );
}

#[test]
fn a_foreign_predicate_type_is_refused() {
    let predicate = Predicate::from_json_bytes(b"{}").unwrap();
    assert_eq!(
        code(Statement::new(
            vec![subject()],
            "https://slsa.dev/provenance/v1",
            predicate
        )),
        "PREDICATE_TYPE_REFUSED"
    );
}

#[test]
fn custody_and_semantic_ids_differ_for_one_statement_wrapped_twice() {
    let (first, second) = (TestKey::new(1), TestKey::new(2));
    let trusted = trust(&[&first, &second]);
    let a = verify(
        &seal(&statement(), &first).unwrap().to_bytes().unwrap(),
        &trusted,
    )
    .unwrap();
    let b = verify(
        &seal(&statement(), &second).unwrap().to_bytes().unwrap(),
        &trusted,
    )
    .unwrap();
    assert_ne!(a.link(IdentityKind::Custody), b.link(IdentityKind::Custody));
    assert_eq!(
        a.link(IdentityKind::Semantic),
        b.link(IdentityKind::Semantic)
    );
    let semantic = a.link(IdentityKind::Semantic);
    assert_eq!(semantic.kind, IdentityKind::Semantic);
    assert!(semantic.digest.starts_with("omegaCanonJcsUtf16v1_sha256:"));
    assert!(a.link(IdentityKind::Custody).digest.starts_with("sha256:"));
    let expected = statement().semantic_id().unwrap();
    assert_eq!(
        semantic.digest,
        format!(
            "{CANON_DIGEST_NAME}:{}",
            expected.get(CANON_DIGEST_NAME).unwrap()
        )
    );
}

#[test]
fn a_predicate_with_a_decimal_cannot_be_built() {
    assert_eq!(
        code(Predicate::from_json_bytes(br#"{"cost":0.5}"#)),
        "FLOAT_FORBIDDEN"
    );
    let _ = base64_encode(b"");
}

#[test]
fn a_large_admitted_payload_survives_base64_wrapping() {
    let key = TestKey::new(1);
    let input = format!(r#"{{"text":"{}"}}"#, "x".repeat(900_000));
    let predicate = Predicate::from_json_bytes(input.as_bytes()).unwrap();
    let statement = Statement::new(vec![subject()], "omega-evidence/v1", predicate).unwrap();
    let bytes = seal(&statement, &key).unwrap().to_bytes().unwrap();
    assert!(bytes.len() > 1 << 20);
    assert_eq!(
        verify(&bytes, &trust(&[&key])).unwrap().statement,
        statement
    );
}

#[test]
fn sealing_refuses_a_statement_that_exceeds_payload_admission() {
    let key = TestKey::new(1);
    let predicate = Predicate::from_json_bytes(b"{}").unwrap();
    let mut item = subject();
    item.name = "x".repeat(1 << 20);
    let statement = Statement::new(vec![item], "omega-evidence/v1", predicate).unwrap();
    let refusal = seal(&statement, &key).expect_err("oversized statement must not be sealed");
    assert_eq!(refusal.code, "PAYLOAD_NOT_ADMITTED");
}
#[test]
fn predicate_value_conversion_preserves_literal_number_objects() {
    use omega_kernel::receipt_envelope::Predicate;
    let bytes =
        br#"{"nested":[{"\u0024serde_json::private::Number":"1.5"}],"integer":9007199254740991}"#;
    let predicate = Predicate::from_json_bytes(bytes).unwrap();
    let value = predicate.to_json_value();
    assert!(value["nested"][0].is_object());
    assert_eq!(value["integer"].as_i64(), Some(9007199254740991));
    let rebuilt = Predicate::from_json_bytes(&serde_json::to_vec(&value).unwrap()).unwrap();
    assert_eq!(
        predicate.canonical_bytes().unwrap(),
        rebuilt.canonical_bytes().unwrap()
    );
}
