//! ENV-02 acceptance: the signed capability registry, its layout policy, the
//! tier rules and revocation as a registry verb.
//! AuthorityEffect: None.

use omega_epistemic_immune_system::authenticated::{
    Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA,
};
use omega_epistemic_immune_system::authorization_envelope::TestKeySigner;
use omega_epistemic_immune_system::capability_registry::{
    capability_digest, listing_due, seal_registry, tool_id, tool_tier, verify_registry,
    CapabilityEntry, CapabilityKind, LayoutRule, Registry, Role, Tier, ToolListing,
    VerifiedRegistry, DIGEST_MISMATCH, REGISTRY_PREDICATE,
};
use engine_kernel::receipt_envelope::{
    seal, DigestSet, IdentityKind, Predicate, ResourceDescriptor, Statement, CANON_DIGEST_NAME,
    RAW_SHA256,
};
use serde_json::json;

const NOW: u64 = 1_700_000_000;
const EVIDENCE: &str = "omega-evidence/v1";
const EVALUATION: &str = "omega-evaluation/v1";

fn signer(seed: u8, name: &str) -> TestKeySigner {
    TestKeySigner::new(format!("test-only/{name}"), [seed; 32]).unwrap()
}

fn listing(description: &str) -> ToolListing {
    ToolListing {
        name: "read_file".into(),
        description: description.into(),
        input_schema: json!({"type":"object","properties":{"path":{"type":"string"}}}),
        output_schema: None,
        annotations: Some(json!({"readOnlyHint": true, "openWorldHint": false})),
    }
}

fn entry(id: &str, kind: CapabilityKind, digest: String, tier: Tier) -> CapabilityEntry {
    CapabilityEntry {
        capability_id: id.into(),
        kind,
        source_revision: "rev-1".into(),
        capability_digest: digest,
        tier,
        scopes: vec!["context".into()],
        predicate_types: vec![],
        signer_key_id: None,
        public_key_hex: None,
        max_calls_per_run: 4,
        not_before: NOW - 100,
        not_after: NOW + 100,
        revoked: false,
    }
}

fn digest_of(text: &str) -> String {
    format!(
        "{CANON_DIGEST_NAME}:{}",
        DigestSet::of(CANON_DIGEST_NAME, text.as_bytes())
            .unwrap()
            .get(CANON_DIGEST_NAME)
            .unwrap()
    )
}

fn signing(mut e: CapabilityEntry, key: &TestKeySigner, predicate: &str) -> CapabilityEntry {
    use engine_kernel::receipt_envelope::DsseSigner;
    e.signer_key_id = Some(key.keyid().into());
    e.public_key_hex = Some(key.public_key_hex());
    e.predicate_types = vec![predicate.into()];
    e
}

struct Fixture {
    registry: Registry,
    evidence_key: TestKeySigner,
    evaluation_key: TestKeySigner,
}

fn fixture() -> Fixture {
    let evidence_key = signer(11, "evidence");
    let evaluation_key = signer(12, "evaluation");
    let tool = tool_id("files", "read_file").unwrap();
    let entries = vec![
        entry(
            "checker.alpha",
            CapabilityKind::Checker,
            digest_of("alpha"),
            Tier::ReadOnly,
        ),
        entry(
            "checker.expired",
            CapabilityKind::Checker,
            digest_of("old"),
            Tier::ReadOnly,
        ),
        entry(
            "checker.revoked",
            CapabilityKind::Checker,
            digest_of("bad"),
            Tier::ReadOnly,
        ),
        signing(
            entry(
                "checker.evidence",
                CapabilityKind::Checker,
                digest_of("ev"),
                Tier::ReadOnly,
            ),
            &evidence_key,
            EVIDENCE,
        ),
        signing(
            entry(
                "judge.evaluation",
                CapabilityKind::Judge,
                digest_of("eval"),
                Tier::ReadOnly,
            ),
            &evaluation_key,
            EVALUATION,
        ),
        entry(
            &tool,
            CapabilityKind::Tool,
            capability_digest(&listing("Read a file")).unwrap(),
            Tier::ReadOnly,
        ),
    ];
    let mut entries = entries;
    entries.sort_by(|a, b| a.capability_id.cmp(&b.capability_id));
    for e in &mut entries {
        if e.capability_id == "checker.expired" {
            e.not_after = NOW - 1;
            e.not_before = NOW - 50;
        }
        if e.capability_id == "checker.revoked" {
            e.revoked = true;
        }
    }
    let layout = vec![
        LayoutRule {
            role: Role::Evidence,
            predicate_type: EVIDENCE.into(),
            signer_capability_id: "checker.evidence".into(),
        },
        LayoutRule {
            role: Role::Evaluation,
            predicate_type: EVALUATION.into(),
            signer_capability_id: "judge.evaluation".into(),
        },
    ];
    Fixture {
        registry: Registry::new(1, entries, layout).unwrap(),
        evidence_key,
        evaluation_key,
    }
}

fn operator_policy(key: &TestKeySigner) -> TrustPolicy {
    use engine_kernel::receipt_envelope::DsseSigner;
    TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: key.keyid().into(),
            public_key_hex: key.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![REGISTRY_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    }
}

fn verified(registry: &Registry) -> VerifiedRegistry {
    let held = signer(1, "registry-held");
    let bytes = seal_registry(registry, &held).unwrap().to_bytes().unwrap();
    verify_registry(&bytes, &operator_policy(&held), NOW).unwrap()
}

#[test]
fn signed_registry_round_trips_with_a_set_digest() {
    let f = fixture();
    let v = verified(&f.registry);
    assert_eq!(v.registry, f.registry);
    assert_eq!(v.set_digest, f.registry.set_digest().unwrap());
    assert!(v.set_digest.starts_with("omegaCanonJcsUtf16v1_sha256:"));
}

#[test]
fn registry_signed_by_a_key_outside_the_policy_is_refused() {
    let f = fixture();
    let held = signer(1, "registry-held");
    let other = signer(2, "registry-other");
    let bytes = seal_registry(&f.registry, &other)
        .unwrap()
        .to_bytes()
        .unwrap();
    let r = verify_registry(&bytes, &operator_policy(&held), NOW).unwrap_err();
    assert!(r.message.contains("CAPABILITY_REGISTRY_UNKNOWN_KEY"), "{r}");
}

#[test]
fn break_unknown_revoked_expired_checker_refused() {
    let f = fixture();
    let reg = &f.registry;
    assert!(reg
        .admit("checker.alpha", CapabilityKind::Checker, NOW)
        .is_ok());
    assert_eq!(
        reg.admit("checker.nobody", CapabilityKind::Checker, NOW)
            .unwrap_err()
            .code,
        "CAPABILITY_UNKNOWN"
    );
    assert_eq!(
        reg.admit("checker.revoked", CapabilityKind::Checker, NOW)
            .unwrap_err()
            .code,
        "CAPABILITY_REVOKED"
    );
    assert_eq!(
        reg.admit("checker.expired", CapabilityKind::Checker, NOW)
            .unwrap_err()
            .code,
        "CAPABILITY_EXPIRED"
    );
    assert_eq!(
        reg.admit("checker.alpha", CapabilityKind::Judge, NOW)
            .unwrap_err()
            .code,
        "CAPABILITY_KIND"
    );
}

fn sealed(key: &TestKeySigner, predicate_type: &str, subject: ResourceDescriptor) -> Vec<u8> {
    let predicate = Predicate::from_json_bytes(br#"{"result":"ok"}"#).unwrap();
    let statement = Statement::new(vec![subject], predicate_type, predicate).unwrap();
    seal(&statement, key).unwrap().to_bytes().unwrap()
}

fn subject() -> ResourceDescriptor {
    ResourceDescriptor::new(
        "candidate",
        DigestSet::of(CANON_DIGEST_NAME, b"candidate").unwrap(),
    )
}

#[test]
fn evaluation_signed_by_the_evidence_signer_is_refused_by_the_layout() {
    let f = fixture();
    let v = verified(&f.registry);
    let evidence = sealed(&f.evidence_key, EVIDENCE, subject());
    let receipt = v.verify_role(Role::Evidence, &evidence, NOW).unwrap();
    let link = receipt.link(IdentityKind::Custody).digest;
    let evidence_ref = ResourceDescriptor::new(
        "evidence",
        DigestSet::new([(
            RAW_SHA256.to_owned(),
            link.trim_start_matches("sha256:").to_owned(),
        )])
        .unwrap(),
    );
    // The right signer, chained by digest: accepted.
    let evaluation = sealed(&f.evaluation_key, EVALUATION, evidence_ref.clone());
    assert_eq!(
        v.verify_chain(
            &[(Role::Evidence, &evidence), (Role::Evaluation, &evaluation)],
            NOW
        )
        .unwrap()
        .len(),
        2
    );
    // An evaluation predicate signed by the evidence signer: refused.
    let forged = sealed(&f.evidence_key, EVALUATION, evidence_ref);
    let r = v.verify_role(Role::Evaluation, &forged, NOW).unwrap_err();
    assert!(r.message.contains("CAPABILITY_LAYOUT_SIGNER"), "{r}");
    // The right signer but not chained to the evidence envelope: refused.
    let unchained = sealed(&f.evaluation_key, EVALUATION, subject());
    let r = v
        .verify_chain(
            &[(Role::Evidence, &evidence), (Role::Evaluation, &unchained)],
            NOW,
        )
        .unwrap_err();
    assert_eq!(r.code, "CAPABILITY_LAYOUT_CHAIN");
    // Roles out of order: refused.
    let r = v
        .verify_chain(&[(Role::Evaluation, &evaluation)], NOW)
        .unwrap_err();
    assert_eq!(r.code, "CAPABILITY_LAYOUT_ORDER");
}

#[test]
fn one_byte_description_change_is_a_digest_mismatch() {
    let f = fixture();
    assert!(f
        .registry
        .check_listing("files", &listing("Read a file"), NOW)
        .is_ok());
    let r = f
        .registry
        .check_listing("files", &listing("Read a file!"), NOW)
        .unwrap_err();
    assert_eq!(r.code, DIGEST_MISMATCH);
    assert!(listing_due(1_000, 1_500, 500));
    assert!(!listing_due(1_000, 1_499, 500));
}

#[test]
fn read_only_hint_never_relaxes_a_tier() {
    let mut l = listing("Delete things");
    l.annotations = Some(json!({"readOnlyHint": true, "openWorldHint": false}));
    assert_eq!(
        tool_tier(&l, Some(Tier::Compensable)).unwrap(),
        Tier::Compensable
    );
    l.annotations =
        Some(json!({"readOnlyHint": true, "destructiveHint": true, "openWorldHint": false}));
    assert_eq!(
        tool_tier(&l, Some(Tier::ReadOnly)).unwrap(),
        Tier::Irreversible
    );
    l.annotations = Some(json!({"readOnlyHint": true, "openWorldHint": false}));
    assert_eq!(
        tool_tier(&l, None).unwrap_err().code,
        "CAPABILITY_TIER_UNDECLARED"
    );
}

#[test]
fn open_world_tool_with_no_declared_tier_is_irreversible() {
    let mut l = listing("Fetch a URL");
    l.annotations = Some(json!({"openWorldHint": true, "readOnlyHint": true}));
    assert_eq!(tool_tier(&l, None).unwrap(), Tier::Irreversible);
    l.annotations = None; // MCP default: open world
    assert_eq!(tool_tier(&l, None).unwrap(), Tier::Irreversible);
}

#[test]
fn a_revoked_id_is_refused_by_the_next_run() {
    let f = fixture();
    let run1 = verified(&f.registry);
    assert!(run1
        .registry
        .admit("checker.alpha", CapabilityKind::Checker, NOW)
        .is_ok());
    let next = f.registry.revoke("checker.alpha").unwrap();
    assert_eq!(next.version, 2);
    assert_ne!(next.set_digest().unwrap(), f.registry.set_digest().unwrap());
    let run2 = verified(&next);
    assert_eq!(
        run2.registry
            .admit("checker.alpha", CapabilityKind::Checker, NOW)
            .unwrap_err()
            .code,
        "CAPABILITY_REVOKED"
    );
}

#[test]
fn malformed_registries_are_refused() {
    let f = fixture();
    let mut unsorted = f.registry.clone();
    unsorted.entries.reverse();
    assert_eq!(
        unsorted.validate().unwrap_err().code,
        "CAPABILITY_REGISTRY_ORDER"
    );
    let mut bad_tool = f.registry.clone();
    let i = bad_tool
        .entries
        .iter()
        .position(|e| e.kind == CapabilityKind::Tool)
        .unwrap();
    bad_tool.entries[i].capability_id = "read_file".into();
    bad_tool
        .entries
        .sort_by(|a, b| a.capability_id.cmp(&b.capability_id));
    assert_eq!(bad_tool.validate().unwrap_err().code, "CAPABILITY_ID");
    let mut bad_layout = f.registry.clone();
    bad_layout.layout[1].predicate_type = EVIDENCE.into();
    assert_eq!(bad_layout.validate().unwrap_err().code, "CAPABILITY_LAYOUT");
    assert!(tool_id("a/b", "c").is_err());
}
