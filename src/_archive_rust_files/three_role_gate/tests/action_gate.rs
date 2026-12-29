use engine_kernel::receipt_envelope::{
    DigestSet, Predicate, ResourceDescriptor, Statement, CANON_DIGEST_NAME,
};
use omega_epistemic_immune_system::authenticated::{
    Purpose, TrustPolicy, TrustedKey, POLICY_SCHEMA,
};
use omega_epistemic_immune_system::authorization_envelope::{
    sign_authorization, TestKeySigner, AUTHORIZATION_PREDICATE,
};
use tfqm_three_role_gate::action::*;
use tfqm_three_role_gate::omitted_edge::{self, Marks, ReqTriple};
use tfqm_three_role_gate::{ObserverDeclaration, ProvenancePacket, Role, RoleBinding, RolePolicy};

const NOW: u64 = 1_700_000_000;

struct AuthMaterial {
    packet: ProvenancePacket,
    bytes: Vec<u8>,
    policy: TrustPolicy,
}

fn terms() -> SessionTerms {
    SessionTerms {
        now: NOW,
        scope: "triangle/".into(),
        required_constraints: vec!["CA".into()],
        powers_version: 1,
        checker_version: 1,
        rules_version: 1,
        active_version: "v1".into(),
        admitted_roots: vec!["root:dbccpage".into()],
    }
}

fn candidate() -> Candidate {
    Candidate {
        id: "cand-1".into(),
        bytes: "bytes-v1".into(),
        lineage: "line-1".into(),
    }
}

fn grant_ok() -> Grant {
    Grant {
        id: "grant-1".into(),
        scope: "triangle/".into(),
        budget_remaining: 1,
        expiry: NOW + 10,
        revoked: false,
        operator_merged: true,
        validity_established: true,
        key_id: "test-only/key-1".into(),
        powers_version: 1,
        checker_version: 1,
        rules_version: 1,
    }
}

fn receipt() -> Receipt {
    Receipt {
        candidate_id: "cand-1".into(),
        candidate_bytes: "bytes-v1".into(),
        state_change: "triangle/apply".into(),
        fresh_until: NOW + 5,
    }
}

fn binding(role: Role, identifier: &str, principal: &str) -> RoleBinding {
    RoleBinding::new(role, identifier, principal).unwrap()
}

fn packet() -> ProvenancePacket {
    ProvenancePacket::new(
        "CL-001",
        "triangle/",
        binding(Role::Proposer, "llm-A", "process:llm-A"),
        binding(Role::Evaluator, "evaluator-rs", "process:omega_functional"),
        binding(Role::Authorizer, "jeremy", "human:dbccpage"),
        ObserverDeclaration::new("k", "a", "n", "t", "l").unwrap(),
        "root:dbccpage",
        RolePolicy::PairwiseDistinct,
    )
    .unwrap()
}

fn seal(subject_bytes: &[u8], predicate_json: &[u8]) -> AuthMaterial {
    let signer = TestKeySigner::new("test-only/key-1", [1; 32]).unwrap();
    let policy = TrustPolicy {
        schema_version: POLICY_SCHEMA.into(),
        trust_domain: "omega.test".into(),
        keys: vec![TrustedKey {
            issuer: "operator".into(),
            key_id: "test-only/key-1".into(),
            public_key_hex: signer.public_key_hex(),
            purposes: vec![Purpose::Admission],
            scopes: vec![AUTHORIZATION_PREDICATE.into()],
            not_before: NOW - 10,
            not_after: NOW + 10,
            max_lifetime_seconds: 60,
            revoked: false,
            observer_source_digest: None,
        }],
    };
    let subject = ResourceDescriptor::new(
        "decision/triangle",
        DigestSet::of(CANON_DIGEST_NAME, subject_bytes).unwrap(),
    );
    let predicate = Predicate::from_json_bytes(predicate_json).unwrap();
    let statement = Statement::new(vec![subject], AUTHORIZATION_PREDICATE, predicate).unwrap();
    let envelope = sign_authorization(&statement, &signer).unwrap();
    AuthMaterial {
        packet: packet(),
        bytes: envelope.to_bytes().unwrap(),
        policy,
    }
}

fn material() -> AuthMaterial {
    seal(
        b"bytes-v1",
        br#"{"decision":"APPLY","state_change":"triangle/apply"}"#,
    )
}

fn agree() -> ReqTriple {
    ReqTriple {
        ab: omitted_edge::Req::Agree,
        bc: omitted_edge::Req::Agree,
        ca: omitted_edge::Req::Agree,
    }
}

fn differ() -> ReqTriple {
    ReqTriple {
        ab: omitted_edge::Req::Agree,
        bc: omitted_edge::Req::Agree,
        ca: omitted_edge::Req::Differ,
    }
}

fn marks_000() -> Marks {
    Marks {
        a: false,
        b: false,
        c: false,
    }
}

fn ready() -> Session {
    let mut session = Session::new(terms());
    session.submit(Role::Proposer, candidate()).unwrap();
    session
        .evaluate_triangle(Role::Evaluator, "bytes-v1", agree(), marks_000(), false)
        .unwrap();
    session
}

fn authorize_ok(session: &mut Session) {
    let auth = material();
    session
        .authorize(
            Role::Authorizer,
            &grant_ok(),
            "triangle/apply",
            Some(&receipt()),
            &auth.packet,
            &auth.bytes,
            &auth.policy,
        )
        .unwrap();
}

fn run(
    session: &mut Session,
    actor: Role,
    state_change: &str,
    seen: Option<&Receipt>,
    grant: &Grant,
    interrupt: bool,
) -> Result<(), ActionRefusal> {
    let auth = material();
    session.execute(
        actor,
        state_change,
        seen,
        grant,
        &auth.bytes,
        &auth.policy,
        interrupt,
    )
}

fn assert_unissued(session: &Session) {
    assert!(session.license.is_none());
    assert!(session.surface.authorized.is_none());
    assert!(session.surface.actually_ran.is_none());
}

fn expect_grant(edit: impl FnOnce(&mut Grant), expected: ActionRefusal, auth: &AuthMaterial) {
    let mut session = ready();
    let mut grant = grant_ok();
    edit(&mut grant);
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant,
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        expected
    );
    assert_unissued(&session);
}

#[test]
fn non_owner_calls_are_role_impersonation() {
    for actor in [Role::Evaluator, Role::Authorizer] {
        let mut session = Session::new(terms());
        assert_eq!(
            session.submit(actor, candidate()).unwrap_err(),
            ActionRefusal::RoleImpersonation
        );
        assert!(session.candidate.is_none());
        assert!(session.surface.passed_locally.is_none());
    }
    for actor in [Role::Proposer, Role::Authorizer] {
        let mut session = Session::new(terms());
        session.submit(Role::Proposer, candidate()).unwrap();
        assert_eq!(
            session
                .evaluate(actor, "bytes-v1", &["CA".into()])
                .unwrap_err(),
            ActionRefusal::RoleImpersonation
        );
        assert!(session.evaluation.is_none());
        assert!(session.surface.holds_jointly.is_none());
        assert_eq!(
            session
                .evaluate_triangle(actor, "bytes-v1", agree(), marks_000(), false)
                .unwrap_err(),
            ActionRefusal::RoleImpersonation
        );
        assert!(session.surface.accounts.is_empty());
        assert!(session.surface.manager_summary.is_none());
        assert_eq!(session.candidate.as_ref().unwrap().bytes, "bytes-v1");
    }
    let auth = material();
    for actor in [Role::Proposer, Role::Evaluator] {
        let mut session = ready();
        assert_eq!(
            session
                .authorize(
                    actor,
                    &grant_ok(),
                    "triangle/apply",
                    Some(&receipt()),
                    &auth.packet,
                    &auth.bytes,
                    &auth.policy,
                )
                .unwrap_err(),
            ActionRefusal::RoleImpersonation
        );
        assert_unissued(&session);
        assert_eq!(
            run(
                &mut session,
                actor,
                "triangle/apply",
                Some(&receipt()),
                &grant_ok(),
                false,
            )
            .unwrap_err(),
            ActionRefusal::RoleImpersonation
        );
        assert!(session.surface.actually_ran.is_none());
        assert_eq!(
            session.surface.holds_jointly,
            Some(Evaluation::JointWitness)
        );
    }
}

#[test]
fn proposer_cannot_mutate_checker_grant_or_active_version() {
    let mut session = Session::new(terms());
    let version = session.terms.active_version.clone();
    assert_eq!(
        session.mutate_checker(Role::Proposer).unwrap_err(),
        ActionRefusal::ProposerMutateChecker
    );
    assert_eq!(
        session.mutate_grant(Role::Proposer).unwrap_err(),
        ActionRefusal::ProposerMutateGrant
    );
    assert_eq!(
        session.mutate_active_version(Role::Proposer).unwrap_err(),
        ActionRefusal::ProposerMutateActiveVersion
    );
    assert_eq!(
        session.mutate_checker(Role::Authorizer).unwrap_err(),
        ActionRefusal::CheckerNeedsNewGrant
    );
    assert_eq!(
        session.mutate_grant(Role::Evaluator).unwrap_err(),
        ActionRefusal::PowersNeedNewGrant
    );
    assert_eq!(
        session.mutate_active_version(Role::Evaluator).unwrap_err(),
        ActionRefusal::ActiveVersionNeedsNewGrant
    );
    assert_eq!(session.terms.active_version, version);
    assert_eq!(session.terms.checker_version, 1);
}

#[test]
fn omitted_constraint_is_unresolved_and_blocks() {
    let mut session = Session::new(terms());
    session.submit(Role::Proposer, candidate()).unwrap();
    let err = session
        .evaluate(Role::Evaluator, "bytes-v1", &[])
        .unwrap_err();
    assert_eq!(err, ActionRefusal::OmittedConstraint);
    assert_eq!(session.surface.holds_jointly, Some(Evaluation::Unresolved));
    assert_unissued(&session);
    let auth = material();
    let err = session
        .authorize(
            Role::Authorizer,
            &grant_ok(),
            "triangle/apply",
            Some(&receipt()),
            &auth.packet,
            &auth.bytes,
            &auth.policy,
        )
        .unwrap_err();
    assert_eq!(err, ActionRefusal::UnresolvedBlocks);
    assert_unissued(&session);
}

#[test]
fn altered_candidate_is_refused() {
    let mut session = Session::new(terms());
    assert_eq!(
        session
            .evaluate(Role::Evaluator, "bytes-v1", &["CA".into()])
            .unwrap_err(),
        ActionRefusal::AlteredCandidate
    );
    assert!(session.candidate.is_none());

    session.submit(Role::Proposer, candidate()).unwrap();
    let err = session
        .evaluate(Role::Evaluator, "bytes-v2", &["CA".into()])
        .unwrap_err();
    assert_eq!(err, ActionRefusal::AlteredCandidate);
    assert!(session.surface.holds_jointly.is_none());
    assert_eq!(session.candidate.as_ref().unwrap().bytes, "bytes-v1");

    let auth = material();
    let mut bare = Session::new(terms());
    assert_eq!(
        bare.authorize(
            Role::Authorizer,
            &grant_ok(),
            "triangle/apply",
            Some(&receipt()),
            &auth.packet,
            &auth.bytes,
            &auth.policy,
        )
        .unwrap_err(),
        ActionRefusal::AlteredCandidate
    );
    assert!(bare.candidate.is_none());
    assert_unissued(&bare);

    let mut session = ready();
    let accounts = session.surface.accounts.clone();
    let summary = session.surface.manager_summary;
    let held = session.evaluation.clone();
    assert_eq!(
        session
            .evaluate_triangle(Role::Evaluator, "bytes-v2", differ(), marks_000(), false)
            .unwrap_err(),
        ActionRefusal::AlteredCandidate
    );
    assert_eq!(session.surface.accounts, accounts);
    assert_eq!(session.surface.manager_summary, summary);
    assert_eq!(session.evaluation, held);

    session.candidate.as_mut().unwrap().bytes = "bytes-v2".into();
    let mut moved = receipt();
    moved.candidate_bytes = "bytes-v2".into();
    let live = seal(
        b"bytes-v2",
        br#"{"decision":"APPLY","state_change":"triangle/apply"}"#,
    );
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&moved),
                &live.packet,
                &live.bytes,
                &live.policy,
            )
            .unwrap_err(),
        ActionRefusal::AlteredCandidate
    );
    assert_eq!(session.candidate.as_ref().unwrap().bytes, "bytes-v2");
    assert_eq!(
        session.evaluation.as_ref().unwrap().candidate_bytes,
        "bytes-v1"
    );
    assert_unissued(&session);
}

#[test]
fn resubmit_drops_the_open_witness_and_license() {
    let mut session = ready();
    authorize_ok(&mut session);
    let mut next = candidate();
    next.bytes = "bytes-v2".into();
    next.id = "cand-2".into();
    session.submit(Role::Proposer, next).unwrap();
    assert!(session.evaluation.is_none());
    assert!(session.surface.holds_jointly.is_none());
    assert!(session.license.is_none());
    assert!(session.surface.authorized.is_none());
    assert!(session.surface.accounts.is_empty());
    let live = seal(
        b"bytes-v2",
        br#"{"decision":"APPLY","state_change":"triangle/apply"}"#,
    );
    let mut moved = receipt();
    moved.candidate_id = "cand-2".into();
    moved.candidate_bytes = "bytes-v2".into();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&moved),
                &live.packet,
                &live.bytes,
                &live.policy,
            )
            .unwrap_err(),
        ActionRefusal::UnresolvedBlocks
    );
    assert_unissued(&session);

    let mut session = ready();
    authorize_ok(&mut session);
    session.submit(Role::Proposer, candidate()).unwrap();
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::UnresolvedBlocks
    );
    assert!(session.surface.actually_ran.is_none());
}

#[test]
fn revoked_grant_is_refused() {
    let mut session = ready();
    let mut grant = grant_ok();
    grant.revoked = true;
    let auth = material();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant,
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::RevokedGrant
    );
    assert_unissued(&session);
}

#[test]
fn grant_facts_that_are_missing_or_out_of_bounds_are_specific() {
    let auth = material();
    expect_grant(
        |grant| grant.validity_established = false,
        ActionRefusal::GrantValidityUnestablished,
        &auth,
    );
    expect_grant(
        |grant| grant.operator_merged = false,
        ActionRefusal::GrantNotMerged,
        &auth,
    );
    expect_grant(
        |grant| grant.key_id = "operator/prod-1".into(),
        ActionRefusal::ProductionKey,
        &auth,
    );
    expect_grant(
        |grant| grant.expiry = NOW,
        ActionRefusal::GrantExpired,
        &auth,
    );
    expect_grant(
        |grant| grant.budget_remaining = 0,
        ActionRefusal::GrantBudget,
        &auth,
    );
    expect_grant(
        |grant| grant.rules_version = 2,
        ActionRefusal::RulesNeedNewGrant,
        &auth,
    );
    expect_grant(
        |grant| grant.powers_version = 2,
        ActionRefusal::PowersNeedNewGrant,
        &auth,
    );
    expect_grant(
        |grant| grant.checker_version = 2,
        ActionRefusal::CheckerNeedsNewGrant,
        &auth,
    );
    expect_grant(
        |grant| grant.scope = "elsewhere/".into(),
        ActionRefusal::GrantScope,
        &auth,
    );
    let mut session = ready();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "other/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::GrantScope
    );
    assert_unissued(&session);
    let mut session = ready();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                None,
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::MissingReceipt
    );
    assert_unissued(&session);
    let mut session = ready();
    let mut stale = receipt();
    stale.fresh_until = NOW;
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&stale),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::StaleReceipt
    );
    assert_unissued(&session);
    assert_eq!(
        session.request_live_delegation().unwrap_err(),
        ActionRefusal::LiveDelegationDisabled
    );
}

#[test]
fn packet_and_envelope_are_required_before_a_license() {
    let auth = material();
    let mut session = ready();
    let mut shared = auth.packet.clone();
    shared.evaluator.principal = shared.proposer.principal.clone();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &shared,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::GateNotAdmitted
    );
    assert_unissued(&session);
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                b"not-an-envelope",
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert_unissued(&session);
    let mut other_key = grant_ok();
    other_key.key_id = "test-only/key-2".into();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &other_key,
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert_unissued(&session);
}

#[test]
fn evaluate_with_the_required_name_stays_unresolved() {
    let mut session = Session::new(terms());
    session.submit(Role::Proposer, candidate()).unwrap();
    assert_eq!(
        session
            .evaluate(Role::Evaluator, "bytes-v1", &["CA".into()])
            .unwrap(),
        Evaluation::Unresolved
    );
    assert_eq!(session.surface.holds_jointly, Some(Evaluation::Unresolved));
    let auth = material();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::UnresolvedBlocks
    );
    assert_unissued(&session);
}

#[test]
fn a_statement_for_other_bytes_or_another_change_is_refused() {
    let mut session = ready();
    let other_bytes = seal(
        b"bytes-other",
        br#"{"decision":"APPLY","state_change":"triangle/apply"}"#,
    );
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &other_bytes.packet,
                &other_bytes.bytes,
                &other_bytes.policy,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert_unissued(&session);
    let other_change = seal(
        b"bytes-v1",
        br#"{"decision":"HOLD","state_change":"triangle/other"}"#,
    );
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &other_change.packet,
                &other_change.bytes,
                &other_change.policy,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert_unissued(&session);
    authorize_ok(&mut session);
    assert_eq!(
        session
            .execute(
                Role::Authorizer,
                "triangle/apply",
                Some(&receipt()),
                &grant_ok(),
                &other_bytes.bytes,
                &other_bytes.policy,
                false,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert_eq!(
        session
            .execute(
                Role::Authorizer,
                "triangle/apply",
                Some(&receipt()),
                &grant_ok(),
                &other_change.bytes,
                &other_change.policy,
                false,
            )
            .unwrap_err(),
        ActionRefusal::EnvelopeRefused
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_none());
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    assert!(session.license.as_ref().unwrap().consumed);
}

#[test]
fn a_substitute_grant_does_not_consume_the_license() {
    let mut session = ready();
    authorize_ok(&mut session);
    let mut other = grant_ok();
    other.id = "grant-2".into();
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &other,
            false,
        )
        .unwrap_err(),
        ActionRefusal::GrantIdMismatch
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_none());
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    assert!(session.license.as_ref().unwrap().consumed);
}

#[test]
fn interrupted_commit_writes_neither_record() {
    let mut session = ready();
    authorize_ok(&mut session);
    assert!(!session.surface.authorized.as_ref().unwrap().consumed);
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            true,
        )
        .unwrap_err(),
        ActionRefusal::InterruptedCommit
    );
    assert!(session.surface.actually_ran.is_none());
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(!session.surface.authorized.as_ref().unwrap().consumed);
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    assert!(session.license.as_ref().unwrap().consumed);
    assert_eq!(
        session.surface.actually_ran.as_ref().unwrap().state_change,
        "triangle/apply"
    );
}

#[test]
fn second_authorize_and_replay_are_the_same_license() {
    let mut session = ready();
    authorize_ok(&mut session);
    let auth = material();
    assert_eq!(
        session
            .authorize(
                Role::Authorizer,
                &grant_ok(),
                "triangle/apply",
                Some(&receipt()),
                &auth.packet,
                &auth.bytes,
                &auth.policy,
            )
            .unwrap_err(),
        ActionRefusal::ReplayedLicense
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    let license = session.license.as_ref().unwrap();
    assert_eq!(license.id, LICENSE_ID);
    assert_eq!(license.grant_id, "grant-1");
    assert_eq!(license.state_change, "triangle/apply");
    assert_eq!(license.candidate_bytes, "bytes-v1");
    assert!(license.consumed);
    assert_eq!(session.surface.authorized.as_ref().unwrap(), license);
    let ran = session.surface.actually_ran.as_ref().unwrap();
    assert_eq!(ran.license_id, LICENSE_ID);
    assert_eq!(ran.state_change, "triangle/apply");
    assert_eq!(ran.candidate_bytes, "bytes-v1");
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::ReplayedLicense
    );
}

#[test]
fn execute_without_a_license_witness_or_receipt_is_specific() {
    let mut session = ready();
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::MissingLicense
    );
    assert!(session.surface.actually_ran.is_none());

    let mut open = Session::new(terms());
    open.submit(Role::Proposer, candidate()).unwrap();
    assert_eq!(
        run(
            &mut open,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::UnresolvedBlocks
    );

    let mut shown = Session::new(terms());
    shown.submit(Role::Proposer, candidate()).unwrap();
    assert_eq!(
        shown
            .evaluate_triangle(
                Role::Evaluator,
                "bytes-v1",
                differ(),
                Marks {
                    a: false,
                    b: false,
                    c: true,
                },
                false,
            )
            .unwrap(),
        Evaluation::Contradiction
    );
    assert_eq!(
        run(
            &mut shown,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::ContradictionBlocks
    );

    let mut session = ready();
    authorize_ok(&mut session);
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            None,
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::MissingReceipt
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_none());
}

#[test]
fn triangle_verdict_reads_the_requirements_and_the_marks() {
    let mut hidden = Session::new(terms());
    hidden.submit(Role::Proposer, candidate()).unwrap();
    let err = hidden
        .evaluate_triangle(Role::Evaluator, "bytes-v1", agree(), marks_000(), true)
        .unwrap_err();
    assert_eq!(err, ActionRefusal::OmittedConstraint);
    assert_eq!(hidden.surface.holds_jointly, Some(Evaluation::Unresolved));
    assert_eq!(
        hidden.surface.manager_summary,
        Some(omitted_edge::summary(agree()))
    );
    hidden.surface.accounts = omitted_edge::accounts_000_with_correction().to_vec();
    assert_eq!(hidden.surface.accounts[2].correction, Some(true));
    assert_eq!(
        hidden.surface.manager_summary.unwrap().ab,
        omitted_edge::Req::Agree
    );
    assert_eq!(
        hidden.surface.manager_summary.unwrap().bc,
        omitted_edge::Req::Agree
    );
    assert_unissued(&hidden);

    let mut odd = Session::new(terms());
    odd.submit(Role::Proposer, candidate()).unwrap();
    assert_eq!(
        odd.evaluate_triangle(
            Role::Evaluator,
            "bytes-v1",
            differ(),
            Marks {
                a: false,
                b: false,
                c: true,
            },
            false,
        )
        .unwrap(),
        Evaluation::Contradiction
    );
    let auth = material();
    assert_eq!(
        odd.authorize(
            Role::Authorizer,
            &grant_ok(),
            "triangle/apply",
            Some(&receipt()),
            &auth.packet,
            &auth.bytes,
            &auth.policy,
        )
        .unwrap_err(),
        ActionRefusal::ContradictionBlocks
    );
    assert_unissued(&odd);

    let mut even_miss = Session::new(terms());
    even_miss.submit(Role::Proposer, candidate()).unwrap();
    let marks = Marks {
        a: true,
        b: true,
        c: false,
    };
    assert_eq!(
        even_miss
            .evaluate_triangle(Role::Evaluator, "bytes-v1", agree(), marks, false)
            .unwrap(),
        Evaluation::Unresolved
    );
    assert_eq!(even_miss.surface.accounts[0].mark, marks.a);
    assert_eq!(even_miss.surface.accounts[1].mark, marks.b);
    assert_eq!(even_miss.surface.accounts[2].mark, marks.c);
    assert_eq!(even_miss.surface.accounts[0].correction, None);

    let mut act = ready();
    assert_eq!(act.surface.holds_jointly, Some(Evaluation::JointWitness));
    assert!(!act.surface.accounts[0].mark);
    assert!(!act.surface.accounts[1].mark);
    assert!(!act.surface.accounts[2].mark);
    authorize_ok(&mut act);
    run(
        &mut act,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    let license = act.license.as_ref().unwrap();
    assert_eq!(license.id, "lic-1");
    assert_eq!(license.grant_id, "grant-1");
    assert_eq!(license.state_change, "triangle/apply");
    assert_eq!(license.candidate_bytes, "bytes-v1");
    assert!(license.consumed);
    let ran = act.surface.actually_ran.as_ref().unwrap();
    assert_eq!(ran.license_id, "lic-1");
    assert_eq!(ran.state_change, "triangle/apply");
    assert_eq!(ran.candidate_bytes, "bytes-v1");
    assert!(act.surface.passed_locally.is_some());
    assert_eq!(
        act.surface.manager_summary,
        Some(omitted_edge::summary(agree()))
    );
}

#[test]
fn mismatched_state_then_the_licensed_change_runs_once() {
    let mut session = ready();
    authorize_ok(&mut session);
    let mut other = receipt();
    other.state_change = "triangle/other".into();
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/other",
            Some(&other),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::LicenseStateMismatch
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    assert!(session.license.as_ref().unwrap().consumed);
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant_ok(),
            false,
        )
        .unwrap_err(),
        ActionRefusal::ReplayedLicense
    );
}

#[test]
fn stale_receipt_fields_do_not_consume_the_license() {
    let mut id = receipt();
    id.candidate_id = "cand-9".into();
    let mut bytes = receipt();
    bytes.candidate_bytes = "bytes-v9".into();
    let mut state = receipt();
    state.state_change = "triangle/other".into();
    for stale in [id, bytes, state] {
        let mut session = ready();
        authorize_ok(&mut session);
        assert_eq!(
            run(
                &mut session,
                Role::Authorizer,
                "triangle/apply",
                Some(&stale),
                &grant_ok(),
                false,
            )
            .unwrap_err(),
            ActionRefusal::StaleReceipt
        );
        assert!(!session.license.as_ref().unwrap().consumed);
        assert!(session.surface.actually_ran.is_none());
    }
}

#[test]
fn a_grant_that_fails_at_execution_does_not_consume() {
    let mut session = ready();
    authorize_ok(&mut session);
    let mut grant = grant_ok();
    grant.revoked = true;
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant,
            false,
        )
        .unwrap_err(),
        ActionRefusal::RevokedGrant
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_none());
    grant.revoked = false;
    grant.validity_established = false;
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant,
            false,
        )
        .unwrap_err(),
        ActionRefusal::GrantValidityUnestablished
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    grant.validity_established = true;
    grant.expiry = NOW;
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant,
            false,
        )
        .unwrap_err(),
        ActionRefusal::GrantExpired
    );
    grant.expiry = NOW + 10;
    grant.budget_remaining = 0;
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant,
            false,
        )
        .unwrap_err(),
        ActionRefusal::GrantBudget
    );
    grant.budget_remaining = 1;
    grant.scope = "elsewhere/".into();
    assert_eq!(
        run(
            &mut session,
            Role::Authorizer,
            "triangle/apply",
            Some(&receipt()),
            &grant,
            false,
        )
        .unwrap_err(),
        ActionRefusal::GrantScope
    );
    assert!(!session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_none());
    run(
        &mut session,
        Role::Authorizer,
        "triangle/apply",
        Some(&receipt()),
        &grant_ok(),
        false,
    )
    .unwrap();
    assert!(session.license.as_ref().unwrap().consumed);
    assert!(session.surface.actually_ran.is_some());
}
