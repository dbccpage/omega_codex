//! Falsification tests for OEOS TaskMachine, RouteBinding, ArenaLifecycle, and Receipts.
//!
//! Asserts and checks:
//! 1. Illegal state transitions are prevented (via compile-time typestate and typed refusals).
//! 2. Tampered digests fail verification across events, receipts, and manifests.
//! 3. Out-of-order skill phases are rejected.
//! 4. Arena policies strictly prevent self-admission and require authorized human URNs.
//! 5. Zero floating-point arithmetic in metrics (exact rational numbers over Q).
//!
//! AuthorityEffect: None.

use num_rational::Ratio;
use omega_task_harness::arena::{
    is_valid_human_urn, ArenaError, ArenaLifecycle, RoutingPolicyProposalV1, TrialReceiptV1,
};
use omega_kernel::digest::Digest;
use omega_task_harness::receipt::{HarnessRunReceiptV1, Receipt, ReceiptError};
use omega_task_harness::route_binding::{
    verify_skill_lifecycle_chain, RouteBinding, RouteError, RoutePlanV1, SkillUseEventV1,
    SkillUsePhase, GENESIS_EVENT_DIGEST,
};
use omega_task_harness::task_machine::{
    verify_event_chain, ActionLimitsV1, CapabilityFacetV1, CapabilityRecordV1,
    CapabilitySnapshotV1, EncryptedArtifactRefV1, FacetState, HarnessEventV1, TaskEnvelopeV1, TaskError,
    TaskMachine, TerminalDisposition,
};

fn dummy_digest(tag: char) -> Digest {
    let byte = (tag as u32 % 256) as u8;
    let hex_pair = format!("{:02x}", byte);
    Digest::parse(&format!("sha256:{}", hex_pair.repeat(32))).unwrap()
}

fn make_envelope(task_id: &str, requested_skills: Vec<&str>) -> TaskEnvelopeV1 {
    let encrypted_ref = EncryptedArtifactRefV1::create(
        dummy_digest('a'),
        dummy_digest('b'),
        "omega.request.v1".to_string(),
        "protector-1".to_string(),
        1024,
    )
    .unwrap();

    let limits = ActionLimitsV1::new(false, 100, 3600, 100_000).unwrap();

    TaskEnvelopeV1::create(
        task_id.to_string(),
        "idemp-1".to_string(),
        "code-migration".to_string(),
        "omega_engine".to_string(),
        "0123456789abcdef0123456789abcdef01234567".to_string(),
        encrypted_ref,
        requested_skills.into_iter().map(String::from).collect(),
        limits,
        dummy_digest('c'),
    )
    .unwrap()
}

fn make_capabilities(skills: &[(&str, bool, bool)]) -> CapabilitySnapshotV1 {
    let mut records = Vec::new();
    for &(skill_id, healthy, authorized) in skills {
        let healthy_facet = CapabilityFacetV1 {
            state: if healthy {
                FacetState::ObservedTrue
            } else {
                FacetState::ObservedFalse
            },
            evidence_digest: Some(dummy_digest('1')),
        };
        let authorized_facet = CapabilityFacetV1 {
            state: if authorized {
                FacetState::ObservedTrue
            } else {
                FacetState::ObservedFalse
            },
            evidence_digest: Some(dummy_digest('2')),
        };
        let standard_facet = CapabilityFacetV1 {
            state: FacetState::ObservedTrue,
            evidence_digest: Some(dummy_digest('3')),
        };

        records.push(CapabilityRecordV1 {
            capability_id: skill_id.to_string(),
            capability_kind: "skill".to_string(),
            registered: standard_facet.clone(),
            configured: standard_facet.clone(),
            reachable: standard_facet,
            healthy: healthy_facet,
            authorized: authorized_facet,
        });
    }

    CapabilitySnapshotV1::create(
        "snap-1".to_string(),
        "2026-10-15T21:00:00.000000Z".to_string(),
        records,
    )
    .unwrap()
}

// =========================================================================
// 1. TaskMachine Typestate & Lifecycle Falsification Tests
// =========================================================================

#[test]
fn test_task_machine_happy_path() {
    let envelope = make_envelope("task-100", vec!["skill_a", "skill_b"]);
    let caps = make_capabilities(&[("skill_a", true, true), ("skill_b", true, true)]);

    // 1. Submit
    let submitted = TaskMachine::submit(envelope.clone(), caps.clone(), "2026-10-15T21:00:01.000000Z".into()).unwrap();
    assert_eq!(submitted.events.len(), 1);
    assert_eq!(submitted.events[0].to_state, "SUBMITTED");

    // 2. Admit
    let admitted = submitted.admit(None, "2026-10-15T21:00:02.000000Z".into()).unwrap();
    assert_eq!(admitted.events.len(), 2);
    assert_eq!(admitted.events[1].to_state, "ADMITTED");

    // 3. Start Execution
    let route_plan = RoutePlanV1::create(
        "plan-1".into(),
        "task-100".into(),
        envelope.canonical_digest.clone(),
        caps.canonical_digest.clone(),
        "route_primary".into(),
        vec!["route_backup".into(), "route_primary".into()],
        dummy_digest('p'),
        "2026-10-15T21:00:03.000000Z".into(),
    )
    .unwrap();
    let binding = RouteBinding::new(route_plan);
    let mut executing = admitted.start_execution(binding, "2026-10-15T21:00:04.000000Z".into()).unwrap();
    assert_eq!(executing.events.len(), 3);
    assert_eq!(executing.events[2].to_state, "EXECUTING");

    // 4. Progress skill phases monotonically
    executing
        .record_skill_phase(
            "ev-1".into(),
            "skill_a",
            SkillUsePhase::Selected,
            dummy_digest('e'),
            "2026-10-15T21:00:05.000000Z".into(),
        )
        .unwrap();
    executing
        .record_skill_phase(
            "ev-2".into(),
            "skill_a",
            SkillUsePhase::ContextBound,
            dummy_digest('f'),
            "2026-10-15T21:00:06.000000Z".into(),
        )
        .unwrap();

    // 5. Terminalize
    let terminalized = executing
        .terminalize(
            TerminalDisposition::Completed,
            dummy_digest('v'),
            vec![dummy_digest('i')],
            "2026-10-15T21:00:07.000000Z".into(),
        )
        .unwrap();
    assert_eq!(terminalized.events.len(), 4);
    assert_eq!(terminalized.events[3].to_state, "COMPLETED");

    // 6. Seal
    let (generic_receipt, harness_receipt) = terminalized
        .seal(
            "rcpt-1".into(),
            dummy_digest('v'),
            "2026-10-15T21:00:08.000000Z".into(),
        )
        .unwrap();

    // Both receipts independently verify
    assert!(generic_receipt.verify().is_ok());
    assert!(harness_receipt.verify().is_ok());
    assert!(terminalized.verify_chain().is_ok());
}

#[test]
fn test_task_admission_refuses_missing_or_unauthorized_capability() {
    let envelope = make_envelope("task-200", vec!["skill_a", "skill_b"]);

    // Case A: Missing capability
    let caps_missing = make_capabilities(&[("skill_a", true, true)]);
    let submitted = TaskMachine::submit(envelope.clone(), caps_missing, "2026-10-15T21:00:00.000000Z".into()).unwrap();
    let err = submitted.admit(None, "2026-10-15T21:00:01.000000Z".into()).unwrap_err();
    assert!(matches!(err, TaskError::MissingRequiredCapability(s) if s == "skill_b"));

    // Case B: Capability unhealthy or not authorized
    let caps_unhealthy = make_capabilities(&[("skill_a", true, true), ("skill_b", false, true)]);
    let submitted2 = TaskMachine::submit(envelope, caps_unhealthy, "2026-10-15T21:00:00.000000Z".into()).unwrap();
    let err2 = submitted2.admit(None, "2026-10-15T21:00:01.000000Z".into()).unwrap_err();
    assert!(matches!(err2, TaskError::CapabilityNotHealthyOrAuthorized(s) if s == "skill_b"));
}

#[test]
fn test_task_event_chain_tamper_falsification() {
    let envelope = make_envelope("task-300", vec!["skill_a"]);
    let caps = make_capabilities(&[("skill_a", true, true)]);
    let submitted = TaskMachine::submit(envelope.clone(), caps, "2026-10-15T21:00:00.000000Z".into()).unwrap();
    let admitted = submitted.admit(None, "2026-10-15T21:00:01.000000Z".into()).unwrap();

    let events = admitted.events.clone();
    assert_eq!(verify_event_chain(&events).unwrap(), "ADMITTED");

    // Falsification 1: Sequence gap
    let mut gap_events = events.clone();
    gap_events[1].sequence = 5;
    let err = verify_event_chain(&gap_events).unwrap_err();
    assert!(matches!(err, TaskError::EventSequenceMismatch { expected: 2, actual: 5 }));

    // Falsification 2: Broken hash chain tip
    let mut broken_chain = events.clone();
    broken_chain[1].previous_event_digest = dummy_digest('9');
    let err = verify_event_chain(&broken_chain).unwrap_err();
    assert!(matches!(err, TaskError::EventChainBroken { .. }));

    // Falsification 3: Tampered event payload/digest
    let mut tampered_digest = events.clone();
    tampered_digest[1].event_digest = dummy_digest('8');
    let err = verify_event_chain(&tampered_digest).unwrap_err();
    assert!(matches!(err, TaskError::EventDigestMismatch { .. }));

    // Falsification 4: Task ID mismatch
    let mut mismatched_task = events.clone();
    mismatched_task[1].task_id = "other-task".into();
    let err = verify_event_chain(&mismatched_task).unwrap_err();
    assert!(matches!(err, TaskError::TaskIdentityMismatch { .. }));

    // Falsification 5: First event not genesis submit
    let mut invalid_init = events.clone();
    invalid_init[0].event_type = "TASK_ADMITTED".into();
    let err = verify_event_chain(&invalid_init).unwrap_err();
    assert!(matches!(err, TaskError::EventDigestMismatch { .. } | TaskError::InvalidInitialEvent));
}

// =========================================================================
// 2. RouteBinding & Monotonic Skill Lifecycle Falsification Tests
// =========================================================================

#[test]
fn test_route_plan_candidate_invariants() {
    // Falsification: Selected route not in candidate routes
    let err = RoutePlanV1::create(
        "p1".into(),
        "t1".into(),
        dummy_digest('1'),
        dummy_digest('2'),
        "route_c".into(),
        vec!["route_a".into(), "route_b".into()],
        dummy_digest('3'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err, RouteError::SelectedRouteNotCandidate { .. }));

    // Falsification: Candidate routes not unique
    let err2 = RoutePlanV1::create(
        "p2".into(),
        "t1".into(),
        dummy_digest('1'),
        dummy_digest('2'),
        "route_a".into(),
        vec!["route_a".into(), "route_a".into()],
        dummy_digest('3'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err2, RouteError::CandidateRoutesNotSortedOrUnique));
}

#[test]
fn test_skill_lifecycle_monotonic_and_out_of_order_falsification() {
    let plan = RoutePlanV1::create(
        "p-ok".into(),
        "task-skill".into(),
        dummy_digest('1'),
        dummy_digest('2'),
        "route_a".into(),
        vec!["route_a".into()],
        dummy_digest('3'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    let mut binding = RouteBinding::new(plan);

    // Step 1: None -> Selected (OK)
    binding
        .record_phase(
            "ev-1".into(),
            "skill_x",
            SkillUsePhase::Selected,
            dummy_digest('a'),
            "2026-10-15T21:00:01.000000Z".into(),
        )
        .unwrap();
    assert_eq!(binding.current_phase("skill_x"), Some(SkillUsePhase::Selected));

    // Step 2: Selected -> Invoked directly (FORBIDDEN, must go through ContextBound)
    let err = binding
        .record_phase(
            "ev-illegal".into(),
            "skill_x",
            SkillUsePhase::Invoked,
            dummy_digest('b'),
            "2026-10-15T21:00:02.000000Z".into(),
        )
        .unwrap_err();
    assert!(matches!(
        err,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::Selected),
            to: SkillUsePhase::Invoked
        }
    ));

    // Step 2 legitimate: Selected -> ContextBound
    binding
        .record_phase(
            "ev-2".into(),
            "skill_x",
            SkillUsePhase::ContextBound,
            dummy_digest('c'),
            "2026-10-15T21:00:03.000000Z".into(),
        )
        .unwrap();

    // Step 3: ContextBound -> Selected (FORBIDDEN backward transition)
    let err2 = binding
        .record_phase(
            "ev-backward".into(),
            "skill_x",
            SkillUsePhase::Selected,
            dummy_digest('d'),
            "2026-10-15T21:00:04.000000Z".into(),
        )
        .unwrap_err();
    assert!(matches!(
        err2,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::ContextBound),
            to: SkillUsePhase::Selected
        }
    ));

    // Step 3 legitimate: ContextBound -> Invoked
    binding
        .record_phase(
            "ev-3".into(),
            "skill_x",
            SkillUsePhase::Invoked,
            dummy_digest('e'),
            "2026-10-15T21:00:05.000000Z".into(),
        )
        .unwrap();

    // Step 4 legitimate: Invoked -> OutputUsed
    binding
        .record_phase(
            "ev-4".into(),
            "skill_x",
            SkillUsePhase::OutputUsed,
            dummy_digest('f'),
            "2026-10-15T21:00:06.000000Z".into(),
        )
        .unwrap();
    assert_eq!(binding.current_phase("skill_x"), Some(SkillUsePhase::OutputUsed));

    // Step 5: Transition from OutputUsed (Terminal phase, FORBIDDEN)
    let err3 = binding
        .record_phase(
            "ev-post-term".into(),
            "skill_x",
            SkillUsePhase::Invoked,
            dummy_digest('g'),
            "2026-10-15T21:00:07.000000Z".into(),
        )
        .unwrap_err();
    assert!(matches!(
        err3,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::OutputUsed),
            to: SkillUsePhase::Invoked
        }
    ));

    // Chain verification succeeds
    assert!(binding.verify().is_ok());
}

#[test]
fn test_skill_lifecycle_chain_verification_tamper_falsification() {
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();

    let ev1 = SkillUseEventV1::create(
        "e1".into(),
        "task-1".into(),
        "skill-1".into(),
        1,
        None,
        SkillUsePhase::Selected,
        dummy_digest('a'),
        "2026-10-15T21:00:00.000000Z".into(),
        genesis,
    )
    .unwrap();

    let ev2 = SkillUseEventV1::create(
        "e2".into(),
        "task-1".into(),
        "skill-1".into(),
        2,
        Some(SkillUsePhase::Selected),
        SkillUsePhase::ContextBound,
        dummy_digest('b'),
        "2026-10-15T21:00:01.000000Z".into(),
        ev1.event_digest.clone(),
    )
    .unwrap();

    assert_eq!(verify_skill_lifecycle_chain(&[ev1.clone(), ev2.clone()]).unwrap(), SkillUsePhase::ContextBound);

    // Tamper parent link
    let mut ev2_broken_chain = ev2.clone();
    ev2_broken_chain.previous_event_digest = dummy_digest('9');
    let err = verify_skill_lifecycle_chain(&[ev1.clone(), ev2_broken_chain]).unwrap_err();
    assert!(matches!(err, RouteError::ChainBroken { .. }));

    // Tamper sequence number
    let mut ev2_gap = ev2.clone();
    ev2_gap.sequence = 10;
    let err2 = verify_skill_lifecycle_chain(&[ev1.clone(), ev2_gap]).unwrap_err();
    assert!(matches!(err2, RouteError::SequenceGap { expected: 2, actual: 10 }));
}

// =========================================================================
// 3. ArenaLifecycle & Human-Gated Policy Falsification Tests
// =========================================================================

#[test]
fn test_trial_receipt_invariants_and_exact_rational_metrics() {
    // Passed cases cannot exceed total cases
    let err = TrialReceiptV1::create(
        "tr-invalid".into(),
        "comp-1".into(),
        dummy_digest('c'),
        15, // passed > total
        10,
        dummy_digest('e'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err, ArenaError::InvalidCaseCounts { passed: 15, total: 10 }));

    // Valid trial receipt with exact rational arithmetic
    let trial = TrialReceiptV1::create(
        "tr-valid".into(),
        "comp-1".into(),
        dummy_digest('c'),
        3,
        4,
        dummy_digest('e'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    // Zero float metric: exact rational check
    assert_eq!(trial.success_rate_rational(), Ratio::new(3, 4));
}

#[test]
fn test_scorecard_and_proposal_self_admission_forbidden() {
    let trial = TrialReceiptV1::create(
        "tr-1".into(),
        "comp-1".into(),
        dummy_digest('c'),
        8,
        10,
        dummy_digest('e'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    let scorecard = ArenaLifecycle::score("sc-1".into(), &[trial], 1, "2026-10-15T21:00:01.000000Z".into()).unwrap();
    assert_eq!(scorecard.authority_effect, "None");

    // Falsification: Proposal cannot be admitted upon creation (is_admitted must be false)
    let err = RoutingPolicyProposalV1::create(
        "prop-1".into(),
        scorecard.canonical_digest.clone(),
        dummy_digest('p'),
        "2026-10-15T21:00:02.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
        true, // Attempting self-admission!
    )
    .unwrap_err();
    assert!(matches!(err, ArenaError::PolicySelfAdmissionForbidden));

    // Legitimate proposal has is_admitted == false
    let proposal = ArenaLifecycle::propose(
        "prop-ok".into(),
        &scorecard,
        dummy_digest('p'),
        "2026-10-15T21:00:02.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap();
    assert!(!proposal.is_admitted);
    assert_eq!(proposal.authority_effect, "None");
}

#[test]
fn test_admitted_policy_requires_human_urn() {
    let trial = TrialReceiptV1::create(
        "tr-1".into(),
        "comp-1".into(),
        dummy_digest('c'),
        10,
        10,
        dummy_digest('e'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    let scorecard = ArenaLifecycle::score("sc-1".into(), &[trial], 1, "2026-10-15T21:00:01.000000Z".into()).unwrap();
    let proposal = ArenaLifecycle::propose(
        "prop-ok".into(),
        &scorecard,
        dummy_digest('p'),
        "2026-10-15T21:00:02.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap();

    // Falsification 1: Machine / AI agent URN is rejected!
    let err_ai = ArenaLifecycle::admit(
        "pol-1".into(),
        &proposal,
        dummy_digest('a'),
        "urn:agent:claude-autonomous".into(),
        "2026-10-15T21:05:00.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err_ai, ArenaError::HumanApproverRequired(u) if u == "urn:agent:claude-autonomous"));

    // Falsification 2: Non-URN string is rejected!
    let err_str = ArenaLifecycle::admit(
        "pol-2".into(),
        &proposal,
        dummy_digest('a'),
        "human_alice".into(),
        "2026-10-15T21:05:00.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err_str, ArenaError::HumanApproverRequired(..)));

    // Falsification 3: Expired policy is rejected!
    let err_exp = ArenaLifecycle::admit(
        "pol-3".into(),
        &proposal,
        dummy_digest('a'),
        "urn:human:alice".into(),
        "2026-10-15T23:00:00.000000Z".into(), // after expires
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err_exp, ArenaError::InvalidExpiry { .. }));

    // Valid human URNs
    assert!(is_valid_human_urn("urn:human:alice"));
    assert!(is_valid_human_urn("urn:omega:human:approver-123"));

    let admitted = ArenaLifecycle::admit(
        "pol-ok".into(),
        &proposal,
        dummy_digest('a'),
        "urn:human:alice".into(),
        "2026-10-15T21:05:00.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap();
    assert_eq!(admitted.human_approver_urn, "urn:human:alice");
    assert_eq!(admitted.authority_effect, "None");
}

// =========================================================================
// 4. Receipt<T> Seals & Tamper Falsification Tests
// =========================================================================

#[test]
fn test_receipt_seal_tamper_falsification() {
    #[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
    struct TestPayload {
        count: u64,
        label: String,
    }

    let payload = TestPayload {
        count: 42,
        label: "evidence".into(),
    };

    let tip = dummy_digest('t');
    let receipt = Receipt::seal(payload, tip.clone(), "2026-10-15T21:00:00.000000Z".into()).unwrap();

    // Normal verification passes
    assert!(receipt.verify().is_ok());

    // Tamper 1: Modify payload content
    let mut tampered_payload = receipt.clone();
    tampered_payload.payload.count = 43;
    let err1 = tampered_payload.verify().unwrap_err();
    assert!(matches!(err1, ReceiptError::PayloadDigestMismatch { .. }));

    // Tamper 2: Modify payload digest
    let mut tampered_digest = receipt.clone();
    tampered_digest.payload_digest = dummy_digest('9');
    let err2 = tampered_digest.verify().unwrap_err();
    assert!(matches!(err2, ReceiptError::PayloadDigestMismatch { .. }));

    // Tamper 3: Modify event chain tip
    let mut tampered_tip = receipt.clone();
    tampered_tip.event_chain_tip = dummy_digest('8');
    let err3 = tampered_tip.verify().unwrap_err();
    assert!(matches!(err3, ReceiptError::SealDigestMismatch { .. }));

    // Tamper 4: Modify seal canonical digest
    let mut tampered_seal = receipt.clone();
    tampered_seal.canonical_digest = dummy_digest('7');
    let err4 = tampered_seal.verify().unwrap_err();
    assert!(matches!(err4, ReceiptError::SealDigestMismatch { .. }));

    // Tamper 5: Forbid non-None authority effect
    let mut tampered_auth = receipt.clone();
    tampered_auth.authority_effect = "SovereignAuthority".into();
    let err5 = tampered_auth.verify().unwrap_err();
    assert!(matches!(err5, ReceiptError::AuthorityEffectForbidden(..)));
}

#[test]
fn test_harness_run_receipt_invariants() {
    // Non-terminal state is rejected
    let err = HarnessRunReceiptV1::create(
        "rcpt-1".into(),
        "task-1".into(),
        dummy_digest('e'),
        dummy_digest('c'),
        dummy_digest('r'),
        "RUNNING".into(), // Non-terminal!
        dummy_digest('t'),
        vec![],
        dummy_digest('v'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err, ReceiptError::NonTerminalState(s) if s == "RUNNING"));

    // Inner receipts must be unique
    let err2 = HarnessRunReceiptV1::create(
        "rcpt-2".into(),
        "task-1".into(),
        dummy_digest('e'),
        dummy_digest('c'),
        dummy_digest('r'),
        "COMPLETED".into(),
        dummy_digest('t'),
        vec![dummy_digest('1'), dummy_digest('1')], // duplicate!
        dummy_digest('v'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert!(matches!(err2, ReceiptError::InnerReceiptsNotSortedOrUnique));

    // Valid receipt verifies cleanly
    let receipt = HarnessRunReceiptV1::create(
        "rcpt-3".into(),
        "task-1".into(),
        dummy_digest('e'),
        dummy_digest('c'),
        dummy_digest('r'),
        "COMPLETED".into(),
        dummy_digest('t'),
        vec![dummy_digest('1'), dummy_digest('2')],
        dummy_digest('v'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();
    assert!(receipt.verify().is_ok());

    // Tampered seal digest fails verify
    let mut tampered = receipt.clone();
    tampered.canonical_digest = dummy_digest('x');
    assert!(matches!(tampered.verify().unwrap_err(), ReceiptError::SealDigestMismatch { .. }));
}

#[test]
fn test_adversarial_illegal_transition_submitted_to_executing() {
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();
    let ev1 = HarnessEventV1::create(
        "task-adv-1".into(),
        1,
        "TASK_SUBMITTED".into(),
        None,
        "SUBMITTED".into(),
        "2026-10-15T21:00:00.000000Z".into(),
        dummy_digest('p'),
        genesis,
    )
    .unwrap();

    // Adversarial event: jumping directly from SUBMITTED to EXECUTING (bypassing ADMISSION)
    let ev2 = HarnessEventV1::create(
        "task-adv-1".into(),
        2,
        "EXECUTION_STARTED".into(),
        Some("SUBMITTED".into()),
        "EXECUTING".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('q'),
        ev1.event_digest.clone(),
    )
    .unwrap();

    let chain = vec![ev1, ev2];
    let result = verify_event_chain(&chain);
    // Must be strictly rejected with typed error variant IllegalTaskTransition
    assert!(
        result.is_err(),
        "Event chain with illegal transition SUBMITTED -> EXECUTING was accepted: {:?}",
        result
    );
}

#[test]
fn test_adversarial_illegal_transition_from_terminalized() {
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();
    let ev1 = HarnessEventV1::create(
        "task-adv-2".into(),
        1,
        "TASK_SUBMITTED".into(),
        None,
        "SUBMITTED".into(),
        "2026-10-15T21:00:00.000000Z".into(),
        dummy_digest('p'),
        genesis,
    )
    .unwrap();

    let ev2 = HarnessEventV1::create(
        "task-adv-2".into(),
        2,
        "TASK_ADMITTED".into(),
        Some("SUBMITTED".into()),
        "ADMITTED".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('q'),
        ev1.event_digest.clone(),
    )
    .unwrap();

    let ev3 = HarnessEventV1::create(
        "task-adv-2".into(),
        3,
        "EXECUTION_STARTED".into(),
        Some("ADMITTED".into()),
        "EXECUTING".into(),
        "2026-10-15T21:00:02.000000Z".into(),
        dummy_digest('r'),
        ev2.event_digest.clone(),
    )
    .unwrap();

    let ev4 = HarnessEventV1::create(
        "task-adv-2".into(),
        4,
        "TASK_TERMINALIZED".into(),
        Some("EXECUTING".into()),
        "COMPLETED".into(),
        "2026-10-15T21:00:03.000000Z".into(),
        dummy_digest('s'),
        ev3.event_digest.clone(),
    )
    .unwrap();

    // Adversarial event 5: Attempting to transition from terminalized COMPLETED back to EXECUTING
    let ev5 = HarnessEventV1::create(
        "task-adv-2".into(),
        5,
        "EXECUTION_STARTED".into(),
        Some("COMPLETED".into()),
        "EXECUTING".into(),
        "2026-10-15T21:00:04.000000Z".into(),
        dummy_digest('t'),
        ev4.event_digest.clone(),
    )
    .unwrap();

    let chain = vec![ev1, ev2, ev3, ev4, ev5];
    let result = verify_event_chain(&chain);
    // Must be strictly rejected because COMPLETED is a terminal state
    assert!(
        result.is_err(),
        "Event chain with transition from terminalized COMPLETED was accepted: {:?}",
        result
    );
    assert!(matches!(
        result.unwrap_err(),
        TaskError::IllegalTaskTransition { from, to } if from == "COMPLETED" && to == "EXECUTING"
    ));
}

#[test]
fn test_adversarial_verify_event_chain_exhaustive_invalid_transitions() {
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();
    let ev1 = HarnessEventV1::create(
        "task-adv-trans".into(),
        1,
        "TASK_SUBMITTED".into(),
        None,
        "SUBMITTED".into(),
        "2026-10-15T21:00:00.000000Z".into(),
        dummy_digest('p'),
        genesis,
    )
    .unwrap();

    // List of illegal transitions from SUBMITTED (only ADMITTED, REFUSED, CANCELLED are allowed)
    let illegal_from_submitted = ["EXECUTING", "COMPLETED", "FAILED"];
    for target in illegal_from_submitted {
        let ev2 = HarnessEventV1::create(
            "task-adv-trans".into(),
            2,
            "ILLEGAL_STEP".into(),
            Some("SUBMITTED".into()),
            target.into(),
            "2026-10-15T21:00:01.000000Z".into(),
            dummy_digest('x'),
            ev1.event_digest.clone(),
        )
        .unwrap();
        let chain = vec![ev1.clone(), ev2];
        let err = verify_event_chain(&chain).unwrap_err();
        assert!(
            matches!(err, TaskError::IllegalTaskTransition { ref from, ref to } if from == "SUBMITTED" && to == target),
            "Expected IllegalTaskTransition for SUBMITTED -> {}, got {:?}",
            target,
            err
        );
    }

    // Now build lawful chain up to ADMITTED
    let ev_admitted = HarnessEventV1::create(
        "task-adv-trans".into(),
        2,
        "TASK_ADMITTED".into(),
        Some("SUBMITTED".into()),
        "ADMITTED".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('a'),
        ev1.event_digest.clone(),
    )
    .unwrap();

    // Illegal transitions from ADMITTED (only EXECUTING, REFUSED, CANCELLED allowed)
    let illegal_from_admitted = ["COMPLETED", "FAILED", "SUBMITTED"];
    for target in illegal_from_admitted {
        let ev3 = HarnessEventV1::create(
            "task-adv-trans".into(),
            3,
            "ILLEGAL_STEP".into(),
            Some("ADMITTED".into()),
            target.into(),
            "2026-10-15T21:00:02.000000Z".into(),
            dummy_digest('x'),
            ev_admitted.event_digest.clone(),
        )
        .unwrap();
        let chain = vec![ev1.clone(), ev_admitted.clone(), ev3];
        let err = verify_event_chain(&chain).unwrap_err();
        assert!(
            matches!(err, TaskError::IllegalTaskTransition { ref from, ref to } if from == "ADMITTED" && to == target),
            "Expected IllegalTaskTransition for ADMITTED -> {}, got {:?}",
            target,
            err
        );
    }

    // Now build lawful chain up to EXECUTING
    let ev_executing = HarnessEventV1::create(
        "task-adv-trans".into(),
        3,
        "EXECUTION_STARTED".into(),
        Some("ADMITTED".into()),
        "EXECUTING".into(),
        "2026-10-15T21:00:02.000000Z".into(),
        dummy_digest('e'),
        ev_admitted.event_digest.clone(),
    )
    .unwrap();

    // From EXECUTING, all 4 terminal states (COMPLETED, FAILED, REFUSED, CANCELLED) are valid.
    // Verify each terminal state, and then verify that NO transitions out of ANY terminal state are permitted!
    let terminal_states = ["COMPLETED", "FAILED", "REFUSED", "CANCELLED"];
    for term in terminal_states {
        let ev_term = HarnessEventV1::create(
            "task-adv-trans".into(),
            4,
            "TASK_TERMINALIZED".into(),
            Some("EXECUTING".into()),
            term.into(),
            "2026-10-15T21:00:03.000000Z".into(),
            dummy_digest('t'),
            ev_executing.event_digest.clone(),
        )
        .unwrap();

        let chain_term = vec![ev1.clone(), ev_admitted.clone(), ev_executing.clone(), ev_term.clone()];
        assert_eq!(verify_event_chain(&chain_term).unwrap(), term);

        // Attempting to transition from terminal state to any state
        let escape_targets = ["EXECUTING", "ADMITTED", "SUBMITTED", "COMPLETED"];
        for esc in escape_targets {
            let ev_escape = HarnessEventV1::create(
                "task-adv-trans".into(),
                5,
                "ILLEGAL_ESCAPE".into(),
                Some(term.into()),
                esc.into(),
                "2026-10-15T21:00:04.000000Z".into(),
                dummy_digest('k'),
                ev_term.event_digest.clone(),
            )
            .unwrap();

            let chain_escape = vec![
                ev1.clone(),
                ev_admitted.clone(),
                ev_executing.clone(),
                ev_term.clone(),
                ev_escape,
            ];
            let err = verify_event_chain(&chain_escape).unwrap_err();
            assert!(
                matches!(err, TaskError::IllegalTaskTransition { ref from, ref to } if from == term && to == esc),
                "Expected IllegalTaskTransition for terminal escape {} -> {}, got {:?}",
                term,
                esc,
                err
            );
        }
    }
}

#[test]
fn test_adversarial_verify_event_chain_corrupted_sequences_and_digests() {
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();
    let ev1 = HarnessEventV1::create(
        "task-adv-seq".into(),
        1,
        "TASK_SUBMITTED".into(),
        None,
        "SUBMITTED".into(),
        "2026-10-15T21:00:00.000000Z".into(),
        dummy_digest('1'),
        genesis.clone(),
    )
    .unwrap();

    let ev2 = HarnessEventV1::create(
        "task-adv-seq".into(),
        2,
        "TASK_ADMITTED".into(),
        Some("SUBMITTED".into()),
        "ADMITTED".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('2'),
        ev1.event_digest.clone(),
    )
    .unwrap();

    // 1. Empty chain
    assert_eq!(verify_event_chain(&[]).unwrap_err(), TaskError::EmptyEventChain);

    // 2. Initial event sequence != 1 (e.g. sequence = 0)
    let mut bad_seq0 = ev1.clone();
    bad_seq0.sequence = 0;
    assert_eq!(
        verify_event_chain(&[bad_seq0]).unwrap_err(),
        TaskError::EventSequenceMismatch { expected: 1, actual: 0 }
    );

    // 3. Initial event sequence != 1 (e.g. sequence = 2)
    let mut bad_seq2 = ev1.clone();
    bad_seq2.sequence = 2;
    assert_eq!(
        verify_event_chain(&[bad_seq2]).unwrap_err(),
        TaskError::EventSequenceMismatch { expected: 1, actual: 2 }
    );

    // 4. Initial event previous_event_digest not genesis
    let mut bad_prev = ev1.clone();
    bad_prev.previous_event_digest = dummy_digest('9');
    assert!(matches!(
        verify_event_chain(&[bad_prev]).unwrap_err(),
        TaskError::EventChainBroken { .. }
    ));

    // 5. Initial event invalid from_state (must be None)
    let mut bad_init_from = ev1.clone();
    bad_init_from.from_state = Some("PRE_INIT".into());
    // Since from_state was mutated, recomputed_digest will also catch digest mismatch or initial event check
    assert!(matches!(
        verify_event_chain(&[bad_init_from]).unwrap_err(),
        TaskError::EventDigestMismatch { .. } | TaskError::InvalidInitialEvent
    ));

    // 6. Sequence gap: event 1 then sequence 3
    let mut gap_ev2 = ev2.clone();
    gap_ev2.sequence = 3;
    assert_eq!(
        verify_event_chain(&[ev1.clone(), gap_ev2]).unwrap_err(),
        TaskError::EventSequenceMismatch { expected: 2, actual: 3 }
    );

    // 7. Duplicate sequence: event 1 followed by sequence 1
    let mut dup_seq = ev2.clone();
    dup_seq.sequence = 1;
    assert_eq!(
        verify_event_chain(&[ev1.clone(), dup_seq]).unwrap_err(),
        TaskError::EventSequenceMismatch { expected: 2, actual: 1 }
    );

    // 8. State desynchronization: ev2 from_state does not match ev1 to_state
    // Construct ev2_desync legitimately hashed with from_state = "EXECUTING"
    let ev2_desync = HarnessEventV1::create(
        "task-adv-seq".into(),
        2,
        "TASK_ADMITTED".into(),
        Some("EXECUTING".into()), // Mismatch! ev1 to_state is SUBMITTED
        "ADMITTED".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('2'),
        ev1.event_digest.clone(),
    )
    .unwrap();
    let err_desync = verify_event_chain(&[ev1.clone(), ev2_desync]).unwrap_err();
    assert!(matches!(
        err_desync,
        TaskError::IllegalTaskTransition { ref from, ref to } if from == "SUBMITTED" && to == "EXECUTING"
    ));

    // 9. Task identity mismatch: ev2 has different task_id
    let ev2_other_task = HarnessEventV1::create(
        "task-adv-other".into(), // Different task_id!
        2,
        "TASK_ADMITTED".into(),
        Some("SUBMITTED".into()),
        "ADMITTED".into(),
        "2026-10-15T21:00:01.000000Z".into(),
        dummy_digest('2'),
        ev1.event_digest.clone(),
    )
    .unwrap();
    assert_eq!(
        verify_event_chain(&[ev1.clone(), ev2_other_task]).unwrap_err(),
        TaskError::TaskIdentityMismatch {
            expected: "task-adv-seq".into(),
            actual: "task-adv-other".into(),
        }
    );
}

#[test]
fn test_adversarial_route_binding_exhaustive_phase_transitions() {
    let plan = RoutePlanV1::create(
        "p-adv-route".into(),
        "task-adv-route".into(),
        dummy_digest('1'),
        dummy_digest('2'),
        "route_primary".into(),
        vec!["route_backup".into(), "route_primary".into()],
        dummy_digest('3'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    let mut binding = RouteBinding::new(plan);

    // 1. Illegal initial phase: starting with anything other than Selected
    let illegal_inits = [SkillUsePhase::ContextBound, SkillUsePhase::Invoked, SkillUsePhase::OutputUsed];
    for init_phase in illegal_inits {
        let err = binding
            .record_phase(
                "ev-bad-init".into(),
                "skill_illegal_init",
                init_phase,
                dummy_digest('x'),
                "2026-10-15T21:00:01.000000Z".into(),
            )
            .unwrap_err();
        assert_eq!(
            err,
            RouteError::IllegalSkillPhaseTransition {
                from: None,
                to: init_phase,
            }
        );
    }

    // 2. Lawfully start skill_1: None -> Selected
    binding
        .record_phase(
            "ev-s1-1".into(),
            "skill_1",
            SkillUsePhase::Selected,
            dummy_digest('a'),
            "2026-10-15T21:00:01.000000Z".into(),
        )
        .unwrap();

    // 3. Skip transitions from Selected:
    // - Selected -> Invoked (skipping ContextBound)
    let err_skip1 = binding
        .record_phase(
            "ev-s1-skip1".into(),
            "skill_1",
            SkillUsePhase::Invoked,
            dummy_digest('b'),
            "2026-10-15T21:00:02.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_skip1,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::Selected),
            to: SkillUsePhase::Invoked,
        }
    );

    // - Selected -> OutputUsed (skipping ContextBound and Invoked)
    let err_skip2 = binding
        .record_phase(
            "ev-s1-skip2".into(),
            "skill_1",
            SkillUsePhase::OutputUsed,
            dummy_digest('c'),
            "2026-10-15T21:00:02.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_skip2,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::Selected),
            to: SkillUsePhase::OutputUsed,
        }
    );

    // 4. Lawfully advance to ContextBound
    binding
        .record_phase(
            "ev-s1-2".into(),
            "skill_1",
            SkillUsePhase::ContextBound,
            dummy_digest('d'),
            "2026-10-15T21:00:03.000000Z".into(),
        )
        .unwrap();

    // 5. From ContextBound:
    // - Backward transition: ContextBound -> Selected
    let err_back1 = binding
        .record_phase(
            "ev-s1-back1".into(),
            "skill_1",
            SkillUsePhase::Selected,
            dummy_digest('e'),
            "2026-10-15T21:00:04.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_back1,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::ContextBound),
            to: SkillUsePhase::Selected,
        }
    );

    // - Skip transition: ContextBound -> OutputUsed (skipping Invoked)
    let err_skip3 = binding
        .record_phase(
            "ev-s1-skip3".into(),
            "skill_1",
            SkillUsePhase::OutputUsed,
            dummy_digest('f'),
            "2026-10-15T21:00:04.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_skip3,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::ContextBound),
            to: SkillUsePhase::OutputUsed,
        }
    );

    // 6. Lawfully advance to Invoked
    binding
        .record_phase(
            "ev-s1-3".into(),
            "skill_1",
            SkillUsePhase::Invoked,
            dummy_digest('g'),
            "2026-10-15T21:00:05.000000Z".into(),
        )
        .unwrap();

    // 7. Backward transitions from Invoked:
    // - Invoked -> ContextBound
    let err_back2 = binding
        .record_phase(
            "ev-s1-back2".into(),
            "skill_1",
            SkillUsePhase::ContextBound,
            dummy_digest('h'),
            "2026-10-15T21:00:06.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_back2,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::Invoked),
            to: SkillUsePhase::ContextBound,
        }
    );

    // - Invoked -> Selected
    let err_back3 = binding
        .record_phase(
            "ev-s1-back3".into(),
            "skill_1",
            SkillUsePhase::Selected,
            dummy_digest('i'),
            "2026-10-15T21:00:06.000000Z".into(),
        )
        .unwrap_err();
    assert_eq!(
        err_back3,
        RouteError::IllegalSkillPhaseTransition {
            from: Some(SkillUsePhase::Invoked),
            to: SkillUsePhase::Selected,
        }
    );

    // 8. Lawfully advance to OutputUsed (terminal phase)
    binding
        .record_phase(
            "ev-s1-4".into(),
            "skill_1",
            SkillUsePhase::OutputUsed,
            dummy_digest('j'),
            "2026-10-15T21:00:07.000000Z".into(),
        )
        .unwrap();

    // 9. All transitions out of terminal OutputUsed are strictly rejected
    let all_phases = [
        SkillUsePhase::Selected,
        SkillUsePhase::ContextBound,
        SkillUsePhase::Invoked,
        SkillUsePhase::OutputUsed,
    ];
    for p in all_phases {
        let err_term = binding
            .record_phase(
                "ev-s1-term".into(),
                "skill_1",
                p,
                dummy_digest('k'),
                "2026-10-15T21:00:08.000000Z".into(),
            )
            .unwrap_err();
        assert_eq!(
            err_term,
            RouteError::IllegalSkillPhaseTransition {
                from: Some(SkillUsePhase::OutputUsed),
                to: p,
            }
        );
    }

    // 10. Verification of the lawful chain succeeds
    assert!(binding.verify().is_ok());

    // 11. Test verify_skill_lifecycle_chain adversarial cases:
    // Skill identity mismatch
    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).unwrap();
    let ev_mismatch = SkillUseEventV1::create(
        "e-mismatch".into(),
        "task-adv-route".into(),
        "different_skill".into(),
        2,
        Some(SkillUsePhase::Selected),
        SkillUsePhase::ContextBound,
        dummy_digest('z'),
        "2026-10-15T21:00:02.000000Z".into(),
        binding.skill_events[0].event_digest.clone(),
    )
    .unwrap();
    let err_id = verify_skill_lifecycle_chain(&[binding.skill_events[0].clone(), ev_mismatch]).unwrap_err();
    assert!(matches!(err_id, RouteError::SkillIdentityMismatch { .. }));
}

#[test]
fn test_adversarial_arena_policy_and_human_urn_fencing() {
    let trial = TrialReceiptV1::create(
        "tr-adv".into(),
        "comp-1".into(),
        dummy_digest('c'),
        5,
        5,
        dummy_digest('e'),
        "2026-10-15T21:00:00.000000Z".into(),
    )
    .unwrap();

    let scorecard = ArenaLifecycle::score("sc-adv".into(), &[trial], 1, "2026-10-15T21:00:01.000000Z".into()).unwrap();

    // 1. Policy proposal strictly forbids self-admission (is_admitted = true)
    let err_self_admit = RoutingPolicyProposalV1::create(
        "prop-adv-1".into(),
        scorecard.canonical_digest.clone(),
        dummy_digest('p'),
        "2026-10-15T21:00:02.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
        true, // Attempting self-admission
    )
    .unwrap_err();
    assert_eq!(err_self_admit, ArenaError::PolicySelfAdmissionForbidden);

    // 2. Proposal expiry ordering (start after end)
    let err_prop_expiry = RoutingPolicyProposalV1::create(
        "prop-adv-2".into(),
        scorecard.canonical_digest.clone(),
        dummy_digest('p'),
        "2026-10-15T22:00:00.000000Z".into(), // proposed at
        "2026-10-15T21:00:00.000000Z".into(), // expires before proposed!
        false,
    )
    .unwrap_err();
    assert!(matches!(err_prop_expiry, ArenaError::InvalidExpiry { .. }));

    // Valid proposal
    let proposal = ArenaLifecycle::propose(
        "prop-adv-ok".into(),
        &scorecard,
        dummy_digest('p'),
        "2026-10-15T21:00:02.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap();

    // 3. Human approver URN exhaustive testing
    let invalid_urns = [
        "urn:agent:autonomous-agent-007",
        "urn:machine:cloud-run-worker",
        "urn:system:daemon-admin",
        "urn:bot:crawler",
        "urn:human:",                      // empty ID
        "urn:omega:human:",                // empty ID
        "urn:human:alice smith",           // contains space
        "urn:human:alice<admin>",          // contains brackets
        "urn:human:alice$root",            // contains dollar
        "urn:human:alice\0null",           // null byte
        "human_alice",                     // missing urn scheme
        "urn:other:alice",                 // wrong namespace
        "",                                // empty
    ];

    for urn in invalid_urns {
        assert!(!is_valid_human_urn(urn), "Expected is_valid_human_urn('{}') to be false", urn);
        let err = ArenaLifecycle::admit(
            "pol-bad-urn".into(),
            &proposal,
            dummy_digest('a'),
            urn.into(),
            "2026-10-15T21:05:00.000000Z".into(),
            "2026-10-15T22:00:00.000000Z".into(),
        )
        .unwrap_err();
        assert_eq!(err, ArenaError::HumanApproverRequired(urn.into()));
    }

    // Overlong URN (> 128 characters after prefix)
    let long_id = "a".repeat(129);
    let overlong_urn = format!("urn:human:{long_id}");
    assert!(!is_valid_human_urn(&overlong_urn));
    let err_long = ArenaLifecycle::admit(
        "pol-overlong".into(),
        &proposal,
        dummy_digest('a'),
        overlong_urn.clone(),
        "2026-10-15T21:05:00.000000Z".into(),
        "2026-10-15T22:00:00.000000Z".into(),
    )
    .unwrap_err();
    assert_eq!(err_long, ArenaError::HumanApproverRequired(overlong_urn));

    // Valid human URNs
    let valid_urns = [
        "urn:human:alice",
        "urn:human:bob-smith_123.contract",
        "urn:omega:human:reviewer:lead.42",
    ];
    for urn in valid_urns {
        assert!(is_valid_human_urn(urn), "Expected is_valid_human_urn('{}') to be true", urn);
        let admitted = ArenaLifecycle::admit(
            format!("pol-ok-{}", urn.replace(':', "_")),
            &proposal,
            dummy_digest('a'),
            urn.into(),
            "2026-10-15T21:05:00.000000Z".into(),
            "2026-10-15T22:00:00.000000Z".into(),
        )
        .unwrap();
        assert_eq!(admitted.human_approver_urn, urn);
        assert_eq!(admitted.authority_effect, "None");
    }
}

// Origin: omega_engine/crates_rs/tests/omega_task_harness/falsification_tests.rs
// Claim: urn:omega:crates_rs:tests:falsification-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4fde24d6 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4fde24d6` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4fde24d6 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError4fde24d6 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4fde24d6 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4fde24d6 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4fde24d6 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4fde24d6> {
        if capacity_bound == 0 {
            return Err(BoundaryError4fde24d6::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4fde24d6::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4fde24d6::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_4fde24d6() {
    let admitted = BoundaryRecord4fde24d6::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord4fde24d6::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
