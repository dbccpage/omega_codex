//! Slice 3 gap completion controls: 5-rule antibody candidate terms, Atlas card
//! tamper detection, mutagen replacement, stall_k, trace-chain replay levels.

use _v0::app::gardens::{
    atlas_card, mutagen_for_failure, parse_claim_ledger, replacement_proposal, replay_trace_chain,
    stall_k, verify_atlas_card, AtlasRefusal, ReplayLevel,
};
use _v0::domain::antibody::{
    check_candidate_terms, AntibodyCandidate, AntibodyLedger, CandidateTermsRefusal,
    FailureObservation, MiningSource, TrapPrefix, TrapSeverity,
};
use _v0::domain::budget::BudgetSnapshot;
use _v0::domain::gate::{Disposition, HarnessVerdict, Terminal};
use _v0::domain::state::Mutagen;
use _v0::domain::status::{ExecutionOrigin, MathematicalStatus, ResearchStatus};
use _v0::domain::trace::TraceRecord;

fn candidate() -> AntibodyCandidate {
    AntibodyCandidate {
        source: MiningSource::Trace,
        observation: FailureObservation {
            prefix: TrapPrefix::Rule,
            category: "UnboundClaim".into(),
            severity: TrapSeverity::High,
            canonical_key: "missing_assert".into(),
            checker_id: "forge_custody".into(),
            source_trace_hash: "tracehash1".into(),
        },
        definition: "Reject promotion unless an explicit ASSERT claim binding is present.".into(),
        pattern_token: "unbound_claim".into(),
        positive_sample: "candidate flagged unbound_claim by forge".into(),
        provenance_sha256: "tracehash1".into(),
        diagnostic_only: false,
    }
}

#[test]
fn candidate_terms_five_rules() {
    let known = vec!["tracehash1".to_string()];
    let clean = vec!["verified operon text with assert binding".to_string()];
    assert!(check_candidate_terms(&candidate(), &known, &clean).is_ok());

    let mut c = candidate();
    c.diagnostic_only = true;
    assert_eq!(
        check_candidate_terms(&c, &known, &clean),
        Err(CandidateTermsRefusal::DiagnosticOnly)
    );

    let mut c = candidate();
    c.provenance_sha256 = "forged".into();
    c.observation.source_trace_hash = "forged".into();
    assert_eq!(
        check_candidate_terms(&c, &known, &clean),
        Err(CandidateTermsRefusal::ProvenanceUnknown)
    );

    let mut c = candidate();
    c.observation.source_trace_hash = "other".into();
    assert_eq!(
        check_candidate_terms(&c, &known, &clean),
        Err(CandidateTermsRefusal::CustodyMismatch)
    );

    let mut c = candidate();
    c.definition = "bare".into();
    assert_eq!(
        check_candidate_terms(&c, &known, &clean),
        Err(CandidateTermsRefusal::DefinitionIncomplete)
    );

    let mut c = candidate();
    c.positive_sample = "nothing here".into();
    assert_eq!(
        check_candidate_terms(&c, &known, &clean),
        Err(CandidateTermsRefusal::PositiveControlFailed)
    );

    // Negative control: pattern matches verified work -> refused.
    let dirty = vec!["verified operon mentions unbound_claim handling".to_string()];
    assert_eq!(
        check_candidate_terms(&candidate(), &known, &dirty),
        Err(CandidateTermsRefusal::NegativeControlFailed)
    );

    // Refused candidate leaves ledger untouched; accepted one records.
    let mut ledger = AntibodyLedger::new();
    let mut bad = candidate();
    bad.diagnostic_only = true;
    assert!(ledger.record_candidate(&bad, &known, &clean).is_err());
    assert!(ledger.entries().is_empty());
    assert!(ledger
        .record_candidate(&candidate(), &known, &clean)
        .is_ok());
    assert_eq!(ledger.entries().len(), 1);
}

fn trace(
    round: u32,
    parent: Option<String>,
    state_in: &str,
    state_out: &str,
    t: Terminal,
) -> TraceRecord {
    TraceRecord {
        run_id: "run1".into(),
        round,
        parent_trace_sha256: parent,
        envelope_sha256: "env".into(),
        state_in_sha256: state_in.into(),
        state_out_sha256: state_out.into(),
        candidate_sha256: "cand".into(),
        candidate_origin: ExecutionOrigin::Synthetic,
        evidence_origin: ExecutionOrigin::Host,
        checker_name: Some("rational_identity".into()),
        claim_digest: Some("digest".into()),
        result_provenance: "host_checked".into(),
        custody: "Bound".into(),
        calls: Vec::new(),
        metrics: Vec::new(),
        opposition_calls: 1,
        distinct_opposer_models: 1,
        valid_counterexamples: 0,
        harness_verdict: HarnessVerdict::Pass,
        terminal: t,
        disposition: Disposition::Accept,
        mathematical_status: MathematicalStatus::Checked,
        research_status: ResearchStatus::NotEstablished,
        garden_door: "LeftConsolidate".into(),
        antibodies_captured: Vec::new(),
        prompt_sha256: "prompt".into(),
        prompt_family: "test".into(),
        hella_decision: "work".into(),
        woland_route: "continue".into(),
        selected_candidate: None,
        review_routing: Vec::new(),
        conversation: Vec::new(),
        learning_candidates: Vec::new(),
        budget: BudgetSnapshot {
            spent_calls: 1,
            spent_cost_units: 0,
            spent_token_units: 0,
            max_calls: 10,
            max_cost_units: 10,
            max_token_units: 10,
            cost_unit_kind: "units",
            authority_effect: None,
        },
        authority_effect: None,
    }
}

#[test]
fn atlas_card_tamper_and_ledger_refusals() {
    let ledger = "C1 | (x+1)^2 identity | checked\nC2 | sign claim | open\n";
    let tr = trace(1, None, "s0", "s1", Terminal::Verified);
    let card = atlas_card(&tr, ledger, &["C1".to_string()]).unwrap();
    assert!(verify_atlas_card(&card, &tr, ledger, &["C1".to_string()]).is_ok());
    let tampered = card.replace("checked", "proved");
    assert!(matches!(
        verify_atlas_card(&tampered, &tr, ledger, &["C1".to_string()]),
        Err(AtlasRefusal::CardTampered(_))
    ));
    assert!(matches!(
        atlas_card(&tr, ledger, &["ZZ".to_string()]),
        Err(AtlasRefusal::UnknownClaimId(_))
    ));
    assert!(matches!(
        parse_claim_ledger("C1 | a | b\nC1 | c | d\n"),
        Err(AtlasRefusal::LedgerDuplicateClaim(_))
    ));
    assert!(matches!(
        parse_claim_ledger("  \n"),
        Err(AtlasRefusal::LedgerEmpty)
    ));
}

#[test]
fn mutagen_replacement_deterministic() {
    assert_eq!(mutagen_for_failure("CountermodelHit"), Mutagen::Negation);
    assert_eq!(
        mutagen_for_failure("CountermodelHit"),
        mutagen_for_failure("CountermodelHit")
    );
    let p = replacement_proposal("dead1", "H1Obstruction");
    assert_eq!(p.mutagen, Mutagen::AlienSubstrate);
    assert_eq!(p.reentry_stage, "barn");
}

#[test]
fn stall_k_and_replay_levels() {
    let t1 = trace(1, None, "s0", "s1", Terminal::Stalled);
    let t2 = trace(2, Some(t1.trace_sha256()), "s1", "s1", Terminal::Stalled);
    let t3 = trace(3, Some(t2.trace_sha256()), "s1", "s1", Terminal::Stalled);
    assert!(stall_k(&[t1.clone(), t2.clone(), t3.clone()], 2));
    assert!(!stall_k(&[t1.clone()], 2));
    assert!(!stall_k(&[t1.clone(), t2.clone()], 0));

    // Chain + transitions consistent, no Verified claim: recheck vacuously
    // passes, but a failing recheck on a Verified record caps the level.
    assert_eq!(
        replay_trace_chain(&[t1.clone(), t2.clone()], |_| true),
        ReplayLevel::CheckerReexecuted
    );
    let v1 = trace(1, None, "s0", "s1", Terminal::Verified);
    assert_eq!(
        replay_trace_chain(&[v1.clone()], |_| false),
        ReplayLevel::TransitionReplayed
    );
    assert_eq!(
        replay_trace_chain(&[v1], |_| true),
        ReplayLevel::CheckerReexecuted
    );
    // Broken parent chain -> Unverified. Broken state transition -> Receipt.
    let bad_parent = trace(2, Some("forged".into()), "s1", "s2", Terminal::Stalled);
    assert_eq!(
        replay_trace_chain(&[t1.clone(), bad_parent], |_| true),
        ReplayLevel::Unverified
    );
    let bad_state = trace(2, Some(t1.trace_sha256()), "WRONG", "s2", Terminal::Stalled);
    assert_eq!(
        replay_trace_chain(&[t1, bad_state], |_| true),
        ReplayLevel::ReceiptConsistent
    );
    assert_eq!(replay_trace_chain(&[], |_| true), ReplayLevel::Unverified);
}
