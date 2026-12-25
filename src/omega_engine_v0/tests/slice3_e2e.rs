//! End-to-end tests for Slice 3 (Stages 1–6 inside zero-dependency `_v0`).

use std::collections::{BTreeMap, BTreeSet};

use _v0::app::barn::BarnEnvelope;
use _v0::app::controller::{run_round, RoundInput};
use _v0::app::fake::FakeModelPort;
use _v0::app::forge::{CandidateCustody, ForgeConfig, ForgeSeats};
use _v0::app::ports::{BuiltinCheckerRouter, ControlledModel, Seat};
use _v0::app::sieve::GardenDoor;
use _v0::domain::antibody::AntibodyLedger;
use _v0::domain::budget::BudgetAccountant;
use _v0::domain::gate::{Disposition, Terminal};
use _v0::domain::roster::{Availability, CostClass, Roster, RosterEntry};
use _v0::domain::stage_graph::default_white_barn_graph;
use _v0::domain::state::{Budget, Portfolio, RoundState};
use _v0::domain::status::{ExecutionOrigin, ResearchStatus};
use _v0::domain::template::{OutputContract, SeatRole, TemplateSpec};
use _v0::domain::verification::{
    Claim, HostChecker, RationalIdentityChecker, VerificationRequest, Witness,
};
use _v0::symbol_wire::AntibodyRegistry;
use _v0::white_barn::Arrival;

fn make_state(round_id: u64) -> RoundState {
    RoundState {
        round_id,
        prompt: "Verify the rational identity (x + 1)**2 == x**2 + 2*x + 1".to_string(),
        operons: Vec::new(),
        dead_ends: Vec::new(),
        antibodies: Vec::new(),
        portfolio: Portfolio::default(),
        budget: Budget {
            max_calls: 12,
            max_cost_units: 100,
            spent_calls: 0,
            spent_cost_units: 0,
        },
        mutagens: Vec::new(),
        sanctuary: Vec::new(),
        stage_antibodies: BTreeMap::new(),
    }
}

fn make_roster() -> Roster {
    let entries = vec![
        RosterEntry {
            id: "ctor-model".to_string(),
            provider: "openrouter".to_string(),
            cost_class: CostClass::Free,
            family: "FamilyA".to_string(),
            max_output_tokens: Some(4096),
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "opp-model-a".to_string(),
            provider: "openrouter".to_string(),
            cost_class: CostClass::Free,
            family: "FamilyB".to_string(),
            max_output_tokens: Some(4096),
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "opp-model-b".to_string(),
            provider: "nvidia".to_string(),
            cost_class: CostClass::Free,
            family: "FamilyC".to_string(),
            max_output_tokens: Some(4096),
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "adj-model".to_string(),
            provider: "gemini".to_string(),
            cost_class: CostClass::Free,
            family: "FamilyD".to_string(),
            max_output_tokens: Some(4096),
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
    ];
    let mut preset = BTreeMap::new();
    preset.insert("hella".to_string(), "nvidia:opp-model-b".to_string());
    preset.insert("begemot".to_string(), "openrouter:ctor-model".to_string());
    preset.insert("the_master".to_string(), "gemini:adj-model".to_string());
    preset.insert("koroviev".to_string(), "openrouter:opp-model-a".to_string());
    preset.insert("woland".to_string(), "gemini:adj-model".to_string());
    let mut presets = BTreeMap::new();
    presets.insert("minimal_v0".to_string(), preset);
    Roster::try_new(entries, presets).unwrap()
}

fn make_seats() -> ForgeSeats {
    ForgeSeats {
        begemot: Seat::new("begemot", "openrouter:ctor-model"),
        koroviev: Seat::new("koroviev", "openrouter:opp-model-a"),
        woland: Seat::new("woland", "gemini:adj-model"),
    }
}

fn script_hella(fake: &mut FakeModelPort) {
    fake.push_text(
        "hella",
        "Geometry read. This is work for the house.\nHELLA_DECISION: WORK\nHELLA_REASON: well-formed identity demand\n",
    );
}

fn script_forge(fake: &mut FakeModelPort, candidate: &str) {
    for _ in 0..3 {
        fake.push_text("begemot", candidate);
    }
    fake.push_text(
        "koroviev",
        "CANDIDATE 1\n1. Keep. Detailed: expansion checks term by term.\nCANDIDATE 2\n1. Keep.\nCANDIDATE 3\n1. Keep.\nANTIPATTERN: skipping the cross term\nHELPFUL_PATTERN: expand both sides before comparing\n",
    );
    fake.push_text(
        "woland",
        "Peace. Candidate 1 survives Koroviev.\nSELECTED_CANDIDATE: 1\nWOLAND_ROUTE: MASTER_REVIEW\nDISPOSITION: ACCEPT\n",
    );
}

#[test]
fn slice3_full_pipeline_verified_with_retinue_conversation_narrative() {
    let tpl_ctor = TemplateSpec::try_new(
        "begemot_v1",
        1,
        SeatRole::Constructor,
        "begemot",
        false,
        BTreeSet::from(["PROBLEM".to_string()]),
        OutputContract::AssertClaim,
        BTreeSet::new(),
        "Construct and ASSERT: {{PROBLEM}}",
    )
    .unwrap();
    let stmt = "(x + 1)**2 == x**2 + 2*x + 1";
    let ctor_reply = format!("Expanding the square:\nASSERT c1 {stmt}\n");
    let mut fake = FakeModelPort::new("1. Keep.\n");
    script_hella(&mut fake);
    script_forge(&mut fake, &ctor_reply);
    let mut model = ControlledModel::new(fake);
    let checker = BuiltinCheckerRouter;
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let mut ledger = AntibodyLedger::new();
    let wire_abs = AntibodyRegistry::seeded();

    let id_checker = RationalIdentityChecker;
    let req = VerificationRequest::new(
        "c1",
        Claim::RationalIdentity {
            statement: stmt.to_string(),
        },
        Some(Witness::RationalIdentity {
            statement: stmt.to_string(),
        }),
        id_checker.name(),
        id_checker.version(),
        id_checker.config_hash(),
    );

    let out = run_round(
        RoundInput {
            run_id: "test-run-001",
            prompt_family: "rational_identity",
            parent_trace_sha256: None,
            envelope: BarnEnvelope {
                arrival: Arrival::Slip("verify square expansion".to_string()),
                candidate_origin: ExecutionOrigin::Synthetic,
                state: make_state(1),
                stages: default_white_barn_graph(),
                roster: make_roster(),
                preset_name: "minimal_v0".to_string(),
                prior_generator: None,
            },
            demand: None,
            wire_antibodies: &wire_abs,
            hella_seat: &Seat::new("hella", "nvidia:opp-model-b"),
            hella_base_prompt: "Receive the prompt first.",
            hella_template_sha256: "hella-sha",
            constructor_base_prompt: "Solve carefully.",
            constructor_template_sha256: tpl_ctor.sha256(),
            opposer_base_prompt: "Attack rigorously.",
            opposer_template_sha256: "opp-sha",
            woland_base_prompt: "Adjudicate.",
            woland_template_sha256: "adj-sha",
            requested_layer: 1,
            seats: &make_seats(),
            forge_config: ForgeConfig::default(),
            verification_request: Some(&req),
            signed_graph: None,
            antibody_cap: 5,
            stalled: false,
        },
        &mut model,
        &checker,
        &mut acc,
        &mut ledger,
    )
    .unwrap();

    assert_eq!(
        out.forge.as_ref().unwrap().custody,
        CandidateCustody::BoundToCandidate
    );
    assert_eq!(out.forge.as_ref().unwrap().distinct_opposer_models, 1);
    assert_eq!(
        out.sieve.as_ref().unwrap().gate.terminal,
        Terminal::Verified,
        "reason={} downgrade={:?} detail={:?}",
        out.sieve.as_ref().unwrap().gate.reason,
        out.sieve.as_ref().unwrap().downgrade_reason,
        out.forge
            .as_ref()
            .unwrap()
            .verification
            .as_ref()
            .map(|v| &v.detail)
    );
    assert_eq!(
        out.sieve.as_ref().unwrap().gate.host_disposition,
        Disposition::Accept
    );
    assert_eq!(
        out.sieve.as_ref().unwrap().route_door,
        GardenDoor::LeftConsolidate
    );
    assert_eq!(out.trace.research_status, ResearchStatus::NotEstablished);
    assert_eq!(out.garden.as_ref().unwrap().next_state.round_id, 2);
    assert!(out.trace.antibodies_captured.is_empty());

    let jsonl = out.trace.to_canonical_jsonl();
    assert!(jsonl.contains("\"schema\":\"omega_engine_v0/trace/v2\""));
    assert!(jsonl.contains("\"distinct_opposer_models\":1"));
    assert!(jsonl.contains("\"authority_effect\":null"));
    assert!(out.narrative.contains(&out.trace.trace_sha256()));
    assert!(out.narrative.contains("Act I — Hella Receives the Prompt"));
    assert!(out.narrative.contains("Act VII — Immune Capture"));
    // The narrative carries the actual conversation, in speaking order.
    let speakers: Vec<&str> = out
        .trace
        .conversation
        .iter()
        .map(|t| t.speaker_id.as_str())
        .collect();
    assert_eq!(
        speakers,
        vec!["hella", "begemot", "begemot", "begemot", "koroviev", "woland"]
    );
    assert!(out
        .narrative
        .contains("Geometry read. This is work for the house."));
    assert!(out.narrative.contains("Expanding the square:"));
    assert!(out
        .narrative
        .contains("Detailed: expansion checks term by term."));
    assert!(out
        .narrative
        .contains("Peace. Candidate 1 survives Koroviev."));
    assert!(out
        .novella
        .contains("Chapter 1 — Hella receives the prompt"));
    assert_eq!(out.trace.hella_decision, "work");
    assert_eq!(out.trace.woland_route, "master_review");
    assert_eq!(out.trace.selected_candidate, Some(1));
    assert!(!out.trace.review_routing.is_empty());
    // Learning candidates mined from Koroviev's turn, candidate-only.
    assert_eq!(out.learning_candidates.len(), 2);
    assert!(out
        .learning_candidates
        .iter()
        .all(|c| c.status == "candidate_only"
            && c.authority_effect.is_none()
            && c.prompt_family == "rational_identity"
            && c.source_turns == vec![5]));
}

#[test]
fn slice3_negative_controls_capture_antibodies_and_downgrade_unbound_claim() {
    let stmt = "(x + 1)**2 == x**2 + 2*x + 1";
    let mut fake = FakeModelPort::new("1. Keep.\n");
    script_hella(&mut fake);
    script_forge(
        &mut fake,
        "I discussed (x + 1)**2 == x**2 + 2*x + 1 without asserting it.",
    );
    let mut model = ControlledModel::new(fake);
    let checker = BuiltinCheckerRouter;
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let mut ledger = AntibodyLedger::new();
    let wire_abs = AntibodyRegistry::seeded();

    let id_checker = RationalIdentityChecker;
    let req = VerificationRequest::new(
        "c1",
        Claim::RationalIdentity {
            statement: stmt.to_string(),
        },
        Some(Witness::RationalIdentity {
            statement: stmt.to_string(),
        }),
        id_checker.name(),
        id_checker.version(),
        id_checker.config_hash(),
    );

    let out = run_round(
        RoundInput {
            run_id: "test-run-002",
            prompt_family: "rational_identity",
            parent_trace_sha256: None,
            envelope: BarnEnvelope {
                arrival: Arrival::Slip("verify square expansion".to_string()),
                candidate_origin: ExecutionOrigin::Synthetic,
                state: make_state(1),
                stages: default_white_barn_graph(),
                roster: make_roster(),
                preset_name: "minimal_v0".to_string(),
                prior_generator: None,
            },
            demand: None,
            wire_antibodies: &wire_abs,
            hella_seat: &Seat::new("hella", "nvidia:opp-model-b"),
            hella_base_prompt: "Receive the prompt first.",
            hella_template_sha256: "hella-sha",
            constructor_base_prompt: "Solve.",
            constructor_template_sha256: "ctor-sha",
            opposer_base_prompt: "Attack.",
            opposer_template_sha256: "opp-sha",
            woland_base_prompt: "Adjudicate.",
            woland_template_sha256: "adj-sha",
            requested_layer: 1,
            seats: &make_seats(),
            forge_config: ForgeConfig::default(),
            verification_request: Some(&req),
            signed_graph: None,
            antibody_cap: 5,
            stalled: false,
        },
        &mut model,
        &checker,
        &mut acc,
        &mut ledger,
    )
    .unwrap();

    assert_eq!(
        out.forge.as_ref().unwrap().custody,
        CandidateCustody::UnboundClaim
    );
    assert_ne!(
        out.sieve.as_ref().unwrap().gate.terminal,
        Terminal::Verified
    );
    assert_eq!(
        out.sieve.as_ref().unwrap().route_door,
        GardenDoor::RightReplace
    );
    assert!(!out.trace.antibodies_captured.is_empty());
    assert!(out.trace.antibodies_captured[0].starts_with("R:UnboundClaim:s3#"));
    assert_eq!(ledger.entries().len(), 1);
}
