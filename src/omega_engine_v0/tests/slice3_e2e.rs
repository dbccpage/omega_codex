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
use _v0::domain::verification::{Claim, HostChecker, RationalIdentityChecker, VerificationRequest, Witness};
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
    preset.insert("constructor".to_string(), "openrouter:ctor-model".to_string());
    preset.insert("consolidator".to_string(), "gemini:adj-model".to_string());
    preset.insert("koroviev_a".to_string(), "openrouter:opp-model-a".to_string());
    preset.insert("koroviev_b".to_string(), "nvidia:opp-model-b".to_string());
    preset.insert("adjudicator".to_string(), "gemini:adj-model".to_string());
    let mut presets = BTreeMap::new();
    presets.insert("minimal_v0".to_string(), preset);
    Roster::try_new(entries, presets).unwrap()
}

fn make_seats() -> ForgeSeats {
    ForgeSeats {
        constructor: Seat::new("constructor", "openrouter:ctor-model"),
        opposers: vec![
            Seat::new("koroviev_a", "openrouter:opp-model-a"),
            Seat::new("koroviev_b", "nvidia:opp-model-b"),
        ],
        adjudicator: Some(Seat::new("adjudicator", "gemini:adj-model")),
    }
}

#[test]
fn slice3_full_pipeline_verified_with_multi_family_opposers_and_narrative() {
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
    fake.push_text("constructor", &ctor_reply);
    fake.push_text("koroviev_a", "1. Keep.\n");
    fake.push_text("koroviev_b", "1. Keep.\n");
    fake.push_text("adjudicator", "DISPOSITION: ACCEPT\n");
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

    assert_eq!(out.forge.custody, CandidateCustody::BoundToCandidate);
    assert_eq!(out.forge.distinct_opposer_models, 2);
    assert_eq!(
        out.sieve.gate.terminal,
        Terminal::Verified,
        "reason={} downgrade={:?} detail={:?}",
        out.sieve.gate.reason,
        out.sieve.downgrade_reason,
        out.forge.verification.as_ref().map(|v| &v.detail)
    );
    assert_eq!(out.sieve.gate.host_disposition, Disposition::Accept);
    assert_eq!(out.sieve.route_door, GardenDoor::LeftConsolidate);
    assert_eq!(out.trace.research_status, ResearchStatus::NotEstablished);
    assert_eq!(out.garden.next_state.round_id, 2);
    assert!(out.trace.antibodies_captured.is_empty());

    let jsonl = out.trace.to_canonical_jsonl();
    assert!(jsonl.contains("\"schema\":\"omega_engine_v0/trace/v1\""));
    assert!(jsonl.contains("\"distinct_opposer_models\":2"));
    assert!(jsonl.contains("\"authority_effect\":null"));
    assert!(out.narrative.contains(&out.trace.trace_sha256()));
    assert!(out.narrative.contains("Act I — Barn & Entryway"));
    assert!(out.narrative.contains("Act VII — Immune Capture"));
}

#[test]
fn slice3_negative_controls_capture_antibodies_and_downgrade_unbound_claim() {
    let stmt = "(x + 1)**2 == x**2 + 2*x + 1";
    let mut fake = FakeModelPort::new("1. Keep.\n");
    fake.push_text(
        "constructor",
        "I discussed (x + 1)**2 == x**2 + 2*x + 1 without asserting it.",
    );
    fake.push_text("koroviev_a", "1. Keep.\n");
    fake.push_text("koroviev_b", "1. Keep.\n");
    fake.push_text("adjudicator", "DISPOSITION: ACCEPT\n");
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

    assert_eq!(out.forge.custody, CandidateCustody::UnboundClaim);
    assert_ne!(out.sieve.gate.terminal, Terminal::Verified);
    assert_eq!(out.sieve.route_door, GardenDoor::RightReplace);
    assert!(!out.trace.antibodies_captured.is_empty());
    assert!(out.trace.antibodies_captured[0].starts_with("R:UnboundClaim:s3#"));
    assert_eq!(ledger.entries().len(), 1);
}
