//! Retinue Forge controls: Hella first, Begemot x3, Koroviev detailed
//! opposition, Woland adjudication/routing, conversation narrative,
//! explicit model fallback provenance. Each control can fail.

use std::collections::BTreeMap;

use _v0::app::barn::BarnEnvelope;
use _v0::app::controller::{run_round, HellaDecision, RoundInput};
use _v0::app::fake::FakeModelPort;
use _v0::app::forge::{ForgeConfig, ForgeSeats, WolandRoute};
use _v0::app::ports::{
    BuiltinCheckerRouter, ControlledModel, ModelReply, ProviderErrorKind, ProviderFailure, Seat,
};
use _v0::domain::antibody::AntibodyLedger;
use _v0::domain::budget::BudgetAccountant;
use _v0::domain::gate::Terminal;
use _v0::domain::retinue::{employee, RETINUE};
use _v0::domain::roster::{Availability, CostClass, Roster, RosterEntry};
use _v0::domain::stage_graph::default_white_barn_graph;
use _v0::domain::state::{Budget, Portfolio, RoundState};
use _v0::domain::status::ExecutionOrigin;
use _v0::symbol_wire::AntibodyRegistry;
use _v0::white_barn::Arrival;

fn entry(id: &str, provider: &str, family: &str) -> RosterEntry {
    RosterEntry {
        id: id.into(),
        provider: provider.into(),
        cost_class: CostClass::Free,
        family: family.into(),
        max_output_tokens: Some(4096),
        short_seats_only: false,
        cost_units: 0,
        availability: Availability::Available,
    }
}

fn roster() -> Roster {
    let entries = vec![
        entry("hella-m", "openrouter", "deepseek"),
        entry("begemot-local", "local", "qwen"),
        entry("begemot-alt", "openrouter", "google"),
        entry("koroviev-m", "openrouter", "deepseek"),
        entry("woland-m", "openrouter", "mistral"),
        entry("master-m", "openrouter", "deepseek"),
    ];
    let preset = BTreeMap::from([
        ("hella".into(), "openrouter:hella-m".into()),
        ("begemot".into(), "local:begemot-local".into()),
        ("begemot_alt".into(), "openrouter:begemot-alt".into()),
        ("koroviev".into(), "openrouter:koroviev-m".into()),
        ("woland".into(), "openrouter:woland-m".into()),
        ("the_master".into(), "openrouter:master-m".into()),
    ]);
    Roster::try_new(entries, BTreeMap::from([("retinue_v1".into(), preset)])).unwrap()
}

fn state() -> RoundState {
    RoundState {
        round_id: 1,
        prompt: "prove something".into(),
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

fn seats() -> ForgeSeats {
    ForgeSeats {
        begemot: Seat::new("begemot", "local:begemot-local")
            .with_alternatives(vec!["openrouter:begemot-alt".into()]),
        koroviev: Seat::new("koroviev", "openrouter:koroviev-m"),
        woland: Seat::new("woland", "openrouter:woland-m"),
    }
}

fn run(
    fake: FakeModelPort,
    retry_limit: u32,
) -> Result<_v0::app::controller::RoundOutput, _v0::app::controller::RoundRefusal> {
    let hella_seat = Seat::new("hella", "openrouter:hella-m");
    let seats = seats();
    let wire_abs = AntibodyRegistry::seeded();
    let mut model = ControlledModel::new(fake);
    let checker = BuiltinCheckerRouter;
    let mut acc = BudgetAccountant::new(12, 0, 100_000);
    let mut ledger = AntibodyLedger::new();
    run_round(
        RoundInput {
            run_id: "retinue-test",
            prompt_family: "test_family",
            parent_trace_sha256: None,
            envelope: BarnEnvelope {
                arrival: Arrival::Slip("prove something".into()),
                candidate_origin: ExecutionOrigin::Synthetic,
                state: state(),
                stages: default_white_barn_graph(),
                roster: roster(),
                preset_name: "retinue_v1".into(),
                prior_generator: None,
            },
            demand: None,
            wire_antibodies: &wire_abs,
            hella_seat: &hella_seat,
            hella_base_prompt: "Receive first.",
            hella_template_sha256: "hella-sha",
            constructor_base_prompt: "Construct.",
            constructor_template_sha256: "begemot-sha",
            opposer_base_prompt: "Oppose in detail.",
            opposer_template_sha256: "koroviev-sha",
            woland_base_prompt: "Adjudicate.",
            woland_template_sha256: "woland-sha",
            requested_layer: 1,
            seats: &seats,
            forge_config: ForgeConfig {
                retry_limit,
                ..ForgeConfig::default()
            },
            verification_request: None,
            signed_graph: None,
            antibody_cap: 5,
            stalled: false,
        },
        &mut model,
        &checker,
        &mut acc,
        &mut ledger,
    )
}

fn script_work(fake: &mut FakeModelPort) {
    fake.push_text(
        "hella",
        "I read the geometry. Work.\nHELLA_DECISION: WORK\nHELLA_REASON: admissible\n",
    );
}

fn script_forge(fake: &mut FakeModelPort, woland_text: &str) {
    for n in 1..=3 {
        fake.push_text("begemot", format!("candidate idea {n}, similar but varied"));
    }
    fake.push_text(
        "koroviev",
        "CANDIDATE 1\n1. Reject. Detailed flaw in idea 1.\nCANDIDATE 2\n1. Keep. Idea 2 survives with repairs.\nCANDIDATE 3\n1. Reject. Idea 3 collapses.\nANTIRULE: never trust the first candidate\n",
    );
    fake.push_text("woland", woland_text);
}

#[test]
fn retinue_is_twenty_two_employees_with_forge_duties() {
    assert_eq!(RETINUE.len(), 22);
    assert_eq!(employee("hella").unwrap().name, "Hella");
    assert_eq!(
        employee("begemot").unwrap().assignment.primary.provider,
        "local"
    );
    assert_eq!(
        employee("woland").unwrap().assignment.primary.slug,
        "mistralai/mistral-5-nano"
    );
}

#[test]
fn hella_ignore_stops_the_forge_and_narrative_carries_her_words() {
    let mut fake = FakeModelPort::new("unused");
    fake.push_text(
        "hella",
        "Cold syntax. This does not enter the house.\nHELLA_DECISION: IGNORE\nHELLA_REASON: hostile malformed demand\n",
    );
    let out = run(fake, 1).unwrap();
    assert_eq!(out.hella.decision, HellaDecision::Ignore);
    assert!(out.forge.is_none() && out.sieve.is_none() && out.garden.is_none());
    assert_eq!(out.trace.conversation.len(), 1);
    assert_eq!(out.trace.conversation[0].speaker_id, "hella");
    assert!(out.narrative.contains("This does not enter the house."));
    assert_eq!(out.trace.woland_route, "not_reached");
    assert!(out.trace.review_routing.is_empty());
}

#[test]
fn hella_speaks_first_and_woland_route_gates_master_review() {
    let mut fake = FakeModelPort::new("unused");
    script_work(&mut fake);
    script_forge(
        &mut fake,
        "Koroviev is right about 1 and 3. Revise 2.\nSELECTED_CANDIDATE: 2\nWOLAND_ROUTE: REVISE\nDISPOSITION: REJECT\n",
    );
    let out = run(fake, 1).unwrap();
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
    let forge = out.forge.as_ref().unwrap();
    assert_eq!(forge.begemot_candidates.len(), 3);
    assert_eq!(forge.koroviev_sections.len(), 3);
    assert!(forge.koroviev_sections[0].contains("Detailed flaw in idea 1"));
    assert_eq!(forge.woland_route, WolandRoute::Revise);
    assert_eq!(forge.selected_candidate, 2);
    // No Master review without Woland's MASTER_REVIEW route.
    assert!(forge.review_routing.is_empty());
    assert!(out.trace.review_routing.is_empty());
    // Narrative contains actual turn text and model provenance, in order.
    let h = out.narrative.find("I read the geometry.").unwrap();
    let b = out.narrative.find("candidate idea 2").unwrap();
    let k = out.narrative.find("Detailed flaw in idea 1").unwrap();
    let w = out
        .narrative
        .find("Koroviev is right about 1 and 3.")
        .unwrap();
    assert!(h < b && b < k && k < w);
    assert!(out.novella.contains("Woland"));
    // Learning candidate linked to prompt family + Koroviev's turn (seq 5).
    assert_eq!(out.learning_candidates.len(), 1);
    let c = &out.learning_candidates[0];
    assert_eq!(c.kind, "antirule");
    assert_eq!(c.prompt_family, "test_family");
    assert_eq!(c.source_turns, vec![5]);
    assert_eq!(c.status, "candidate_only");
    assert!(c.authority_effect.is_none());
    // Conversation never mints verification.
    assert_ne!(
        out.sieve.as_ref().unwrap().gate.terminal,
        Terminal::Verified
    );
    assert!(out
        .trace
        .to_canonical_jsonl()
        .contains("\"authority_effect\":null"));
}

#[test]
fn begemot_explicit_alternative_answers_only_after_primary_failure_and_is_recorded() {
    let mut fake = FakeModelPort::new("unused");
    script_work(&mut fake);
    // Candidate 1: local primary fails, OpenRouter alternative answers.
    fake.push_error(
        "begemot",
        ProviderFailure::new(ProviderErrorKind::ProviderError, "local server down"),
    );
    fake.push_result(
        "begemot",
        Ok(ModelReply {
            text: "candidate idea 1 via the alternative".into(),
            model_id: "openrouter:begemot-alt".into(),
            provider: "openrouter".into(),
            model_slug: "google/gemma-4-26b-a4b-it:free".into(),
            token_units: 7,
            finish_reason: "stop".into(),
        }),
    );
    fake.push_text("begemot", "candidate idea 2");
    fake.push_text("begemot", "candidate idea 3");
    fake.push_text(
        "koroviev",
        "CANDIDATE 1\n1. Keep.\nCANDIDATE 2\n1. Keep.\nCANDIDATE 3\n1. Keep.\n",
    );
    fake.push_text(
        "woland",
        "Proceed.\nSELECTED_CANDIDATE: 1\nWOLAND_ROUTE: MASTER_REVIEW\nDISPOSITION: ACCEPT\n",
    );
    let out = run(fake, 1).unwrap();
    let turn = &out.trace.conversation[1];
    assert_eq!(turn.speaker_id, "begemot");
    assert!(turn.fallback_used);
    assert_eq!(turn.configured_model_key, "local:begemot-local");
    assert_eq!(turn.actual_model_key, "openrouter:begemot-alt");
    assert_eq!(turn.actual_provider, "openrouter");
    assert_eq!(turn.actual_model_slug, "google/gemma-4-26b-a4b-it:free");
    assert!(out.narrative.contains("explicit alternative answered"));
    assert!(!out.trace.review_routing.is_empty());
}

#[test]
fn koroviev_missing_a_candidate_section_refuses() {
    let mut fake = FakeModelPort::new("unused");
    script_work(&mut fake);
    for n in 1..=3 {
        fake.push_text("begemot", format!("idea {n}"));
    }
    fake.push_text("koroviev", "CANDIDATE 1\n1. Keep.\nCANDIDATE 2\n1. Keep.\n");
    fake.push_text(
        "woland",
        "SELECTED_CANDIDATE: 1\nWOLAND_ROUTE: STOP\nDISPOSITION: REJECT\n",
    );
    let err = match run(fake, 1) {
        Ok(_) => panic!("expected refusal"),
        Err(e) => e,
    };
    assert!(format!("{err}").contains("OppositionSections"), "{err}");
}

#[test]
fn woland_without_a_route_refuses_instead_of_defaulting() {
    let mut fake = FakeModelPort::new("unused");
    script_work(&mut fake);
    script_forge(&mut fake, "Fine, whatever. DISPOSITION: ACCEPT\n");
    let err = match run(fake, 1) {
        Ok(_) => panic!("expected refusal"),
        Err(e) => e,
    };
    assert!(format!("{err}").contains("WolandRouteParse"), "{err}");
}

#[test]
fn hella_without_a_decision_refuses_before_anyone_else() {
    let mut fake = FakeModelPort::new("unused");
    fake.push_text("hella", "Hmm, interesting geometry.");
    let err = match run(fake, 1) {
        Ok(_) => panic!("expected refusal"),
        Err(e) => e,
    };
    assert!(format!("{err}").contains("HELLA_DECISION"), "{err}");
}
