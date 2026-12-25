use std::collections::BTreeMap;

use _v0::app::barn::{admit_envelope, BarnEnvelope, BarnRefusal};
use _v0::app::entryway::{receive_slip, EntrywayRefusal};
use _v0::app::fake::FakeModelPort;
use _v0::app::forge::{run_forge, ForgeConfig, ForgeSeats};
use _v0::app::ports::{
    BuiltinCheckerRouter, ControlledModel, HostCheckerPort, ProviderErrorKind, ProviderFailure,
    Seat,
};
use _v0::app::sieve::{run_sieve, GardenDoor};
use _v0::domain::budget::BudgetAccountant;
use _v0::domain::gate::{Disposition, HarnessVerdict, Terminal};
use _v0::domain::opposition::WitnessKind;
use _v0::domain::roster::{Availability, CostClass, Roster, RosterEntry};
use _v0::domain::stage_graph::default_white_barn_graph;
use _v0::domain::state::{AntibodyRule, Budget, DeadEnd, Mutagen, Operon, Portfolio, RoundState};
use _v0::domain::status::{ExecutionOrigin, MathematicalStatus, Outcome, ResearchStatus};
use _v0::domain::verification::{
    Claim, HostChecker, IdentitySyntheticChecker, RationalIdentityChecker, SignedGraphChecker,
    Witness,
};
use _v0::symbol_wire::{AntibodyRegistry, Demand, Route};
use _v0::white_barn::{Arrival, PromptClass, Refusal as SiteRefusal};
use _v0::{bowtie, bowtie_protected, stacked_cycle_repair};

type NoReplay = fn(WitnessKind, &str) -> Result<HarnessVerdict, ()>;

fn test_state() -> RoundState {
    let mut stage_antibodies = BTreeMap::new();
    stage_antibodies.insert("koroviev".into(), vec!["AB001".into()]);
    RoundState {
        round_id: 5,
        prompt: "Verify polynomial identity.".into(),
        operons: vec![Operon {
            id: "OP1".into(),
            text: "Exact arithmetic only.".into(),
            source: "host".into(),
        }],
        dead_ends: vec![DeadEnd {
            id: "DE1".into(),
            text: "Float approximations.".into(),
            reason: "Refused".into(),
        }],
        antibodies: vec![AntibodyRule {
            id: "AB001".into(),
            definition: "SECRET_ANTIBODY_TEXT_NEVER_IN_CONSTRUCTOR".into(),
        }],
        portfolio: Portfolio {
            alien_wildcard: Some("OP1".into()),
            coupler: None,
            boundary_anchor: None,
        },
        budget: Budget {
            max_calls: 20,
            max_cost_units: 0,
            spent_calls: 0,
            spent_cost_units: 0,
        },
        mutagens: vec![Mutagen::Sparsity],
        sanctuary: vec![],
        stage_antibodies,
    }
}

fn test_roster() -> Roster {
    let entries = vec![
        RosterEntry {
            id: "ctor-m".into(),
            provider: "nvidia".into(),
            cost_class: CostClass::Free,
            family: "nvidia".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "opp-m".into(),
            provider: "openrouter".into(),
            cost_class: CostClass::Free,
            family: "recursive".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "woland-short".into(),
            provider: "nvidia".into(),
            cost_class: CostClass::Free,
            family: "nvidia".into(),
            max_output_tokens: None,
            short_seats_only: true,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "cons-m".into(),
            provider: "gemini".into(),
            cost_class: CostClass::Free,
            family: "google".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
    ];
    let mut p = BTreeMap::new();
    p.insert("begemot".into(), "nvidia:ctor-m".into());
    p.insert("koroviev".into(), "openrouter:opp-m".into());
    p.insert("the_master".into(), "gemini:cons-m".into());
    p.insert("woland".into(), "nvidia:woland-short".into());
    let mut presets = BTreeMap::new();
    presets.insert("default".into(), p);
    Roster::try_new(entries, presets).unwrap()
}

fn test_seats() -> ForgeSeats {
    ForgeSeats {
        begemot: Seat::new("begemot", "nvidia:ctor-m"),
        koroviev: Seat::new("koroviev", "openrouter:opp-m"),
        woland: Seat::new("woland", "nvidia:woland-short"),
    }
}

fn koroviev_keep() -> &'static str {
    "CANDIDATE 1\n1. Keep.\nCANDIDATE 2\n1. Keep.\nCANDIDATE 3\n1. Keep.\n"
}

fn woland_route(route: &str, selected: usize, disposition: &str) -> String {
    format!("Peace.\nSELECTED_CANDIDATE: {selected}\nWOLAND_ROUTE: {route}\nDISPOSITION: {disposition}\n")
}

/// Script one full Forge conversation: Begemot x3, Koroviev, Woland.
fn script_forge(fake: &mut FakeModelPort, candidate: &str) {
    for _ in 0..3 {
        fake.push_text("begemot", candidate);
    }
    fake.push_text("koroviev", koroviev_keep());
    fake.push_text("woland", woland_route("MASTER_REVIEW", 1, "ACCEPT"));
}

#[test]
fn stages_1_to_4_verified_routes_to_left_garden_with_zero_authority() {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("prove (x+1)**2 == x**2 + 2*x + 1".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    assert_eq!(admitted.authority_effect(), None);

    let demand: Demand = [("opt".into(), "10".into())].into();
    let reg = AntibodyRegistry::seeded();
    let handoff = receive_slip(admitted, &state, Some(&demand), &reg, "Invent:", 1).unwrap();
    assert!(!handoff.judges_the_idea());
    assert_eq!(handoff.geometry().prompt_class, PromptClass::Proof);
    assert!(handoff.geometry().novelty.is_heuristic());
    assert!(handoff.geometry().decidability.is_heuristic());
    assert!(!handoff
        .constructor_prompt()
        .contains("SECRET_ANTIBODY_TEXT_NEVER_IN_CONSTRUCTOR"));

    let mut fake = FakeModelPort::new("1. Keep.");
    fake.push_error(
        "begemot",
        ProviderFailure::new(ProviderErrorKind::EmptyContent, "flaky once"),
    );
    for _ in 0..3 {
        fake.push_text("begemot", "ASSERT C1 (x+1)**2 == x**2 + 2*x + 1\nopt=10\n");
    }
    fake.push_text(
        "koroviev",
        "CANDIDATE 1\n1. **Reject.** Assertion without witness.\nCANDIDATE 2\n1. **Keep.** Exact.\nCANDIDATE 3\n1. **Keep.** Exact.\nANTIPATTERN: asserting without a witness line\n",
    );
    fake.push_text("woland", woland_route("MASTER_REVIEW", 1, "REJECT"));

    let mut model = ControlledModel::new(fake);
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let stmt = "(x+1)**2 == x**2 + 2*x + 1";
    let req = RationalIdentityChecker.request(
        "C1",
        Claim::RationalIdentity {
            statement: stmt.into(),
        },
        Some(Witness::RationalIdentity {
            statement: stmt.into(),
        }),
    );
    let g = bowtie();
    let prot = bowtie_protected();
    let forge = run_forge::<_, _, NoReplay>(
        &handoff,
        &state,
        &test_seats(),
        ForgeConfig::default(),
        &mut model,
        &BuiltinCheckerRouter,
        &mut acc,
        Some(&req),
        Some((&g, &prot)),
        "Attack:",
        "Judge:",
        None,
    )
    .unwrap();

    // Retry on candidate 1, then 3 candidates + Koroviev + Woland = 6 calls.
    assert_eq!(forge.begemot_candidates.len(), 3);
    assert_eq!(forge.begemot_attempts, 4);
    assert_eq!(acc.spent_calls(), 6);
    assert_eq!(forge.adjudication.assertion_only_rejects, 1);
    assert!(!forge.adjudication.effective_reject);
    assert!(forge.adjudication.disagreement); // Woland said REJECT, host accepted
    assert!(forge.woland_phi.is_some());

    let verdict = run_sieve(
        &handoff,
        &forge,
        Some(&demand),
        &reg,
        true,
        acc.exhausted(),
        false,
    );
    assert!(verdict.purity_is_not_correctness);
    assert!(verdict.crf_tensor.is_some());
    assert_eq!(verdict.gate.terminal, Terminal::Verified);
    assert_eq!(verdict.gate.host_disposition, Disposition::Accept);
    assert_eq!(verdict.route_door, GardenDoor::LeftConsolidate);
    // R04: synthetic candidate + real host checker on the candidate's own
    // stated claim establishes that statement (evidence origin Host);
    // research status never promotes.
    assert_eq!(verdict.candidate_origin, ExecutionOrigin::Synthetic);
    assert_eq!(verdict.evidence_origin, ExecutionOrigin::Host);
    assert_eq!(
        verdict.status.mathematical_status(),
        MathematicalStatus::Proved
    );
    assert_eq!(
        verdict.status.research_status(),
        ResearchStatus::NotEstablished
    );
    assert_eq!(
        forge.custody,
        _v0::app::forge::CandidateCustody::BoundToCandidate
    );
    // One Koroviev, three candidate sections, one model source: advisory only.
    assert_eq!(forge.distinct_opposer_models, 1);
    assert_eq!(forge.adjudication.opposition_calls, 3);
    assert_eq!(forge.selected_candidate, 1);
    assert!(!forge.review_routing.is_empty());
    assert_eq!(verdict.authority_effect, None);

    // Regression: budget exhaustion must not be masked by a Pass verdict;
    // the canonical gate routes it to Stalled, never Verified.
    let exhausted = run_sieve(&handoff, &forge, Some(&demand), &reg, true, true, false);
    assert_eq!(exhausted.gate.terminal, Terminal::Stalled);
    assert_eq!(exhausted.gate.reason, "budget_exhausted");
    assert_eq!(exhausted.route_door, GardenDoor::RightReplace);
}

#[test]
fn entryway_blocks_antibody_leak_and_wraps_layer_four_in_shell() {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("carrier<lp>\ntry<x=2>\nhit<10>\n>QED>\n".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    let reg = AntibodyRegistry::seeded();

    // Requested layer 4 -> wrapped lawfully in Shell, residual reported
    let handoff = receive_slip(admitted.clone(), &state, None, &reg, "Base", 4).unwrap();
    assert!(handoff.shell().is_some());
    assert_eq!(handoff.round_trip_residual(), Some(1));
    assert!(handoff
        .prompt_antibody_tags()
        .contains(&"layer_limit_shell_wrapped".to_string()));

    // Leaked antibody text in constructor template -> hard refusal
    let err = receive_slip(
        admitted,
        &state,
        None,
        &reg,
        "Remember: SECRET_ANTIBODY_TEXT_NEVER_IN_CONSTRUCTOR",
        1,
    )
    .unwrap_err();
    assert_eq!(err.code(), "ANTIBODY_LEAK");
    assert!(matches!(err, EntrywayRefusal::AntibodyLeak { .. }));
}

#[test]
fn sieve_blocks_synthetic_checker_cochain_laundering_and_counterexamples() {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("prove (x+1)**2 == x**2 + 1".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    let reg = AntibodyRegistry::seeded();
    let handoff = receive_slip(admitted, &state, None, &reg, "Base", 1).unwrap();

    // 1. IdentitySyntheticChecker PASS is downgraded to DiagnosticOnly -> RightReplace
    let mut fake = FakeModelPort::new("1. Keep.");
    script_forge(&mut fake, "opt=10\n");
    let mut model = ControlledModel::new(fake);
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let synth_req = IdentitySyntheticChecker.request(
        "S1",
        Claim::Synthetic { label: "s".into() },
        Some(Witness::Synthetic {
            asserted_verdict: HarnessVerdict::Pass,
        }),
    );
    let seats = test_seats();
    let forge = run_forge::<_, _, NoReplay>(
        &handoff,
        &state,
        &seats,
        ForgeConfig::default(),
        &mut model,
        &BuiltinCheckerRouter,
        &mut acc,
        Some(&synth_req),
        None,
        "Opp",
        "",
        None,
    )
    .unwrap();
    let verdict = run_sieve(&handoff, &forge, None, &reg, true, false, false);
    assert_eq!(verdict.gate.terminal, Terminal::DiagnosticOnly);
    assert_eq!(verdict.downgrade_reason, Some("synthetic_plumbing_only"));
    assert_eq!(verdict.route_door, GardenDoor::RightReplace);

    // 2. Cochain laundering antibody routes Refuse -> OpenObstruction -> RightReplace
    let mut fake2 = FakeModelPort::new("1. Keep.");
    script_forge(&mut fake2, "try<F=ln|x-5|>\nuse<F(10)-F(0)>\nopt=0\n");
    let mut model2 = ControlledModel::new(fake2);
    let mut acc2 = BudgetAccountant::new(10, 0, 10_000);
    let demand: Demand = [("opt".into(), "0".into())].into();
    let forge2 = run_forge::<_, _, NoReplay>(
        &handoff,
        &state,
        &seats,
        ForgeConfig::default(),
        &mut model2,
        &BuiltinCheckerRouter,
        &mut acc2,
        None,
        None,
        "Opp",
        "",
        None,
    )
    .unwrap();
    let verdict2 = run_sieve(&handoff, &forge2, Some(&demand), &reg, true, false, false);
    assert_eq!(
        verdict2.antibody_hit,
        Some(("cochain_laundering".into(), Route::Refuse))
    );
    assert_eq!(verdict2.gate.terminal, Terminal::OpenObstruction);
    assert_eq!(verdict2.route_door, GardenDoor::RightReplace);
}

#[test]
fn signed_graph_checker_audits_stacked_certificate_and_barn_refuses_person() {
    let g = bowtie();
    let prot = bowtie_protected();
    let repaired = stacked_cycle_repair(&g, &prot).unwrap();
    let edges = vec![
        (0, 1, 1),
        (1, 2, 1),
        (2, 0, 1),
        (0, 3, 0),
        (3, 4, 0),
        (4, 0, 0),
    ];
    let req = SignedGraphChecker.request(
        "SG1",
        Claim::SignedGraphRepair {
            vertices: 5,
            edges,
            protected: prot,
        },
        Some(Witness::SignedGraphRepair(repaired.certificate)),
    );
    let res = BuiltinCheckerRouter.check_request(&req);
    assert!(res.binds(&req));
    assert_eq!(res.verdict, HarnessVerdict::Pass);
    assert_eq!(res.status.reported_outcome(), Outcome::ClaimChecked);
    assert_eq!(res.rejection_class, None);

    // Barn still refuses a person on the bridge
    let env = BarnEnvelope {
        arrival: Arrival::Person,
        candidate_origin: ExecutionOrigin::Host,
        state: test_state(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    assert_eq!(
        admit_envelope(&env).unwrap_err(),
        BarnRefusal::Site(SiteRefusal::PersonNotAdmitted)
    );
}

// --- R01-R17 adversarial custody controls (T01-T15) ---

fn custody_pipeline(
    candidate: &str,
    claim_stmt: &str,
) -> (
    _v0::app::entryway::EntrywayHandoff,
    _v0::app::forge::ForgeOutcome,
) {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("prove the identity".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    let reg = AntibodyRegistry::seeded();
    let handoff = receive_slip(admitted, &state, None, &reg, "Base", 1).unwrap();
    let mut fake = FakeModelPort::new("1. Keep.");
    script_forge(&mut fake, candidate);
    let mut model = ControlledModel::new(fake);
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let req = RationalIdentityChecker.request(
        "C1",
        Claim::RationalIdentity {
            statement: claim_stmt.into(),
        },
        Some(Witness::RationalIdentity {
            statement: claim_stmt.into(),
        }),
    );
    let seats = test_seats();
    let forge = run_forge::<_, _, NoReplay>(
        &handoff,
        &state,
        &seats,
        ForgeConfig::default(),
        &mut model,
        &BuiltinCheckerRouter,
        &mut acc,
        Some(&req),
        None,
        "Opp",
        "",
        None,
    )
    .unwrap();
    (handoff, forge)
}

#[test]
fn unrelated_verification_cannot_accept_or_consolidate_candidate() {
    let reg = AntibodyRegistry::seeded();
    // T01: unrelated candidate + true identity.
    let (handoff, forge) = custody_pipeline("prose\nopt=10\n", "(x+1)**2 == x**2 + 2*x + 1");
    assert_eq!(
        forge.custody,
        _v0::app::forge::CandidateCustody::UnboundClaim
    );
    let verdict = run_sieve(&handoff, &forge, None, &reg, true, false, false);
    assert_ne!(verdict.gate.terminal, Terminal::Verified);
    assert_eq!(verdict.route_door, GardenDoor::RightReplace);
    assert_eq!(
        verdict.downgrade_reason,
        Some("verification_unbound_to_candidate")
    );

    // False identity stated by candidate, different true identity verified.
    let (handoff, forge) = custody_pipeline(
        "(x+1)**2 == x**2 + 1\nopt=10\n",
        "(x+1)**2 == x**2 + 2*x + 1",
    );
    let verdict = run_sieve(&handoff, &forge, None, &reg, true, false, false);
    assert_ne!(verdict.gate.terminal, Terminal::Verified);
    assert_eq!(verdict.route_door, GardenDoor::RightReplace);

    // Candidate modified after forge: custody hash mismatch downgrades.
    let (handoff, mut forge) = custody_pipeline(
        "ASSERT C1 (x+1)**2 == x**2 + 2*x + 1\nopt=10\n",
        "(x+1)**2 == x**2 + 2*x + 1",
    );
    forge.begemot_reply.text = "tampered candidate".into();
    let verdict = run_sieve(&handoff, &forge, None, &reg, true, false, false);
    assert_ne!(verdict.gate.terminal, Terminal::Verified);
    assert_eq!(
        verdict.downgrade_reason,
        Some("custody_substituted_after_forge")
    );
}

#[test]
fn envelope_fingerprint_binds_roster_and_stage_graph() {
    // T03/T04: same slip/preset/state, different roster or stages.
    let base = BarnEnvelope {
        arrival: Arrival::Slip("prove".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: test_state(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let a = admit_envelope(&base).unwrap();

    let mut stages = default_white_barn_graph();
    stages[0].name = "renamed barn".into();
    let mut env2 = base.clone();
    env2.stages = stages;
    let b = admit_envelope(&env2).unwrap();
    assert_ne!(a.envelope_sha256(), b.envelope_sha256());

    // Roster with a different opposer family under the same preset name.
    let mut entries: Vec<RosterEntry> = test_roster().entries().to_vec();
    entries[1].family = "other-family".into();
    let mut p = BTreeMap::new();
    p.insert("begemot".into(), "nvidia:ctor-m".into());
    p.insert("koroviev".into(), "openrouter:opp-m".into());
    p.insert("the_master".into(), "gemini:cons-m".into());
    p.insert("woland".into(), "nvidia:woland-short".into());
    let mut presets = BTreeMap::new();
    presets.insert("default".into(), p);
    let mut env3 = base.clone();
    env3.roster = Roster::try_new(entries, presets).unwrap();
    let c = admit_envelope(&env3).unwrap();
    assert_ne!(a.envelope_sha256(), c.envelope_sha256());
}

#[test]
fn state_and_seat_substitution_are_refused() {
    // T02: admit state A, present state B at entryway.
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("prove".into()),
        candidate_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    let reg = AntibodyRegistry::seeded();
    let mut other = state.clone();
    other.round_id = 6;
    let err = receive_slip(admitted.clone(), &other, None, &reg, "Base", 1).unwrap_err();
    assert_eq!(err.code(), "STATE_SUBSTITUTED");

    // T05: execution seat model not in admitted preset.
    let handoff = receive_slip(admitted, &state, None, &reg, "Base", 1).unwrap();
    let mut seats = test_seats();
    seats.woland = Seat::new("woland", "nvidia:not-in-roster");
    let mut model = ControlledModel::new(FakeModelPort::new("1. Keep."));
    let mut acc = BudgetAccountant::new(10, 0, 10_000);
    let err = run_forge::<_, _, NoReplay>(
        &handoff,
        &state,
        &seats,
        ForgeConfig::default(),
        &mut model,
        &BuiltinCheckerRouter,
        &mut acc,
        None,
        None,
        "Opp",
        "",
        None,
    )
    .unwrap_err();
    assert!(matches!(
        err,
        _v0::app::forge::ForgeRefusal::SeatNotAdmitted { .. }
    ));
    assert_eq!(acc.spent_calls(), 0, "refused before any model call");
}

#[test]
fn malformed_wire_is_retained_and_english_is_not_a_packet() {
    // T08/R09.
    let state = test_state();
    let reg = AntibodyRegistry::seeded();
    let mk = |slip: &str| {
        let env = BarnEnvelope {
            arrival: Arrival::Slip(slip.into()),
            candidate_origin: ExecutionOrigin::Synthetic,
            state: state.clone(),
            stages: default_white_barn_graph(),
            roster: test_roster(),
            preset_name: "default".into(),
            prior_generator: None,
        };
        receive_slip(admit_envelope(&env).unwrap(), &state, None, &reg, "Base", 1).unwrap()
    };
    let malformed = mk("try<x=2\ncarrier<lp\n");
    assert!(matches!(
        malformed.packet_parse(),
        _v0::app::entryway::PacketParse::Malformed { .. }
    ));
    assert!(malformed
        .prompt_antibody_tags()
        .contains(&"malformed_wire_packet".to_string()));
    let english = mk("please prove the identity carefully");
    assert_eq!(
        english.packet_parse(),
        &_v0::app::entryway::PacketParse::NotPacket
    );
}

#[test]
fn contains_is_not_asserts_structured_binding_only() {
    // R21: quoting a true identity while asserting a false one binds nothing.
    let stmt = "(x+1)**2 == x**2 + 2*x + 1";
    for candidate in [
        // Quoted true identity, false assertion in prose.
        "\"(x+1)**2 == x**2 + 2*x + 1\" is known; I assert (x+1)**2 == x**2 + 1",
        // Explicit rejection of the checked statement.
        "I reject (x+1)**2 == x**2 + 2*x + 1",
        // Claim-id reuse with a different payload.
        "ASSERT C1 (x+1)**2 == x**2 + 1",
        // Same statement under a different claim id.
        "ASSERT C2 (x+1)**2 == x**2 + 2*x + 1",
        // Changed assumptions retaining the conclusion.
        "ASSERT C1 assuming x=0 (x+1)**2 == x**2 + 2*x + 1",
        // Bare statement without structured assertion.
        "(x+1)**2 == x**2 + 2*x + 1",
    ] {
        let (_, forge) = custody_pipeline(candidate, stmt);
        assert_eq!(
            forge.custody,
            _v0::app::forge::CandidateCustody::UnboundClaim,
            "candidate must not bind: {candidate}"
        );
    }
    // Multiple claims: only the evaluated claim's ASSERT line binds.
    let (_, forge) = custody_pipeline(
        "ASSERT C9 x == x + 1\nASSERT C1 (x+1)**2 == x**2 + 2*x + 1",
        stmt,
    );
    assert_eq!(
        forge.custody,
        _v0::app::forge::CandidateCustody::BoundToCandidate
    );
    let (_, forge) = custody_pipeline("ASSERT C9 x == x + 1", stmt);
    assert_eq!(
        forge.custody,
        _v0::app::forge::CandidateCustody::UnboundClaim
    );
}
