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
    stage_antibodies.insert("opposer".into(), vec!["AB001".into()]);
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
    p.insert("constructor".into(), "nvidia:ctor-m".into());
    p.insert("opposer".into(), "openrouter:opp-m".into());
    p.insert("consolidator".into(), "gemini:cons-m".into());
    let mut presets = BTreeMap::new();
    presets.insert("default".into(), p);
    Roster::try_new(entries, presets).unwrap()
}

fn test_seats() -> ForgeSeats {
    ForgeSeats {
        constructor: Seat::new("constructor", "nvidia:ctor-m"),
        opposers: vec![
            Seat::new("opposer_a", "openrouter:opp-m"),
            Seat::new("opposer_b", "openrouter:opp-m"),
        ],
        adjudicator: Some(Seat::new("adjudicator", "nvidia:woland-short")),
    }
}

#[test]
fn stages_1_to_4_verified_routes_to_left_garden_with_zero_authority() {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("prove (x+1)**2 == x**2 + 2*x + 1".into()),
        execution_origin: ExecutionOrigin::Synthetic,
        state: state.clone(),
        stages: default_white_barn_graph(),
        roster: test_roster(),
        preset_name: "default".into(),
        prior_generator: None,
    };
    let admitted = admit_envelope(&env).unwrap();
    assert_eq!(admitted.authority_effect, None);

    let demand: Demand = [("opt".into(), "10".into())].into();
    let reg = AntibodyRegistry::seeded();
    let handoff = receive_slip(admitted, &state, Some(&demand), &reg, "Invent:", 1).unwrap();
    assert!(!handoff.judges_the_idea);
    assert_eq!(handoff.geometry.prompt_class, PromptClass::Proof);
    assert!(handoff.geometry.novelty.is_measured());
    assert!(handoff.geometry.decidability.is_measured());
    assert!(!handoff
        .constructor_prompt
        .contains("SECRET_ANTIBODY_TEXT_NEVER_IN_CONSTRUCTOR"));

    let mut fake = FakeModelPort::new("1. Keep.");
    fake.push_error(
        "constructor",
        ProviderFailure::new(ProviderErrorKind::EmptyContent, "flaky once"),
    );
    fake.push_text("constructor", "prose\nopt=10\n");
    fake.push_text("opposer_a", "1. **Reject.** Assertion without witness.");
    fake.push_text("opposer_b", "1. **Keep.** Exact.");
    fake.push_text("adjudicator", "DISPOSITION: REJECT");

    let mut model = ControlledModel::new(fake);
    let mut acc = BudgetAccountant::new(10, 0, 0);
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

    // Retry consumed 2 calls on constructor + 2 opposers + 1 woland = 5 calls reserved
    assert_eq!(forge.begemot_attempts, 2);
    assert_eq!(acc.spent_calls(), 5);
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
        false,
        ExecutionOrigin::Synthetic,
    );
    assert!(verdict.purity_is_not_correctness);
    assert!(verdict.crf_tensor.is_some());
    assert_eq!(verdict.gate.terminal, Terminal::Verified);
    assert_eq!(verdict.gate.host_disposition, Disposition::Accept);
    assert_eq!(verdict.route_door, GardenDoor::LeftConsolidate);
    // Synthetic execution NEVER promotes mathematical or research status (R07)
    assert_eq!(
        verdict.status.mathematical_status,
        MathematicalStatus::NotEstablished
    );
    assert_eq!(
        verdict.status.research_status,
        ResearchStatus::NotEstablished
    );
    assert_eq!(verdict.authority_effect, None);

    // Regression: budget exhaustion must not be masked by a Pass verdict;
    // the canonical gate routes it to Stalled, never Verified.
    let exhausted = run_sieve(
        &handoff,
        &forge,
        Some(&demand),
        &reg,
        true,
        true,
        false,
        false,
        ExecutionOrigin::Synthetic,
    );
    assert_eq!(exhausted.gate.terminal, Terminal::Stalled);
    assert_eq!(exhausted.gate.reason, "budget_exhausted");
    assert_eq!(exhausted.route_door, GardenDoor::RightReplace);
}

#[test]
fn entryway_blocks_antibody_leak_and_wraps_layer_four_in_shell() {
    let state = test_state();
    let env = BarnEnvelope {
        arrival: Arrival::Slip("carrier<lp>\ntry<x=2>\nhit<10>\n>QED>\n".into()),
        execution_origin: ExecutionOrigin::Synthetic,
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
    assert!(handoff.shell.is_some());
    assert_eq!(handoff.round_trip_residual, Some(1));
    assert!(handoff
        .prompt_antibody_tags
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
        execution_origin: ExecutionOrigin::Synthetic,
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
    fake.push_text("constructor", "opt=10\n");
    let mut model = ControlledModel::new(fake);
    let mut acc = BudgetAccountant::new(10, 0, 0);
    let synth_req = IdentitySyntheticChecker.request(
        "S1",
        Claim::Synthetic { label: "s".into() },
        Some(Witness::Synthetic {
            asserted_verdict: HarnessVerdict::Pass,
        }),
    );
    let mut seats = test_seats();
    seats.adjudicator = None;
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
    let verdict = run_sieve(
        &handoff,
        &forge,
        None,
        &reg,
        true,
        false,
        false,
        false,
        ExecutionOrigin::Synthetic,
    );
    assert_eq!(verdict.gate.terminal, Terminal::DiagnosticOnly);
    assert_eq!(verdict.downgrade_reason, Some("synthetic_plumbing_only"));
    assert_eq!(verdict.route_door, GardenDoor::RightReplace);

    // 2. Cochain laundering antibody routes Refuse -> OpenObstruction -> RightReplace
    let mut fake2 = FakeModelPort::new("1. Keep.");
    fake2.push_text("constructor", "try<F=ln|x-5|>\nuse<F(10)-F(0)>\nopt=0\n");
    let mut model2 = ControlledModel::new(fake2);
    let mut acc2 = BudgetAccountant::new(10, 0, 0);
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
    let verdict2 = run_sieve(
        &handoff,
        &forge2,
        Some(&demand),
        &reg,
        true,
        false,
        false,
        false,
        ExecutionOrigin::Synthetic,
    );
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
    assert_eq!(res.status.outcome, Outcome::ClaimChecked);
    assert_eq!(res.rejection_class, None);

    // Barn still refuses a person on the bridge
    let env = BarnEnvelope {
        arrival: Arrival::Person,
        execution_origin: ExecutionOrigin::Host,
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
