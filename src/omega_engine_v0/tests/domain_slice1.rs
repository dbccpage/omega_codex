use std::collections::{BTreeMap, BTreeSet};

use _v0::domain::budget::BudgetAccountant;
use _v0::domain::gate::{gate, Disposition, GateInput, HarnessVerdict, Terminal};
use _v0::domain::roster::{Availability, CostClass, Roster, RosterEntry, RosterRefusal};
use _v0::domain::stage_graph::{
    default_white_barn_graph, execute_stage_graph, topo_order, Stage, StageGraphRefusal,
};
use _v0::domain::state::{
    apply_antibodies, sanctuary_status, state_identity, validate_consolidation, validate_state,
    AntibodyRule, Budget, DeadEnd, DomainRefusal, Mutagen, Operon, Portfolio, RoundState,
    SanctuaryEntry, SanctuaryOutcome, SanctuaryStatus,
};
use _v0::domain::status::{
    ExecutionOrigin, MathematicalStatus, Outcome, ReplayLevel, ResearchStatus, StatusFields,
};

fn sample_state() -> RoundState {
    let mut stage_antibodies = BTreeMap::new();
    stage_antibodies.insert(
        "opposer".to_string(),
        vec!["AB001".to_string(), "AB010".to_string()],
    );
    RoundState {
        round_id: 5,
        prompt: "Coupled non-commuting two-path clock crucible (round_005).".to_string(),
        operons: vec![Operon {
            id: "OP1".to_string(),
            text: "Chain concatenation is non-commuting on distinct move sequences.".to_string(),
            source: "round_005 harness scope".to_string(),
        }],
        dead_ends: vec![DeadEnd {
            id: "DE1".to_string(),
            text: "Lookup table keyed by path pair.".to_string(),
            reason: "Rejected by harness no_lookup_table check.".to_string(),
        }],
        antibodies: vec![
            AntibodyRule {
                id: "AB001".to_string(),
                definition: "Candidate must not crash on empty, one-move, or two-move paths."
                    .to_string(),
            },
            AntibodyRule {
                id: "AB010".to_string(),
                definition: "No lookup table or memorised correlation table.".to_string(),
            },
        ],
        portfolio: Portfolio {
            alien_wildcard: Some("OP1".to_string()),
            coupler: None,
            boundary_anchor: None,
        },
        budget: Budget {
            max_calls: 40,
            max_cost_units: 0,
            spent_calls: 0,
            spent_cost_units: 0,
        },
        mutagens: vec![
            Mutagen::AlienSubstrate,
            Mutagen::SingleRuleCoupling,
            Mutagen::Sparsity,
        ],
        sanctuary: vec![],
        stage_antibodies,
    }
}

#[test]
fn state_validation_bare_ab_and_order_independent_identity() {
    let s = sample_state();
    validate_state(&s).unwrap();
    let id1 = state_identity(&s).unwrap();

    let mut reordered = s.clone();
    reordered.antibodies.reverse();
    reordered.mutagens.reverse();
    reordered
        .stage_antibodies
        .get_mut("opposer")
        .unwrap()
        .reverse();
    assert_eq!(id1, state_identity(&reordered).unwrap());

    let mut bare_ref = s.clone();
    bare_ref.operons[0].text = "violates AB999 silently".to_string();
    assert_eq!(
        validate_state(&bare_ref).unwrap_err().code(),
        "BARE_AB_REFERENCE"
    );

    let mut bare_def = s.clone();
    bare_def.antibodies[0].definition = "AB001".to_string();
    assert_eq!(
        validate_state(&bare_def).unwrap_err().code(),
        "BARE_ANTIBODY_DEFINITION"
    );

    let mut cross_dup = s.clone();
    cross_dup.dead_ends[0].id = "OP1".to_string();
    assert_eq!(
        validate_state(&cross_dup).unwrap_err().code(),
        "DUPLICATE_ID"
    );
}

#[test]
fn consolidation_custody_blocks_drop_redefinition_and_cap() {
    let prev = sample_state();
    let mut next = prev.clone();
    next.round_id = 6;
    next.budget.spent_calls = 3;
    validate_consolidation(&prev, &next, 5).unwrap();

    // Antibody cap enforced
    assert_eq!(
        validate_consolidation(&prev, &next, 1).unwrap_err().code(),
        "ANTIBODY_CAP_EXCEEDED"
    );

    // Dropping verified operon refused (R10)
    let mut dropped = next.clone();
    dropped.operons.clear();
    dropped.portfolio = Portfolio::default();
    assert_eq!(
        validate_consolidation(&prev, &dropped, 5)
            .unwrap_err()
            .code(),
        "VERIFIED_RECORD_DISCARDED"
    );

    // Redefining antibody refused
    let mut redefined = next.clone();
    redefined.antibodies[0].definition = "silently replaced".to_string();
    assert_eq!(
        validate_consolidation(&prev, &redefined, 5)
            .unwrap_err()
            .code(),
        "ANTIBODY_REDEFINED"
    );

    // Normalized duplicate dead end refused
    let mut dup_de = next.clone();
    dup_de.dead_ends.push(DeadEnd {
        id: "DE2".to_string(),
        text: "  lookup   TABLE keyed by path pair. ".to_string(),
        reason: "again".to_string(),
    });
    assert_eq!(
        validate_consolidation(&prev, &dup_de, 5)
            .unwrap_err()
            .code(),
        "DUPLICATE_DEAD_END"
    );
}

#[test]
fn sanctuary_protects_two_rounds_then_judges() {
    let idea = vec![SanctuaryEntry {
        idea_id: "seed".to_string(),
        entered_round: 1,
        text: "alien seed".to_string(),
    }];
    let failing: BTreeSet<&str> = ["seed"].into_iter().collect();
    assert_eq!(sanctuary_status(1, 2).unwrap(), SanctuaryStatus::Protected);
    assert_eq!(sanctuary_status(1, 3).unwrap(), SanctuaryStatus::Judged);
    assert_eq!(
        apply_antibodies(&idea, &failing, 1).unwrap()[0].outcome,
        SanctuaryOutcome::ProtectedSurvives
    );
    assert_eq!(
        apply_antibodies(&idea, &failing, 2).unwrap()[0].outcome,
        SanctuaryOutcome::ProtectedSurvives
    );
    assert_eq!(
        apply_antibodies(&idea, &failing, 3).unwrap()[0].outcome,
        SanctuaryOutcome::JudgedRejected
    );
    assert_eq!(
        apply_antibodies(&idea, &BTreeSet::new(), 3).unwrap()[0].outcome,
        SanctuaryOutcome::JudgedKept
    );
    assert!(matches!(
        sanctuary_status(3, 2),
        Err(DomainRefusal::SanctuaryRound(_))
    ));
}

#[test]
fn white_barn_stage_graph_orders_and_refuses_model_on_host() {
    let stages = default_white_barn_graph();
    let order = topo_order(&stages).unwrap();
    let ids: Vec<&str> = order.iter().map(|s| s.id.as_str()).collect();
    let pos = |id: &str| ids.iter().position(|&x| x == id).unwrap();
    assert!(pos("barn") < pos("entryway"));
    assert!(pos("entryway") < pos("begemot"));
    assert!(pos("begemot") < pos("host_check"));
    assert!(pos("host_check") < pos("koroviev_a"));
    assert!(pos("host_check") < pos("koroviev_b"));
    assert!(pos("koroviev_b") < pos("host_replay"));
    assert!(pos("host_replay") < pos("woland"));
    assert!(pos("woland") < pos("sieve"));
    assert!(pos("sieve") < pos("consolidator"));
    assert!(pos("consolidator") < pos("gardens"));
    assert!(pos("gardens") < pos("immune"));

    let executed = execute_stage_graph(&stages, |_| Ok(())).unwrap();
    assert_eq!(executed.len(), stages.len());

    let mut bad = Stage::host("sieve", "bad", "sieve_gate", &[]);
    bad.seat = Some("woland".to_string());
    assert_eq!(
        topo_order(&[bad]).unwrap_err().code(),
        "MODEL_ON_HOST_STAGE"
    );

    let cyc = vec![
        Stage::host("a", "a", "h", &["b"]),
        Stage::host("b", "b", "h", &["a"]),
    ];
    assert!(matches!(
        topo_order(&cyc),
        Err(StageGraphRefusal::StageCycle(_))
    ));
}

#[test]
fn roster_enforces_family_short_seat_paid_and_ambiguity() {
    let entries = vec![
        RosterEntry {
            id: "ultra".into(),
            provider: "nvidia".into(),
            cost_class: CostClass::Free,
            family: "nvidia".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "ultra".into(),
            provider: "openrouter".into(),
            cost_class: CostClass::Free,
            family: "nvidia".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "glm-flash".into(),
            provider: "nvidia".into(),
            cost_class: CostClass::Free,
            family: "z-ai".into(),
            max_output_tokens: Some(1024),
            short_seats_only: true,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "gemini-4-hydrogen".into(),
            provider: "gemini".into(),
            cost_class: CostClass::Free,
            family: "google".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 0,
            availability: Availability::Available,
        },
        RosterEntry {
            id: "paid-model".into(),
            provider: "openrouter".into(),
            cost_class: CostClass::Metered,
            family: "deepseek".into(),
            max_output_tokens: None,
            short_seats_only: false,
            cost_units: 1,
            availability: Availability::Available,
        },
    ];
    let mut default_preset = BTreeMap::new();
    default_preset.insert("constructor".into(), "nvidia:ultra".into());
    default_preset.insert("adjudicator".into(), "nvidia:glm-flash".into());
    default_preset.insert("consolidator".into(), "gemini:gemini-4-hydrogen".into());
    let mut presets = BTreeMap::new();
    presets.insert("default".into(), default_preset);

    let roster = Roster::try_new(entries.clone(), presets).unwrap();
    assert!(matches!(
        roster.resolve("ultra"),
        Err(RosterRefusal::AmbiguousModel { .. })
    ));
    assert!(matches!(
        roster.fallback_order("constructor", "nvidia:glm-flash", false),
        Err(RosterRefusal::ShortSeatOnly { .. })
    ));
    assert!(matches!(
        roster.fallback_order("constructor", "openrouter:paid-model", false),
        Err(RosterRefusal::PaidRefused(_))
    ));
    let fallback = roster
        .fallback_order("constructor", "nvidia:ultra", false)
        .unwrap();
    assert!(!fallback.iter().any(|e| e.short_seats_only || e.is_paid()));

    let mut same_fam_preset = BTreeMap::new();
    same_fam_preset.insert("constructor".into(), "nvidia:ultra".into());
    same_fam_preset.insert("consolidator".into(), "openrouter:ultra".into());
    let mut bad_presets = BTreeMap::new();
    bad_presets.insert("bad".into(), same_fam_preset);
    assert!(matches!(
        Roster::try_new(entries, bad_presets),
        Err(RosterRefusal::SameFamily(_))
    ));
}

#[test]
fn gate_budget_and_status_fields_preserve_zero_authority() {
    let mut acc = BudgetAccountant::new(2, 0, 0);
    acc.reserve(2, 0, 0, "two_calls").unwrap();
    let out = gate(GateInput {
        harness_verdict: HarnessVerdict::Pass,
        effective_reject: false,
        budget_exhausted: acc.exhausted(),
        stalled: false,
        diagnostic: false,
    });
    assert_eq!(out.terminal, Terminal::Stalled);
    assert_eq!(out.host_disposition, Disposition::Reject);
    assert_eq!(out.authority_effect, None);

    let sf = StatusFields::for_run(
        Outcome::IdentityProved,
        ExecutionOrigin::Synthetic,
        ReplayLevel::CheckerReexecuted,
    );
    assert_eq!(sf.mathematical_status, MathematicalStatus::NotEstablished);
    assert_eq!(sf.research_status, ResearchStatus::NotEstablished);
    assert_eq!(sf.authority_effect, None);
}
