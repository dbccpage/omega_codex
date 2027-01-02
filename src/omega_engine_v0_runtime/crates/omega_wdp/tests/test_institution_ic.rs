//! WP5: the Intelligence Community as a finite institution, from a stipulated synthetic
//! fixture. The model is synthetic; no statement is made about real agencies.
//!
//! The report replays byte-identically against a committed golden file. To rewrite the
//! golden after a deliberate fixture change, run this test with `IC_GOLDEN_WRITE=1`.
//!
//! AuthorityEffect: None.
use omega_wdp::institution::Robustness;
use omega_wdp::institution_ic::*;

const FIXTURE: &str = include_str!("fixtures/institution_ic/ic_institution_fixture.json");
const GOLDEN: &str = include_str!("fixtures/institution_ic/ic_institution_report.golden.json");
const ROSTER: &str = include_str!(
    "../../../../omega_engine_governance/anomalon_councils/documentation/intelligence_community.yaml"
);

fn report() -> IcReport {
    build_report(&parse_fixture(FIXTURE).unwrap()).unwrap()
}

fn cfg<'a>(r: &'a IcReport, name: &str) -> &'a ConfigurationReport {
    r.configurations.iter().find(|c| c.configuration == name).unwrap()
}

fn qrep<'a>(i: &'a InstitutionReport, q: &str) -> &'a QuestionReport {
    i.questions.iter().find(|x| x.question == q).unwrap()
}

#[test]
fn report_replays_byte_identically_against_golden() {
    let a = render_report_json(FIXTURE).unwrap();
    let b = render_report_json(FIXTURE).unwrap();
    assert_eq!(a, b, "two runs differ");
    if std::env::var("IC_GOLDEN_WRITE").as_deref() == Ok("1") {
        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/omega_wdp/fixtures/institution_ic/ic_institution_report.golden.json"
        );
        std::fs::write(path, a.as_bytes()).unwrap();
        return;
    }
    assert_eq!(a, GOLDEN, "report differs from the committed golden file");
}

#[test]
fn fixture_roster_matches_the_canon_yaml_in_order_and_tier() {
    let f = parse_fixture(FIXTURE).unwrap();
    let y: serde_yaml::Value = serde_yaml::from_str(ROSTER).unwrap();
    let ic = y.get("intelligence_community").unwrap().as_mapping().unwrap();
    let canon: Vec<(String, u64)> = ic
        .iter()
        .map(|(k, v)| (k.as_str().unwrap().to_string(), v.get("tier").unwrap().as_u64().unwrap()))
        .collect();
    let fx: Vec<(String, u64)> = f.agencies.iter().map(|a| (a.id.clone(), a.tier)).collect();
    assert_eq!(canon.len(), 23);
    assert_eq!(fx, canon);
    assert!(f.carrier.len() <= 6);
}

#[test]
fn fused_run_matches_hand_computed_values() {
    let r = report();
    let fused = &cfg(&r, "fused").institutions[0];
    assert_eq!(fused.seats.len(), 25);
    assert_eq!(fused.total_cost, 59);
    // region x level_zero x west_level_one x level_survey separates all six cases.
    assert_eq!(fused.class_count, 6);
    for q in &fused.questions {
        assert!(q.knows, "{}", q.question);
        assert_eq!(q.unresolved_pair, None);
    }
    // Only the level survey (one seat, nga) separates cases 4 and 5, so identity is
    // known with redundancy 1 and nga is pivotal.
    let id = qrep(fused, "q_identity");
    assert_eq!(
        id.robustness,
        Robustness::Bounded { k: 0, min_redundancy: 1, pair: (4, 5) }
    );
    assert_eq!(id.pivotal_seats, vec!["nga/level_survey".to_string()]);
    assert_eq!(id.pivotal_agencies, vec!["nga".to_string()]);
    assert!(id.exceeds);
    // Region is held by cia, nsa, fbi, af; pair (0,3) is separated by those four only.
    let east = qrep(fused, "q_region_east");
    assert_eq!(east.robustness, Robustness::Bounded { k: 3, min_redundancy: 4, pair: (0, 3) });
    assert!(east.pivotal_seats.is_empty());
    assert_eq!(east.seats_knowing_alone.len(), 4);
    assert!(!east.exceeds);
}

#[test]
fn stovepipes_cannot_answer_what_fusion_answers() {
    let r = report();
    let by_agency = cfg(&r, "stovepipe_by_agency");
    assert_eq!(by_agency.institutions.len(), 23);
    let by_cluster = cfg(&r, "stovepipe_by_cluster");
    assert_eq!(by_cluster.institutions.len(), 4);
    let cmp = |q: &str| r.comparisons.iter().find(|c| c.question == q).unwrap();
    // No single agency knows case two, parity or identity; the fused institution does.
    for q in ["q_case_two", "q_parity", "q_identity"] {
        let c = cmp(q);
        assert!(c.fused_knows && c.fused_only_vs_agencies, "{q}");
        assert!(c.agencies_knowing_alone.is_empty(), "{q}");
    }
    // nsa holds region and level zero, so it alone knows "west and not level zero".
    let w = cmp("q_west_not_level_zero");
    assert!(!w.fused_only_vs_agencies);
    assert!(w.agencies_knowing_alone.contains(&"nsa".to_string()));
    // The signals cluster holds nsa, nro and nga and so reproduces the fused answers.
    assert_eq!(cmp("q_identity").clusters_knowing_alone, vec!["cluster_signals_and_geospatial"]);
    // The analysis cluster has no level survey and cannot separate cases 4 and 5.
    let analysis = by_cluster
        .institutions
        .iter()
        .find(|i| i.institution == "cluster_analysis_and_assessment")
        .unwrap();
    assert!(!qrep(analysis, "q_parity").knows);
    assert_eq!(qrep(analysis, "q_parity").unresolved_pair, Some((4, 5)));
}

#[test]
fn ballots_lose_what_pooled_observations_keep() {
    let r = report();
    let ballot = &cfg(&r, "ballot").institutions[0];
    // nga's stance (level zero or not) merges levels one and two, so cases 4 and 5 share a
    // ballot signature.
    assert_eq!(ballot.class_count, 5);
    let cmp = |q: &str| r.comparisons.iter().find(|c| c.question == q).unwrap();
    for q in ["q_parity", "q_identity"] {
        assert!(cmp(q).ballot_loses, "{q}");
        assert!(!qrep(ballot, q).knows);
    }
    for q in ["q_region_east", "q_level_zero", "q_west_not_level_zero", "q_case_two"] {
        assert!(!cmp(q).ballot_loses, "{q}");
    }
}

#[test]
fn malformed_fixtures_are_typed_refusals() {
    let mut v: serde_json::Value = serde_json::from_str(FIXTURE).unwrap();
    v["agencies"][0]["instruments"][0]["table"] = serde_json::json!([0, 0]);
    let e = parse_fixture(&v.to_string()).unwrap_err();
    assert!(matches!(e, IcError::Fixture(m) if m.contains("table length")));

    let mut v: serde_json::Value = serde_json::from_str(FIXTURE).unwrap();
    v["stovepipe_clusters"][0]["agencies"] = serde_json::json!([]);
    let e = parse_fixture(&v.to_string()).unwrap_err();
    assert!(matches!(e, IcError::Fixture(m) if m.contains("partition")));

    let mut v: serde_json::Value = serde_json::from_str(FIXTURE).unwrap();
    v["model_status"] = serde_json::json!("MEASURED");
    assert!(parse_fixture(&v.to_string()).is_err());
}
