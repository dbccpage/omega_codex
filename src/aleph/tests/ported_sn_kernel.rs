//! Ported S(n) kernel, stages S0..S6, realizations, RGB firewall,
//! S(n) wire/packet codecs, WIR/chromaticity, and mirror witness tests.
//!
//! `AuthorityEffect: None`.

use aleph::grammar_codec::{EbnfGrammar, MssnGlyph};
use aleph::sn_kernel::{
    authority_filter, bounded_exists, bounded_forall, debruijn_shift, decode_sn, deserialize_sn,
    discrete_hodge_dimension_sum, encode_sn, irreflexive_cut, minimum_tag_values, parse_packet,
    parse_sn, polygraph2_normal_form, render_packet, render_sn, run_mirror_checks, serialize_sn,
    topological_relational_join, verify_finite_filtration, verify_wir, wire_issue,
    AdjunctionCochain, AlternationMonitor, DDAEventRecord, DaggerArrow, DownstreamApplication,
    HashimotoGraph, InnerBody, Kleene3, Packet, RGBChannel, S0Ground, S1Supply, S2Collapse,
    S3Separation, S4Orbit, S5Continuation, S6Descent, SessionChannel, Simplex1,
    Simplicial1Skeleton, SnAst, SnNode, WirReport,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

const SN_EBNF: &str = r#"
digit = "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
lower_latin = "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" | "j"
            | "k" | "l" | "m" | "n" | "o" | "p" | "q" | "r" | "s" | "t"
            | "u" | "v" | "w" | "x" | "y" | "z" ;
glyph = lower_latin | digit ;
digits = digit, { digit } ;
ground_token = "<>" ;
supplied_token = "<", glyph, ">" ;
retained_pair = "<", glyph, glyph, ">" ;
directed_cut = "<", glyph, "->", glyph, ">" ;
simplex_cut = "[", glyph, ",", glyph, "]" ;
relation_token = retained_pair | directed_cut | simplex_cut ;
inner_body = glyph, "->", glyph | glyph, ",", glyph | { glyph } ;
section_lift = "u_", digits, "<", inner_body, ">" ;
retraction_map = "r_", digits, "<", inner_body, ">" ;
non_descent = "NON_DESCENT" ;
sn_presentation = ground_token | supplied_token | relation_token | section_lift | retraction_map | non_descent ;
"#;

#[test]
fn test_core_stages_s0_through_s6() {
    let s0 = S0Ground::new();
    assert!(s0.verify_inertia());

    let s1 = S1Supply::default();
    assert!(s1.verify_subsingleton("a"));
    assert!(S1Supply::supply_mark("x").is_empty());
    assert_eq!(
        S1Supply::admit_mark("<ab>"),
        BTreeSet::from(["<ab>".to_string()])
    );

    assert_eq!(S2Collapse::permute_pair(("alpha", "beta")), ("beta", "alpha"));
    assert!(S2Collapse::verify_set_equivalence("a", "b"));

    let s3 = S3Separation::default();
    assert!(s3.verify_separation("a", "b"));
    assert!(!s3.verify_separation("a", "a"));
    assert_eq!(S3Separation::coboundary_delta(0, 1), 1);
    assert_eq!(S3Separation::coboundary_delta(1, 0), -1);

    let s4 = S4Orbit::default();
    let verts = ["v0", "v1", "v2", "v3"];
    assert_eq!(S4Orbit::complete_edges(&verts).unwrap().len(), 6);
    assert!(s4.verify_orbit_closure(&verts).unwrap());

    let s5 = S5Continuation::default();
    assert!(s5.verify_continuation_demand());
    assert!(S5Continuation::assert_endogenous_inertia(&BTreeSet::from([
        "m1".to_string(),
        "m2".to_string()
    ])));

    let s6 = S6Descent { s_6: 1, delta_n: 2 };
    assert!(s6.verify_retraction_identity(&[0, 1, 2, 5, 10]));
    assert_eq!(s6.descent_status((42, 0)), "DESCENT");
    assert_eq!(S6Descent::retraction_down((42, 0)), Some(42));
    assert_eq!(s6.descent_status((42, 1)), "NON_DESCENT");
    assert_eq!(S6Descent::retraction_down((42, 1)), None);
}

#[test]
fn test_realizations_and_rgb_firewall() {
    let s = Simplex1::try_new("a", "b").unwrap();
    assert_eq!(
        s.boundary(),
        BTreeMap::from([("b".to_string(), 1), ("a".to_string(), -1)])
    );
    assert!(Simplex1::try_new("a", "a").is_err());

    let skel = Simplicial1Skeleton { n: 5 };
    assert!(skel.verify_edge_count());
    assert_eq!(skel.generate_edges().len(), 10);

    assert!(irreflexive_cut("node1", "node2").unwrap());
    assert!(irreflexive_cut("node1", "node1").is_err());

    let carrier = [2, 4, 6, 8];
    assert!(bounded_forall(&carrier, |x| x % 2 == 0));
    assert!(!bounded_forall(&carrier, |x| *x > 5));
    assert!(bounded_exists(&carrier, |x| *x == 6));
    assert!(!bounded_exists(&carrier, |x| *x == 5));

    assert_eq!(polygraph2_normal_form("<><><><>"), "<>");
    assert!(AdjunctionCochain::verify_counit(&[-100, 0, 42, 999]));

    for label in ["^dagger", "x^dagger^dagger", "", "ordinary"] {
        let arr = DaggerArrow::new("a", "b", label);
        assert!(arr.verify_double_dagger());
    }

    assert_eq!(debruijn_shift("010", "1"), "101");
    assert_eq!(authority_filter("proposal").unwrap(), "RED");
    assert_eq!(authority_filter("verified_solver").unwrap(), "BLUE");
    assert_eq!(authority_filter("human_signoff").unwrap(), "GREEN");
    assert!(authority_filter("untracked").is_err());

    let mut rgb = RGBChannel::default();
    rgb.propose_red("p");
    assert!(rgb.authorize_green("p", || true).is_err());
    assert!(rgb.verify_blue("p", || true).unwrap());
    assert!(rgb.authorize_green("p", || true).unwrap());
    assert!(!rgb.is_promoted_to_genesis("p"));
    assert!(!rgb.verify_blue("p", || false).unwrap());
    assert!(!rgb.green.contains("p"));

    let valid_filt: Vec<BTreeSet<usize>> = (1..=5).map(|i| (0..i).collect()).collect();
    assert!(verify_finite_filtration(&valid_filt, 100));
    assert!(!verify_finite_filtration(
        &[BTreeSet::from([1, 2]), BTreeSet::from([3, 4])],
        100
    ));

    assert!(discrete_hodge_dimension_sum(1, 1, 1, 3));
    assert!(!discrete_hodge_dimension_sum(-1, 1, 1, 1));
    assert_eq!(
        HashimotoGraph {
            num_vertices: 4,
            num_undirected_edges: 6
        }
        .num_directed_edges(),
        12
    );
}

#[test]
fn test_applications_and_verification_machinery() {
    let table_a = vec![
        ("Alice".to_string(), "Engineering".to_string()),
        ("Bob".to_string(), "Design".to_string()),
    ];
    let table_b = vec![
        ("Engineering".to_string(), "Building1".to_string()),
        ("Design".to_string(), "Building2".to_string()),
    ];
    let joined = topological_relational_join(&table_a, &table_b);
    assert_eq!(joined.len(), 2);

    let mut chan = SessionChannel::default();
    chan.send("DATA_PAYLOAD").unwrap();
    assert_eq!(chan.recv().unwrap(), "ACK");
    assert!(chan.is_closed());
    assert!(chan.send("SECOND_SEND").is_err());

    let app = DownstreamApplication::new("discrete_regge", "physics");
    assert!(app.verify_fences());
    let mut rogue = app.clone();
    rogue.authority_effect = "Full".to_string();
    assert!(!rogue.verify_fences());

    let mut mon = AlternationMonitor::new(12);
    assert_eq!(AlternationMonitor::CANONICAL_ROUTES.len(), 11);
    assert_eq!(mon.evaluate_step(1, "s0", 1), "ROUTE_CONTINUE");
    assert_eq!(mon.evaluate_step(2, "s1", 2), "ROUTE_CONTINUE");
    assert_eq!(mon.evaluate_step(3, "s0", 1), "ROUTE_REPAIR");
    assert_eq!(mon.evaluate_step(13, "s_deep", 100), "ROUTE_REFUSE");

    let rec_valid = DDAEventRecord {
        budget: 50,
        c_in: 10,
        s_in: 2,
        op: "step".into(),
        cost: 5,
        c_out: 15,
        s_out: 1,
        d_in: 0,
        d_out: 0,
        obs_in: 1,
        obs_out: 1,
        delta: 5,
    };
    assert!(rec_valid.fuel_conserved());
    let mut rec_depleted = rec_valid.clone();
    rec_depleted.budget = 2;
    assert_eq!(Kleene3::evaluate_fuel_status(&rec_depleted), Kleene3::Unknown);
    assert_eq!(Kleene3::and(Kleene3::False, Kleene3::Unknown), Kleene3::False);
    assert_eq!(Kleene3::or(Kleene3::True, Kleene3::Unknown), Kleene3::True);
    assert_eq!(Kleene3::kleene_not(Kleene3::Unknown), Kleene3::Unknown);
}

#[test]
fn test_sn_codec_wire_profiles_and_conformance() {
    let g = |c| MssnGlyph::try_new(c).unwrap();
    let samples = vec![
        SnNode::GroundToken,
        SnNode::SuppliedToken(g('a')),
        SnNode::RetainedPair(g('a'), g('b')),
        SnNode::DirectedCut(g('a'), g('b')),
        SnNode::SimplexCut(g('a'), g('b')),
        SnNode::SectionLift {
            stage: 6,
            body: InnerBody::Arrow(g('a'), g('b')),
        },
        SnNode::RetractionMap {
            stage: 3,
            body: InnerBody::Glyphs(vec![g('z')]),
        },
        SnNode::NonDescent,
    ];
    let grammar = EbnfGrammar::parse(SN_EBNF).expect("parse sn ebnf");
    for node in samples {
        let wire = serialize_sn(&node);
        assert!(grammar.accepts("sn_presentation", &wire).unwrap());
        assert_eq!(deserialize_sn(&wire).unwrap(), node);
    }

    for bad in [
        "", "   ", "<", ">", "<abc>", "<a->>", "<->b>", "[a]", "[a,b,c]", "u_<abc>",
        "u_-1<a>", "r_<a>", "NON_DESCENT_EXTRA", "Op<1>", "<A>", "<a-b>", "<١>",
    ] {
        assert!(deserialize_sn(bad).is_err());
    }

    let cases_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../atlas/ANA-053-SYMBOLGAME/rewriting/sn_conformance_cases.json");
    let cases: Vec<Value> =
        serde_json::from_str(&std::fs::read_to_string(cases_path).unwrap()).unwrap();
    assert_eq!(cases.len(), 85);
    for c in &cases {
        let start = c["start"].as_str().unwrap();
        let text = c["text"].as_str().unwrap();
        let accept = c["accept"].as_bool().unwrap();
        assert_eq!(
            grammar.accepts(start, text).unwrap(),
            accept,
            "sn.ebnf mismatch for {}",
            c["id"]
        );
    }

    // Wire v1/v2 & tagged packet codec roundtrips
    let v1_node = parse_sn("u_6<a->b>", "sn-wire-v1", 128).unwrap();
    assert_eq!(render_sn(&v1_node, "sn-wire-v1").unwrap(), "u_6<a->b>");
    assert_eq!(
        render_packet(&encode_sn(&v1_node).unwrap()),
        "<<u><6><<bodycut><a><b>>>"
    );
    assert_eq!(
        decode_sn(&encode_sn(&v1_node).unwrap(), "sn-wire-v1", 128).unwrap(),
        v1_node
    );

    let v2_node = parse_sn("r_6<u_6<<ab>>>", "sn-wire-v2", 128).unwrap();
    assert_eq!(
        decode_sn(&encode_sn(&v2_node).unwrap(), "sn-wire-v2", 128).unwrap(),
        v2_node
    );
    assert!(parse_sn("r_6<u_6<<ab>>>", "sn-wire-v1", 128).is_err());
    assert!(wire_issue("r_6<u_6<<ab>>>", "sn-wire-v1", 128).is_some());
    assert!(wire_issue("r_6<u_6<<ab>>>", "sn-wire-v2", 128).is_none());

    let pkt = parse_packet("<<rat><pos><1><1>>", 128).unwrap();
    assert!(matches!(pkt, Packet::Composite(_)));
    assert_eq!(render_packet(&pkt), "<<rat><pos><1><1>>");
    let _unused = SnAst::Ground;
}

#[test]
fn test_wir_chromaticity_and_mirror_checks() {
    let rep = verify_wir(
        &["false", "true"],
        &BTreeMap::from([(("false", "true"), 1), (("true", "false"), 0)]),
        true,
    )
    .unwrap();
    assert_eq!(
        rep,
        WirReport {
            carrier_size: 2,
            primitive_endpoint_arity: 2,
            asserted_pair_count: 1,
            witness_occurrence_count: 1,
        }
    );
    assert!(verify_wir(&["a", "b"], &BTreeMap::from([(("a", "a"), 1)]), true).is_err());
    assert!(verify_wir(&["a", "a"], &BTreeMap::from([(("a", "b"), 1)]), true).is_err());
    assert!(verify_wir(&["a", "b"], &BTreeMap::from([(("a", "b"), 0)]), true).is_err());

    assert_eq!(
        minimum_tag_values(&["a", "b"], &[("a", "b")], 6).unwrap(),
        2
    );
    assert_eq!(
        minimum_tag_values(
            &["a", "b", "c"],
            &[("a", "b"), ("b", "c"), ("a", "c")],
            6
        )
        .unwrap(),
        3
    );
    assert_eq!(
        minimum_tag_values(
            &["a", "b", "c", "d"],
            &[("a", "b"), ("b", "c"), ("c", "d"), ("d", "a")],
            6
        )
        .unwrap(),
        2
    );
    assert!(minimum_tag_values(&["a", "b", "c", "d", "e", "f", "g"], &[], 6).is_err());

    run_mirror_checks().unwrap();
}
