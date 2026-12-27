//! Ported Genesis Primitives (Categories 1-19), Primitive Boundaries, Supply Erasure,
//! Sheaf Theory (SH-01..SH-25), Homotopy Type Theory (HoTT-01..HoTT-05),
//! Quantum Regge Calculus (RQ-01..RQ-10), and Genesis Grammar tests.
//!
//! Ported from `atlas/ANA-000-ALEPH/code/gen/tests/`:
//! - `test_genesis_grammar.py`
//! - `test_genesis_primitives.py`
//! - `test_primitive_boundaries.py`
//! - `test_sheaf_hott_quantum_regge.py`
//! - `test_supply_erasure.py`

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::sync::Arc;

use aleph::exact_rational::ExactRational;
use aleph::genesis_controls::{
    all_kinds, all_permutations, apply_perm_rel, are_independent_events, are_isomorphic_relations,
    attach_checked, automorphism_group, canonical_delta, canonical_json_bytes,
    canonical_regime_snapshot, cand_a, cand_bs, cand_c, cand_d, cand_f, cand_w,
    classical_lhv_fixture, contexts, effectual_outside_dichotomy_check,
    equivalence_theorem_exhaustive, full_without, interp_k, is_apart, indist_is_equivalence,
    iso_canon_key, lawful_to, mu1, mu2, obst_p, pr_box_fixture, profile, prot_sep,
    protected_p, pstep, ptd_hom_is_valid, rational_pythagorean_bell_fixture, readmit_fact,
    readmit_reify_tagged, regime_separable, rel_cotransitive, rel_irreflexive, rel_symmetric,
    rel_transpose, replay_regime, response_live, retained_p, same_profile, same_ray, shell_guard,
    step_regime, total_weights, trace_commutes, transport_weights, up_block, up_family,
    world_quiescent, world_sat, world_viol, zero_p_gate, CanonicalValue, ConstitutionDesc,
    ContactKernel, DeltaItem, DerivationNode, DerivationTree, DiffObs, FrameTransformation,
    GenEvent, GenRegime, LocalSection, MeasurementContext, ObserverPresheaf, PEvent,
    PassageState, PtdRel, RSt, RepresentedWorld, Setting, TransitionRecord, WitnessedDiffBool,
    DDC_ALPHABET, FULL_K, KIND_NAMES, OBSERVER_SLOTS,
};
use aleph::grammar_codec::EbnfGrammar;
use aleph::sheaf_hott_regge_controls::{
    analyze_flat_triangulation_zero_modes, boundary, bridge_regge_to_quantum_cech,
    cech_coboundary_rational, check_groupoid_laws, check_leray_acyclic_condition,
    check_metric_polytope_admissibility, check_separated, check_sheaf_condition,
    closed_2d_tetrahedron_surface_regge_fixture, compute_cech_h0, compute_cech_h1_obstruction,
    compute_curvature_bounded_path_integral, compute_equalizer_kernel,
    compute_ponzano_regge_amplitude, compute_quantum_regge_path_integral_1d_edge,
    compute_quantum_tetrahedron_spectrum, compute_regge_action_with_lambda,
    compute_regge_edge_gradient, compute_stalk, connecting_homomorphism_delta_star,
    cstep, curved_2d_icosahedral_cap_regge_fixture, curved_3d_5_tetrahedra_star_regge_fixture,
    d2_vanishes, evaluate_simplicial_wheeler_dewitt, flat_2d_hexagon_regge_fixture,
    flat_3d_tetrahedral_cluster_regge_fixture, funext_finite, idtoeqv, is_flasque_sheaf,
    j_eliminator, make_constant_presheaf, make_constant_sheaf, make_skyscraper_sheaf,
    path_concat, path_inverse, plus_construction, presheaf_kernel, pullback_presheaf,
    pushforward_sheaf, refl, saddle_2d_hyperbolic_regge_fixture, sheafify, shell1, transport,
    verify_finite_univalence, verify_schlafli_identity_2d, CEvent, CechCochain,
    GenesisCarrier, GrothendieckSite, Hinge, HottPath, IdentityType,
    LocalToGlobalSpectralSequencePage, OpenSet, PartitionOfUnity, PointwiseHomotopy,
    PosetTopology, Presheaf, PresheafMorphism, PrincipalBundleZ2, SimplicialComplex,
    StructureSheaf, TopSimplex,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("repo root")
        .to_path_buf()
}

fn approx(a: f64, b: f64, tol: f64) -> bool {
    (a - b).abs() <= tol
}

// ===========================================================================
// Grammar conformance (`test_genesis_grammar.py`)
// ===========================================================================

#[test]
fn test_genesis_ebnf_loads_and_matches_conformance() {
    let rewriting_dir = repo_root().join("atlas/ANA-053-SYMBOLGAME/rewriting");
    let ebnf = std::fs::read_to_string(rewriting_dir.join("genesis.ebnf")).expect("genesis.ebnf");
    let grammar = EbnfGrammar::parse(&ebnf).expect("parse genesis.ebnf");

    let positive = [
        "<>",
        "<a>",
        "<ab>",
        "<a->b>",
        "supply(<>)",
        "admit_datum(<a>)",
        "admit_form(2)",
        "admit_inst(0,[0,1])",
        "admit_rule_all(0)",
        "impose(0,1)",
        "delta<>",
        "delta<NewDatum;NewForm(2);NewInst(0,[0,1]);NewRuleAll(0)>",
        "regime<data:2,forms:1,insts:1,rules:0>",
    ];
    for text in positive {
        assert!(
            grammar.accepts("genesis_statement", text).unwrap(),
            "expected accept for {text}"
        );
    }

    let negative = [
        "",
        "<>extra",
        "admit_form()",
        "regime<data:2>",
        "<A>",
        "delta<Unknown>",
    ];
    for text in negative {
        assert!(
            !grammar.accepts("genesis_statement", text).unwrap(),
            "expected reject for {text}"
        );
    }
}

// ===========================================================================
// Genesis Primitives Categories 1-19 (`test_genesis_primitives.py`)
// ===========================================================================

#[test]
fn test_seed_and_regime_determinism_and_errors() {
    let r0 = GenRegime::empty();
    assert_eq!(r0.n_data(), 0);
    assert_eq!(r0.n_forms(), 0);

    let r1 = step_regime(&r0, &GenEvent::Supply("<>".to_string())).unwrap();
    assert_eq!(r1, r0);

    let r2 = step_regime(&r1, &GenEvent::AdmitDatum("<>".to_string())).unwrap();
    assert_eq!(r2.n_data(), 1);
    assert_eq!(r2.data, vec!["<>"]);
    assert_eq!(
        step_regime(&r2, &GenEvent::AdmitDatum("<>".to_string())).unwrap(),
        r2
    );

    let r3 = step_regime(&r2, &GenEvent::AdmitDatum("<a>".to_string())).unwrap();
    assert_eq!(r3.n_data(), 2);
    let r4 = step_regime(&r3, &GenEvent::AdmitForm(2)).unwrap();
    assert_eq!(r4.n_forms(), 1);
    assert_eq!(r4.forms, vec![2]);

    let r5 = step_regime(&r4, &GenEvent::AdmitInst(0, vec![0, 1])).unwrap();
    assert_eq!(r5.insts.len(), 1);
    assert!(r5.insts.contains(&(0, vec![0, 1])));

    let r6 = step_regime(&r5, &GenEvent::Impose(0, 1)).unwrap();
    assert!(r6.reqs.contains(&(0, 1)));

    let history = vec![
        GenEvent::Supply("<>".to_string()),
        GenEvent::AdmitDatum("<>".to_string()),
        GenEvent::AdmitDatum("<a>".to_string()),
        GenEvent::AdmitForm(2),
        GenEvent::AdmitInst(0, vec![0, 1]),
        GenEvent::Impose(0, 1),
    ];
    assert_eq!(replay_regime(&history, None).unwrap(), r6);

    assert!(step_regime(&GenRegime::empty(), &GenEvent::AdmitForm(0)).is_err());
    assert!(step_regime(&GenRegime::empty(), &GenEvent::AdmitInst(0, vec![0])).is_err());
    assert!(step_regime(&GenRegime::empty(), &GenEvent::Impose(1, 0)).is_err());

    let d = vec![
        DeltaItem::NewInst(0, vec![0, 1]),
        DeltaItem::NewForm(2),
        DeltaItem::NewDatum,
    ];
    let canon = canonical_delta(&d);
    assert_eq!(canon[0], DeltaItem::NewDatum);
    assert_eq!(canon[1], DeltaItem::NewForm(2));
    assert_eq!(mu1(&canon), 3);
    assert_eq!(mu2(&canon), (3, 2));
}

#[test]
fn test_primitive_difference_and_ptd_rel() {
    let rel_irrefl = BTreeSet::from([(0, 1), (1, 2)]);
    let rel_refl = BTreeSet::from([(0, 0), (0, 1)]);
    assert!(rel_irreflexive(&rel_irrefl));
    assert!(!rel_irreflexive(&rel_refl));
    assert!(rel_symmetric(&BTreeSet::from([(0, 1), (1, 0)])));
    assert!(!rel_symmetric(&BTreeSet::from([(0, 1)])));
    assert_eq!(
        rel_transpose(&BTreeSet::from([(0, 1)])),
        BTreeSet::from([(1, 0)])
    );
    assert!(rel_cotransitive(&BTreeSet::from([(0, 1)]), 2));

    let s_a = Setting::try_new(
        2,
        BTreeSet::from([(0, 1)]),
        0,
        1,
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
    )
    .unwrap();
    assert!(cand_w(&s_a));
    assert!(cand_a(&s_a));
    assert!(cand_d(&s_a));
    assert!(!cand_bs(&s_a));
    assert!(!cand_c(&s_a));
    assert!(!cand_f(&s_a));

    let s_w = Setting::try_new(
        1,
        BTreeSet::from([(0, 0)]),
        0,
        0,
        BTreeSet::new(),
        BTreeSet::new(),
        BTreeSet::new(),
    )
    .unwrap();
    assert!(cand_w(&s_w));
    assert!(!cand_a(&s_w));
    assert!(!cand_d(&s_w));

    let p_src = PtdRel::try_new(2, BTreeSet::from([(0, 1)]), 0, 1).unwrap();
    let p_tgt = PtdRel::try_new(3, BTreeSet::from([(1, 2)]), 1, 2).unwrap();
    assert!(ptd_hom_is_valid(&p_src, &p_tgt, &[1, 2]));
}

#[test]
fn test_passage_refusal_simplicial_and_regge_cat5() {
    let s0 = PassageState::default();
    assert!(!aleph::genesis_controls::declared_p(&s0));
    let s1 = pstep(&s0, &PEvent::AdmitOcc(0));
    let s2 = pstep(&s1, &PEvent::AdmitOcc(1));
    let s3 = pstep(&s2, &PEvent::AssertWit(0, 1));
    let s4 = pstep(&s3, &PEvent::AdmitWit(0, 1));
    assert!(retained_p(&s4, 0, 1));
    assert!(!protected_p(&s4, 0, 1));
    assert!(!obst_p(&s4, 0, 1));

    let s5 = pstep(&s4, &PEvent::Protect(0, 1));
    assert!(protected_p(&s5, 0, 1));
    assert!(!obst_p(&s5, 0, 1));

    let s6 = pstep(&s5, &PEvent::DeclareObs);
    assert!(aleph::genesis_controls::declared_p(&s6));
    assert!(zero_p_gate(&s6, 0, 1));
    assert!(obst_p(&s6, 0, 1));

    let s7 = pstep(&s6, &PEvent::SetBudget(5));
    let s8 = pstep(&s7, &PEvent::AddCol(vec![0]));
    assert!(!zero_p_gate(&s8, 0, 1));
    assert!(!obst_p(&s8, 0, 1));

    let obs = DiffObs {
        carrier_size: 2,
        zero_rel: BTreeSet::from([(0, 0), (1, 1)]),
    };
    assert!(obs.is_reflexive());
    assert!(obs.is_symmetric());
    assert!(obs.is_transitive());

    let rst0 = RSt::default();
    assert_eq!(readmit_fact(&rst0, "token_a").refusals, 1);
    let rst2 = readmit_reify_tagged(&rst0, "token_b");
    assert_eq!(rst2.data.len(), 1);
    assert!(rst2.tags.contains(&0));

    for idx in 0..64 {
        let d = ConstitutionDesc::from_index(idx);
        assert_eq!(d.to_index(), idx);
    }

    // Category 5 simplicial boundary cancellation
    let mut cx = SimplicialComplex::default();
    cx = cstep(&cx, &CEvent::AddV(0));
    cx = cstep(&cx, &CEvent::AddV(1));
    assert!(shell1(&cx, 0, 1));
    cx = cstep(&cx, &CEvent::AddE(0, 1));
    assert_eq!(cx.c1, vec![(0, 1)]);

    let tri = [0, 1, 2];
    assert_eq!(
        boundary(&tri),
        vec![(1, vec![1, 2]), (-1, vec![0, 2]), (1, vec![0, 1])]
    );
    assert!(d2_vanishes(&tri));
    assert!(d2_vanishes(&[0, 1, 2, 3]));

    // Regge curvature bounds & Cech gluing obstruction
    let rc_hex = flat_2d_hexagon_regge_fixture().unwrap();
    assert!(rc_hex.is_internal_hinge(Hinge::Vertex(0)));
    assert!(approx(rc_hex.deficit_angle(Hinge::Vertex(0)).unwrap(), 0.0, 1e-12));
    assert!(approx(
        rc_hex.cech_gluing_obstruction(Hinge::Vertex(0)).unwrap(),
        0.0,
        1e-12
    ));
    assert!(rc_hex.has_global_gluing(Hinge::Vertex(0), 1e-7).unwrap());

    let rc_ico = curved_2d_icosahedral_cap_regge_fixture().unwrap();
    assert!(approx(
        rc_ico.deficit_angle(Hinge::Vertex(0)).unwrap(),
        std::f64::consts::FRAC_PI_3,
        1e-12
    ));
    assert!(!rc_ico.has_global_gluing(Hinge::Vertex(0), 1e-7).unwrap());

    let rc_sad = saddle_2d_hyperbolic_regge_fixture().unwrap();
    assert!(approx(
        rc_sad.deficit_angle(Hinge::Vertex(0)).unwrap(),
        -std::f64::consts::FRAC_PI_3,
        1e-12
    ));
    assert!(!rc_sad.has_global_gluing(Hinge::Vertex(0), 1e-7).unwrap());

    let rc_tet = closed_2d_tetrahedron_surface_regge_fixture().unwrap();
    assert_eq!(rc_tet.euler_characteristic(), 2);
    for &v in &rc_tet.complex.c0 {
        assert!(approx(
            rc_tet.deficit_angle(Hinge::Vertex(v)).unwrap(),
            std::f64::consts::PI,
            1e-12
        ));
    }
    assert!(approx(
        rc_tet.discrete_gauss_bonnet_discrepancy().unwrap(),
        0.0,
        1e-12
    ));

    let rc_3df = flat_3d_tetrahedral_cluster_regge_fixture().unwrap();
    assert!(rc_3df.is_internal_hinge(Hinge::Edge((0, 1))));
    for top in rc_3df.incident_top_simplices(Hinge::Edge((0, 1))) {
        let TopSimplex::Tet(tet) = top else {
            panic!("expected tet");
        };
        assert!(approx(
            rc_3df.tetrahedron_dihedral_angle(tet, (0, 1)).unwrap(),
            std::f64::consts::FRAC_PI_2,
            1e-12
        ));
    }
    assert!(approx(
        rc_3df.deficit_angle(Hinge::Edge((0, 1))).unwrap(),
        0.0,
        1e-12
    ));
    assert!(rc_3df.has_global_gluing(Hinge::Edge((0, 1)), 1e-7).unwrap());

    let rc_3dc = curved_3d_5_tetrahedra_star_regge_fixture().unwrap();
    let dih_reg = (1.0_f64 / 3.0).acos();
    let expected_eps = 2.0 * std::f64::consts::PI - 5.0 * dih_reg;
    assert!(approx(
        rc_3dc.deficit_angle(Hinge::Edge((0, 1))).unwrap(),
        expected_eps,
        1e-12
    ));
    let (b20, max20, _) = rc_3dc.check_curvature_bound(0.2, true, 1e-9).unwrap();
    assert!(b20 && approx(max20, expected_eps, 1e-12));
    let (b10, _, _) = rc_3dc.check_curvature_bound(0.1, true, 1e-9).unwrap();
    assert!(!b10);

    let ps_hex = rc_hex.to_observer_presheaf(Hinge::Vertex(0)).unwrap();
    assert_eq!(ps_hex.contexts.len(), 6);
    assert_eq!(ps_hex.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
    let ps_3df = rc_3df.to_observer_presheaf(Hinge::Edge((0, 1))).unwrap();
    assert_eq!(ps_3df.contexts.len(), 4);
    assert_eq!(ps_3df.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
    let ps_3dc = rc_3dc.to_observer_presheaf(Hinge::Edge((0, 1))).unwrap();
    assert_eq!(ps_3dc.contexts.len(), 5);
    assert_eq!(ps_3dc.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
}

#[test]
fn test_categories_6_through_19_and_boundaries() {
    assert_eq!(DDC_ALPHABET.len(), 8);
    let rec = TransitionRecord::make(&PassageState::default(), &PEvent::AdmitOcc(0));
    assert!(rec.is_well_formed());
    let mut forged = rec.clone();
    forged.cls = "forged".to_string();
    assert!(!forged.is_well_formed());

    let n = 3;
    let apart_rel: BTreeSet<(usize, usize)> = (0..n)
        .flat_map(|i| (0..n).filter(move |&j| i != j).map(move |j| (i, j)))
        .collect();
    assert!(is_apart(n, &apart_rel));
    assert!(indist_is_equivalence(n, &apart_rel));
    assert!(equivalence_theorem_exhaustive(2).unwrap());

    let k = WitnessedDiffBool::canonical();
    assert!(k.is_diag_zero(false));
    assert!(k.is_diag_zero(true));
    assert!(k.is_witness_nonzero());
    assert!(k.kernel_apart(false, true));
    assert!(!k.kernel_apart(true, false));

    let ck = ContactKernel {
        size: 3,
        contacts: BTreeSet::from([(BTreeSet::from([0]), BTreeSet::from([1]))]),
    };
    assert!(ck.touches(&BTreeSet::from([0, 1]), &BTreeSet::from([1, 2])));
    assert!(ck.separated(&BTreeSet::from([0]), &BTreeSet::from([2])));

    assert!(lawful_to(|_| 0, 5));
    assert!(!lawful_to(|x| x + 1, 3));
    let s_occ = pstep(&PassageState::default(), &PEvent::AdmitOcc(100));
    assert_eq!(up_block(&s_occ, 0).len(), 4);
    assert_eq!(up_family(&s_occ).len(), 1);
    assert!(attach_checked(&s_occ, 0).is_ok());
    assert!(attach_checked(&s_occ, 99).is_err());
    assert!(shell_guard(2, &[0, 1, 2]));
    assert!(!shell_guard(2, &[0, 2, 1]));

    assert_eq!(all_permutations(3).unwrap().len(), 6);
    let r_c1 = BTreeSet::from([(0, 1), (1, 2), (2, 0)]);
    let r_c2 = BTreeSet::from([(1, 2), (2, 0), (0, 1)]);
    let r_path = BTreeSet::from([(0, 1), (1, 2)]);
    assert!(are_isomorphic_relations(3, &r_c1, &r_c2).unwrap());
    assert!(!are_isomorphic_relations(3, &r_c1, &r_path).unwrap());
    assert_eq!(automorphism_group(3, &BTreeSet::new()).unwrap().len(), 6);
    let r_swapped = apply_perm_rel(&[1, 0, 2], &r_path).unwrap();
    assert_eq!(
        iso_canon_key(3, &r_path).unwrap(),
        iso_canon_key(3, &r_swapped).unwrap()
    );

    assert_eq!(OBSERVER_SLOTS.len(), 9);
    let r = replay_regime(
        &[
            GenEvent::AdmitDatum("A".to_string()),
            GenEvent::AdmitDatum("B".to_string()),
            GenEvent::AdmitForm(1),
            GenEvent::AdmitInst(0, vec![0]),
        ],
        None,
    )
    .unwrap();
    assert!(!contexts(&r).is_empty());
    assert_ne!(profile(&r, 0), profile(&r, 1));
    assert!(regime_separable(&r, 0, 1));

    // ObserverPresheaf Bell / CHSH / PR box / Signaling
    let lhv = classical_lhv_fixture().unwrap();
    assert_eq!(lhv.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
    assert!(approx(lhv.compute_chsh_correlator("A1", "A2", "B1", "B2").unwrap(), 2.0, 1e-9));
    assert!(approx(lhv.cech_gluing_obstruction("A1", "A2", "B1", "B2").unwrap(), 0.0, 1e-9));
    assert!(lhv.has_global_gluing(1e-9).unwrap());

    let bell = rational_pythagorean_bell_fixture().unwrap();
    assert_eq!(bell.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
    assert!(approx(bell.compute_chsh_correlator("A1", "A2", "B1", "B2").unwrap(), 2.8, 1e-9));
    assert!(approx(bell.cech_gluing_obstruction("A1", "A2", "B1", "B2").unwrap(), 0.8, 1e-9));
    assert!(!bell.has_global_gluing(1e-9).unwrap());

    let pr = pr_box_fixture().unwrap();
    assert_eq!(pr.check_cech_0_cycle_compatibility(1e-9).unwrap(), (true, 0));
    assert!(approx(pr.compute_chsh_correlator("A1", "A2", "B1", "B2").unwrap(), 4.0, 1e-9));
    assert!(approx(pr.cech_gluing_obstruction("A1", "A2", "B1", "B2").unwrap(), 2.0, 1e-9));

    let ctx_a1b1 = MeasurementContext::try_new(&["A1", "B1"]).unwrap();
    let sig_sec = LocalSection::try_new(
        ctx_a1b1.clone(),
        BTreeMap::from([
            (vec![1, 1], 0.9),
            (vec![1, -1], 0.0),
            (vec![-1, 1], 0.0),
            (vec![-1, -1], 0.1),
        ]),
    )
    .unwrap();
    let mut sig_sections = bell.sections.clone();
    sig_sections.insert(ctx_a1b1, sig_sec);
    let sig_presheaf = ObserverPresheaf {
        contexts: bell.contexts.clone(),
        sections: sig_sections,
    };
    let (compat_sig, disc_sig) = sig_presheaf.check_cech_0_cycle_compatibility(1e-9).unwrap();
    assert!(!compat_sig && disc_sig > 0);

    // Controller category & trace algebra
    assert_eq!(KIND_NAMES.len(), 10);
    assert_eq!(all_kinds().len(), 1024);
    assert!(response_live(&FULL_K));
    assert!(!response_live(&full_without("setBudget").unwrap()));
    assert_eq!(
        interp_k(&FULL_K, &PassageState::default(), &PEvent::AdmitOcc(10))
            .occ
            .len(),
        1
    );
    assert_eq!(
        interp_k(
            &full_without("admitOcc").unwrap(),
            &PassageState::default(),
            &PEvent::AdmitOcc(10)
        )
        .occ
        .len(),
        0
    );
    assert!(are_independent_events(
        &PEvent::AssertWit(0, 1),
        &PEvent::SetBudget(50)
    ));
    assert!(trace_commutes(
        &PassageState::default(),
        &PEvent::AssertWit(0, 1),
        &PEvent::SetBudget(50)
    ));

    // Stable content, weight profiles, represented world, endogenous fidelity
    let ps = PassageState {
        prot: vec![(0, 1)],
        obs: Some(vec![vec![0], vec![1]]),
        ..Default::default()
    };
    assert!(prot_sep(&ps, 0, 1));
    assert!(!prot_sep(&ps, 1, 0));

    let carrier = [0, 1, 2];
    let w = BTreeMap::from([(0, 2), (1, 4), (2, 6)]);
    let v = BTreeMap::from([(0, 4), (1, 8), (2, 12)]);
    let u = BTreeMap::from([(0, 2), (1, 5), (2, 6)]);
    assert_eq!(total_weights(&carrier, &w).unwrap(), 12);
    assert!(same_profile(&carrier, &w, &v).unwrap());
    assert!(same_ray(&carrier, &w, &v).unwrap());
    assert!(!same_profile(&carrier, &w, &u).unwrap());
    let wt = transport_weights(&BTreeMap::from([(0, 1), (1, 1), (2, 2)]), &w).unwrap();
    assert_eq!(wt[&1], 6);
    assert_eq!(wt[&2], 6);

    let rw1 = RepresentedWorld {
        data: vec![0, 1, 2],
        views: vec![vec![0], vec![1, 2]],
        reqs: vec![(0, 1)],
        budget: 10,
        notes: vec![123],
        ..Default::default()
    };
    let rw2 = RepresentedWorld {
        notes: vec![999],
        ..rw1.clone()
    };
    assert!(world_sat(&rw1, (0, 1)));
    assert!(!world_viol(&rw1, (0, 1)));
    assert!(world_quiescent(&rw1));
    assert!(effectual_outside_dichotomy_check(&rw1, &rw2, world_quiescent));

    // Boundary & anti-forgery (`test_primitive_boundaries.py`)
    assert!(FrameTransformation::try_new("a", "b", BTreeMap::from([(0, 0), (1, 0)])).is_err());
    let encoded = canonical_json_bytes(&CanonicalValue::Map(BTreeMap::from([
        (
            "fraction".to_string(),
            CanonicalValue::Rat(ExactRational::try_new(2, 4).unwrap()),
        ),
        (
            "integer_rational".to_string(),
            CanonicalValue::Rat(ExactRational::from_i64(1)),
        ),
    ])))
    .unwrap();
    assert_eq!(
        encoded,
        b"{\"fraction\":\"1/2\",\"integer_rational\":\"1/1\"}\n"
    );
    assert!(canonical_json_bytes(&CanonicalValue::FloatRefused).is_err());
    assert_eq!(
        canonical_regime_snapshot(&GenRegime::empty())["$type"],
        "seed_and_regime.Regime"
    );

    let malformed_cx = SimplicialComplex::try_new(
        vec![0, 1, 2],
        vec![],
        vec![(0, 1, 2)],
        vec![],
    )
    .unwrap();
    assert!(malformed_cx.validate_boundary().is_err());
    let good_cx = SimplicialComplex::try_new(
        vec![0, 1, 2],
        vec![(0, 1), (0, 2), (1, 2)],
        vec![(0, 1, 2)],
        vec![],
    )
    .unwrap();
    assert!(good_cx.validate_boundary().is_ok());

    let mut dnode = DerivationNode::new(0, 0);
    assert!(dnode.set_certified(true).is_err());
    assert!(!dnode.is_certified());
    let dtree = DerivationTree::new("L");
    assert!(!dtree.all_certified());
    assert_eq!(dtree.certification_status(), "SOURCE_ENGINE_REPLAY_REQUIRED");
}

// ===========================================================================
// Supply Erasure (`test_supply_erasure.py`)
// ===========================================================================

struct Lcg(u64);
impl Lcg {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1);
        self.0
    }
    fn randrange(&mut self, n: usize) -> usize {
        ((self.next_u64() >> 32) as usize) % n
    }
    fn unit_f64(&mut self) -> f64 {
        ((self.next_u64() >> 11) as f64) / ((1u64 << 53) as f64)
    }
}

fn random_well_formed_history(rng: &mut Lcg, length: usize) -> Vec<GenEvent> {
    let mut r = GenRegime::empty();
    let mut hist = Vec::with_capacity(length);
    for k in 0..length {
        let choice = rng.unit_f64();
        let ev = if choice < 0.30 {
            GenEvent::Supply(format!("t{}", rng.randrange(6)))
        } else if choice < 0.50 {
            GenEvent::AdmitDatum(format!("t{}", rng.randrange(6)))
        } else if choice < 0.62 {
            GenEvent::AdmitForm((1 + rng.randrange(2)) as isize)
        } else if choice < 0.80 && !r.forms.is_empty() && !r.data.is_empty() {
            let form = rng.randrange(r.forms.len());
            let args = (0..r.forms[form]).map(|_| rng.randrange(r.data.len())).collect();
            GenEvent::AdmitInst(form, args)
        } else if choice < 0.90 && !r.forms.is_empty() {
            GenEvent::AdmitRuleAll(rng.randrange(r.forms.len()))
        } else if r.data.len() >= 2 {
            let i = rng.randrange(r.data.len() - 1);
            let j = i + 1 + rng.randrange(r.data.len() - 1 - i);
            GenEvent::Impose(i as isize, j as isize)
        } else {
            GenEvent::Supply(format!("t{k}"))
        };
        r = step_regime(&r, &ev).unwrap();
        hist.push(ev);
    }
    hist
}

#[test]
fn test_supply_erasure_identities() {
    for seed in 0..20u64 {
        let mut rng = Lcg(seed + 1);
        let h = random_well_formed_history(&mut rng, 40);
        let kept: Vec<GenEvent> = h
            .iter()
            .filter(|e| !matches!(e, GenEvent::Supply(_)))
            .cloned()
            .collect();
        let r_h = replay_regime(&h, None).unwrap();
        let r_kept = replay_regime(&kept, None).unwrap();
        assert_eq!(r_kept, r_h);
        assert_eq!(
            step_regime(&r_h, &GenEvent::Supply("x".to_string())).unwrap(),
            r_h
        );

        let base = replay_regime(&random_well_formed_history(&mut rng, 10), None).unwrap();
        let supplies: Vec<GenEvent> = (0..rng.randrange(8))
            .map(|_| GenEvent::Supply(format!("s{}", rng.randrange(9))))
            .collect();
        assert_eq!(replay_regime(&supplies, Some(&base)).unwrap(), base);

        let mut interleaved = Vec::new();
        for e in &kept {
            for _ in 0..rng.randrange(3) {
                interleaved.push(GenEvent::Supply(format!("u{}", rng.randrange(9))));
            }
            interleaved.push(e.clone());
        }
        assert_eq!(replay_regime(&interleaved, None).unwrap(), r_h);
    }
}

// ===========================================================================
// Sheaf Theory (SH-01..25), HoTT (HoTT-01..05), Quantum Regge (RQ-01..10)
// ===========================================================================

fn sample_triangle_poset() -> PosetTopology {
    let base: BTreeSet<String> = ["v0", "v1", "v2", "e01", "e12", "e02", "t"]
        .into_iter()
        .map(str::to_string)
        .collect();
    let le: BTreeSet<(String, String)> = [
        ("v0", "e01"),
        ("v0", "e02"),
        ("v0", "t"),
        ("v1", "e01"),
        ("v1", "e12"),
        ("v1", "t"),
        ("v2", "e12"),
        ("v2", "e02"),
        ("v2", "t"),
        ("e01", "t"),
        ("e12", "t"),
        ("e02", "t"),
    ]
    .into_iter()
    .map(|(a, b)| (a.to_string(), b.to_string()))
    .collect();
    PosetTopology {
        base_elements: base,
        le_relation: le,
    }
}

#[test]
fn test_sheaf_theory_sh_01_through_25() {
    let topo = sample_triangle_poset();
    let u_v0 = topo.minimal_open_neighborhood("v0");
    assert_eq!(u_v0, OpenSet::from_strs(&["v0", "e01", "e02", "t"]));
    assert!(topo.is_open(&u_v0));
    assert!(!topo.is_open(&OpenSet::from_strs(&["v0"])));
    let u_v1 = topo.minimal_open_neighborhood("v1");
    assert!(topo.is_open(&u_v0.union(&u_v1)));
    assert_eq!(u_v0.intersection(&u_v1), OpenSet::from_strs(&["e01", "t"]));

    // SH-02..05
    let v_sub = OpenSet::from_strs(&["e01", "t"]);
    let w_sub = OpenSet::from_strs(&["t"]);
    let sec_u = BTreeMap::from([
        ("v0".to_string(), 42),
        ("e01".to_string(), 42),
        ("e02".to_string(), 42),
        ("t".to_string(), 42),
    ]);
    let presh = Presheaf {
        name: "TestPresh".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([(u_v0.clone(), vec![sec_u.clone()])]),
        restriction_op: Arc::new(|_, v_s: &OpenSet, s: &BTreeMap<String, i64>| {
            s.iter()
                .filter(|(k, _)| v_s.elements.contains(*k))
                .map(|(k, val)| (k.clone(), *val))
                .collect()
        }),
    };
    assert!(presh.check_functoriality(&u_v0, &v_sub, &w_sub, &sec_u).unwrap());
    assert_eq!(compute_stalk(&presh, "v0").len(), 1);

    let f_rat = Presheaf {
        name: "F".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([(
            u_v0.clone(),
            vec![vec![ExactRational::ONE], vec![ExactRational::ZERO]],
        )]),
        restriction_op: Arc::new(|_, _, s: &Vec<ExactRational>| s.clone()),
    };
    let g_rat = Presheaf {
        name: "G".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([(
            u_v0.clone(),
            vec![vec![ExactRational::from_i64(2)], vec![ExactRational::ZERO]],
        )]),
        restriction_op: Arc::new(|_, _, s: &Vec<ExactRational>| s.clone()),
    };
    let morph = PresheafMorphism {
        source: f_rat,
        target: g_rat,
        component_map: Arc::new(|_, s: &Vec<ExactRational>| {
            vec![s[0].checked_mul(ExactRational::from_i64(2)).unwrap()]
        }),
    };
    assert!(morph
        .check_naturality(&u_v0, &u_v0, &vec![ExactRational::ONE])
        .unwrap());
    let ker = presheaf_kernel(&morph, &[ExactRational::ZERO]);
    assert_eq!(ker.sections(&u_v0), vec![vec![ExactRational::ZERO]]);

    // SH-06..14
    let cover_sep = vec![
        OpenSet::from_strs(&["v0", "e01"]),
        OpenSet::from_strs(&["v0", "e02"]),
    ];
    let p_sep = Presheaf {
        name: "Sep".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([(u_v0.clone(), vec!["s1".to_string(), "s2".to_string()])]),
        restriction_op: Arc::new(|_, _, _: &String| "same".to_string()),
    };
    assert_eq!(
        check_separated(&p_sep, &u_v0, &cover_sep).unwrap(),
        (false, Some(("s1".to_string(), "s2".to_string())))
    );

    let oa = OpenSet::from_strs(&["a"]);
    let ob = OpenSet::from_strs(&["b"]);
    let oab = oa.union(&ob);
    let p_noglue = Presheaf {
        name: "NoGlue".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([
            (oa.clone(), vec!["val_a".to_string()]),
            (ob.clone(), vec!["val_b".to_string()]),
            (oab.clone(), vec![]),
        ]),
        restriction_op: Arc::new(|_, _, s: &String| s.clone()),
    };
    let glue_res = check_sheaf_condition(&p_noglue, &oab, &[oa, ob]).unwrap();
    assert!(!glue_res.is_sheaf && glue_res.is_separated);

    let g1 = OpenSet::from_strs(&["v0", "e01"]);
    let g2 = OpenSet::from_strs(&["v1", "e01"]);
    let gu = g1.union(&g2);
    let s1 = BTreeMap::from([("v0".to_string(), 1), ("e01".to_string(), 2)]);
    let s2 = BTreeMap::from([("v1".to_string(), 3), ("e01".to_string(), 2)]);
    let eq_presh = Presheaf {
        name: "Eq".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([
            (g1.clone(), vec![s1.clone()]),
            (g2.clone(), vec![s2.clone()]),
            (gu.clone(), vec![]),
        ]),
        restriction_op: Arc::new(|_, v_s: &OpenSet, s: &BTreeMap<String, i64>| {
            s.iter()
                .filter(|(k, _)| v_s.elements.contains(*k))
                .map(|(k, val)| (k.clone(), *val))
                .collect()
        }),
    };
    let eq = compute_equalizer_kernel(&eq_presh, &gu, &[g1, g2]).unwrap();
    assert_eq!(eq, vec![vec![s1, s2]]);

    let cp = make_constant_presheaf(&topo, "val");
    assert_eq!(cp.name, "ConstantPresheaf");
    assert_eq!(plus_construction(&cp).unwrap().name, "ConstantPresheaf^+");
    assert_eq!(sheafify(&cp).unwrap().name, "ConstantPresheaf^#");
    assert_eq!(make_constant_sheaf(&topo, "val").unwrap().name, "ConstantPresheaf^+");

    let sky = make_skyscraper_sheaf(&topo, "v0", "MASS_V0");
    assert_eq!(sky.sections(&u_v0), vec!["MASS_V0"]);
    assert_eq!(sky.sections(&u_v1), vec!["0"]);
    assert_eq!(
        pushforward_sheaf(|x| x.to_string(), &sky, &topo).sections(&u_v0),
        vec!["MASS_V0"]
    );
    assert_eq!(
        pullback_presheaf(|x| x.to_string(), &topo, &sky).sections(&u_v0),
        vec!["MASS_V0"]
    );

    // SH-15..25
    let ox = StructureSheaf {
        topology: topo.clone(),
    };
    assert_eq!(ox.sections(&u_v0).len(), 5);

    let dummy_rat = Presheaf {
        name: "Rat".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::new(),
        restriction_op: Arc::new(|_, _, s: &ExactRational| *s),
    };
    let cech_cover = vec![
        OpenSet::from_strs(&["v0", "e01"]),
        OpenSet::from_strs(&["v1", "e01"]),
        OpenSet::from_strs(&["v2", "e01"]),
    ];
    let c0 = CechCochain {
        degree: 0,
        data: BTreeMap::from([
            (vec![0], ExactRational::from_i64(1)),
            (vec![1], ExactRational::from_i64(2)),
            (vec![2], ExactRational::from_i64(3)),
        ]),
    };
    let d_c0 = cech_coboundary_rational(&c0, &cech_cover, &dummy_rat).unwrap();
    let d2_c0 = cech_coboundary_rational(&d_c0, &cech_cover, &dummy_rat).unwrap();
    assert!(d2_c0.data.values().all(|&v| v == ExactRational::ZERO));

    let h0 = compute_cech_h0(&cech_cover[..2], &dummy_rat).unwrap();
    assert_eq!(h0.len(), 1);
    assert_eq!(h0[0].data[&vec![0]], ExactRational::ONE);

    let cycle_cover = vec![
        OpenSet::from_strs(&["a", "b"]),
        OpenSet::from_strs(&["b", "c"]),
        OpenSet::from_strs(&["c", "a"]),
    ];
    let h1_triv = compute_cech_h1_obstruction(
        &cycle_cover,
        &dummy_rat,
        &BTreeMap::from([
            ((0, 1), ExactRational::ONE),
            ((1, 2), ExactRational::ONE),
            ((0, 2), ExactRational::from_i64(2)),
        ]),
    )
    .unwrap();
    assert!(h1_triv.is_trivial && h1_triv.dim_h1 == 0);
    let h1_obs = compute_cech_h1_obstruction(
        &cycle_cover,
        &dummy_rat,
        &BTreeMap::from([
            ((0, 1), ExactRational::ONE),
            ((1, 2), ExactRational::ONE),
            ((0, 2), ExactRational::ONE),
        ]),
    )
    .unwrap();
    assert!(!h1_obs.is_trivial && h1_obs.dim_h1 == 1);

    let b_triv = PrincipalBundleZ2 {
        cover: cycle_cover.clone(),
        transition_signs: BTreeMap::from([((0, 1), 1), ((1, 2), 1), ((0, 2), 1)]),
    };
    assert!(b_triv.is_trivial_bundle());
    let b_mob = PrincipalBundleZ2 {
        cover: cycle_cover,
        transition_signs: BTreeMap::from([((0, 1), 1), ((1, 2), 1), ((0, 2), -1)]),
    };
    assert!(!b_mob.is_trivial_bundle());
    assert_eq!(b_mob.holonomy_around_loop(&[0, 1, 2]), -1);

    let conn = connecting_homomorphism_delta_star(
        ExactRational::from_i64(5),
        ExactRational::from_i64(5),
        ExactRational::ZERO,
    );
    assert!(conn.is_exact_at_boundary && conn.connecting_coboundary_h1 == ExactRational::ZERO);

    let flasque_p = Presheaf {
        name: "Flasque".to_string(),
        topology: topo.clone(),
        sections_map: BTreeMap::from([
            (u_v0.clone(), vec!["s1".to_string(), "s2".to_string()]),
            (v_sub.clone(), vec!["s1".to_string()]),
        ]),
        restriction_op: Arc::new(|_, _, _: &String| "s1".to_string()),
    };
    assert!(is_flasque_sheaf(&flasque_p, &[(u_v0.clone(), v_sub)]).unwrap());

    let pou = PartitionOfUnity {
        cover: vec![
            OpenSet::from_strs(&["x", "y"]),
            OpenSet::from_strs(&["y", "z"]),
        ],
        weights: BTreeMap::from([
            ((0, "x".to_string()), ExactRational::ONE),
            ((1, "x".to_string()), ExactRational::ZERO),
            ((0, "y".to_string()), ExactRational::try_new(1, 2).unwrap()),
            ((1, "y".to_string()), ExactRational::try_new(1, 2).unwrap()),
            ((0, "z".to_string()), ExactRational::ZERO),
            ((1, "z".to_string()), ExactRational::ONE),
        ]),
    };
    let pts: BTreeSet<String> = ["x", "y", "z"].into_iter().map(str::to_string).collect();
    assert!(pou.verify_sum_to_one(&pts).unwrap());

    let site = GrothendieckSite { topology: topo };
    assert!(site.is_covering_sieve(
        &u_v0,
        &[
            OpenSet::from_strs(&["v0", "e01"]),
            OpenSet::from_strs(&["e02", "t"]),
        ]
    ));
    assert!(check_leray_acyclic_condition(
        &[OpenSet::from_strs(&["0", "1"]), OpenSet::from_strs(&["1", "2"])],
        |_| true
    ));
    let e2 = LocalToGlobalSpectralSequencePage {
        e2_table: BTreeMap::from([((0, 0), 1), ((1, 0), 0), ((0, 1), 2), ((1, 1), 1)]),
    };
    assert_eq!(e2.total_cohomology_bound(1), 2);
}

#[test]
fn test_hott_01_through_05() {
    let p_refl = refl("GenesisCarrier", 0usize);
    assert!(p_refl.is_reflexive());
    let id_t = IdentityType {
        type_name: "GenesisCarrier".to_string(),
        x: 0,
        y: 0,
        witness: Some(p_refl.clone()),
    };
    assert!(id_t.is_inhabited());

    let pr42 = refl("Carrier", 42usize);
    assert_eq!(
        transport(|_| None, &pr42, "evidence_datum".to_string()),
        "evidence_datum"
    );
    assert_eq!(j_eliminator(&pr42, |x| format!("proved({x})")), "proved(42)");

    let p = HottPath {
        type_name: "Carrier".to_string(),
        start: 0,
        end: 1,
        label: "p01".to_string(),
    };
    let q = HottPath {
        type_name: "Carrier".to_string(),
        start: 1,
        end: 2,
        label: "p12".to_string(),
    };
    let r = HottPath {
        type_name: "Carrier".to_string(),
        start: 2,
        end: 3,
        label: "p23".to_string(),
    };
    assert_eq!(path_inverse(&p).start, 1);
    assert_eq!(path_concat(&p, &q).unwrap().end, 2);
    assert_eq!(check_groupoid_laws(&p, &q, &r).unwrap(), (true, true, true));

    let f = BTreeMap::from([(0usize, "a".to_string()), (1usize, "b".to_string())]);
    let g = f.clone();
    let homotopy = PointwiseHomotopy {
        f: f.clone(),
        g: g.clone(),
        domain: BTreeSet::from([0, 1]),
        path_map: BTreeMap::from([
            (0, refl("TargetType", "a".to_string())),
            (1, refl("TargetType", "b".to_string())),
        ]),
    };
    assert!(homotopy.is_valid_homotopy());
    let p_ext = funext_finite(&homotopy).unwrap();
    assert_eq!(p_ext.start, f);
    assert_eq!(p_ext.end, g);

    let d2 = GenesisCarrier {
        name: "D2".to_string(),
        elements: BTreeSet::from([0, 1]),
        relation: BTreeSet::from([(0, 1)]),
        src: 0,
        tgt: 1,
    };
    let d2_rev = GenesisCarrier {
        name: "D2_rev".to_string(),
        elements: BTreeSet::from([0, 1]),
        relation: BTreeSet::from([(1, 0)]),
        src: 1,
        tgt: 0,
    };
    let res = verify_finite_univalence(&d2, &d2_rev);
    assert!(res.is_univalent && res.equivalences.len() == 1);
    assert_eq!(res.identity_path.start, d2);
    assert_eq!(res.identity_path.end, d2_rev);
    assert!(idtoeqv(&res.identity_path).is_relational_isomorphism());
}

#[test]
fn test_quantum_regge_rq_01_through_10() {
    let hex = flat_2d_hexagon_regge_fixture().unwrap();
    let r_int = compute_regge_action_with_lambda(&hex, 0.5, true).unwrap();
    assert!(approx(r_int.curvature_term, 0.0, 1e-12));
    assert!(r_int.cosmological_term > 0.0);
    assert!(approx(r_int.total_action, -r_int.cosmological_term, 1e-12));
    let r_full = compute_regge_action_with_lambda(&hex, 0.5, false).unwrap();
    assert!(approx(r_full.curvature_term, 2.0 * std::f64::consts::PI, 1e-12));

    let sch = verify_schlafli_identity_2d(&hex, (0, 1, 2)).unwrap();
    assert!(sch.is_vanishing);
    let _grad = compute_regge_edge_gradient(&hex, (0, 1), 1e-6).unwrap();

    let poly = check_metric_polytope_admissibility(&hex).unwrap();
    assert!(poly.is_admissible && poly.triangle_inequality_violations.is_empty());

    let pi_res = compute_quantum_regge_path_integral_1d_edge(&hex, (0, 1), (0.8, 1.2), 20, 1.0).unwrap();
    assert!(pi_res.admissible_configs > 0 && pi_res.amplitude.abs() > 0.0);

    let star = curved_3d_5_tetrahedra_star_regge_fixture().unwrap();
    let wdw = evaluate_simplicial_wheeler_dewitt(&star, 0, 1.0, 0.0).unwrap();
    assert_eq!(wdw.vertex, 0);
    assert!(wdw.potential_term.abs() > 0.0);

    let pr = compute_ponzano_regge_amplitude([1.0; 6]).unwrap();
    assert!(approx(
        pr.tetrahedron_volume,
        1.0 / (6.0 * std::f64::consts::SQRT_2),
        1e-6
    ));

    let spec = compute_quantum_tetrahedron_spectrum(0.5, 0.5, 0.5, 0.5, 0.2375, 1.0);
    assert_eq!(spec.face_areas.len(), 4);
    assert!(approx(spec.face_areas[0], spec.face_areas[1], 1e-12));
    assert!(spec.volume_eigenvalue_estimate > 0.0);

    let zm = analyze_flat_triangulation_zero_modes(&hex, &[(0, 1), (0, 2), (0, 3)], 1e-5).unwrap();
    assert_eq!(zm.eigenvalues.len(), 3);

    let cb = compute_curvature_bounded_path_integral(&hex, (0, 1), (0.8, 1.2), 0.5, 20, 1.0).unwrap();
    assert!((0.0..=1.0 + 1e-12).contains(&cb.suppression_factor));

    let bf = bridge_regge_to_quantum_cech(&hex, Hinge::Vertex(0)).unwrap();
    assert!(!bf.is_contextual && approx(bf.cech_obstruction, 0.0, 1e-12));
    assert!(approx(bf.bell_chsh_violation_bound, 2.0, 1e-12));

    let ico = curved_2d_icosahedral_cap_regge_fixture().unwrap();
    let bc = bridge_regge_to_quantum_cech(&ico, Hinge::Vertex(0)).unwrap();
    assert!(bc.is_contextual && bc.cech_obstruction > 0.0 && bc.bell_chsh_violation_bound > 2.0);
}
