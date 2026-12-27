//! Falsifying switching normal-form, BSS-NF, MIC-NF, C4 orthogonality, and
//! zero-float rational tests (`NF-20`, `NF-21`, `NF-22`, `NF-23`, `NF-24`).
//!
//! AuthorityEffect: None.

use normal_forms::cochain::hodge_zfnf::{
    d0_cycle4, dot_product_4, harmonic_cycle4, zfnf_duality_route, DiscreteCycle4Cochain, ExactRat,
    RatError, ZfnfRoute,
};
use normal_forms::cochain::switching::{
    bssnf_eliminate_edge, chord_count, fundamental_cycle, integral_gauge, integral_normal,
    is_forest_edge, normal, parity, root_count, switch, triangle_cycle, triangle_gauge,
    triangle_normal, validate_forest, ForestWitness, IntegralCochain, MeronPair, SwitchGraph,
    SwitchingError, TriangleSigns,
};

#[test]
fn integral_cochain_gauge_laws_and_overflow_refusal() {
    let c = IntegralCochain { x: 4, y: 11 };
    let nc = integral_normal(c).expect("normal");
    assert_eq!(nc, IntegralCochain { x: 0, y: 3 });
    assert_eq!(integral_normal(nc), Ok(nc));
    assert_eq!(integral_gauge(-4, c), Ok(nc));
    assert_eq!(integral_normal(integral_gauge(9, c).expect("gauge")), Ok(nc));

    assert_eq!(
        integral_normal(IntegralCochain { x: i64::MAX, y: 0 }),
        Err(SwitchingError::Overflow)
    );
}

#[test]
fn triangle_signs_exhaustive_soundness_idempotence_and_completeness() {
    let all_signs = [false, true]
        .into_iter()
        .flat_map(|s01| {
            [false, true].into_iter().flat_map(move |s12| {
                [false, true]
                    .into_iter()
                    .map(move |s20| TriangleSigns { s01, s12, s20 })
            })
        })
        .collect::<Vec<_>>();
    let all_gauges = [false, true]
        .into_iter()
        .flat_map(|a0| {
            [false, true]
                .into_iter()
                .flat_map(move |a1| [false, true].into_iter().map(move |a2| (a0, a1, a2)))
        })
        .collect::<Vec<_>>();

    let all_pos = TriangleSigns {
        s01: false,
        s12: false,
        s20: false,
    };

    for &s in &all_signs {
        let ns = triangle_normal(s);
        assert_eq!(triangle_normal(ns), ns, "idempotent");
        let reachable = all_gauges
            .iter()
            .any(|&(a0, a1, a2)| triangle_gauge(a0, a1, a2, s) == ns);
        assert!(reachable, "soundness for {s:?}");
        for &(a0, a1, a2) in &all_gauges {
            let t = triangle_gauge(a0, a1, a2, s);
            assert_eq!(triangle_cycle(t), triangle_cycle(s));
            assert_eq!(triangle_normal(t), ns);
            if triangle_cycle(s) {
                assert_ne!(t, all_pos, "odd triangle cannot be switched all-positive");
            }
        }
    }
}

#[test]
fn spanning_forest_switching_t1_to_t5_and_invalid_forest_refusals() {
    // Component 0: triangle on {0,1,2} plus parallel edge (1,2) and self-loop (2,2).
    // Component 1: isolated vertex {3}.
    let g = SwitchGraph {
        n: 4,
        edges: vec![
            (0, 1), // 0: forest parent of 1
            (1, 2), // 1: forest parent of 2
            (2, 0), // 2: chord
            (1, 2), // 3: parallel chord
            (2, 2), // 4: self-loop chord
        ],
    };
    let f = ForestWitness {
        parent: vec![None, Some(0), Some(1), None],
        depth: vec![0, 1, 2, 0],
        comp: vec![0, 0, 0, 1],
    };
    assert_eq!(validate_forest(&g, &f), Ok(()));

    let s = vec![true, false, true, true, true];
    let ns = normal(&g, &f, &s).expect("normal");
    // Forest edges zeroed.
    for (e, &bit) in ns.iter().enumerate() {
        if is_forest_edge(&f, e) {
            assert!(!bit, "forest edge {e} must be zeroed");
        }
    }
    // Idempotence.
    assert_eq!(normal(&g, &f, &ns), Ok(ns.clone()));
    // Gauge invariance.
    let switched = switch(&g, &s, &[true, false, true, true]).expect("switch");
    assert_eq!(normal(&g, &f, &switched), Ok(ns.clone()));
    // Fundamental cycle parity matches normal form coordinate.
    for (e, &bit) in ns.iter().enumerate() {
        let cyc = fundamental_cycle(&g, &f, e).expect("fundamental cycle");
        assert_eq!(parity(&s, &cyc), Ok(bit), "edge {e}");
    }
    // Chord count identity: |chords| + |V| = |E| + |roots|.
    let chords = chord_count(&g, &f).expect("chords");
    let roots = root_count(&g, &f).expect("roots");
    assert_eq!(chords + g.n, g.edges.len() + roots);

    // Negative controls on invalid forest witnesses.
    let bad_depth = ForestWitness {
        depth: vec![2, 1, 2, 0],
        ..f.clone()
    };
    assert!(matches!(
        validate_forest(&g, &bad_depth),
        Err(SwitchingError::DepthNotDescending { .. })
    ));

    let two_roots = ForestWitness {
        parent: vec![None, None, Some(1), None],
        depth: vec![0, 0, 1, 0],
        comp: vec![0, 0, 0, 1],
    };
    assert_eq!(
        validate_forest(&g, &two_roots),
        Err(SwitchingError::MultipleRootsInComponent { comp: 0 })
    );

    let bad_incident = ForestWitness {
        parent: vec![None, Some(4), Some(1), None],
        depth: vec![0, 1, 2, 0],
        comp: vec![0, 0, 0, 1],
    };
    assert_eq!(
        validate_forest(&g, &bad_incident),
        Err(SwitchingError::ParentNotIncident { vertex: 1, edge: 4 })
    );
}

#[test]
fn bssnf_and_micnf_exact_cancellation_and_refusals() {
    for s in [-1_i64, 1] {
        for v_src in [0_u64, 1, 5] {
            let (_v_dst, out) = bssnf_eliminate_edge(s, v_src).expect("eliminate");
            assert_eq!(out, 1);
        }
    }
    assert_eq!(bssnf_eliminate_edge(0, 0), Err(SwitchingError::InvalidSign));
    assert_eq!(bssnf_eliminate_edge(2, 0), Err(SwitchingError::InvalidSign));

    let pair = MeronPair::try_new(42, 1, -1).expect("valid meron pair");
    assert_eq!(pair.pair_sum(), Ok(0));
    assert_eq!(
        MeronPair::try_new(42, 1, 1),
        Err(SwitchingError::InvalidMeronSigns)
    );
}

#[test]
fn c4_orthogonality_and_exact_rat_domain_consistency() {
    let exact = d0_cycle4(5, -3, 12, 7).expect("d0_cycle4");
    let harm = harmonic_cycle4(9);
    assert_eq!(dot_product_4(exact, harm), Ok(0));

    let non_exact = DiscreteCycle4Cochain {
        e0: 1,
        e1: 0,
        e2: 0,
        e3: 0,
    };
    assert_eq!(dot_product_4(non_exact, harmonic_cycle4(3)), Ok(3));

    // ExactRat domain consistency: i128::MIN rejected everywhere.
    assert_eq!(ExactRat::from_int(i128::MIN), Err(RatError::OutOfDomainMin));
    assert_eq!(ExactRat::try_new(i128::MIN, 1), Err(RatError::OutOfDomainMin));
    assert_eq!(ExactRat::try_new(1, i128::MIN), Err(RatError::OutOfDomainMin));
    assert_eq!(ExactRat::try_new(1, 0), Err(RatError::DivisionByZero));

    let half = ExactRat::try_new(-2, -4).expect("reduce");
    assert_eq!((half.num(), half.den()), (1, 2));
    let third = ExactRat::try_new(1, 3).expect("third");
    let sum = half.checked_add(third).expect("add");
    assert_eq!((sum.num(), sum.den()), (5, 6));
    let diff = sum.checked_sub(third).expect("sub");
    assert_eq!(diff, half);
    let prod = half.checked_mul(third).expect("mul");
    assert_eq!((prod.num(), prod.den()), (1, 6));
    let quot = prod.checked_div(third).expect("div");
    assert_eq!(quot, half);
    assert_eq!(half.checked_div(ExactRat::ZERO), Err(RatError::DivisionByZero));
    assert_eq!(
        ExactRat::from_int(i128::MAX).expect("max").checked_add(ExactRat::ONE),
        Err(RatError::Overflow)
    );

    assert_eq!(zfnf_duality_route(0), ZfnfRoute::Preserve);
    assert_eq!(zfnf_duality_route(1), ZfnfRoute::Escalate);
    assert_eq!(zfnf_duality_route(-1), ZfnfRoute::Escalate);
}

