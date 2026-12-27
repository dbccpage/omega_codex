//! Falsifying BQNF, multigraph exactness, extrema, quantile, and sign-packet tests
//! (`NF-08`, `NF-09`, `NF-10`, `NF-11`, `NF-12`, `NF-13`).
//!
//! AuthorityEffect: None.

use normal_forms::cochain::bqnf_extrema::{
    bqnf_terminal_routing, delete_max_cochain, erase_max, extremum_2_cochain, max_list,
    non_invertible_aggregate_repair_routing, quantile_sketch_repair_routing, two_deletion_demand,
    BqnfState, BqnfTerminalRoute, NonInvertibleDeletionEvent, PriorityQueueCochain,
    QuantileDeletionEvent, QuantileSketchCochain,
};
use normal_forms::cochain::bqnf_slice::{
    apply_delete, apply_insert, apply_update, balanced_defect, circulation3, d0,
    d1_d0_on_declared_face, d1_triangle, group_sum, mean, potential_repairs_cycle, report,
    residual, route_transition, Arrow, BqnfError, MeanRatio, ReturnRoute, SumCount, Tri,
    BALANCED_POTENTIAL, CYCLE3,
};
use normal_forms::cochain::exactness::{
    check, circulation_of, graph, verify_potential, ExactnessError, Step, Witness,
};
use normal_forms::cochain::sign_packet::{route_sign_packet, SignPacketMetrics, SignPacketRoute};

#[test]
fn bqnf_slice_exactness_nilpotence_and_overflow_refusal() {
    let alpha = [3_i64, -2, 7];
    for a in CYCLE3 {
        let w = d0(&alpha, a).expect("d0");
        assert_eq!(residual(&alpha, w, a), Ok(0));
    }
    assert_eq!(circulation3(|a| d0(&alpha, a).unwrap_or(0)), Ok(0));

    let face = Tri {
        a01: CYCLE3[0],
        a12: CYCLE3[1],
        a20: CYCLE3[2],
    };
    assert_eq!(d1_d0_on_declared_face(&alpha, &face), Ok(0));

    let unchained = Tri {
        a01: Arrow { src: 0, tgt: 0 },
        a12: Arrow { src: 0, tgt: 0 },
        a20: Arrow { src: 0, tgt: 1 },
    };
    assert_eq!(
        d1_d0_on_declared_face(&alpha, &unchained),
        Err(BqnfError::NotADeclaredFace)
    );

    assert_eq!(d1_triangle(|a| d0(&alpha, a).unwrap_or(0), 0, 1, 2), Ok(0));
    assert_eq!(potential_repairs_cycle([1, 1, 1], 2), Ok(false));
    assert_eq!(potential_repairs_cycle([1, -1, 0], 1), Ok(true));

    // Overflow must refuse rather than wrap.
    assert_eq!(
        d0(&[i64::MIN, i64::MAX], Arrow { src: 0, tgt: 1 }),
        Err(BqnfError::Overflow)
    );
    assert_eq!(
        d0(&[0], Arrow { src: 0, tgt: 1 }),
        Err(BqnfError::VertexOutOfRange)
    );
}

#[test]
fn group_sum_and_scalar_mean_insufficiency_and_balanced_defect() {
    let rows = [("North", 10_i64), ("South", 5), ("North", -3)];
    let mut extended = rows.to_vec();
    extended.push(("North", 4));
    assert_eq!(
        group_sum(&extended, "North").expect("ext"),
        group_sum(&rows, "North").expect("base") + 4
    );

    let a = [1_i64, 5];
    let b = [2_i64, 3, 4];
    let ma = mean(&a).expect("ma").expect("nonempty");
    let mb = mean(&b).expect("mb").expect("nonempty");
    assert!(ma.eqv(&mb), "both histories start at mean 3");
    assert!(MeanRatio::try_new(1, 0).is_err());

    let ma_next = mean(&[1, 5, 9]).expect("ma9").expect("nonempty");
    let mb_next = mean(&[2, 3, 4, 9]).expect("mb9").expect("nonempty");
    assert!(!ma_next.eqv(&mb_next), "means diverge after inserting 9");

    let sa = report(&a).expect("sa");
    let sb = report(&b).expect("sb");
    assert_ne!(sa, sb, "(SUM, COUNT) separates the two fibers");
    assert_eq!(apply_insert(sa, 9), report(&[1, 5, 9]));
    assert_eq!(apply_update(SumCount { sum: 15, count: 3 }, 1, 4), Ok(SumCount { sum: 18, count: 3 }));
    assert_eq!(
        apply_delete(SumCount { sum: 18, count: 3 }, 9),
        Ok(Some(SumCount { sum: 9, count: 2 }))
    );
    assert_eq!(apply_delete(SumCount { sum: 0, count: 0 }, 1), Ok(None));

    // Balanced defect has zero circulation, yet zero potential leaves residual 1 on 0->1.
    assert_eq!(circulation3(balanced_defect), Ok(0));
    assert_eq!(residual(&[0, 0, 0], balanced_defect(CYCLE3[0]), CYCLE3[0]), Ok(1));
    for a in CYCLE3 {
        assert_eq!(residual(&BALANCED_POTENTIAL, balanced_defect(a), a), Ok(0));
    }

    assert_eq!(route_transition(false, 5, true), ReturnRoute::Preserve);
    assert_eq!(route_transition(true, 0, true), ReturnRoute::UnresolvedResidual);
    assert_eq!(route_transition(true, 3, true), ReturnRoute::ExtendedRegime);
    assert_eq!(route_transition(true, 3, false), ReturnRoute::RetainRemainder(3));
}

#[test]
fn multigraph_exactness_covers_five_fixtures_parallel_loops_and_overflow() {
    // 1. Zero defect.
    let g_zero = graph(3, &[(0, 1, 0), (1, 2, 0), (2, 0, 0)]);
    match check(&g_zero).expect("zero exact") {
        Witness::Potential(p) => assert!(verify_potential(&g_zero, &p).is_ok()),
        other => panic!("expected Potential, got {other:?}"),
    }

    // 2. Nonzero exact defect.
    let g_exact = graph(3, &[(0, 1, 2), (1, 2, -5), (2, 0, 3)]);
    match check(&g_exact).expect("exact") {
        Witness::Potential(p) => assert!(verify_potential(&g_exact, &p).is_ok()),
        other => panic!("expected Potential, got {other:?}"),
    }

    // 3. Unfilled 3-cycle with weights 1, 1, 1.
    let g_cyc = graph(3, &[(0, 1, 1), (1, 2, 1), (2, 0, 1)]);
    match check(&g_cyc).expect("cycle") {
        Witness::Cycle { steps, circulation } => {
            assert_eq!(circulation_of(&g_cyc, &steps), Ok(circulation));
            assert_ne!(circulation, 0);
        }
        other => panic!("expected Cycle, got {other:?}"),
    }

    // 4. Filled triangle with weights 1, 0, 0 (faces ignored by edge checker).
    let g_tri = graph(3, &[(0, 1, 1), (1, 2, 0), (2, 0, 0)]);
    match check(&g_tri).expect("tri obstruction") {
        Witness::Cycle { steps, circulation } => {
            assert_eq!(circulation_of(&g_tri, &steps), Ok(circulation));
            assert_eq!(circulation.abs(), 1);
        }
        other => panic!("expected Cycle, got {other:?}"),
    }

    // 5. Disconnected exact graph with constant shift invariance on component 2.
    let g_disc = graph(4, &[(0, 1, 4), (2, 3, -7)]);
    match check(&g_disc).expect("disconnected") {
        Witness::Potential(mut p) => {
            assert!(verify_potential(&g_disc, &p).is_ok());
            p[2] += 100;
            p[3] += 100;
            assert!(verify_potential(&g_disc, &p).is_ok());
        }
        other => panic!("expected Potential, got {other:?}"),
    }

    // Parallel edges with disagreeing weights.
    let g_par = graph(2, &[(0, 1, 1), (0, 1, 2)]);
    assert!(matches!(check(&g_par), Ok(Witness::Cycle { .. })));

    // Nonzero self-loop refuses potential.
    let g_loop = graph(1, &[(0, 0, 1)]);
    assert!(matches!(check(&g_loop), Ok(Witness::Cycle { .. })));

    // Invalid endpoint and i64::MIN reversal overflow.
    assert_eq!(check(&graph(2, &[(0, 2, 1)])), Err(ExactnessError::EndpointOutOfRange));
    assert_eq!(check(&graph(2, &[(0, 1, i64::MIN)])), Err(ExactnessError::Overflow));
    assert_eq!(
        circulation_of(&g_zero, &[Step { arrow: 0, reversed: false }]),
        Err(ExactnessError::EmptyOrOpenCycle)
    );
}

#[test]
fn extrema_cochain_quantile_and_sign_packet_routing() {
    assert_eq!(
        bqnf_terminal_routing(BqnfState {
            has_defect: false,
            is_exact_boundary: false,
            coboundary_closed: false
        }),
        BqnfTerminalRoute::Preserve
    );
    assert_eq!(
        bqnf_terminal_routing(BqnfState {
            has_defect: true,
            is_exact_boundary: true,
            coboundary_closed: false
        }),
        BqnfTerminalRoute::Repair
    );
    assert_eq!(
        bqnf_terminal_routing(BqnfState {
            has_defect: true,
            is_exact_boundary: false,
            coboundary_closed: true
        }),
        BqnfTerminalRoute::Invalidate
    );
    assert_eq!(
        bqnf_terminal_routing(BqnfState {
            has_defect: true,
            is_exact_boundary: false,
            coboundary_closed: false
        }),
        BqnfTerminalRoute::Refuse
    );

    // Scalar max obstruction: [10, 9] vs [10, 2].
    assert_eq!(max_list(&[10, 9]), max_list(&[10, 2]));
    assert_ne!(max_list(&erase_max(&[10, 9])), max_list(&erase_max(&[10, 2])));
    assert_ne!(extremum_2_cochain(&[10, 9]), extremum_2_cochain(&[10, 2]));
    assert_eq!(delete_max_cochain(extremum_2_cochain(&[10, 9])), 9);

    // Two-deletion obstruction: [10, 9, 8] vs [10, 9, 2].
    assert_eq!(extremum_2_cochain(&[10, 9, 8]), extremum_2_cochain(&[10, 9, 2]));
    assert_ne!(two_deletion_demand(&[10, 9, 8]), two_deletion_demand(&[10, 9, 2]));

    assert_eq!(
        non_invertible_aggregate_repair_routing(NonInvertibleDeletionEvent {
            deleted_is_extremum: false,
            cochain: None
        }),
        BqnfTerminalRoute::Repair
    );
    assert_eq!(
        non_invertible_aggregate_repair_routing(NonInvertibleDeletionEvent {
            deleted_is_extremum: true,
            cochain: Some(PriorityQueueCochain {
                has_elements: true,
                top_is_extremum: true
            })
        }),
        BqnfTerminalRoute::Repair
    );
    assert_eq!(
        non_invertible_aggregate_repair_routing(NonInvertibleDeletionEvent {
            deleted_is_extremum: true,
            cochain: Some(PriorityQueueCochain {
                has_elements: false,
                top_is_extremum: true
            })
        }),
        BqnfTerminalRoute::Recompute
    );
    assert_eq!(
        non_invertible_aggregate_repair_routing(NonInvertibleDeletionEvent {
            deleted_is_extremum: true,
            cochain: None
        }),
        BqnfTerminalRoute::Recompute
    );

    // Quantile tolerance boundaries.
    assert_eq!(
        quantile_sketch_repair_routing(QuantileDeletionEvent {
            sketch: Some(QuantileSketchCochain {
                count: 5,
                error_bound_scaled: 100,
                tolerance_scaled: 100
            })
        }),
        BqnfTerminalRoute::Repair
    );
    assert_eq!(
        quantile_sketch_repair_routing(QuantileDeletionEvent {
            sketch: Some(QuantileSketchCochain {
                count: 5,
                error_bound_scaled: 101,
                tolerance_scaled: 100
            })
        }),
        BqnfTerminalRoute::Recompute
    );
    assert_eq!(
        quantile_sketch_repair_routing(QuantileDeletionEvent {
            sketch: Some(QuantileSketchCochain {
                count: 0,
                error_bound_scaled: 0,
                tolerance_scaled: 100
            })
        }),
        BqnfTerminalRoute::Recompute
    );
    assert_eq!(
        quantile_sketch_repair_routing(QuantileDeletionEvent { sketch: None }),
        BqnfTerminalRoute::Recompute
    );

    // Sign packet 5-way exhaustive routing.
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: false,
            disjoint_supports: true,
            closure_defect: 1,
            residual_mass: 1,
            has_involution_witness: false
        }),
        SignPacketRoute::ClosureFailure
    );
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: true,
            disjoint_supports: true,
            closure_defect: 1,
            residual_mass: 1,
            has_involution_witness: false
        }),
        SignPacketRoute::SplitBrainRefusal
    );
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: true,
            disjoint_supports: false,
            closure_defect: 1,
            residual_mass: 0,
            has_involution_witness: true
        }),
        SignPacketRoute::OpenSignObstruction
    );
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: true,
            disjoint_supports: false,
            closure_defect: 0,
            residual_mass: 0,
            has_involution_witness: false
        }),
        SignPacketRoute::ExactRepair
    );
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: true,
            disjoint_supports: false,
            closure_defect: 0,
            residual_mass: 3,
            has_involution_witness: true
        }),
        SignPacketRoute::ExactRepair
    );
    assert_eq!(
        route_sign_packet(SignPacketMetrics {
            is_valid_complex: true,
            disjoint_supports: false,
            closure_defect: 0,
            residual_mass: 3,
            has_involution_witness: false
        }),
        SignPacketRoute::ClosedResidual
    );
}

