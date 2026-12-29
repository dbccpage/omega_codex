use num_rational::BigRational as Rat;
use serde_json::json;
use std::collections::BTreeSet;
use engine_wdp::calibrated_reports::{CalibratedModel, Channel};
use engine_wdp::genesis_future_compression::{
    clipped_report, decode_clipped, generate_bounded_future,
};
use engine_wdp::observation_cost::{
    certificate_json, solve, verify_certificate_json, Instrument, ObservationInstance,
};

fn q(n: i64, d: i64) -> Rat {
    Rat::new(n.into(), d.into())
}

fn names(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}{i}")).collect()
}

pub(super) fn exact_priced_queries_replay_and_reject_a_changed_value() {
    let states = names("state", 4);
    let instruments = [[0, 0, 1, 1], [0, 1, 0, 0], [0, 0, 0, 1]]
        .into_iter()
        .enumerate()
        .map(|(i, row)| Instrument {
            name: format!("test{i}"),
            outcomes: row.map(|x| x.to_string()).to_vec(),
            cost: q(3, 2),
        })
        .collect();
    let instance =
        ObservationInstance::new(states.clone(), vec![String::new(); 4], states, instruments)
            .expect("aligned tables");
    let result = solve(&instance);
    assert_eq!(result.fixed_value, Some(q(9, 2)));
    assert_eq!(result.adaptive_value, Some(q(3, 1)));
    let mut wire = certificate_json(&result);
    assert!(verify_certificate_json(&instance, &wire).accepted);
    wire["adaptive_value"] = json!("5/2");
    assert!(!verify_certificate_json(&instance, &wire).accepted);
}

pub(super) fn overlapping_closed_intervals_keep_the_endpoint_signature() {
    let states = names("state", 4);
    let channel = |name: &str, intervals: [(i64, i64); 4]| Channel {
        name: name.into(),
        raw_unit: "u".into(),
        unit: "u".into(),
        gain: q(1, 1),
        offset: q(0, 1),
        intervals: intervals.map(|(lo, hi)| (q(lo, 1), q(hi, 1))).to_vec(),
        price: q(3, 2),
    };
    let channels = vec![
        channel("root", [(0, 2), (1, 2), (4, 6), (6, 7)]),
        channel("left", [(0, 0), (1, 1), (0, 0), (0, 0)]),
        channel("right", [(0, 0), (0, 0), (0, 0), (1, 1)]),
    ];
    let model = CalibratedModel::new(states.clone(), vec![String::new(); 4], states, channels)
        .expect("valid calibration model");
    let expected = [
        BTreeSet::from([0]),
        BTreeSet::from([0, 1]),
        BTreeSet::from([2]),
        BTreeSet::from([2, 3]),
        BTreeSet::from([3]),
    ];
    assert_eq!(
        model.alphabet(0).into_iter().collect::<BTreeSet<_>>(),
        BTreeSet::from(expected)
    );
    assert_eq!(model.fixed_robust_cost(), Some((q(9, 2), 0b111)));
    assert_eq!(model.adaptive_robust_cost(), Some(q(3, 1)));
}

pub(super) fn source25_partitions_cover_and_clipped_reports_round_trip() {
    let census = generate_bounded_future().expect("bounded source-25 census");
    assert_eq!(
        (
            census.profile.max_terms,
            census.profile.max_count,
            census.profile.horizon
        ),
        (3, 4, 2)
    );
    assert!(!census.states.is_empty());
    let compare_classes = |left: &[usize], right: &[usize]| {
        let mut witnesses = std::collections::BTreeMap::new();
        left.iter()
            .zip(right)
            .all(|(&l, &r)| *witnesses.entry(l).or_insert(r) == r)
    };
    for layers in [
        &census.partitions.terminal_present_only,
        &census.partitions.terminal_status_probes,
    ] {
        assert_eq!(layers.len(), 3);
        for classes in layers {
            assert_eq!(classes.len(), census.states.len());
        }
        for pair in layers.windows(2) {
            assert!(compare_classes(&pair[1], &pair[0]));
        }
    }
    for (plain, probed) in census
        .partitions
        .terminal_present_only
        .iter()
        .zip(&census.partitions.terminal_status_probes)
    {
        assert!(compare_classes(probed, plain));
    }

    let mut actual_recovery = 0;
    for state in &census.states {
        let report = clipped_report(state);
        assert_eq!(decode_clipped(&report).expect("valid report"), state.raw);
        if state
            .raw
            .r
            .iter()
            .chain(&state.raw.s)
            .any(|&count| count > 2)
        {
            actual_recovery += 1;
        }
    }
    assert!(actual_recovery > 0);
}

pub(super) fn repair_quotient_norm_six_does_not_determine_the_cokernel_dimension() {
    use engine_solvers::data_repair_packet::RepairPacket;

    let z = q(0, 1);
    let one = q(1, 1);
    let weights = vec![one.clone(), q(2, 1), q(3, 1)];
    let line = RepairPacket::new(
        vec![vec![one.clone()], vec![-&one], vec![z.clone()]],
        1,
        weights.clone(),
    )
    .unwrap();
    let plane = RepairPacket::new(
        vec![
            vec![one.clone(), z.clone()],
            vec![z.clone(), one],
            vec![z.clone(), z.clone()],
        ],
        2,
        weights,
    )
    .unwrap();
    let defect = [z.clone(), z, q(2, 1)];
    let shift = [q(4, 1), q(-4, 1), q(0, 1)];
    assert_eq!(line.repair_witness(&shift).unwrap(), Some(vec![q(4, 1)]));
    let shifted: Vec<_> = defect.iter().zip(shift).map(|(a, b)| a + b).collect();
    for packet in [&line, &plane] {
        for x in [defect.as_slice(), shifted.as_slice()] {
            assert_eq!(packet.quotient_norm(x).unwrap().value(), &q(6, 1));
        }
    }
    assert_eq!(line.cokernel_dimension().unwrap(), 2);
    assert_eq!(plane.cokernel_dimension().unwrap(), 1);
}

pub(super) fn vector_cycle_and_column_norm_replay_the_named_inputs() {
    use engine_wdp::gauge_classification::{
        single_cycle_quotient_rational, MixedClosureBoundChecker,
    };

    let weights = [q(2, 1), q(3, 1), q(2, 1)];
    let cochain = [
        vec![q(1, 1), q(0, 1)],
        vec![q(0, 1), q(1, 1)],
        vec![q(0, 1), q(0, 1)],
    ];
    assert_eq!(
        single_cycle_quotient_rational(&weights, &cochain, 2),
        Ok(q(4, 1))
    );
    let incidence = [
        vec![q(1, 1), q(-1, 1), q(0, 1)],
        vec![q(0, 1), q(1, 1), q(-1, 1)],
    ];
    assert_eq!(
        MixedClosureBoundChecker::compute_operator_norm(
            &incidence,
            &[q(1, 1), q(1, 1)],
            &[q(1, 1), q(1, 1), q(1, 1)],
        ),
        q(2, 1),
    );
}

pub(super) fn v6_cyclotomic_rows_match_the_domination_census() {
    use engine_number_theory::polynomial::mobius;
    use num_integer::Integer;
    use std::collections::BTreeSet;

    let mut diverse = 0;
    let mut refused = 0;
    for n in 1_usize..=60 {
        // Sum the contributions of the orders d dividing both n and a.
        let row: Vec<i64> = (0..n)
            .map(|a| {
                let common = n.gcd(&a);
                (1..=common)
                    .filter(|d| common % d == 0)
                    .map(|d| d as i64 * i64::from(mobius(n / d)))
                    .sum()
            })
            .collect();
        if n == 3 {
            assert_eq!(row, [2, -1, -1]);
        }
        let magnitudes: BTreeSet<_> = row.iter().map(|w| w.abs()).filter(|&w| w != 0).collect();
        diverse += usize::from(magnitudes.len() >= 2);
        let count = |value: i64| row.iter().filter(|&&w| w == value).count();
        let positive_dominated = magnitudes.iter().all(|&m| count(m) <= count(-m));
        let negative_dominated = magnitudes.iter().all(|&m| count(-m) <= count(m));
        refused += usize::from(!positive_dominated && !negative_dominated);
    }
    assert_eq!((diverse, refused), (54, 29));
}

pub(super) fn open_ising_chain_has_the_factored_characteristic_polynomial() {
    use engine_quantum_physics::lattice_gauge_manybody_benchmark::open_tfim;
    use linear_algebra::exact_field::characteristic_polynomial::characteristic_polynomial;

    for (j, h) in [
        (q(1, 1), q(1, 1)),
        (q(-3, 2), q(1, 3)),
        (q(0, 1), q(2, 1)),
        (q(2, 1), q(0, 1)),
    ] {
        let matrix = open_tfim(2, &j, &h).unwrap();
        let a = j.pow(2);
        let b = &a + q(4, 1) * h.pow(2);
        let expected = vec![&a * &b, q(0, 1), -(&a + &b), q(0, 1), q(1, 1)];
        assert_eq!(characteristic_polynomial(&matrix).unwrap(), expected);
    }
}

pub(super) fn cycle_loads_and_harmonic_selection_use_the_exact_owners() {
    use engine_solvers::solver_lp_phi1_boundary::{Boundary1, BoundaryEdge};
    use engine_wdp::phi1_d_sel::{select_delta_irr, select_delta_irr_l2};

    let triangle = Boundary1 {
        num_vertices: 3,
        edges: (0..3)
            .map(|tail| BoundaryEdge {
                tail,
                head: (tail + 1) % 3,
                weight: 1,
            })
            .collect(),
    };
    let uniform = select_delta_irr(&triangle, &[1, 1, 1]).unwrap();
    assert_eq!(uniform.vertex_load, vec![q(2, 1); 3]);
    assert_eq!(uniform.e7a_lower_bound(&q(3, 1)), Some(q(6, 7)));
    let harmonic = select_delta_irr_l2(&triangle, &[3, 0, 0]).unwrap();
    assert_eq!(harmonic.delta_harmonic, vec![q(1, 1); 3]);
    assert_eq!(harmonic.phi_l1_min, q(3, 1));
    assert_eq!(harmonic.l1_of_harmonic, harmonic.phi_l1_min);
    assert!(harmonic.is_l1_optimal);
    let witness = harmonic.optimality_certificate.unwrap();
    assert_eq!(witness.primal_residual(), harmonic.delta_harmonic);
}
