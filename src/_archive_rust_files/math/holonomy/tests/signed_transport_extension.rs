use num_rational::BigRational;
use engine_holonomy::signed_transport::{
    certify_signed_transport, compare_realizing_gauges, SignedCoefficientGraph,
    SignedTransportCertificate, SignedTransportOutcome,
};

fn graph(rows: &[&[&str]]) -> SignedCoefficientGraph {
    SignedCoefficientGraph::from_strings(
        &rows
            .iter()
            .map(|r| r.iter().map(|s| s.to_string()).collect())
            .collect::<Vec<_>>(),
    )
    .unwrap()
}
fn balanced() -> SignedCoefficientGraph {
    graph(&[
        &["-9", "2/3", "-11/13", "0"],
        &["2/3", "17", "5/7", "0"],
        &["-11/13", "5/7", "0", "0"],
        &["0", "0", "0", "101/3"],
    ])
}

#[test]
fn complete_rational_coefficients_forest_and_component_root_freedom() {
    let g = balanced();
    let cert = certify_signed_transport(&g);
    cert.verify(&g).unwrap();
    let SignedTransportOutcome::Gauge(left) = cert.outcome else {
        panic!("balanced fixture");
    };
    assert_eq!(left.roots, vec![0, 0, 0, 3]);
    assert_eq!(left.gauge_parities, vec![false, true, false, false]);
    let mut right = left.clone();
    for v in 0..3 {
        right.gauge_parities[v] ^= true;
    }
    assert_eq!(
        compare_realizing_gauges(&g, &left, &right).unwrap(),
        vec![(0, true), (3, false)]
    );
    let alternate = SignedTransportCertificate {
        original_coefficients: g.canonical_coefficients(),
        outcome: SignedTransportOutcome::Gauge(right),
    };
    alternate.verify(&g).unwrap();
    assert_eq!(g.edge_parity(0, 0), None); // Arbitrary diagonal is retained, never a self-edge.
}

#[test]
fn negative_cycle_is_actual_and_independently_replayed() {
    let g = graph(&[
        &["4", "1/2", "-3"],
        &["1/2", "-2", "-5/4"],
        &["-3", "-5/4", "7"],
    ]);
    let cert = certify_signed_transport(&g);
    cert.verify(&g).unwrap();
    let SignedTransportOutcome::NegativeCycle(walk) = &cert.outcome else {
        panic!("negative fixture");
    };
    assert_eq!(walk.first(), walk.last());
    assert!(g.walk_parity(walk).unwrap());
    let mut forged = cert.clone();
    forged.outcome = SignedTransportOutcome::NegativeCycle(vec![0, 0, 1, 0]);
    assert!(forged.verify(&g).is_err());
    let missing = SignedTransportCertificate {
        original_coefficients: balanced().canonical_coefficients(),
        outcome: SignedTransportOutcome::NegativeCycle(vec![0, 1, 3, 0]),
    };
    assert!(missing.verify(&balanced()).is_err());
}

#[test]
fn every_original_magnitude_diagonal_zero_and_edge_is_bound() {
    let g = balanced();
    let cert = certify_signed_transport(&g);
    let mut changed = g.canonical_coefficients();
    changed[0][0] = "-10".to_string();
    assert!(cert
        .verify(&SignedCoefficientGraph::from_strings(&changed).unwrap())
        .is_err());
    let mut changed = g.canonical_coefficients();
    changed[0][1] = "4/3".to_string();
    changed[1][0] = "4/3".to_string();
    assert!(cert
        .verify(&SignedCoefficientGraph::from_strings(&changed).unwrap())
        .is_err());
    let mut forged = cert.clone();
    let SignedTransportOutcome::Gauge(f) = &mut forged.outcome else {
        unreachable!()
    };
    f.gauge_parities[1] = false;
    assert!(forged.verify(&g).is_err());
    let mut forged = cert;
    let SignedTransportOutcome::Gauge(f) = &mut forged.outcome else {
        unreachable!()
    };
    f.paths[1] = vec![0, 3, 1];
    assert!(forged.verify(&g).is_err());
    let mut forged = certify_signed_transport(&g);
    let SignedTransportOutcome::Gauge(f) = &mut forged.outcome else {
        unreachable!()
    };
    f.paths[1] = vec![0, 4, 1];
    assert!(forged.verify(&g).is_err());
    let mut forged = certify_signed_transport(&g);
    let SignedTransportOutcome::Gauge(f) = &mut forged.outcome else {
        unreachable!()
    };
    f.roots[1] = 1;
    f.paths[1] = vec![1];
    assert!(forged.verify(&g).is_err());
}

#[test]
fn exact_wire_shape_symmetry_and_raw_denominator_refusals() {
    for bad in ["1/0", "1.0", "+1", "01", "2/4", "1/1", "-1/-2"] {
        assert!(
            SignedCoefficientGraph::from_strings(&[vec![bad.to_string()]]).is_err(),
            "{bad}"
        );
    }
    assert!(SignedCoefficientGraph::from_strings(&[
        vec!["0".into(), "1".into()],
        vec!["0".into(), "0".into()]
    ])
    .is_err());
    assert!(SignedCoefficientGraph::from_strings(&[vec!["0".into(), "1".into()]]).is_err());
    assert!(
        SignedCoefficientGraph::try_new(vec![vec![BigRational::new_raw(1.into(), 0.into())]])
            .is_err()
    );
    assert!(
        SignedCoefficientGraph::try_new(vec![vec![BigRational::new_raw(2.into(), 4.into())]])
            .is_err()
    );
    let empty = SignedCoefficientGraph::try_new(vec![]).unwrap();
    certify_signed_transport(&empty).verify(&empty).unwrap();
    let single = graph(&[&["17/3"]]);
    certify_signed_transport(&single).verify(&single).unwrap();
}

#[test]
fn generator_matches_independent_all_gauges_on_27_three_vertex_graphs() {
    let choices = ["-2/3", "0", "5/7"];
    for a in choices {
        for b in choices {
            for c in choices {
                let g = graph(&[&["-8", a, b], &[a, "3", c], &[b, c, "17"]]);
                let cert = certify_signed_transport(&g);
                cert.verify(&g).unwrap();
                let mut exists = false;
                for mask in 0..8 {
                    let bits: Vec<_> = (0..3).map(|i| mask & (1 << i) != 0).collect();
                    if (0..3).all(|i| {
                        (i + 1..3)
                            .all(|j| g.edge_parity(i, j).is_none_or(|p| bits[i] ^ bits[j] == p))
                    }) {
                        exists = true;
                    }
                }
                assert_eq!(
                    matches!(cert.outcome, SignedTransportOutcome::Gauge(_)),
                    exists
                );
            }
        }
    }
}
