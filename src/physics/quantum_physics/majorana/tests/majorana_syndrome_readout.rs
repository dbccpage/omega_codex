//! TFQ-1164: on the 2x2 tetron torus the syndrome readout M(w) = d1 w cannot tell the column
//! logical representative from the row one. Both are cocycles with zero syndrome, they are
//! distinct, and their difference is not a coboundary, so they lie in different classes.
//! Replaces the retired Python check DetectorAdequacyAudit.audit_syndrome_readout.
use engine_majorana::complexes::{surface_grid_2x2_torus, torus_logical_x_example, torus_logical_z_example};
use engine_majorana::gf2_terminalizer::{GF2ScheduleStatus, Gf2CocycleClassifier, GF2Matrix};

fn syndrome(d1: &GF2Matrix, w: &[u8]) -> Vec<u8> {
    (0..d1.rows).map(|i| (0..d1.cols).fold(0u8, |s, j| s ^ (d1.data[i][j] & w[j])) & 1).collect()
}

#[test]
fn syndrome_readout_is_detector_inadequate_on_the_2x2_torus() {
    let c = surface_grid_2x2_torus();
    assert_eq!((c.num_vertices, c.num_edges, c.num_faces), (4, 8, 4));
    assert!(c.verify_boundary());
    let (column, row) = (torus_logical_x_example(), torus_logical_z_example());
    assert_ne!(column, row);
    // Equal readout: both syndromes are the zero vector.
    let zero = vec![0u8; c.num_faces];
    assert_eq!(syndrome(&c.d1, &column), zero);
    assert_eq!(syndrome(&c.d1, &row), zero);
    // Different classes: each representative and their sum are closed but not exact.
    let sum: Vec<u8> = column.iter().zip(&row).map(|(a, b)| a ^ b).collect();
    for w in [&column, &row, &sum] {
        let receipt = Gf2CocycleClassifier::classify(&c.d0, &c.d1, w).unwrap();
        assert_eq!(receipt.status, GF2ScheduleStatus::ClosedResidual, "{w:?}");
        assert_eq!(receipt.authority_effect, "None");
    }
    // A coboundary also reads zero but is exact; a single edge reads nonzero and is open.
    let coboundary: Vec<u8> = (0..c.d0.rows).map(|e| c.d0.data[e][0]).collect();
    assert_eq!(syndrome(&c.d1, &coboundary), zero);
    assert_eq!(Gf2CocycleClassifier::classify(&c.d0, &c.d1, &coboundary).unwrap().status, GF2ScheduleStatus::Exact);
    let mut edge = vec![0u8; c.num_edges];
    edge[0] = 1;
    assert_ne!(syndrome(&c.d1, &edge), zero);
    assert_eq!(Gf2CocycleClassifier::classify(&c.d0, &c.d1, &edge).unwrap().status, GF2ScheduleStatus::OpenObstruction);
    // The class space has dimension 2 (first cohomology of the torus over GF(2)).
    assert_eq!(Gf2CocycleClassifier::classify(&c.d0, &c.d1, &column).unwrap().q1_dimension, 2);
}
