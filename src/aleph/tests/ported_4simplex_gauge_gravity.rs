//! Ported 4-simplex Regge metric nondegeneracy & non-Abelian `SU(2)` Bianchi tests.
//!
//! `AuthorityEffect: None`.

use aleph::simplicial_gauge_gravity::{
    verify_4simplex_gauge_gravity, Simplex4GaugeBundle, Simplex4Geometry, Su2Element,
};
use aleph::AlephError;

#[test]
fn test_regular_4simplex_volume_reality_passes() {
    let geom = Simplex4Geometry::regular_unit();
    let (det, v4_sq) = geom
        .verify_volume_reality()
        .expect("Regular 4-simplex must have positive volume");

    assert!((det - (-5.0)).abs() < 1e-10);
    assert!((v4_sq - (5.0 / 9216.0)).abs() < 1e-12);
}

#[test]
fn test_euclidean_orthogonal_4simplex_volume_reality_passes() {
    let mut d = [[0.0; 5]; 5];
    for (i, row) in d.iter_mut().enumerate().skip(1) {
        row[0] = 1.0;
        for (j, cell) in row.iter_mut().enumerate().skip(1) {
            if i != j {
                *cell = 2.0;
            }
        }
    }
    for cell in d[0].iter_mut().skip(1) {
        *cell = 1.0;
    }

    let geom = Simplex4Geometry::from_squared_lengths(d);
    let (det, v4_sq) = geom
        .verify_volume_reality()
        .expect("Orthogonal 4-simplex must have positive volume");

    assert!((det - (-16.0)).abs() < 1e-10);
    assert!((v4_sq - (1.0 / 576.0)).abs() < 1e-12);
}

#[test]
fn test_degenerate_flattened_4simplex_fails_closed() {
    let mut d = [[1.0; 5]; 5];
    for (i, row) in d.iter_mut().enumerate() {
        row[i] = 0.0;
    }
    d[0][1] = 0.0;
    d[1][0] = 0.0;

    let geom = Simplex4Geometry::from_squared_lengths(d);
    let err = geom
        .verify_volume_reality()
        .expect_err("Collapsed edge must fail volume reality");
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_SIMPLICIAL_METRIC_DEFECT" && detail.contains("Non-positive 4-volume squared")
    ));
}

#[test]
fn test_pure_gauge_su2_bianchi_identity_closes() {
    let frames = [
        Su2Element::from_axis_angle(0.3, 1.0, 0.0, 0.0),
        Su2Element::from_axis_angle(0.7, 0.0, 1.0, 0.0),
        Su2Element::from_axis_angle(1.2, 0.0, 0.0, 1.0),
        Su2Element::from_axis_angle(0.5, 1.0, 1.0, 0.0),
        Su2Element::from_axis_angle(0.9, 0.0, 1.0, 1.0),
    ];

    let gauge = Simplex4GaugeBundle::pure_gauge(frames);
    let (passed, max_defect) = gauge
        .verify_tetrahedra_bianchi()
        .expect("Pure gauge bundle must pass Bianchi");

    assert_eq!(passed, 5);
    assert!(max_defect < 1e-13);
}

#[test]
fn test_curved_non_abelian_su2_bianchi_identity_closes() {
    let edges = [
        ((0, 1), Su2Element::from_axis_angle(0.4, 1.0, 0.2, 0.1)),
        ((0, 2), Su2Element::from_axis_angle(0.8, 0.1, 1.0, 0.3)),
        ((0, 3), Su2Element::from_axis_angle(1.1, 0.2, 0.1, 1.0)),
        ((0, 4), Su2Element::from_axis_angle(0.6, 0.5, 0.5, 0.5)),
        ((1, 2), Su2Element::from_axis_angle(0.9, 0.7, 0.3, 0.1)),
        ((1, 3), Su2Element::from_axis_angle(0.3, 0.2, 0.8, 0.4)),
        ((1, 4), Su2Element::from_axis_angle(0.7, 0.4, 0.2, 0.8)),
        ((2, 3), Su2Element::from_axis_angle(1.3, 0.1, 0.9, 0.2)),
        ((2, 4), Su2Element::from_axis_angle(0.5, 0.6, 0.4, 0.5)),
        ((3, 4), Su2Element::from_axis_angle(1.0, 0.3, 0.3, 0.8)),
    ];

    let gauge = Simplex4GaugeBundle::from_links(edges.to_vec()).unwrap();

    let r012 = gauge.face_holonomy(0, 1, 2).unwrap();
    assert!(r012.distance_from_identity() > 0.05);

    let (passed, max_defect) = gauge
        .verify_tetrahedra_bianchi()
        .expect("Curved SU(2) connection must satisfy Bianchi identity");

    assert_eq!(passed, 5);
    assert!(max_defect < 1e-13);
}

#[test]
fn test_full_4simplex_gauge_gravity_receipt() {
    let geom = Simplex4Geometry::regular_unit();
    let frames = [
        Su2Element::from_axis_angle(0.2, 1.0, 0.0, 0.0),
        Su2Element::from_axis_angle(0.4, 0.0, 1.0, 0.0),
        Su2Element::from_axis_angle(0.6, 0.0, 0.0, 1.0),
        Su2Element::from_axis_angle(0.8, 0.5, 0.5, 0.0),
        Su2Element::from_axis_angle(1.0, 0.0, 0.5, 0.5),
    ];
    let gauge = Simplex4GaugeBundle::pure_gauge(frames);

    let receipt = verify_4simplex_gauge_gravity(&geom, &gauge)
        .expect("Full 4-simplex gauge gravity verification must PASS");

    assert_eq!(receipt.status, "PASS");
    assert_eq!(receipt.vertices_count, 5);
    assert_eq!(receipt.edges_count, 10);
    assert_eq!(receipt.triangles_count, 10);
    assert_eq!(receipt.tetrahedra_count, 5);
    assert!(receipt.metric_nondegeneracy_certified);
    assert_eq!(receipt.bianchi_identities_passed, 5);
    assert!(receipt.max_bianchi_closure_defect < 1e-13);
    assert!(receipt.gauge_covariance_certified);

    let json = serde_json::to_string_pretty(&receipt).expect("Receipt must serialize to JSON");
    assert!(json.contains("\"status\": \"PASS\""));
    assert!(json.contains("\"bianchi_identities_passed\": 5"));
}
