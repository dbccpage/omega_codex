//! Core functional unit tests for engine_holonomy.
//!
//! AuthorityEffect: None.
//! Governing Rule: RULE[user_global] (Strict Zero-Float Law, genuine test logic).

use num_bigint::BigInt;
use num_rational::BigRational;
use engine_holonomy::prelude::*;
use engine_kernel::resource_limits::OperationLimits;
use std::collections::BTreeMap;

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

fn rot90() -> RationalMatrix {
    RationalMatrix::try_new(2, 2, vec![rat(0, 1), rat(-1, 1), rat(1, 1), rat(0, 1)]).unwrap()
}

#[test]
fn test_four_cycle_rotation_identity() {
    let limits = OperationLimits::holonomy();
    let mut complex = CellComplex::new(limits);
    complex.add_vertex("v0").unwrap();
    complex.add_vertex("v1").unwrap();
    complex.add_vertex("v2").unwrap();
    complex.add_vertex("v3").unwrap();

    complex.add_edge("v0", "v1").unwrap();
    complex.add_edge("v1", "v2").unwrap();
    complex.add_edge("v2", "v3").unwrap();
    complex.add_edge("v3", "v0").unwrap();

    let mut conn = Connection::new(2, limits);
    let r = rot90();
    conn.set_connection("v0", "v1", r.clone()).unwrap();
    conn.set_connection("v1", "v2", r.clone()).unwrap();
    conn.set_connection("v2", "v3", r.clone()).unwrap();
    conn.set_connection("v3", "v0", r.clone()).unwrap();

    let loop_path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v3".to_string(),
        "v0".to_string(),
    ];

    let hol = compute_loop_holonomy(&conn, &loop_path).unwrap();
    let id2 = RationalMatrix::try_identity(2).unwrap();
    assert_eq!(
        hol, id2,
        "4 rotations by 90 degrees must equal identity in GL(2, Q)"
    );
}

#[test]
fn test_wilson_loop_trace_exact() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);
    let r = rot90();
    conn.set_connection("v0", "v1", r.clone()).unwrap();
    conn.set_connection("v1", "v2", r.clone()).unwrap();
    conn.set_connection("v2", "v3", r.clone()).unwrap();
    conn.set_connection("v3", "v0", r.clone()).unwrap();

    let loop_path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v3".to_string(),
        "v0".to_string(),
    ];

    let tr = wilson_loop_trace(&conn, &loop_path).unwrap();
    assert_eq!(tr, rat(2, 1), "Trace of 2x2 identity matrix must equal 2/1");
}

#[test]
fn test_two_vertex_backtrack_roundtrip() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);

    // Arbitrary invertible rational matrix
    let m =
        RationalMatrix::try_new(2, 2, vec![rat(3, 2), rat(1, 2), rat(2, 1), rat(1, 1)]).unwrap();

    conn.set_connection("u", "v", m).unwrap();
    let loop_path = vec!["u".to_string(), "v".to_string(), "u".to_string()];
    let hol = compute_loop_holonomy(&conn, &loop_path).unwrap();
    let id2 = RationalMatrix::try_identity(2).unwrap();

    assert_eq!(
        hol, id2,
        "Backtrack loop u -> v -> u must evaluate to identity via edge inversion"
    );
}

#[test]
fn test_pure_gauge_flatness_on_triangle() {
    let limits = OperationLimits::holonomy();
    let mut complex = CellComplex::new(limits);
    complex.add_vertex("v0").unwrap();
    complex.add_vertex("v1").unwrap();
    complex.add_vertex("v2").unwrap();

    complex.add_edge("v0", "v1").unwrap();
    complex.add_edge("v1", "v2").unwrap();
    complex.add_edge("v2", "v0").unwrap();

    let mut gauge_values = BTreeMap::new();
    gauge_values.insert(
        "v0".to_string(),
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(2, 1), rat(0, 1), rat(1, 1)]).unwrap(),
    );
    gauge_values.insert(
        "v1".to_string(),
        RationalMatrix::try_new(2, 2, vec![rat(2, 1), rat(1, 1), rat(1, 1), rat(1, 1)]).unwrap(),
    );
    gauge_values.insert(
        "v2".to_string(),
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(0, 1), rat(3, 1), rat(1, 1)]).unwrap(),
    );

    let conn = Connection::from_pure_gauge(&complex, &gauge_values, 2, limits).unwrap();
    let loop_path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v0".to_string(),
    ];

    let hol = compute_loop_holonomy(&conn, &loop_path).unwrap();
    let id2 = RationalMatrix::try_identity(2).unwrap();
    assert_eq!(
        hol, id2,
        "Pure-gauge connection must telescope to identity on any closed loop"
    );
}

#[test]
fn test_curvature_commutator_commuting_matrices() {
    let limits = OperationLimits::holonomy();
    let m1 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(1, 1), rat(0, 1), rat(1, 1)]).unwrap();
    let m2 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(2, 1), rat(0, 1), rat(1, 1)]).unwrap();

    let comm = curvature_commutator(&m1, &m2, &limits).unwrap();
    let zero = rat(0, 1);
    for val in comm.as_slice() {
        assert_eq!(
            *val, zero,
            "Commuting upper-triangular matrices must have vanishing Lie bracket"
        );
    }
    assert!(curvature_commutator_vanishes(&m1, &m2, &limits).unwrap());
}

#[test]
fn test_discrete_bianchi_identity_cube() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);

    // Identity transport on all edges of a cube
    let id2 = RationalMatrix::try_identity(2).unwrap();
    for i in 0..8 {
        for j in 0..8 {
            if i != j {
                let _ = conn.set_connection(format!("v{i}"), format!("v{j}"), id2.clone());
            }
        }
    }

    // 6 faces of a cube (standard 2-sphere boundary orientation)
    let faces = vec![
        vec![
            "v0".into(),
            "v1".into(),
            "v2".into(),
            "v3".into(),
            "v0".into(),
        ],
        vec![
            "v4".into(),
            "v5".into(),
            "v6".into(),
            "v7".into(),
            "v4".into(),
        ],
        vec![
            "v0".into(),
            "v1".into(),
            "v5".into(),
            "v4".into(),
            "v0".into(),
        ],
        vec![
            "v2".into(),
            "v3".into(),
            "v7".into(),
            "v6".into(),
            "v2".into(),
        ],
        vec![
            "v1".into(),
            "v2".into(),
            "v6".into(),
            "v5".into(),
            "v1".into(),
        ],
        vec![
            "v3".into(),
            "v0".into(),
            "v4".into(),
            "v7".into(),
            "v3".into(),
        ],
    ];

    assert!(verify_discrete_bianchi_identity(&conn, &faces).unwrap());
}
