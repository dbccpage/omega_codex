//! Boundary and corner case tests for engine_holonomy.
//!
//! AuthorityEffect: None.
//! Governing Rule: RULE[user_global] (Strict Zero-Float Law, precise error conditions).

use num_bigint::BigInt;
use num_rational::BigRational;
use engine_holonomy::prelude::*;
use engine_kernel::resource_limits::OperationLimits;

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

#[test]
fn test_empty_path_rejection() {
    let limits = OperationLimits::holonomy();
    let conn = Connection::new(2, limits);

    let empty: Vec<String> = vec![];
    let res = compute_path_holonomy(&conn, &empty);
    assert_eq!(res, Err(HolonomyError::EmptyPath));
}

#[test]
fn test_length_one_loop_rejection() {
    let limits = OperationLimits::holonomy();
    let conn = Connection::new(2, limits);

    let single = vec!["v0".to_string()];
    let res = compute_loop_holonomy(&conn, &single);
    assert_eq!(res, Err(HolonomyError::MalformedPath { length: 1 }));
}

#[test]
fn test_open_loop_rejection() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);
    let id2 = RationalMatrix::try_identity(2).unwrap();
    conn.set_connection("v0", "v1", id2.clone()).unwrap();
    conn.set_connection("v1", "v2", id2.clone()).unwrap();

    let open_path = vec!["v0".to_string(), "v1".to_string(), "v2".to_string()];
    let res = compute_loop_holonomy(&conn, &open_path);
    assert_eq!(
        res,
        Err(HolonomyError::OpenLoop {
            start: "v0".to_string(),
            end: "v2".to_string(),
        })
    );
}

#[test]
fn test_missing_edge_rejection() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);
    let id2 = RationalMatrix::try_identity(2).unwrap();
    conn.set_connection("v0", "v1", id2).unwrap();

    // Edge (v1, v2) is not declared
    let path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v0".to_string(),
    ];
    let res = compute_path_holonomy(&conn, &path);
    assert!(matches!(
        res,
        Err(HolonomyError::EdgeNotFound { src, tgt }) if src == "v1" && tgt == "v2"
    ));
}

#[test]
fn test_singular_connection_rejection() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);

    // Singular matrix with det = 0: row1 = [1, 2], row2 = [2, 4]
    let singular =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(2, 1), rat(2, 1), rat(4, 1)]).unwrap();

    let res = conn.set_connection("v0", "v1", singular);
    assert!(matches!(
        res,
        Err(HolonomyError::SingularConnection { src, tgt, .. }) if src == "v0" && tgt == "v1"
    ));
}

#[test]
fn test_dimension_one_scalar_connection_holonomy() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(1, limits);

    // 1x1 matrices: (2/1) * (3/1) * (1/6) = 1/1
    let m1 = RationalMatrix::try_new(1, 1, vec![rat(2, 1)]).unwrap();
    let m2 = RationalMatrix::try_new(1, 1, vec![rat(3, 1)]).unwrap();
    let m3 = RationalMatrix::try_new(1, 1, vec![rat(1, 6)]).unwrap();

    conn.set_connection("v0", "v1", m1).unwrap();
    conn.set_connection("v1", "v2", m2).unwrap();
    conn.set_connection("v2", "v0", m3).unwrap();

    let loop_path = vec![
        "v0".to_string(),
        "v1".to_string(),
        "v2".to_string(),
        "v0".to_string(),
    ];

    let hol = compute_loop_holonomy(&conn, &loop_path).unwrap();
    assert_eq!(hol.get(0, 0).unwrap(), &rat(1, 1));
}

#[test]
fn test_disconnected_components_refusal() {
    let limits = OperationLimits::holonomy();
    let mut complex = CellComplex::new(limits);
    complex.add_vertex("a1").unwrap();
    complex.add_vertex("a2").unwrap();
    complex.add_vertex("b1").unwrap();
    complex.add_vertex("b2").unwrap();

    complex.add_edge("a1", "a2").unwrap();
    complex.add_edge("b1", "b2").unwrap();

    let mut conn = Connection::new(2, limits);
    let id2 = RationalMatrix::try_identity(2).unwrap();
    conn.set_connection("a1", "a2", id2.clone()).unwrap();
    conn.set_connection("b1", "b2", id2.clone()).unwrap();

    // Trying to step from component A to component B
    let path = vec!["a1".to_string(), "b2".to_string()];
    let res = compute_path_holonomy(&conn, &path);
    assert!(matches!(res, Err(HolonomyError::EdgeNotFound { .. })));
}

/// `ExactMatrix::inverse` used to report a singular matrix as a
/// `SingularConnection` on a fictitious edge ("matrix", "inverse"). It now
/// reports `SingularMatrix`; `set_connection` still names the edge.
#[test]
fn test_singular_matrix_is_not_reported_as_a_connection() {
    let singular =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(2, 1), rat(2, 1), rat(4, 1)]).unwrap();
    assert!(matches!(
        singular.inverse(),
        Err(HolonomyError::SingularMatrix { .. })
    ));
    let invertible =
        RationalMatrix::try_new(2, 2, vec![rat(2, 1), rat(1, 1), rat(1, 1), rat(1, 1)]).unwrap();
    let inverse = invertible.inverse().unwrap();
    assert_eq!(
        invertible.matmul(&inverse).unwrap(),
        RationalMatrix::try_identity(2).unwrap()
    );

    let mut conn = Connection::new(2, OperationLimits::holonomy());
    assert!(matches!(
        conn.set_connection("v0", "v1", singular),
        Err(HolonomyError::SingularConnection { src, tgt, .. }) if src == "v0" && tgt == "v1"
    ));
}
