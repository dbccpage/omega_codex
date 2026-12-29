//! Adversarial stress and challenge tests for engine_holonomy.
//!
//! AuthorityEffect: None.
//! Governing Rule: RULE[user_global] (Non-abelian challenges, degenerate diagrams, error precedence).

use num_bigint::BigInt;
use num_rational::BigRational;
use engine_holonomy::prelude::*;
use engine_kernel::resource_limits::OperationLimits;

fn rat(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

#[test]
fn test_non_abelian_holonomy_path_order_sensitivity() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);

    // Non-commuting shear matrices
    let m1 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(2, 1), rat(0, 1), rat(1, 1)]).unwrap();
    let m2 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(0, 1), rat(3, 1), rat(1, 1)]).unwrap();

    conn.set_connection("v0", "v1", m1.clone()).unwrap();
    conn.set_connection("v1", "v2", m2.clone()).unwrap();

    // Transport v0 -> v1 -> v2: M2 * M1
    let p1 = vec!["v0".into(), "v1".into(), "v2".into()];
    let hol1 = compute_path_holonomy(&conn, &p1).unwrap();

    // M2 * M1 = [[1, 0], [3, 1]] * [[1, 2], [0, 1]] = [[1, 2], [3, 7]]
    let expected = m2.matmul(&m1).unwrap();
    assert_eq!(hol1, expected);

    // Reversed path v2 -> v1 -> v0: M1^(-1) * M2^(-1) = (M2 * M1)^(-1)
    let p_rev = vec!["v2".into(), "v1".into(), "v0".into()];
    let hol_rev = compute_path_holonomy(&conn, &p_rev).unwrap();
    assert_eq!(hol_rev, expected.inverse().unwrap());
}

#[test]
fn test_figure_eight_self_intersecting_loop() {
    let limits = OperationLimits::holonomy();
    let mut conn = Connection::new(2, limits);

    let m1 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(1, 1), rat(0, 1), rat(1, 1)]).unwrap();
    let m2 =
        RationalMatrix::try_new(2, 2, vec![rat(1, 1), rat(0, 1), rat(1, 1), rat(1, 1)]).unwrap();

    conn.set_connection("center", "left", m1.clone()).unwrap();
    conn.set_connection("center", "right", m2.clone()).unwrap();

    // Figure-8: center -> left -> center -> right -> center
    // Holonomy = (U(right, center) * U(center, right)) * (U(left, center) * U(center, left)) = I * I = I
    let fig8 = vec![
        "center".into(),
        "left".into(),
        "center".into(),
        "right".into(),
        "center".into(),
    ];

    let hol = compute_loop_holonomy(&conn, &fig8).unwrap();
    let id2 = RationalMatrix::try_identity(2).unwrap();
    assert_eq!(
        hol, id2,
        "Contractible figure-8 loop must evaluate to identity"
    );
}

#[test]
fn test_strict_error_precedence_hierarchy() {
    // Priority order:
    // AllocationFailure > SingularConnection > OpenLoop > VertexNotFound > EdgeNotFound > DimensionMismatch > PathLengthExceeded

    let err_alloc = HolonomyError::AllocationFailure {
        requested: 100,
        detail: "limit".into(),
    };
    let err_sing = HolonomyError::SingularConnection {
        src: "u".into(),
        tgt: "v".into(),
        detail: "zero det".into(),
    };
    let err_open = HolonomyError::OpenLoop {
        start: "a".into(),
        end: "b".into(),
    };
    let err_vtx = HolonomyError::VertexNotFound { id: "x".into() };
    let err_edge = HolonomyError::EdgeNotFound {
        src: "u".into(),
        tgt: "v".into(),
    };
    let err_dim = HolonomyError::DimensionMismatch {
        expected: 2,
        actual: 3,
    };
    let err_path = HolonomyError::PathLengthExceeded {
        length: 10,
        limit: 5,
    };

    assert!(err_alloc.precedence_rank() < err_sing.precedence_rank());
    assert!(err_sing.precedence_rank() < err_open.precedence_rank());
    assert!(err_open.precedence_rank() < err_vtx.precedence_rank());
    assert!(err_vtx.precedence_rank() < err_edge.precedence_rank());
    assert!(err_edge.precedence_rank() < err_dim.precedence_rank());
    assert!(err_dim.precedence_rank() < err_path.precedence_rank());
}
