//! Adversarial boundary and structured-error regression probes for `aleph`.
//!
//! `AuthorityEffect: None`.

use aleph::exact_linear_algebra::GaussianRational;
use aleph::exact_rational::{BigInt, BigRational, CheckedExactField, ExactRational};
use aleph::finite_algebra::{bareiss_determinant, GaussianMatrix};
use aleph::simplicial_gauge_gravity::{Simplex4GaugeBundle, Su2Element};
use aleph::stage024::Stage024Candidate;
use aleph::wire::{self, RequestEnvelope};
use aleph::AlephError;
use serde_json::{json, Value};

#[test]
fn exact_rational_division_by_zero_overflow_and_canonical_zero() {
    // Canonical 0/1 normalization regardless of negative denominator
    assert_eq!(
        ExactRational::try_new(0, i64::MIN).unwrap(),
        ExactRational::ZERO
    );
    assert_eq!(ExactRational::try_new(0, -999).unwrap().den(), 1);

    // Division by zero variants
    assert!(matches!(
        ExactRational::try_new(42, 0),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        ExactRational::ZERO.recip(),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        ExactRational::ONE.checked_div(ExactRational::ZERO),
        Err(AlephError::DivisionByZero(_))
    ));

    // i64 boundary overflow checks
    assert!(matches!(
        ExactRational::try_new(i64::MIN, -1),
        Err(AlephError::ArithmeticOverflow(_))
    ));
    assert!(matches!(
        ExactRational::from_i64(i64::MIN).checked_abs(),
        Err(AlephError::ArithmeticOverflow(_))
    ));
    assert!(matches!(
        ExactRational::from_i64(i64::MAX).checked_mul(ExactRational::from_i64(2)),
        Err(AlephError::ArithmeticOverflow(_))
    ));
    assert!(matches!(
        ExactRational::from_i64(i64::MIN).checked_sub(ExactRational::ONE),
        Err(AlephError::ArithmeticOverflow(_))
    ));

    // BigInt / BigRational boundaries (i128::MIN does not panic; 0-div returns DivisionByZero)
    let bi_min = BigInt::from_i128(i128::MIN);
    assert!(bi_min.is_negative());
    assert!(matches!(
        BigInt::one().div_rem(&BigInt::zero()),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        BigRational::zero().recip(),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        <BigRational as CheckedExactField>::checked_div(&BigRational::one(), &BigRational::zero()),
        Err(AlephError::DivisionByZero(_))
    ));
}

#[test]
fn dimension_mismatch_and_invalid_geometry_return_structured_aleph_errors() {
    // Non-square bareiss_determinant returns DimensionMismatch instead of panicking
    let non_square = vec![vec![1, 2, 3], vec![4, 5, 6]];
    assert!(matches!(
        bareiss_determinant(&non_square),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 3,
            ..
        })
    ));

    // GaussianMatrix ragged / mismatched-dimension operations return DimensionMismatch
    let bad_mat = GaussianMatrix::new(2, vec![vec![GaussianRational::one()]]);
    assert!(matches!(bad_mat, Err(AlephError::DimensionMismatch { .. })));

    let m2 = GaussianMatrix::identity(2);
    let m3 = GaussianMatrix::identity(3);
    assert!(matches!(
        m2.add(&m3),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 3,
            ..
        })
    ));
    assert!(matches!(
        m2.mul(&m3),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 3,
            ..
        })
    ));
    assert!(matches!(
        m2.commutator(&m3),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 3,
            ..
        })
    ));

    // Simplicial gauge gravity zero-norm, NaN, and out-of-range vertex index checks
    assert!(matches!(
        Su2Element::try_new(0.0, 0.0, 0.0, 0.0),
        Err(AlephError::InvalidGeometry(_))
    ));
    assert!(matches!(
        Su2Element::try_new(f64::NAN, 1.0, 0.0, 0.0),
        Err(AlephError::InvalidGeometry(_))
    ));
    assert!(matches!(
        Simplex4GaugeBundle::from_links(vec![((5, 0), Su2Element::IDENTITY)]),
        Err(AlephError::OutOfRange { .. })
    ));
    let bundle = Simplex4GaugeBundle::pure_gauge([Su2Element::IDENTITY; 5]);
    assert!(matches!(
        bundle.face_holonomy(0, 5, 1),
        Err(AlephError::OutOfRange { .. })
    ));

    // Stage 024 malformed boundary packet returns MalformedInput, and wire op returns ok: false
    assert!(matches!(
        Stage024Candidate::parse_boundary_packet("<bad>"),
        Err(AlephError::MalformedInput(_))
    ));
    let resp = wire::handle_request(&RequestEnvelope {
        id: "stage024-bad-1".to_owned(),
        op: "stage024".to_owned(),
        payload: json!({ "packet": "<bad>" }),
    });
    assert!(!resp.ok);
    assert_ne!(resp.result, Value::Null);
    assert!(resp.result["error"].as_str().is_some());
}
