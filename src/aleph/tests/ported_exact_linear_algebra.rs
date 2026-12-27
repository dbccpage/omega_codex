//! Ported exact linear algebra tests (Pillars 2 & 3, Regge SO(4)/Cayley-Menger,
//! and pure-Rust ExactRational/BigInt/BigRational invariants).
//! Pillar 1 (SNF / 2-torsion) is owned by `src/normal_forms/src/cochain/hodge_zfnf.rs`.
//!
//! `AuthorityEffect: None`.

use aleph::exact_linear_algebra::{
    audit_fibonacci_f_matrix_square, cayley_menger, signed_volume_4, verify_bianchi_closure,
    Bivector4, GaussianRational, Matrix2x2Quadratic, QuadraticExtension, Simplex4DFrame, So4,
};
use aleph::exact_rational::{BigInt, BigRational, CheckedExactField, ExactRational};
use aleph::AlephError;

fn rat(n: i64, d: i64) -> ExactRational {
    ExactRational::try_new(n, d).expect("valid rational")
}

#[test]
fn test_exact_rational_and_bigint_invariants() {
    assert_eq!(rat(0, -7), ExactRational::ZERO);
    assert_eq!(rat(0, -7).den(), 1);
    assert_eq!(rat(6, -15), rat(-2, 5));
    assert_eq!(rat(6, -15).den(), 5);

    assert!(matches!(
        ExactRational::try_new(1, 0),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        ExactRational::ZERO.checked_div(ExactRational::ZERO),
        Err(AlephError::DivisionByZero(_))
    ));
    assert!(matches!(
        ExactRational::from_i64(i64::MAX).checked_add(ExactRational::ONE),
        Err(AlephError::ArithmeticOverflow(_))
    ));
    assert!(matches!(
        <ExactRational as CheckedExactField>::checked_neg(&ExactRational::from_i64(i64::MIN)),
        Err(AlephError::ArithmeticOverflow(_))
    ));

    let a = BigInt::from_i64(1_000_000_000_000);
    let b = BigInt::from_i64(2_000_000_000_000);
    let prod = a.mul_ref(&b);
    assert_eq!(prod.to_string(), "2000000000000000000000000");

    let br = BigRational::try_new(BigInt::from_i64(-6), BigInt::from_i64(-15)).unwrap();
    assert_eq!(br.to_string(), "2/5");
    assert!(matches!(
        BigRational::try_new(BigInt::one(), BigInt::zero()),
        Err(AlephError::DivisionByZero(_))
    ));
}

#[test]
fn test_pillar_2_quadratic_extension_and_f_matrix_involution() {
    let phi = QuadraticExtension::golden_ratio().unwrap();
    let phi_inv = QuadraticExtension::golden_ratio_inv().unwrap();

    let product = phi.mul(&phi_inv).unwrap();
    assert!(product.is_one());

    assert!(audit_fibonacci_f_matrix_square().unwrap());

    let f_matrix = Matrix2x2Quadratic {
        m: [
            [phi_inv, QuadraticExtension::zero()],
            [
                QuadraticExtension::zero(),
                phi_inv
                    .mul(&QuadraticExtension::from_rational(rat(-1, 1)))
                    .unwrap(),
            ],
        ],
    };
    let f_sq = f_matrix.mul(&f_matrix).unwrap();
    assert_eq!(f_sq.m[0][0], phi_inv.mul(&phi_inv).unwrap());
}

#[test]
fn test_pillar_3_gaussian_rational_and_bianchi_closure() {
    let z1 = GaussianRational::new(rat(3, 5), rat(4, 5));
    assert_eq!(z1.norm_sq().unwrap(), rat(1, 1));

    let z1_inv = z1.inv().expect("Non-zero must have inverse");
    assert_eq!(z1_inv, z1.conj().unwrap());
    assert!(z1.mul(&z1_inv).unwrap().is_one());

    let p0 = Simplex4DFrame::identity();
    let r0 = Simplex4DFrame::identity();
    let loop_transports = vec![(p0.clone(), r0.clone()), (p0, r0)];
    assert!(verify_bianchi_closure(&loop_transports).unwrap());
}

#[test]
fn test_regge_so4_and_cayley_menger_volume_reality() {
    let so4_id = So4::identity();
    assert!(so4_id.is_identity());
    assert_eq!(so4_id.frobenius_defect_squared(), BigRational::zero());

    let mut points: [[BigRational; 4]; 5] =
        std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for axis in 0..4 {
        points[axis + 1][axis] = BigRational::one();
    }
    let vol = signed_volume_4(&points).expect("Volume computation");
    assert_eq!(
        vol,
        BigRational::try_new(BigInt::from(1), BigInt::from(24)).unwrap()
    );

    let mut lengths: [[BigRational; 5]; 5] =
        std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for i in 0..=4 {
        for j in 0..=4 {
            let mut sum = BigRational::zero();
            for (pi_coord, pj_coord) in points[i].iter().zip(points[j].iter()) {
                let delta = pi_coord - pj_coord;
                sum += &delta * &delta;
            }
            lengths[i][j] = sum;
        }
    }
    let cm_res = cayley_menger(4, &lengths).expect("Cayley Menger");
    assert_eq!(
        cm_res.volume_squared,
        BigRational::try_new(BigInt::from(1), BigInt::from(576)).unwrap()
    );

    let e0 = [
        BigRational::one(),
        BigRational::zero(),
        BigRational::zero(),
        BigRational::zero(),
    ];
    let e1 = [
        BigRational::zero(),
        BigRational::one(),
        BigRational::zero(),
        BigRational::zero(),
    ];
    let bivector = Bivector4::from_wedge_half(&e0, &e1).unwrap();
    assert!(bivector.is_simple());
}
