//! Ported finite determinant, involution, and matrix-algebra tests.
//!
//! `AuthorityEffect: None`.

use aleph::exact_linear_algebra::GaussianRational;
use aleph::exact_rational::ExactRational;
use aleph::finite_algebra::{
    bareiss_determinant, verify_bqnf_involution_pairing, GaussianMatrix, SignedPathConfiguration,
};
use std::collections::BTreeMap;

fn rat(n: i64, d: i64) -> ExactRational {
    ExactRational::try_new(n, d).expect("valid rational")
}

#[test]
fn test_bareiss_fraction_free_determinant_exact_integers() {
    let m2 = vec![vec![2, 1], vec![3, 4]];
    assert_eq!(bareiss_determinant(&m2).unwrap(), 5);

    let m3 = vec![vec![1, 2, 3], vec![2, 5, 7], vec![3, 7, 12]];
    assert_eq!(bareiss_determinant(&m3).unwrap(), 2);

    let m3_swap = vec![vec![0, 1, 2], vec![1, 0, 3], vec![4, -3, 8]];
    assert_eq!(bareiss_determinant(&m3_swap).unwrap(), -2);

    let m3_sing = vec![vec![1, 2, 3], vec![2, 4, 6], vec![1, 1, 1]];
    assert_eq!(bareiss_determinant(&m3_sing).unwrap(), 0);

    let m4 = vec![
        vec![2, 0, 1, 3],
        vec![0, 1, 4, 1],
        vec![1, 2, 0, 2],
        vec![3, 1, 2, 1],
    ];
    assert_eq!(bareiss_determinant(&m4).unwrap(), 66);
}

#[test]
fn test_bqnf_involution_sign_pairing_cancellation() {
    let configs = vec![
        SignedPathConfiguration {
            config_id: 1,
            action: rat(5, 2),
            fermion_sign: 1,
            mode_postings: vec!["KZ_PLUS".to_string()],
        },
        SignedPathConfiguration {
            config_id: 2,
            action: rat(5, 2),
            fermion_sign: -1,
            mode_postings: vec!["KZ_MINUS".to_string()],
        },
        SignedPathConfiguration {
            config_id: 3,
            action: rat(11, 4),
            fermion_sign: 1,
            mode_postings: vec!["ARC_TOP".to_string()],
        },
        SignedPathConfiguration {
            config_id: 4,
            action: rat(11, 4),
            fermion_sign: -1,
            mode_postings: vec!["ARC_BOTTOM".to_string()],
        },
    ];

    let mut involution = BTreeMap::new();
    involution.insert(1, 2);
    involution.insert(2, 1);
    involution.insert(3, 4);
    involution.insert(4, 3);

    let receipt = verify_bqnf_involution_pairing(&configs, &involution).unwrap();
    assert_eq!(receipt.total_configurations, 4);
    assert_eq!(receipt.paired_count, 4);
    assert_eq!(receipt.net_fermion_sign, 0);
    assert!(receipt.cancellation_certified);
    assert_eq!(receipt.average_sign, ExactRational::ZERO);

    let broken_configs = vec![
        SignedPathConfiguration {
            config_id: 1,
            action: rat(5, 2),
            fermion_sign: 1,
            mode_postings: vec![],
        },
        SignedPathConfiguration {
            config_id: 2,
            action: rat(9, 2),
            fermion_sign: -1,
            mode_postings: vec![],
        },
    ];
    let mut broken_inv = BTreeMap::new();
    broken_inv.insert(1, 2);
    broken_inv.insert(2, 1);
    assert!(verify_bqnf_involution_pairing(&broken_configs, &broken_inv).is_err());
}

#[test]
fn test_discrete_matrix_commutator_and_jacobi_identity() {
    let sx = GaussianMatrix::new(
        2,
        vec![
            vec![GaussianRational::zero(), GaussianRational::one()],
            vec![GaussianRational::one(), GaussianRational::zero()],
        ],
    )
    .unwrap();

    let sy = GaussianMatrix::new(
        2,
        vec![
            vec![
                GaussianRational::zero(),
                GaussianRational::new(rat(0, 1), rat(-1, 1)),
            ],
            vec![
                GaussianRational::new(rat(0, 1), rat(1, 1)),
                GaussianRational::zero(),
            ],
        ],
    )
    .unwrap();

    let sz = GaussianMatrix::new(
        2,
        vec![
            vec![GaussianRational::one(), GaussianRational::zero()],
            vec![
                GaussianRational::zero(),
                GaussianRational::new(rat(-1, 1), rat(0, 1)),
            ],
        ],
    )
    .unwrap();

    let comm_xy = sx.commutator(&sy).unwrap();
    let expected_comm = GaussianMatrix::new(
        2,
        vec![
            vec![
                GaussianRational::new(rat(0, 1), rat(2, 1)),
                GaussianRational::zero(),
            ],
            vec![
                GaussianRational::zero(),
                GaussianRational::new(rat(0, 1), rat(-2, 1)),
            ],
        ],
    )
    .unwrap();
    assert_eq!(comm_xy, expected_comm);

    let jacobi = sx.jacobi_sum(&sy, &sz).unwrap();
    assert!(jacobi.is_zero());
}

#[test]
fn test_trace_so3_and_nonnegative_commutator_norm() {
    let a = GaussianMatrix::new(
        2,
        vec![
            vec![
                GaussianRational::new(rat(3, 2), rat(1, 4)),
                GaussianRational::new(rat(-5, 3), rat(2, 7)),
            ],
            vec![
                GaussianRational::new(rat(7, 5), rat(-3, 2)),
                GaussianRational::new(rat(1, 6), rat(4, 9)),
            ],
        ],
    )
    .unwrap();
    let b = GaussianMatrix::new(
        2,
        vec![
            vec![
                GaussianRational::new(rat(-2, 3), rat(5, 8)),
                GaussianRational::new(rat(4, 1), rat(-1, 3)),
            ],
            vec![
                GaussianRational::new(rat(3, 4), rat(0, 1)),
                GaussianRational::new(rat(2, 5), rat(-7, 4)),
            ],
        ],
    )
    .unwrap();

    let comm_ab = a.commutator(&b).unwrap();
    assert!(!comm_ab.is_zero());
    assert!(comm_ab.trace().unwrap().is_zero());

    let mut c_identity = GaussianMatrix::identity(2);
    for r in 0..2 {
        c_identity.data[r][r] = GaussianRational::one();
    }
    assert_eq!(
        c_identity.trace().unwrap(),
        GaussianRational::new(rat(2, 1), rat(0, 1))
    );
    assert!(!c_identity.trace().unwrap().is_zero());

    let z = GaussianRational::zero();
    let one = GaussianRational::one();
    let neg_one = GaussianRational::new(rat(-1, 1), rat(0, 1));

    let j1 = GaussianMatrix::new(
        3,
        vec![
            vec![z, z, z],
            vec![z, z, neg_one],
            vec![z, one, z],
        ],
    )
    .unwrap();
    let j2 = GaussianMatrix::new(
        3,
        vec![
            vec![z, z, one],
            vec![z, z, z],
            vec![neg_one, z, z],
        ],
    )
    .unwrap();
    let j3 = GaussianMatrix::new(
        3,
        vec![
            vec![z, neg_one, z],
            vec![one, z, z],
            vec![z, z, z],
        ],
    )
    .unwrap();

    let comm_12 = j1.commutator(&j2).unwrap();
    assert_eq!(comm_12, j3);
    assert_eq!(j2.commutator(&j3).unwrap(), j1);
    assert_eq!(j3.commutator(&j1).unwrap(), j2);

    assert!(j1.trace().unwrap().is_zero());
    assert!(j2.trace().unwrap().is_zero());
    assert!(j3.trace().unwrap().is_zero());
    assert!(j1.jacobi_sum(&j2, &j3).unwrap().is_zero());

    let ym_action_fuzzy = GaussianMatrix::quarter_commutator_norm_sum(&[j1, j2, j3]).unwrap();
    assert_eq!(ym_action_fuzzy, rat(3, 2));
    assert!(ym_action_fuzzy > ExactRational::ZERO);

    let id3 = GaussianMatrix::identity(3);
    let ym_action_vacuum =
        GaussianMatrix::quarter_commutator_norm_sum(&[id3.clone(), id3]).unwrap();
    assert_eq!(ym_action_vacuum, ExactRational::ZERO);
}
