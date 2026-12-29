//! DER-9163 Guard: preserves live verification of `code/rust/reconstruction_certificate.rs`
//! inside `engine_wdp` after PR #1085 retired `omega_codex_kernels`.
//!
//! Verifies all original baselines/rejections AND explicitly tests acceptance of
//! indefinite nondegenerate symmetric forms (`det(H) < 0`, e.g., Witt/hyperbolic
//! form `[[0, 1], [1, 0]]`, `SL(2, Z)` hyperbolic boost on `[[1, 2], [2, 1]]`,
//! rational `[[1, 5/3], [5/3, 1]]`, and 3D indefinite `[[1, 2, -2], [2, 1, 2], [-2, 2, 1]]`),
//! while confirming that non-Toeplitz `diag(1, -1)` is rejected with `NotIsometric` under
//! companion transport.

#[path = "../../reconstruction_certificate.rs"]
mod reconstruction_certificate;

use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use reconstruction_certificate::{check, Certificate, Matrix, Rejection};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn table(lags: &[Q]) -> Matrix {
    (0..lags.len())
        .map(|i| {
            (0..lags.len())
                .map(|j| lags[i.abs_diff(j)].clone())
                .collect()
        })
        .collect()
}

fn cert(p: &[Q]) -> Certificate {
    Certificate {
        dimension: p.len(),
        coefficients: p.to_vec(),
    }
}

fn determinant(a: &Matrix) -> Q {
    if a.is_empty() {
        return Q::one();
    }
    let mut value = Q::zero();
    for j in 0..a.len() {
        let minor: Matrix = a[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .map(|(_, v)| v.clone())
                    .collect()
            })
            .collect();
        let term = &a[0][j] * determinant(&minor);
        if j % 2 == 0 {
            value += term;
        } else {
            value -= term;
        }
    }
    value
}

#[test]
fn preserves_indefinite_nondegenerate_symmetric_form_acceptance() {
    // 1. Witt / hyperbolic plane H = [[0, 1], [1, 0]], det(H) = -1 < 0 (congruent to diag(1, -1)).
    //    O(1,1) reflection T = [[0, 1], [1, 0]] (det T = -1) preserves H.
    let g_witt = table(&[q(0, 1), q(1, 1), q(0, 1)]);
    let m_witt = check(&g_witt, &cert(&[q(1, 1), q(0, 1)])).expect("Witt indefinite form accepted");
    assert_eq!(determinant(&m_witt.metric), q(-1, 1));
    assert_eq!(m_witt.predicted_next, q(1, 1));

    // 2. Indefinite H = [[1, 2], [2, 1]] (eigenvalues 3, -1; det(H) = -3 < 0) with
    //    SL(2, Z) hyperbolic boost T = [[0, -1], [1, 4]] (tr = 4, det = 1).
    let g_boost = table(&[q(1, 1), q(2, 1), q(7, 1)]);
    let m_boost =
        check(&g_boost, &cert(&[q(-1, 1), q(4, 1)])).expect("SL(2,Z) indefinite orbit accepted");
    assert_eq!(determinant(&m_boost.metric), q(-3, 1));
    assert_eq!(m_boost.predicted_next, q(26, 1));

    // 3. Rational indefinite H = [[1, 5/3], [5/3, 1]] (det(H) = -16/9 < 0) with
    //    rational boost T = [[0, -1], [1, 10/3]].
    let g_rat = table(&[q(1, 1), q(5, 3), q(41, 9)]);
    let m_rat = check(&g_rat, &cert(&[q(-1, 1), q(10, 3)]))
        .expect("rational indefinite orbit accepted");
    assert_eq!(determinant(&m_rat.metric), q(-16, 9));
    assert_eq!(m_rat.predicted_next, q(365, 27));

    // 4. 3D indefinite H = [[1, 2, -2], [2, 1, 2], [-2, 2, 1]] (det(H) = -27 < 0, signature (2,1))
    //    with signed permutation isometry T = [[0, 0, -1], [1, 0, 0], [0, 1, 0]].
    let g_3d = table(&[q(1, 1), q(2, 1), q(-2, 1), q(-1, 1)]);
    let m_3d = check(&g_3d, &cert(&[q(-1, 1), q(0, 1), q(0, 1)]))
        .expect("3D indefinite form accepted");
    assert_eq!(determinant(&m_3d.metric), q(-27, 1));
    assert_eq!(m_3d.predicted_next, q(-2, 1));

    // 5. Companion transport T maps e_0 -> e_1, so non-Toeplitz diag(1, -1) with
    //    <e_0, H e_0> = 1 != -1 = <e_1, H e_1> is rejected as NotIsometric (not a bug).
    let g_diag = vec![
        vec![q(1, 1), q(0, 1), q(0, 1)],
        vec![q(0, 1), q(-1, 1), q(0, 1)],
        vec![q(0, 1), q(0, 1), q(1, 1)],
    ];
    assert_eq!(
        check(&g_diag, &cert(&[q(1, 1), q(0, 1)])).unwrap_err(),
        Rejection::NotIsometric
    );
}

#[test]
fn all_seven_supplied_fixtures_and_recurrence_predictions() {
    let fixtures = vec![
        (
            vec![q(2, 1), q(1, 1), q(-1, 1)],
            vec![q(-1, 1), q(1, 1)],
            q(-2, 1),
        ),
        (
            vec![q(1, 1), q(3, 5), q(-7, 25)],
            vec![q(-1, 1), q(6, 5)],
            q(-117, 125),
        ),
        (
            vec![q(1, 1), q(0, 1), q(0, 1), q(1, 1)],
            vec![q(1, 1), q(0, 1), q(0, 1)],
            q(0, 1),
        ),
        (vec![q(1, 1), q(1, 1)], vec![q(1, 1)], q(1, 1)),
        (
            vec![q(1, 1), q(2, 1), q(1, 1)],
            vec![q(1, 1), q(0, 1)],
            q(2, 1),
        ),
        (
            vec![q(1, 1), q(5, 4), q(17, 8)],
            vec![q(-1, 1), q(5, 2)],
            q(65, 16),
        ),
        (
            vec![q(0, 1), q(1, 1), q(0, 1)],
            vec![q(1, 1), q(0, 1)],
            q(1, 1),
        ),
    ];
    for (lags, p, expected) in &fixtures {
        let result = check(&table(lags), &cert(p)).unwrap();
        assert_eq!(&result.predicted_next, expected);
        let recurrence: Q = (0..p.len())
            .map(|i| &p[i] * &lags[lags.len() - p.len() + i])
            .sum();
        assert_eq!(result.predicted_next, recurrence);
        assert!(!determinant(&result.metric).is_zero());
    }
}

#[test]
fn rejections_cover_shapes_symmetry_singularity_isometry_rationals_and_tampered_receipts() {
    let c = cert(&[q(1, 1)]);
    for g in [vec![], vec![vec![]], vec![vec![q(1, 1)]]] {
        assert_eq!(check(&g, &c).unwrap_err(), Rejection::TooFewReceipts);
    }
    for g in [
        vec![vec![q(1, 1)], vec![q(1, 1), q(1, 1)]],
        vec![vec![q(1, 1); 3]; 2],
    ] {
        assert_eq!(check(&g, &c).unwrap_err(), Rejection::ReceiptShape);
    }

    let g_asym = vec![
        vec![q(1, 1), q(1, 1), q(-1, 1)],
        vec![q(-1, 1), q(1, 1), q(1, 1)],
        vec![q(-1, 1), q(-1, 1), q(1, 1)],
    ];
    assert!(matches!(
        check(&g_asym, &cert(&[q(-1, 1), q(0, 1)])),
        Err(Rejection::NotSymmetric { .. })
    ));

    assert_eq!(
        check(
            &table(&[q(0, 1), q(0, 1), q(0, 1)]),
            &cert(&[q(1, 1), q(0, 1)])
        )
        .unwrap_err(),
        Rejection::SingularMetric
    );

    let g = table(&[q(2, 1), q(1, 1), q(-1, 1)]);
    assert_eq!(
        check(&g, &cert(&[q(1, 1), q(1, 1)])).unwrap_err(),
        Rejection::NotIsometric
    );

    let mut corrupt = g.clone();
    corrupt[0][2] = q(0, 1);
    corrupt[2][0] = q(0, 1);
    assert!(matches!(
        check(&corrupt, &cert(&[q(-1, 1), q(1, 1)])),
        Err(Rejection::ReceiptMismatch { .. })
    ));

    let valid = table(&[q(1, 1), q(1, 1)]);
    for bad in [
        Q::new_raw(1.into(), 0.into()),
        Q::new_raw(2.into(), 2.into()),
        Q::new_raw(0.into(), 2.into()),
        Q::new_raw((-1).into(), (-1).into()),
    ] {
        let mut g_bad = valid.clone();
        g_bad[0][0] = bad.clone();
        assert_eq!(
            check(&g_bad, &cert(&[Q::one()])).unwrap_err(),
            Rejection::InvalidRational
        );
        assert_eq!(
            check(&valid, &cert(&[bad])).unwrap_err(),
            Rejection::InvalidRational
        );
    }

    // Arbitrary precision exceeds i128 without overflow
    let huge = Q::from_integer(BigInt::one() << 300usize);
    let g_huge = table(&[huge.clone(), huge.clone()]);
    let res_huge = check(&g_huge, &cert(&[Q::one()])).unwrap();
    assert_eq!(res_huge.predicted_next, huge);
}
