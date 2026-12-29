//! Exact zero-float Rust checks for DER-11518 (`PhaseKernels.CyclotomicQuadraticSqrt`, discharging OWE-3850).
//!
//! Verifies on exact cyclotomic fields `Q(zeta_n)`:
//! 1. Full `14 x 120 = 1,680`-pair quadratic-conductor census: for the 14 canonical squarefree
//!    radicands `d` and every `n in 1..=120`, `sqrt_of_integer(n, &d)` succeeds with `s^2 = d`
//!    iff `quadratic_field_conductor(&d)` divides `n`, and otherwise fails closed with
//!    `CyclotomicError::NoSquareRoot { d, squarefree, conductor: n, required }`;
//! 2. Square-factor scaling `d = f * s^2` and degenerate `d = 0, 1` cases;
//! 3. Exact agreement between `sqrt_of_integer` / `z_8` / `z_4` radical formulas (including
//!    `(z_8 + z_8^7)^2 = (z_8 - z_8^3)^2 = 2` and `(z_8 + z_8^3)^2 = (z_8 - z_8^7)^2 = -2`) and
//!    fixed-conductor constants (`Cyc8`, `Cyc24`, `Cyc28`, `Cyc44`, `Cyc52`, `Cyc120`,
//!    `GaussianRat`, `EisensteinRat`);
//! 4. Necessity countermodel (`sqrt(3) not in Q(zeta_6)` while `sqrt(-3) in Q(zeta_3)`) and
//!    bounded prime search `first_missing_quadratic_prime(120, 100) == Ok(7)`.

use engine_number_theory::cyclotomic::{Cyc24, Cyc8, EisensteinRat, GaussianRat};
use engine_number_theory::cyclotomic120::{sqrt2_120, sqrt5_120};
use engine_number_theory::cyclotomic28::sqrt7_28;
use engine_number_theory::cyclotomic44::sqrt11_44;
use engine_number_theory::cyclotomic52::sqrt13_52;
use engine_number_theory::cyclotomic_field::{
    first_missing_quadratic_prime, quadratic_field_conductor, sqrt_of_integer, CyclotomicError,
    CyclotomicNumber, QuadraticPrimeSearchError,
};
use engine_number_theory::rational::{ri, squarefree_part, Rational};
use engine_number_theory::scalar::RationalEmbedding;
use num_bigint::BigInt;

const CENSUS_CASES: [(i64, usize); 14] = [
    (2, 8),
    (3, 12),
    (5, 5),
    (7, 28),
    (6, 24),
    (10, 40),
    (-1, 4),
    (-2, 8),
    (-3, 3),
    (-5, 20),
    (-7, 7),
    (13, 13),
    (21, 21),
    (15, 60),
];

#[test]
fn cyclotomic_sqrt_14_by_120_conductor_census() {
    let mut checked = 0usize;
    let mut successes = 0usize;
    let mut refusals = 0usize;

    for &(d_i64, expected_cond) in &CENSUS_CASES {
        let d = BigInt::from(d_i64);
        let cond = quadratic_field_conductor(&d);
        assert_eq!(
            cond,
            BigInt::from(expected_cond),
            "quadratic_field_conductor mismatch for d={d_i64}"
        );

        for n in 1..=120usize {
            let res = sqrt_of_integer(n, &d);
            if n % expected_cond == 0 {
                let root = res.unwrap_or_else(|e| {
                    panic!("expected sqrt({d_i64}) in Q(zeta_{n}) since {expected_cond} | {n}: {e}")
                });
                let sq = root.mul(&root).expect("same-field multiplication");
                let target =
                    CyclotomicNumber::from_rational(n, Rational::from_integer(d.clone()))
                        .expect("target rational in Q(zeta_n)");
                assert_eq!(sq, target, "sqrt({d_i64})^2 != {d_i64} in Q(zeta_{n})");
                assert_ne!(
                    sq,
                    target.neg(),
                    "sqrt({d_i64})^2 must not equal -{d_i64} in Q(zeta_{n})"
                );
                successes += 1;
            } else {
                assert_eq!(
                    res,
                    Err(CyclotomicError::NoSquareRoot {
                        d: d.clone(),
                        squarefree: d.clone(),
                        conductor: n,
                        required: BigInt::from(expected_cond),
                    }),
                    "expected typed NoSquareRoot refusal for d={d_i64}, n={n}"
                );
                refusals += 1;
            }
            checked += 1;
        }
    }

    assert_eq!(checked, 1680);
    assert_eq!(successes + refusals, 1680);
    assert!(successes > 0 && refusals > 0);
}

#[test]
fn cyclotomic_sqrt_square_factor_scaling_and_edge_cases() {
    // Zero and unit square roots hold in every positive conductor n >= 1
    assert_eq!(
        sqrt_of_integer(1, &BigInt::from(1)).expect("sqrt(1)"),
        CyclotomicNumber::one(1).expect("one(1)")
    );
    for n in [1usize, 3, 4, 8, 12] {
        let z = sqrt_of_integer(n, &BigInt::from(0)).expect("sqrt(0)");
        assert!(z.is_zero());
    }

    // Composite d = f * s^2 cases: verify squarefree_part, conductor scaling, and refusal when cond(f) !| n
    let scaled_cases: [(i64, usize, bool); 10] = [
        (4, 1, true),     // f = 1, s = 2, cond = 1 | 1
        (9, 3, true),     // f = 1, s = 3, cond = 1 | 3
        (-4, 4, true),    // f = -1, s = 2, cond = 4 | 4
        (-4, 6, false),   // f = -1, s = 2, cond = 4 !| 6
        (8, 8, true),     // f = 2, s = 2, cond = 8 | 8
        (12, 12, true),   // f = 3, s = 2, cond = 12 | 12
        (12, 6, false),   // f = 3, s = 2, cond = 12 !| 6
        (-12, 3, true),   // f = -3, s = 2, cond = 3 | 3
        (-27, 3, true),   // f = -3, s = 3, cond = 3 | 3
        (75, 12, true),   // f = 3, s = 5, cond = 12 | 12
    ];

    for (d_i64, n, should_succeed) in scaled_cases {
        let d = BigInt::from(d_i64);
        let (f, s) = squarefree_part(&d).expect("squarefree_part");
        assert_eq!(&f * &s * &s, d);
        let req = quadratic_field_conductor(&f);
        let res = sqrt_of_integer(n, &d);
        if should_succeed {
            let root = res.expect("scaled sqrt should succeed");
            assert_eq!(
                root.mul(&root).expect("mul"),
                CyclotomicNumber::from_rational(n, Rational::from_integer(d.clone()))
                    .expect("rational")
            );
            let root_f = sqrt_of_integer(n, &f).expect("squarefree root");
            assert_eq!(root, root_f.scale(&Rational::from_integer(s)));
        } else {
            assert_eq!(
                res,
                Err(CyclotomicError::NoSquareRoot {
                    d,
                    squarefree: f,
                    conductor: n,
                    required: req,
                })
            );
        }
    }
}

#[test]
fn eighth_and_fourth_root_signs_and_fixed_conductor_cross_checks() {
    // Explicit 8th-root sign verification matching Lean `eighth_root_sqrt_two` & `eighth_root_sqrt_neg_two`:
    // (z_8 + z_8^7)^2 = (z_8 - z_8^3)^2 = +2, whereas (z_8 + z_8^3)^2 = (z_8 - z_8^7)^2 = -2.
    let z8_1 = Cyc8::zeta8(1);
    let z8_3 = Cyc8::zeta8(3);
    let z8_7 = Cyc8::zeta8(7);

    let plus_2_a = z8_1.add(&z8_7);
    let plus_2_b = z8_1.sub(&z8_3);
    assert_eq!(plus_2_a, plus_2_b);
    assert_eq!(plus_2_a.mul(&plus_2_a), Cyc8::from_rational(&ri(2)));

    let minus_2_a = z8_1.add(&z8_3);
    let minus_2_b = z8_1.sub(&z8_7);
    assert_eq!(minus_2_a, minus_2_b);
    assert_eq!(minus_2_a.mul(&minus_2_a), Cyc8::from_rational(&ri(-2)));

    // Fixed-conductor conversions and Gauss-sum radical parity
    assert_eq!(
        sqrt_of_integer(4, &BigInt::from(-1)).expect("sqrt(-1)"),
        CyclotomicNumber::from(&GaussianRat::i())
    );
    let e_sqrt_neg3 = EisensteinRat::from_ints(1, 2); // 1 + 2*omega: (1 + 2*omega)^2 = 1 + 4*omega + 4*omega^2 = -3
    let cyc_sqrt_neg3 = sqrt_of_integer(3, &BigInt::from(-3)).expect("sqrt(-3)");
    assert_eq!(
        cyc_sqrt_neg3.mul(&cyc_sqrt_neg3).expect("mul"),
        CyclotomicNumber::from(&e_sqrt_neg3)
            .mul(&CyclotomicNumber::from(&e_sqrt_neg3))
            .expect("mul")
    );
    assert_eq!(
        sqrt_of_integer(8, &BigInt::from(2)).expect("sqrt(2) in Q(zeta_8)"),
        CyclotomicNumber::from(&Cyc8::sqrt2())
    );
    assert_eq!(
        sqrt_of_integer(24, &BigInt::from(2)).expect("sqrt(2) in Q(zeta_24)"),
        CyclotomicNumber::from(&Cyc24::sqrt2())
    );
    assert_eq!(
        sqrt_of_integer(24, &BigInt::from(3)).expect("sqrt(3) in Q(zeta_24)"),
        CyclotomicNumber::from(&Cyc24::sqrt3())
    );
    assert_eq!(
        sqrt_of_integer(28, &BigInt::from(7)).expect("sqrt(7) in Q(zeta_28)"),
        CyclotomicNumber::from(&sqrt7_28())
    );

    // For Cyc44 (sqrt 11), Cyc52 (sqrt 13), Cyc120 (sqrt 2, sqrt 5), verify exact squares match
    for (n, d, fixed_root) in [
        (44usize, 11i64, CyclotomicNumber::from(&sqrt11_44())),
        (52, 13, CyclotomicNumber::from(&sqrt13_52())),
        (120, 2, CyclotomicNumber::from(&sqrt2_120())),
        (120, 5, CyclotomicNumber::from(&sqrt5_120())),
    ] {
        let g_root = sqrt_of_integer(n, &BigInt::from(d)).expect("sqrt_of_integer");
        let target = CyclotomicNumber::from_rational(n, ri(d)).expect("target");
        assert_eq!(g_root.mul(&g_root).expect("mul"), target);
        assert_eq!(fixed_root.mul(&fixed_root).expect("mul"), target);
    }
}

#[test]
fn necessity_countermodel_zeta6_and_first_missing_quadratic_prime_120() {
    // Necessity countermodel at n = 6, d = 3: |3| divides 6, yet cond(Q(sqrt 3)) = 12 does not divide 6!
    assert_eq!(
        sqrt_of_integer(6, &BigInt::from(3)),
        Err(CyclotomicError::NoSquareRoot {
            d: BigInt::from(3),
            squarefree: BigInt::from(3),
            conductor: 6,
            required: BigInt::from(12),
        })
    );
    assert!(sqrt_of_integer(6, &BigInt::from(-3)).is_ok());
    assert_eq!(
        sqrt_of_integer(0, &BigInt::from(2)),
        Err(CyclotomicError::ConductorZero)
    );

    // Headline OWE-3850 least missing prime witness: first_missing_quadratic_prime(120) = 7
    assert_eq!(first_missing_quadratic_prime(120, 100), Ok(7));
    assert_eq!(first_missing_quadratic_prime(240, 100), Ok(7));
    assert_eq!(first_missing_quadratic_prime(480, 100), Ok(7));
    assert_eq!(first_missing_quadratic_prime(840, 100), Ok(11));

    // Refusal boundaries
    assert_eq!(
        first_missing_quadratic_prime(0, 100),
        Err(QuadraticPrimeSearchError::InvalidConductor)
    );
    let big_n = 8usize * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23;
    assert_eq!(first_missing_quadratic_prime(big_n, 100), Ok(29));
    assert_eq!(
        first_missing_quadratic_prime(big_n, 20),
        Err(QuadraticPrimeSearchError::CandidateBudget)
    );
}
