use checks_g02::six_j::{area2, isqrt, ladder, orthogonality, six_j, tetrahedral_images, triad};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};

fn r(n: i64, d: i64) -> BigRational {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

#[test]
fn one_casimir_on_every_weight_of_the_ladder() {
    for n in 0..=40 {
        let weights: Vec<i64> = (0..=n).map(|i| -n + 2 * i).collect();
        assert_eq!(weights.len() as i64, n + 1);
        for &k in &weights {
            assert_eq!(ladder(n, k) + k * k + 2 * k, area2(n));
            assert_eq!(ladder(n, k - 2) - ladder(n, k), 4 * k);
            assert!(ladder(n, k) >= 0);
            assert_eq!(ladder(n, k) == 0, k == n);
        }
        assert_eq!(ladder(n, -n - 2), 0);
    }
}

#[test]
fn area_levels_are_increasing_unevenly_spaced_and_never_squares() {
    assert_eq!((0..5).map(area2).collect::<Vec<_>>(), vec![0, 3, 8, 15, 24]);
    for n in 1..=10_000 {
        let a = area2(n);
        let s = isqrt(a);
        assert!(s * s != a && s == n, "n = {n}");
        assert_eq!(area2(n + 1) - a, 2 * n + 3);
    }
}

#[test]
fn six_j_with_a_zero_entry_matches_the_closed_form() {
    // {a b c; 0 c b} = (-1)^(a+b+c) / sqrt((2b+1)(2c+1))
    for a in 0..=6 {
        for b in 0..=6 {
            for c in 0..=6 {
                if !triad(a, b, c) {
                    continue;
                }
                let v = six_j([a, b, c, 0, c, b]).expect("admissible");
                let sign = if ((a + b + c) / 2) % 2 == 0 { 1 } else { -1 };
                assert_eq!(v.signed_square(), r(sign, (b + 1) * (c + 1)), "{a} {b} {c}");
            }
        }
    }
}

#[test]
fn a_known_value() {
    // {1 1 1; 1 1 1} = 1/6
    let v = six_j([2, 2, 2, 2, 2, 2]).unwrap();
    assert_eq!(v.signed_square(), r(1, 36));
    // {1/2 1/2 1; 1/2 1/2 0} = 1/2
    let w = six_j([1, 1, 2, 1, 1, 0]).unwrap();
    assert_eq!(w.signed_square(), r(1, 4));
}

#[test]
fn tetrahedral_symmetry_holds_exactly() {
    let mut checked = 0;
    for code in 0..7i64.pow(6) {
        let mut j = [0i64; 6];
        let mut c = code;
        for slot in j.iter_mut() {
            *slot = c % 7;
            c /= 7;
        }
        let Some(v) = six_j(j) else { continue };
        let images = tetrahedral_images(j);
        assert_eq!(images.len(), 24);
        for im in images {
            assert_eq!(six_j(im).expect("image admissible").signed_square(), v.signed_square(), "{j:?} -> {im:?}");
        }
        checked += 1;
    }
    assert!(checked > 1000, "only {checked} admissible symbols");
}

#[test]
fn orthogonality_holds_exactly() {
    let mut cases = 0;
    for a in 0..=4 {
        for b in 0..=4 {
            for c in 0..=4 {
                for d in 0..=4 {
                    let ps: Vec<i64> = (0..=8).filter(|&p| triad(a, d, p) && triad(c, b, p)).collect();
                    for &p in &ps {
                        for &q in &ps {
                            let s = orthogonality(a, b, c, d, p, q);
                            if p == q {
                                assert!(s.is_one(), "{a} {b} {c} {d} p = {p}: {s}");
                            } else {
                                assert!(s.is_zero(), "{a} {b} {c} {d} p = {p} q = {q}: {s}");
                            }
                            cases += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(cases > 500, "only {cases} cases");
}

#[test]
fn non_admissible_symbols_are_refused() {
    // A triad breaking the triangle inequality, and one with a half-integer sum.
    assert!(six_j([2, 2, 6, 2, 2, 2]).is_none());
    assert!(six_j([1, 2, 2, 2, 2, 2]).is_none());
}
