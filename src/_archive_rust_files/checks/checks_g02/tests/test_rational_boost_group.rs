//! DER-12600: rational boosts form a group labelled by the Doppler factor `k = a + b`.
//! Exact rationals; the census of normalized pairs is found by integer search, independently
//! of the `from_doppler` formula it is then compared with.

use checks_g02::rational_boost_group::{
    from_doppler, identity, is_positive, normalized_census, q, squared_interval, Coeffs, Q,
};
use num_traits::{One, Zero};
use std::collections::BTreeSet;

fn census() -> Vec<Coeffs> {
    normalized_census(24, 80)
}

#[test]
fn census_is_nontrivial_and_every_member_is_normalized() {
    let c = census();
    // (±1, 0), (±5/4, ±3/4), (±5/3, ±4/3), (±13/12, ±5/12), (±17/8, ±15/8), ...
    assert!(c.len() >= 40, "census size {}", c.len());
    assert!(c.contains(&Coeffs::new(q(5, 4), q(3, 4))));
    assert!(c.contains(&Coeffs::new(q(17, 8), q(15, 8))));
    assert!(c.iter().all(Coeffs::is_normalized));
}

#[test]
fn doppler_label_is_faithful_on_the_census() {
    let c = census();
    let mut labels = BTreeSet::new();
    for p in &c {
        let k = p.doppler();
        assert!(!k.is_zero());
        // a - b = 1/k
        assert_eq!(&p.a - &p.b, k.recip());
        // the pair is recovered from k
        assert_eq!(from_doppler(&k).as_ref(), Some(p));
        assert!(labels.insert(k), "two census pairs share a Doppler factor");
    }
    assert_eq!(labels.len(), c.len());
}

#[test]
fn every_nonzero_rational_doppler_factor_gives_a_normalized_pair() {
    for m in -9i64..=9 {
        for n in 1i64..=9 {
            let k = q(m, n);
            match from_doppler(&k) {
                None => assert!(k.is_zero()),
                Some(p) => {
                    assert!(p.is_normalized(), "k = {k}");
                    assert_eq!(p.doppler(), k);
                    // positive k keeps the time direction, negative k reverses it
                    assert_eq!(is_positive(&p.a), is_positive(&k), "k = {k}");
                }
            }
        }
    }
}

#[test]
fn composition_is_a_commutative_group_law_with_multiplied_doppler_factors() {
    let c = census();
    let e = identity();
    for x in &c {
        assert_eq!(x.compose(&e), *x);
        assert_eq!(x.inverse().compose(x), e);
        assert!(x.inverse().is_normalized());
        for y in &c {
            let xy = x.compose(y);
            assert!(xy.is_normalized());
            assert_eq!(xy, y.compose(x));
            assert_eq!(xy.doppler(), x.doppler() * y.doppler());
            if is_positive(&x.doppler()) && is_positive(&y.doppler()) {
                assert!(is_positive(&xy.a));
            }
        }
    }
    for x in c.iter().take(12) {
        for y in c.iter().take(12) {
            for z in c.iter().take(12) {
                assert_eq!(x.compose(y).compose(z), x.compose(&y.compose(z)));
            }
        }
    }
}

#[test]
fn composed_map_equals_applying_both_and_keeps_the_interval() {
    let c = census();
    let grid: Vec<(Q, Q)> = (-3..=3)
        .flat_map(|t| (-3..=3).map(move |x| (q(t, 2), q(x, 3))))
        .collect();
    for x in c.iter().take(16) {
        for y in c.iter().take(16) {
            let xy = x.compose(y);
            for (t, s) in &grid {
                let (t1, s1) = y.apply(t, s);
                let twice = x.apply(&t1, &s1);
                assert_eq!(twice, xy.apply(t, s));
                assert_eq!(squared_interval(&twice.0, &twice.1), squared_interval(t, s));
            }
        }
    }
}

#[test]
fn velocities_add_relativistically() {
    // v = b / a; composing gives (v1 + v2) / (1 + v1 v2), checked exactly.
    let c = census();
    for x in &c {
        for y in &c {
            let (v1, v2) = (x.velocity().unwrap(), y.velocity().unwrap());
            let v12 = x.compose(y).velocity().unwrap();
            let one = Q::one();
            assert_eq!(v12 * (&one + &v1 * &v2), &v1 + &v2);
        }
    }
    // 3/5 twice is 15/17, and the speed is (k² - 1)/(k² + 1) with k = 4
    let b = Coeffs::new(q(5, 4), q(3, 4));
    assert_eq!(b.doppler(), q(2, 1));
    assert_eq!(b.compose(&b), Coeffs::new(q(17, 8), q(15, 8)));
    assert_eq!(b.compose(&b).velocity(), Some(q(15, 17)));
}

#[test]
fn negative_controls() {
    // Without the normalization the interval is scaled, not kept.
    let bad = Coeffs::new(q(2, 1), q(1, 1));
    assert!(!bad.is_normalized());
    let (t, x) = bad.apply(&q(1, 1), &q(0, 1));
    assert_eq!(squared_interval(&t, &x), q(3, 1));
    // A rotation-like pair a² + b² = 1 is not a boost of t² - x².
    let rot = Coeffs::new(q(3, 5), q(4, 5));
    assert!(!rot.is_normalized());
    // k = 0 labels nothing.
    assert!(from_doppler(&Q::zero()).is_none());
    // The census misses pairs outside its window: 41/40 needs denominator 40 > 24.
    let wide = from_doppler(&q(5, 4)).unwrap();
    assert_eq!(wide, Coeffs::new(q(41, 40), q(9, 40)));
    assert!(!census().contains(&wide));
}
