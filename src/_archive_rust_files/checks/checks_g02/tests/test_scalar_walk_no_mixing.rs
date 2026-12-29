//! DER-12602: a one-component nearest-neighbour walk on Z/p cannot mix for p >= 5.

use checks_g02::scalar_walk_no_mixing::*;
use num_traits::{One, Zero};

#[test]
fn every_unitary_scalar_walk_is_single_term_for_p_5_and_7() {
    for p in [5usize, 7] {
        let (total, single) = unitary_census(p);
        assert_eq!(census_values().len(), 17);
        // 8 unit phases in the census set, three positions each.
        assert_eq!(total, 24, "p = {p}");
        assert_eq!(single, total, "p = {p}: a mixing unitary walk exists");
    }
}

#[test]
fn p_3_mixes() {
    // (-1/3, 2/3, 2/3): the Grover-type circulant is real orthogonal on Z/3.
    let taps = [G::r(2, 3), G::r(-1, 3), G::r(2, 3)];
    assert!(is_unitary(&circulant(3, &taps, 1)));
    assert_eq!(nonzero_count(&taps), 3);
    let (total, single) = unitary_census(3);
    assert!(total > single, "p = 3 census found no mixing walk");
}

#[test]
fn p_4_mixes() {
    // On Z/4, a S^-1 + c S = S^-1 (a + c S^2) and S^2 has eigenvalues +-1, so
    // a = (1+i)/2, c = (1-i)/2 gives a + c = 1, a - c = i: unitary with two terms.
    let taps = [G::new(q(1, 2), q(1, 2)), G::zero(), G::new(q(1, 2), q(-1, 2))];
    assert!(is_unitary(&circulant(4, &taps, 1)));
    assert!(!is_unitary(&circulant(5, &taps, 1)));
    let (total, single) = unitary_census(4);
    assert!(total > single, "p = 4 census found no mixing walk");
    assert_eq!(single, 24);
}

#[test]
fn single_term_walks_move_a_point_mass_at_one_speed() {
    let p = 7;
    let phase = G::new(q(3, 5), q(4, 5));
    for (k, speed) in [(0usize, 1i64), (1, 0), (2, -1)] {
        let mut taps = [G::zero(), G::zero(), G::zero()];
        taps[k] = phase.clone();
        let m = circulant(p, &taps, 1);
        let mut f = vec![G::zero(); p];
        f[0] = G::one();
        let mut amp = G::one();
        for n in 1..=10i64 {
            f = apply(&m, &f);
            amp = amp.mul(&phase);
            let at = (n * speed).rem_euclid(p as i64) as usize;
            for (x, v) in f.iter().enumerate() {
                if x == at {
                    assert_eq!(v, &amp);
                } else {
                    assert!(v.is_zero());
                }
            }
        }
    }
}

#[test]
fn coined_walk_spreads_and_keeps_mass() {
    // Positive control: with two components and a rational rotation coin, a point mass splits.
    let p = 11;
    let coin = [[G::r(3, 5), G::r(4, 5)], [G::r(-4, 5), G::r(3, 5)]];
    let mut s = vec![(G::zero(), G::zero()); p];
    s[0].0 = G::one();
    let mut max_support = 0;
    for _ in 0..5 {
        s = coined_step(p, &coin, &s);
        let mass = s.iter().fold(Q::zero(), |m, (u, d)| m + u.norm() + d.norm());
        assert!(mass.is_one());
        let support = s.iter().filter(|(u, d)| !u.is_zero() || !d.is_zero()).count();
        max_support = max_support.max(support);
    }
    assert!(max_support >= 3, "coined walk did not spread");
    for (x, (u, d)) in s.iter().enumerate() {
        let dist = x.min(p - x);
        if dist > 5 {
            assert!(u.is_zero() && d.is_zero());
        }
    }
}

#[test]
fn light_cone_of_a_mixing_free_walk_is_radius_n() {
    // Any taps (unitary or not): U^n delta is zero outside |x| <= n on a large cycle.
    let p = 31;
    let taps = [G::r(1, 2), G::new(q(1, 3), q(1, 1)), G::r(-2, 5)];
    let m = circulant(p, &taps, 1);
    let mut f = vec![G::zero(); p];
    f[0] = G::one();
    for n in 1..=8usize {
        f = apply(&m, &f);
        for (x, v) in f.iter().enumerate() {
            if x.min(p - x) > n {
                assert!(v.is_zero());
            }
        }
        assert!(!f[n].is_zero() && !f[p - n].is_zero());
    }
}
