//! DER-12601: scale is not kept. Dilation keeps the future cone (Euclidean and Manhattan),
//! multiplies the interval by L², and the cone readout does not determine the interval.

use checks_g02::cone_dilation::{grid, q, Event, Q};
use num_traits::One;

fn scales() -> Vec<Q> {
    vec![q(1, 3), q(1, 2), q(1, 1), q(3, 2), q(2, 1), q(5, 1)]
}

#[test]
fn owe_6393_fixture() {
    // t = 1, x = (1, 1), L = 2: l1 radius 2, Euclidean radius² 2, interval -1 -> -4.
    let e = Event::new(q(1, 1), vec![q(1, 1), q(1, 1)]);
    assert_eq!(e.l1(), q(2, 1));
    assert_eq!(e.euclid_sq(), q(2, 1));
    assert_eq!(e.interval(), q(-1, 1));
    assert_eq!(e.dilate(&q(2, 1)).interval(), q(-4, 1));
}

#[test]
fn positive_dilation_keeps_both_cones_exactly_and_scales_the_interval() {
    for dims in 1..=2 {
        let g = grid(dims, 3, 2);
        assert!(g.len() >= 49);
        for l in scales() {
            for e in &g {
                let d = e.dilate(&l);
                assert_eq!(d.future_causal(), e.future_causal(), "{e:?} L={l}");
                assert_eq!(d.future_causal_l1(), e.future_causal_l1(), "{e:?} L={l}");
                assert_eq!(d.interval(), &l * &l * e.interval());
            }
        }
    }
}

#[test]
fn only_unit_scale_keeps_the_interval() {
    let g = grid(1, 3, 1);
    for l in scales() {
        let keeps = g.iter().all(|e| e.dilate(&l).interval() == e.interval());
        assert_eq!(keeps, l == Q::one(), "L = {l}");
    }
    // L = -1 keeps the interval but swaps future and past: not a positive dilation.
    let e = Event::new(q(1, 1), vec![q(0, 1)]);
    let m = e.dilate(&q(-1, 1));
    assert_eq!(m.interval(), e.interval());
    assert!(e.future_causal() && !m.future_causal());
}

#[test]
fn the_cone_readout_does_not_determine_the_interval() {
    let a = Event::new(q(1, 1), vec![q(0, 1)]);
    let b = a.dilate(&q(2, 1));
    assert!(a.future_causal() && b.future_causal());
    assert_ne!(a.interval(), b.interval());
}

#[test]
fn a_dilation_kept_cone_does_not_fix_isotropy() {
    // Both cones are dilation invariant (above) yet differ: (1, (3/5, 3/5)) is inside the
    // Euclidean cone (18/25 ≤ 1) and outside the Manhattan cone (6/5 > 1).
    let e = Event::new(q(1, 1), vec![q(3, 5), q(3, 5)]);
    assert!(e.future_causal());
    assert!(!e.future_causal_l1());
    // In one spatial dimension the two cones agree on the whole grid.
    assert!(grid(1, 4, 3).iter().all(|e| e.future_causal() == e.future_causal_l1()));
}
