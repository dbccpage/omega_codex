//! Twin-ship videos and the comparison of comparisons, exact.
use two_ships_videos::*;

fn q(n: i128, d: i128) -> Q {
    Q::new(n, d).unwrap()
}

/// Measured rate of a video between two receiver times: sender ticks per receiver tick.
fn measured_rate(video: &[Frame], from: usize, to: usize) -> Q {
    let df = Q::int(video[to].sender_tick - video[from].sender_tick);
    let dt = video[to].received_at.sub(video[from].received_at);
    df.div(dt).unwrap()
}

#[test]
fn symmetric_counts_and_mismatch() {
    for k in 1..=7 {
        for j in 1..=4 {
            let t = Trip::symmetric(k, j).unwrap();
            assert_eq!(t.home_ticks(), Q::int((k * k + 1) * j));
            assert_eq!(t.trav_ticks(), Q::int(2 * k * j));
            assert_eq!(t.mismatch(), Q::int((k - 1) * (k - 1) * j));
        }
    }
}

#[test]
fn hour_and_year() {
    let k = 17532;
    let t = Trip::symmetric(k, 1).unwrap();
    assert_eq!(t.trav_ticks(), Q::int(35064));
    assert_eq!(t.home_ticks(), Q::int(307_371_025));
    assert_eq!(t.mismatch(), Q::int(307_335_961));
    // Traveller films 1 home tick on the way out and k^2 on the way back.
    assert_eq!(t.trav_sees_home_tick(Q::int(1)), Q::int(k));
    // Home sees the traveller's turn at home tick k^2.
    assert_eq!(t.home_sees_trav_tick(Q::int(k)), Q::int(k * k));
    let (ft, fh) = switch_fractions(&t).unwrap();
    assert_eq!(ft, q(1, 2));
    assert_eq!(fh, q(k * k, k * k + 1));
}

#[test]
fn videos_hold_the_other_clock_and_the_same_doppler_pair() {
    let (k, j) = (3, 2);
    let t = Trip::symmetric(k, j).unwrap();
    let hv = home_video(&t);
    let tv = trav_video(&t);
    // every frame arrives by reunion, in order
    assert_eq!(hv.len() as i128 - 1, 2 * k * j);
    assert_eq!(tv.len() as i128 - 1, (k * k + 1) * j);
    assert_eq!(hv.last().unwrap().received_at, t.home_ticks());
    assert_eq!(tv.last().unwrap().received_at, t.trav_ticks());
    assert!(hv.windows(2).all(|w| w[0].received_at < w[1].received_at));
    assert!(tv.windows(2).all(|w| w[0].received_at < w[1].received_at));
    // measured rates: out 1/k, back k, in both videos
    let half = (k * j) as usize;
    assert_eq!(measured_rate(&hv, 0, half), q(1, k));
    assert_eq!(measured_rate(&hv, half, 2 * half), Q::int(k));
    let first = j as usize; // home frames seen on the way out
    assert_eq!(tv[first].received_at, Q::int(k * j));
    assert_eq!(measured_rate(&tv, 0, first), q(1, k));
    assert_eq!(measured_rate(&tv, first, tv.len() - 1), Q::int(k));
    assert_eq!(video_rates(&t), vec![q(1, k), Q::int(k)]);
}

#[test]
fn turner_sees_switch_first_on_asymmetric_trips() {
    // all two-leg trips out at k1 > 1, back at k2 < 1, small rationals, that reunite
    let mut seen = 0;
    for a in 2..=6 {
        for b in 1..a {
            for c in 1..=5 {
                for d in (c + 1)..=6 {
                    let (k1, k2) = (q(a, b), q(c, d));
                    for t2 in 1..=12 {
                        // t1 (k1 - 1/k1) = t2 (1/k2 - k2)
                        let r = Q::int(1)
                            .div(k2)
                            .unwrap()
                            .sub(k2)
                            .div(k1.sub(Q::int(1).div(k1).unwrap()))
                            .unwrap();
                        let t1 = r.mul(Q::int(t2));
                        let trip = match Trip::new(vec![
                            Leg { k: k1, tau: t1 },
                            Leg { k: k2, tau: Q::int(t2) },
                        ]) {
                            Ok(t) => t,
                            Err(_) => continue,
                        };
                        seen += 1;
                        assert!(trip.mismatch().is_positive(), "reverse triangle");
                        assert_eq!(tick_cochain_period(&trip), Q::zero().sub(trip.mismatch()));
                        let (ft, fh) = switch_fractions(&trip).unwrap();
                        // On asymmetric trips the traveller's switch is not at one half,
                        // but it still comes earlier in its record than home's does.
                        assert!(ft < fh, "turner first: {} vs {}", ft, fh);
                    }
                }
            }
        }
    }
    assert!(seen > 100, "{seen}");
}

#[test]
fn no_area_law() {
    // scaling: mismatch linear, area quadratic
    let t = Trip::symmetric(2, 1).unwrap();
    let t2 = t.scaled(2).unwrap();
    assert_eq!((t.mismatch(), t.area2()), (Q::int(1), Q::int(15)));
    assert_eq!((t2.mismatch(), t2.area2()), (Q::int(2), Q::int(60)));
    // equal area, unequal mismatch
    let a = Trip::new(vec![Leg { k: q(4, 3), tau: Q::int(10) }, Leg { k: q(2, 3), tau: Q::int(7) }])
        .unwrap();
    let b = Trip::new(vec![Leg { k: q(3, 2), tau: Q::int(9) }, Leg { k: q(1, 4), tau: Q::int(2) }])
        .unwrap();
    assert_eq!(a.area2(), Q::int(105));
    assert_eq!(b.area2(), Q::int(105));
    assert_eq!(a.mismatch(), Q::int(1));
    assert_eq!(b.mismatch(), Q::int(3));
}

#[test]
fn three_leg_trip_closes_flat_and_keeps_counts() {
    // out at 2 for 4 ticks, coast at 1 for 3, back at 1/2 for 4: reunites
    let t = Trip::new(vec![
        Leg { k: Q::int(2), tau: Q::int(4) },
        Leg { k: Q::int(1), tau: Q::int(3) },
        Leg { k: q(1, 2), tau: Q::int(4) },
    ])
    .unwrap();
    assert_eq!(t.home_ticks(), Q::int(13));
    assert_eq!(t.trav_ticks(), Q::int(11));
    assert_eq!(home_video(&t).last().unwrap().received_at, Q::int(13));
    assert_eq!(trav_video(&t).last().unwrap().received_at, Q::int(11));
    // the product of the Doppler factors along the trip is 1: the frame closes
    let prod = t.legs().iter().fold(Q::int(1), |p, g| p.mul(g.k));
    assert_eq!(prod, Q::int(1));
}

#[test]
fn refusals() {
    assert_eq!(Q::new(1, 0), Err(ModelError::ZeroDenominator));
    assert!(matches!(
        Trip::new(vec![Leg { k: Q::int(2), tau: Q::int(1) }]),
        Err(ModelError::NoReunion { .. })
    ));
    assert_eq!(
        Trip::new(vec![Leg { k: q(1, 2), tau: Q::int(1) }, Leg { k: Q::int(2), tau: Q::int(1) }]),
        Err(ModelError::LeftOfHome)
    );
    assert_eq!(Trip::new(vec![]), Err(ModelError::EmptyTrip));
    assert_eq!(
        Trip::new(vec![Leg { k: Q::int(0), tau: Q::int(1) }]),
        Err(ModelError::NonPositiveDoppler)
    );
}

#[test]
fn bell_tables_survive_and_cannot_see_aging() {
    let trials = eta_sample();
    assert_eq!(trials.len(), 40);
    let s = chsh(&table(&trials)).unwrap();
    assert_eq!(s, q(12, 5));
    assert!(s > Q::int(2));
    // deterministic re-pairings (a video's clock map, another reading order)
    let mut perm: Vec<usize> = (0..trials.len()).collect();
    let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
    for round in 0..50 {
        for i in (1..perm.len()).rev() {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let jx = (seed >> 33) as usize % (i + 1);
            perm.swap(i, jx);
        }
        let shuffled: Vec<Trial> = perm.iter().map(|&i| trials[i]).collect();
        assert_eq!(table(&shuffled), table(&trials), "round {round}");
    }
    // two ships, two aging records, one table
    let t = Trip::symmetric(2, 1).unwrap();
    let home = tagged_log(t.home_ticks(), &trials);
    let trav = tagged_log(t.trav_ticks(), &trials);
    let ht: Vec<Trial> = home.iter().map(|x| x.1).collect();
    let tt: Vec<Trial> = trav.iter().map(|x| x.1).collect();
    assert_eq!(chsh(&table(&ht)).unwrap(), chsh(&table(&tt)).unwrap());
    assert_ne!(home.iter().map(|x| x.0).collect::<Vec<_>>(), trav.iter().map(|x| x.0).collect::<Vec<_>>());
    // and a k = 1 trip (no aging difference) gives the same table too
    let t1 = Trip::symmetric(1, 2).unwrap();
    assert_eq!(t1.mismatch(), Q::zero());
    let still: Vec<Trial> = tagged_log(t1.home_ticks(), &trials).iter().map(|x| x.1).collect();
    assert_eq!(table(&still), table(&ht));
}
