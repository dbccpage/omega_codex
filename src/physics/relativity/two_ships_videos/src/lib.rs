//! Two ships, two videos, and the comparison of the comparisons.
//!
//! Exact model of the twin-ship story in null coordinates `u = t + x`,
//! `v = t - x`. Home ship `A` sits at `u = v`. Ship `B` flies a list of legs, each
//! a Doppler factor `k` (positive rational) and an own-tick count `tau`, moving
//! `(du, dv) = (k tau, tau / k)`. Light from `B` to `A` keeps `u`; light from `A`
//! to `B` keeps `v`. A video is the list of the other ship's events with the own
//! time at which each arrives.
//!
//! Every quantity is an exact `i128` rational. There are no floats.
//! Lean owner: `fm/lean/Aleph/TwoShipsVideos.lean`.
//! AuthorityEffect: None.

use std::cmp::Ordering;
use std::fmt;

/// Exact rational with positive denominator in lowest terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    pub n: i128,
    pub d: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    /// Builds `n / d`. Refuses a zero denominator.
    pub fn new(n: i128, d: i128) -> Result<Q, ModelError> {
        if d == 0 {
            return Err(ModelError::ZeroDenominator);
        }
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Ok(Q { n: s * n / g, d: s * d / g })
    }
    pub fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    pub fn zero() -> Q {
        Q::int(0)
    }
    fn mk(n: i128, d: i128) -> Q {
        Q::new(n, d).expect("nonzero denominator by construction")
    }
    pub fn add(self, o: Q) -> Q {
        Q::mk(self.n * o.d + o.n * self.d, self.d * o.d)
    }
    pub fn sub(self, o: Q) -> Q {
        Q::mk(self.n * o.d - o.n * self.d, self.d * o.d)
    }
    pub fn mul(self, o: Q) -> Q {
        Q::mk(self.n * o.n, self.d * o.d)
    }
    pub fn div(self, o: Q) -> Result<Q, ModelError> {
        if o.n == 0 {
            return Err(ModelError::ZeroDenominator);
        }
        Q::new(self.n * o.d, self.d * o.n)
    }
    pub fn is_positive(self) -> bool {
        self.n > 0
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        (self.n * o.d).cmp(&(o.n * self.d))
    }
}
impl fmt::Display for Q {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}

/// Typed refusals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModelError {
    ZeroDenominator,
    NonPositiveDoppler,
    NonPositiveTicks,
    NoReunion { du: Q, dv: Q },
    LeftOfHome,
    EmptyTrip,
}

/// One leg of the traveller: Doppler factor `k` and own ticks `tau`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leg {
    pub k: Q,
    pub tau: Q,
}

impl Leg {
    pub fn du(&self) -> Q {
        self.k.mul(self.tau)
    }
    pub fn dv(&self) -> Q {
        self.tau.div(self.k).expect("k checked positive")
    }
}

/// A checked round trip: legs start and end on the home ship and stay on the
/// side `x >= 0` (`u >= v`), so every light ray in the model is well placed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trip {
    legs: Vec<Leg>,
    /// Corner events `(u, v, own tick)` including the start and the reunion.
    corners: Vec<(Q, Q, Q)>,
}

impl Trip {
    pub fn new(legs: Vec<Leg>) -> Result<Trip, ModelError> {
        if legs.is_empty() {
            return Err(ModelError::EmptyTrip);
        }
        let mut corners = vec![(Q::zero(), Q::zero(), Q::zero())];
        for leg in &legs {
            if !leg.k.is_positive() {
                return Err(ModelError::NonPositiveDoppler);
            }
            if !leg.tau.is_positive() {
                return Err(ModelError::NonPositiveTicks);
            }
            let (u, v, s) = *corners.last().expect("nonempty");
            let next = (u.add(leg.du()), v.add(leg.dv()), s.add(leg.tau));
            if next.0 < next.1 {
                return Err(ModelError::LeftOfHome);
            }
            corners.push(next);
        }
        let (u, v, _) = *corners.last().expect("nonempty");
        if u != v {
            return Err(ModelError::NoReunion { du: u, dv: v });
        }
        Ok(Trip { legs, corners })
    }

    /// The symmetric trip: out at `k` for `k j` ticks, back at `1/k` for `k j`.
    pub fn symmetric(k: i128, j: i128) -> Result<Trip, ModelError> {
        let kq = Q::int(k);
        let tau = Q::int(k * j);
        Trip::new(vec![
            Leg { k: kq, tau },
            Leg { k: Q::int(1).div(kq)?, tau },
        ])
    }

    pub fn legs(&self) -> &[Leg] {
        &self.legs
    }
    pub fn corners(&self) -> &[(Q, Q, Q)] {
        &self.corners
    }
    /// Traveller's own ticks at reunion.
    pub fn trav_ticks(&self) -> Q {
        self.corners.last().expect("nonempty").2
    }
    /// Home ticks at reunion (`u = v = t` on the home ship).
    pub fn home_ticks(&self) -> Q {
        self.corners.last().expect("nonempty").0
    }
    /// Reunion mismatch, home minus traveller.
    pub fn mismatch(&self) -> Q {
        self.home_ticks().sub(self.trav_ticks())
    }

    /// `u` and `v` of the traveller at own tick `s`.
    pub fn uv_at(&self, s: Q) -> (Q, Q) {
        for (i, leg) in self.legs.iter().enumerate() {
            let (u0, v0, s0) = self.corners[i];
            let s1 = self.corners[i + 1].2;
            if s <= s1 {
                let ds = s.sub(s0);
                return (u0.add(leg.k.mul(ds)), v0.add(ds.div(leg.k).expect("k > 0")));
            }
        }
        let (u, v, _) = *self.corners.last().expect("nonempty");
        (u, v)
    }

    /// Home's video of the traveller: home time at which traveller tick `s` arrives.
    pub fn home_sees_trav_tick(&self, s: Q) -> Q {
        self.uv_at(s).0
    }

    /// Traveller's video of home: own tick at which home tick `t` arrives
    /// (the `s` with `v(s) = t`).
    pub fn trav_sees_home_tick(&self, t: Q) -> Q {
        for (i, leg) in self.legs.iter().enumerate() {
            let (_, v0, s0) = self.corners[i];
            let v1 = self.corners[i + 1].1;
            if t <= v1 {
                return s0.add(t.sub(v0).mul(leg.k));
            }
        }
        self.trav_ticks()
    }

    /// Twice the null-coordinate area between the home leg and the trip (shoelace).
    pub fn area2(&self) -> Q {
        let mut acc = Q::zero();
        let pts = &self.corners;
        for w in pts.windows(2) {
            acc = acc.add(w[0].0.mul(w[1].1).sub(w[1].0.mul(w[0].1)));
        }
        // close back along the home diagonal: last corner (U,U) to (0,0) adds 0
        if acc.n < 0 {
            Q::int(0).sub(acc)
        } else {
            acc
        }
    }

    /// Scales every leg's ticks by `l`.
    pub fn scaled(&self, l: i128) -> Result<Trip, ModelError> {
        Trip::new(
            self.legs
                .iter()
                .map(|g| Leg { k: g.k, tau: g.tau.mul(Q::int(l)) })
                .collect(),
        )
    }
}

/// One video frame: the sender's own tick and the receiver's own time of arrival.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub sender_tick: i128,
    pub received_at: Q,
}

/// Home's video of the traveller, one frame per traveller integer tick.
pub fn home_video(trip: &Trip) -> Vec<Frame> {
    let n = trip.trav_ticks();
    let last = n.n / n.d;
    (0..=last)
        .map(|s| Frame { sender_tick: s, received_at: trip.home_sees_trav_tick(Q::int(s)) })
        .collect()
}

/// Traveller's video of home, one frame per home integer tick.
pub fn trav_video(trip: &Trip) -> Vec<Frame> {
    let n = trip.home_ticks();
    let last = n.n / n.d;
    (0..=last)
        .map(|t| Frame { sender_tick: t, received_at: trip.trav_sees_home_tick(Q::int(t)) })
        .collect()
}

/// Doppler rate of each leg as either video shows it: home sees the traveller's
/// ticks at `1/k` per home tick, and the traveller sees home's ticks at `1/k` per
/// own tick. Both videos carry the same list.
pub fn video_rates(trip: &Trip) -> Vec<Q> {
    trip.legs.iter().map(|g| Q::int(1).div(g.k).expect("k > 0")).collect()
}

/// Comparison of comparisons for a two-leg trip: the fraction of its own time at
/// which each ship sees the other's rate switch.
pub fn switch_fractions(trip: &Trip) -> Option<(Q, Q)> {
    if trip.legs.len() != 2 {
        return None;
    }
    let (u1, _, s1) = trip.corners[1];
    let trav = s1.div(trip.trav_ticks()).ok()?;
    // Home sees the turn when the ray from the corner (constant u) arrives: t = u1.
    let home = u1.div(trip.home_ticks()).ok()?;
    Some((trav, home))
}

/// Elapsed-tick cochain on the triangle parting -> turn -> reunion -> parting.
pub fn tick_cochain_period(trip: &Trip) -> Q {
    trip.trav_ticks().sub(trip.home_ticks())
}

/// One Bell trial: settings and outcomes.
pub type Trial = (bool, bool, bool, bool);

/// Count table `N(x,y,a,b)` in a fixed order of the 16 cells.
pub fn table(r: &[Trial]) -> [u64; 16] {
    let mut t = [0u64; 16];
    for &(x, y, a, b) in r {
        let i = (x as usize) << 3 | (y as usize) << 2 | (a as usize) << 1 | (b as usize);
        t[i] += 1;
    }
    t
}

/// Exact CHSH value `S = E00 + E01 + E10 - E11` from a count table.
pub fn chsh(t: &[u64; 16]) -> Result<Q, ModelError> {
    let mut s = Q::zero();
    for x in 0..2usize {
        for y in 0..2usize {
            let c = |a: usize, b: usize| t[x << 3 | y << 2 | a << 1 | b] as i128;
            let tot = c(0, 0) + c(0, 1) + c(1, 0) + c(1, 1);
            let e = Q::new(c(0, 0) + c(1, 1) - c(0, 1) - c(1, 0), tot)?;
            s = if x == 1 && y == 1 { s.sub(e) } else { s.add(e) };
        }
    }
    Ok(s)
}

/// The isotropic `eta = 3/5` sample: per setting pair ten trials `(4,1,1,4)`.
pub fn eta_sample() -> Vec<Trial> {
    let mut r = Vec::new();
    for x in [false, true] {
        for y in [false, true] {
            let agree = !(x && y);
            let good: [Trial; 2] = if agree {
                [(x, y, false, false), (x, y, true, true)]
            } else {
                [(x, y, false, true), (x, y, true, false)]
            };
            let bad: [Trial; 2] = if agree {
                [(x, y, false, true), (x, y, true, false)]
            } else {
                [(x, y, false, false), (x, y, true, true)]
            };
            for _ in 0..4 {
                r.extend_from_slice(&good);
            }
            r.extend_from_slice(&bad);
        }
    }
    r
}

/// A ship's Bell log: each trial tagged with the own tick at which it ran.
pub fn tagged_log(trip_ticks: Q, trials: &[Trial]) -> Vec<(Q, Trial)> {
    let n = trials.len() as i128;
    trials
        .iter()
        .enumerate()
        .map(|(i, &t)| (trip_ticks.mul(Q::mk(i as i128, n)), t))
        .collect()
}
