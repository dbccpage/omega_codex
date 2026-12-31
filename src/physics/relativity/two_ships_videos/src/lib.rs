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
///
/// Fields are private: every value is built through [`Q::new`], which normalizes.
/// Arithmetic is checked: an `i128` overflow in an intermediate product or sum is
/// returned as [`ModelError::Overflow`], never a panic or a wrap. Supported range:
/// every cross product `n1 * d2`, `n2 * d1`, `d1 * d2` and their sum must fit in
/// `i128` after reducing by the denominators' gcd. Out of range is a refusal, not
/// an approximation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Q {
    n: i128,
    d: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    // unsigned magnitudes avoid the |i128::MIN| overflow
    let (mut x, mut y) = (a.unsigned_abs(), b.unsigned_abs());
    while y != 0 {
        let t = x % y;
        x = y;
        y = t;
    }
    // only gcd(MIN, MIN) or gcd(MIN, 0) reach 2^127; clamp, then n / g stays exact
    // for every other input, and Q::new refuses the clamp case through checked_neg
    i128::try_from(x).unwrap_or(i128::MAX)
}

impl Q {
    /// Builds `n / d` in lowest terms with `d > 0`. Refuses `d = 0` and overflow.
    pub fn new(n: i128, d: i128) -> Result<Q, ModelError> {
        if d == 0 {
            return Err(ModelError::ZeroDenominator);
        }
        let g = gcd(n, d).max(1);
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = n.checked_neg().ok_or(ModelError::Overflow)?;
            d = d.checked_neg().ok_or(ModelError::Overflow)?;
        }
        Ok(Q { n, d })
    }
    pub fn int(n: i128) -> Q {
        Q { n, d: 1 }
    }
    pub fn zero() -> Q {
        Q::int(0)
    }
    pub fn numer(self) -> i128 {
        self.n
    }
    pub fn denom(self) -> i128 {
        self.d
    }
    pub fn add(self, o: Q) -> Result<Q, ModelError> {
        let g = gcd(self.d, o.d);
        let (da, db) = (self.d / g, o.d / g);
        let x = self.n.checked_mul(db).ok_or(ModelError::Overflow)?;
        let y = o.n.checked_mul(da).ok_or(ModelError::Overflow)?;
        let num = x.checked_add(y).ok_or(ModelError::Overflow)?;
        let den = self.d.checked_mul(db).ok_or(ModelError::Overflow)?;
        Q::new(num, den)
    }
    pub fn neg(self) -> Result<Q, ModelError> {
        Ok(Q { n: self.n.checked_neg().ok_or(ModelError::Overflow)?, d: self.d })
    }
    pub fn sub(self, o: Q) -> Result<Q, ModelError> {
        self.add(o.neg()?)
    }
    pub fn mul(self, o: Q) -> Result<Q, ModelError> {
        let g1 = gcd(self.n, o.d).max(1);
        let g2 = gcd(o.n, self.d).max(1);
        let n = (self.n / g1).checked_mul(o.n / g2).ok_or(ModelError::Overflow)?;
        let d = (self.d / g2).checked_mul(o.d / g1).ok_or(ModelError::Overflow)?;
        Q::new(n, d)
    }
    pub fn recip(self) -> Result<Q, ModelError> {
        Q::new(self.d, self.n)
    }
    pub fn div(self, o: Q) -> Result<Q, ModelError> {
        self.mul(o.recip()?)
    }
    pub fn is_positive(self) -> bool {
        self.n > 0
    }
    /// Largest integer not above `self`.
    pub fn floor(self) -> i128 {
        self.n.div_euclid(self.d)
    }
}

impl PartialOrd for Q {
    fn partial_cmp(&self, o: &Q) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for Q {
    fn cmp(&self, o: &Q) -> Ordering {
        // compare n1/d1 with n2/d2 without overflow: both denominators positive
        match (self.n.checked_mul(o.d), o.n.checked_mul(self.d)) {
            (Some(a), Some(b)) => a.cmp(&b),
            _ => {
                // continued-fraction comparison on floor parts, exact
                let (fa, fb) = (self.floor(), o.floor());
                if fa != fb {
                    return fa.cmp(&fb);
                }
                // fractional parts via rem_euclid: floor*d can overflow at the limits
                let ra = Q { n: self.n.rem_euclid(self.d), d: self.d };
                let rb = Q { n: o.n.rem_euclid(o.d), d: o.d };
                match (ra.n == 0, rb.n == 0) {
                    (true, true) => Ordering::Equal,
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    // a/b < c/d with 0 < both < 1  iff  b/a > d/c
                    (false, false) => Q { n: rb.d, d: rb.n }.cmp(&Q { n: ra.d, d: ra.n }),
                }
            }
        }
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
    Overflow,
    NonPositiveDoppler,
    NonPositiveTicks,
    NoReunion { du: Q, dv: Q },
    LeftOfHome,
    EmptyTrip,
    DuplicateTrialId(u32),
    MissingPartner(u32),
    TrialOutsideTrip(u32),
    TrialCountMismatch,
}

/// One leg of the traveller: Doppler factor `k` against home and own ticks `tau`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leg {
    pub k: Q,
    pub tau: Q,
}

impl Leg {
    pub fn du(&self) -> Result<Q, ModelError> {
        self.k.mul(self.tau)
    }
    pub fn dv(&self) -> Result<Q, ModelError> {
        self.tau.div(self.k)
    }
}

/// A checked round trip: legs start and end on the home ship and stay on the side
/// `x >= 0` (`u >= v`), so every light ray in the model is well placed.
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
            let next = (u.add(leg.du()?)?, v.add(leg.dv()?)?, s.add(leg.tau)?);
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
        let tau = Q::int(k.checked_mul(j).ok_or(ModelError::Overflow)?);
        Trip::new(vec![Leg { k: kq, tau }, Leg { k: kq.recip()?, tau }])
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
    pub fn mismatch(&self) -> Result<Q, ModelError> {
        self.home_ticks().sub(self.trav_ticks())
    }

    /// `u` and `v` of the traveller at own tick `s` (clamped to the trip).
    pub fn uv_at(&self, s: Q) -> Result<(Q, Q), ModelError> {
        for (i, leg) in self.legs.iter().enumerate() {
            let (u0, v0, s0) = self.corners[i];
            if s <= self.corners[i + 1].2 {
                let ds = s.sub(s0)?;
                return Ok((u0.add(leg.k.mul(ds)?)?, v0.add(ds.div(leg.k)?)?));
            }
        }
        let (u, v, _) = *self.corners.last().expect("nonempty");
        Ok((u, v))
    }

    /// Home's film of the traveller: home time at which traveller tick `s` arrives.
    pub fn home_sees_trav_tick(&self, s: Q) -> Result<Q, ModelError> {
        Ok(self.uv_at(s)?.0)
    }

    /// Traveller's film of home: own tick at which home tick `t` arrives
    /// (the `s` with `v(s) = t`).
    pub fn trav_sees_home_tick(&self, t: Q) -> Result<Q, ModelError> {
        for (i, leg) in self.legs.iter().enumerate() {
            let (_, v0, s0) = self.corners[i];
            if t <= self.corners[i + 1].1 {
                return s0.add(t.sub(v0)?.mul(leg.k)?);
            }
        }
        Ok(self.trav_ticks())
    }

    /// Twice the null-coordinate area between the home leg and the trip (shoelace).
    pub fn area2(&self) -> Result<Q, ModelError> {
        let mut acc = Q::zero();
        for w in self.corners.windows(2) {
            acc = acc.add(w[0].0.mul(w[1].1)?.sub(w[1].0.mul(w[0].1)?)?)?;
        }
        // the closing edge (U,U) -> (0,0) adds nothing
        if acc.numer() < 0 {
            acc.neg()
        } else {
            Ok(acc)
        }
    }

    /// Scales every leg's ticks by `l`.
    pub fn scaled(&self, l: i128) -> Result<Trip, ModelError> {
        let legs: Result<Vec<Leg>, ModelError> = self
            .legs
            .iter()
            .map(|g| Ok(Leg { k: g.k, tau: g.tau.mul(Q::int(l))? }))
            .collect();
        Trip::new(legs?)
    }

    /// Frame closure: the composition of the frame changes `k_next / k_prev` from
    /// home's frame, through every leg, and back into home's frame. This is the
    /// flatness test. The product of the leg Doppler factors is not.
    pub fn frame_loop(&self) -> Result<Q, ModelError> {
        let mut prev = Q::int(1);
        let mut acc = Q::int(1);
        for g in &self.legs {
            acc = acc.mul(g.k.div(prev)?)?;
            prev = g.k;
        }
        acc.mul(Q::int(1).div(prev)?)
    }

    /// Product of the leg Doppler factors (shown only to contrast with `frame_loop`).
    pub fn leg_doppler_product(&self) -> Result<Q, ModelError> {
        self.legs.iter().try_fold(Q::int(1), |p, g| p.mul(g.k))
    }
}

/// One film frame: the sender's own integer tick and the receiver's arrival time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub sender_tick: i128,
    pub received_at: Q,
}

/// Home's film of the traveller, one frame per traveller integer tick.
pub fn home_video(trip: &Trip) -> Result<Vec<Frame>, ModelError> {
    (0..=trip.trav_ticks().floor())
        .map(|s| Ok(Frame { sender_tick: s, received_at: trip.home_sees_trav_tick(Q::int(s))? }))
        .collect()
}

/// Traveller's film of home, one frame per home integer tick.
pub fn trav_video(trip: &Trip) -> Result<Vec<Frame>, ModelError> {
    (0..=trip.home_ticks().floor())
        .map(|t| Ok(Frame { sender_tick: t, received_at: trip.trav_sees_home_tick(Q::int(t))? }))
        .collect()
}

/// Doppler rate of each leg as either film shows it: `1/k` frames per receiver tick.
pub fn video_rates(trip: &Trip) -> Result<Vec<Q>, ModelError> {
    trip.legs.iter().map(|g| g.k.recip()).collect()
}

/// Reads the rate switch from a film's frames alone: the arrival time of the frame
/// where the interval between consecutive arrivals changes. Returns `None` when the
/// film has no change of interval or more than one (the frames then do not fix a
/// single switch). The returned time is the switch time itself only under the
/// sampling condition of `sampling_condition`.
pub fn decode_switch(film: &[Frame]) -> Result<Option<Q>, ModelError> {
    let mut gaps = Vec::new();
    for w in film.windows(2) {
        gaps.push(w[1].received_at.sub(w[0].received_at)?);
    }
    let changes: Vec<usize> = (1..gaps.len()).filter(|&i| gaps[i] != gaps[i - 1]).collect();
    match changes.as_slice() {
        [i] => Ok(Some(film[*i].received_at)),
        _ => Ok(None),
    }
}

/// Sampling condition for a two-leg trip: the turn falls on an integer tick of the
/// traveller and on an integer tick of home's emission (`v` at the turn), and each
/// film has at least one full frame interval on each side of the switch. Under it
/// each film contains a frame emitted exactly at the switch. A trip whose two legs
/// share one Doppler factor (the stationary `k = 1` case among them) has no switch
/// to decode and fails the condition.
pub fn sampling_condition(trip: &Trip) -> bool {
    if trip.legs.len() != 2 || trip.legs[0].k == trip.legs[1].k {
        return false;
    }
    let (_, v1, s1) = trip.corners[1];
    let int = |q: Q| q.denom() == 1;
    let trav_ok = int(s1)
        && s1 >= Q::int(1)
        && trip.trav_ticks().sub(s1).map(|r| r >= Q::int(1)).unwrap_or(false);
    let home_ok = int(v1)
        && v1 >= Q::int(1)
        && trip.home_ticks().sub(v1).map(|r| r >= Q::int(1)).unwrap_or(false);
    trav_ok && home_ok && int(trip.trav_ticks()) && int(trip.home_ticks())
}

/// Comparison of comparisons for a two-leg trip, from the trajectory (continuous
/// model): the fraction of its own time at which each ship sees the other's switch.
pub fn switch_fractions(trip: &Trip) -> Result<Option<(Q, Q)>, ModelError> {
    if trip.legs.len() != 2 {
        return Ok(None);
    }
    let (u1, _, s1) = trip.corners[1];
    let trav = s1.div(trip.trav_ticks())?;
    // home sees the turn when the ray from the corner (constant u) arrives: t = u1
    let home = u1.div(trip.home_ticks())?;
    Ok(Some((trav, home)))
}

/// The same fractions read from the two films with `decode_switch`, divided by the
/// explicit reunion timestamp of each ship's own clock. Refuses (returns `None`)
/// unless `sampling_condition` holds: outside it the decoded frame need not be the
/// switch and the last received frame need not be the reunion.
pub fn switch_fractions_from_films(trip: &Trip) -> Result<Option<(Q, Q)>, ModelError> {
    if !sampling_condition(trip) {
        return Ok(None);
    }
    let tv = trav_video(trip)?;
    let hv = home_video(trip)?;
    match (decode_switch(&tv)?, decode_switch(&hv)?) {
        (Some(st), Some(sh)) => {
            let ft = st.div(trip.trav_ticks())?;
            let fh = sh.div(trip.home_ticks())?;
            Ok(Some((ft, fh)))
        }
        _ => Ok(None),
    }
}

/// Elapsed-tick cochain period on the triangle parting -> turn -> reunion -> parting.
pub fn tick_cochain_period(trip: &Trip) -> Result<Q, ModelError> {
    trip.trav_ticks().sub(trip.home_ticks())
}

/// One joined Bell trial: settings and outcomes `(x, y, a, b)`.
pub type Trial = (bool, bool, bool, bool);

/// One ship's local row: trial ID, own tick, setting, outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LocalRow {
    pub id: u32,
    pub tick: Q,
    pub setting: bool,
    pub outcome: bool,
}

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
            s = if x == 1 && y == 1 { s.sub(e)? } else { s.add(e)? };
        }
    }
    Ok(s)
}

/// The isotropic `eta = 3/5` sample of EXP-12: per setting pair ten trials
/// `(4,1,1,4)`. The outcomes are supplied statistics, not generated here.
pub fn eta_sample() -> Vec<Trial> {
    let mut r = Vec::new();
    for x in [false, true] {
        for y in [false, true] {
            let agree = !(x && y);
            let same: [Trial; 2] = [(x, y, false, false), (x, y, true, true)];
            let diff: [Trial; 2] = [(x, y, false, true), (x, y, true, false)];
            let (good, bad) = if agree { (same, diff) } else { (diff, same) };
            for _ in 0..4 {
                r.extend_from_slice(&good);
            }
            r.extend_from_slice(&bad);
        }
    }
    r
}

/// Schedules the supplied joined trials on a trip. A source on the home ship
/// prepares pair `i` at home tick `t_i = i * T_home / n` (inside the trip). Home
/// measures its half at once; the partner half travels on the light ray that keeps
/// `v` and the traveller measures it on arrival, at `trav_sees_home_tick(t_i)`.
/// Each carrier brings its trial ID. Returns the two local logs.
pub fn schedule(trip: &Trip, trials: &[Trial]) -> Result<(Vec<LocalRow>, Vec<LocalRow>), ModelError> {
    let n = trials.len() as i128;
    if n == 0 {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut home = Vec::new();
    let mut trav = Vec::new();
    for (i, &(x, y, a, b)) in trials.iter().enumerate() {
        let id = u32::try_from(i).map_err(|_| ModelError::Overflow)?;
        let t = trip.home_ticks().mul(Q::new(i as i128, n)?)?;
        let s = trip.trav_sees_home_tick(t)?;
        if t >= trip.home_ticks() || s >= trip.trav_ticks() {
            return Err(ModelError::TrialOutsideTrip(id));
        }
        home.push(LocalRow { id, tick: t, setting: x, outcome: a });
        trav.push(LocalRow { id, tick: s, setting: y, outcome: b });
    }
    Ok((home, trav))
}

/// Joins the two local logs by trial ID (order and timestamps are ignored).
/// Refuses duplicate IDs and unmatched rows.
pub fn join(home: &[LocalRow], trav: &[LocalRow]) -> Result<Vec<Trial>, ModelError> {
    if home.len() != trav.len() {
        return Err(ModelError::TrialCountMismatch);
    }
    let mut by_id = std::collections::BTreeMap::new();
    for r in trav {
        if by_id.insert(r.id, *r).is_some() {
            return Err(ModelError::DuplicateTrialId(r.id));
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut out = Vec::new();
    for r in home {
        if !seen.insert(r.id) {
            return Err(ModelError::DuplicateTrialId(r.id));
        }
        let p = by_id.get(&r.id).ok_or(ModelError::MissingPartner(r.id))?;
        out.push((r.setting, p.setting, r.outcome, p.outcome));
    }
    Ok(out)
}

/// Rational quantum realization of the `eta = 3/5` table: state
/// `7/8 |Phi+><Phi+| + 1/8 |Phi-><Phi-|`, Alice `Z` or `X`, Bob `(3Z +- 4X)/5`.
/// Returns `p(a, b | x, y)` exactly. Outcome `false` is eigenvalue `+1`.
pub fn quantum_eta_probability(x: bool, y: bool, a: bool, b: bool) -> Result<Q, ModelError> {
    // 16 rho
    let rho: [[i128; 4]; 4] = [[8, 0, 0, 6], [0, 0, 0, 0], [0, 0, 0, 0], [6, 0, 0, 8]];
    // 2 P (Alice) and 10 Q (Bob)
    let alice: [[i128; 2]; 2] = match (x, a) {
        (false, false) => [[2, 0], [0, 0]],
        (false, true) => [[0, 0], [0, 2]],
        (true, false) => [[1, 1], [1, 1]],
        (true, true) => [[1, -1], [-1, 1]],
    };
    let bob: [[i128; 2]; 2] = match (y, b) {
        (false, false) => [[8, 4], [4, 2]],
        (false, true) => [[2, -4], [-4, 8]],
        (true, false) => [[8, -4], [-4, 2]],
        (true, true) => [[2, 4], [4, 8]],
    };
    let mut tr: i128 = 0;
    for i in 0..4 {
        for j in 0..4 {
            let op = alice[j / 2][i / 2] * bob[j % 2][i % 2];
            tr += rho[i][j] * op;
        }
    }
    Q::new(tr, 320)
}
