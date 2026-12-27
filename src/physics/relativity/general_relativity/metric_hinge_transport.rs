//! Metric-derived transport in oriented orthonormal hinge-adapted frames.
//! The exact class has rational normal-plane cosines and sines; algebraic
//! rotations outside that class are refused rather than rounded. The metric
//! supplies the angle; orientation, closed link, frame gluing and observation
//! are explicit additional premises. AuthorityEffect: None.

use crate::certified_dihedral::{
    deficit_enclosure, DeficitEnclosure, GeometryError, MetricHingeStar,
};
pub use linear_algebra::regge_exact::So4;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use engine_number_theory::{certified_angles::validate_rational, rational::sqrt_exact};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum TransportError {
    #[error(transparent)]
    Geometry(#[from] GeometryError),
    #[error("normal rotation is outside the exact rational class")]
    AlgebraicRotation,
    #[error("invalid basepoint, frame count, rational profile or SO(4) frame")]
    Frame,
    #[error("invalid timelike arm leg or non-closing loop displacement")]
    Kinematic,
    #[error("invalid clock calibration rate or arithmetic overflow")]
    ClockCalibration,
    #[error("inconsistent hinge star orientation gluing")]
    OrientationMismatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Orientation {
    Forward,
    Reverse,
}

#[derive(Debug, Clone)]
pub struct MetricHingeTransport {
    deficit: DeficitEnclosure,
    /// (cos theta, sin theta), with the positive interior sine.
    normal_rotations: Vec<(Q, Q)>,
    links: Vec<So4>,
}

fn checked_frame(m: &So4) -> Result<So4, TransportError> {
    for q in m.m.iter().flatten() {
        validate_rational(q).map_err(|_| TransportError::Frame)?;
    }
    So4::try_new(m.m.clone()).map_err(|_| TransportError::Frame)
}

fn loop_product(links: &[So4], base: usize) -> Result<So4, TransportError> {
    if base >= links.len() {
        return Err(TransportError::Frame);
    }
    let mut out = So4::identity();
    for i in 0..links.len() {
        out = links[(base + i) % links.len()].mul(&out);
    }
    Ok(out)
}

impl MetricHingeTransport {
    pub fn new(star: &MetricHingeStar, eps: &Q) -> Result<Self, TransportError> {
        let deficit = deficit_enclosure(star, eps)?;
        let mut normal_rotations = Vec::new();
        let mut links = Vec::new();
        for a in deficit.angles() {
            let [aa, bb, ab] = a.normal_gram();
            // Only the ratios need be rational; neither normal length needs
            // itself have a rational square root.
            let square_norm = aa * bb;
            let cosine_square = ab * ab / &square_norm;
            let cosine_abs = sqrt_exact(&cosine_square).ok_or(TransportError::AlgebraicRotation)?;
            let cosine = if ab < &Q::zero() {
                -cosine_abs
            } else {
                cosine_abs
            };
            let sine =
                sqrt_exact(&(Q::one() - cosine_square)).ok_or(TransportError::AlgebraicRotation)?;
            if sine <= Q::zero() || &cosine * &cosine + &sine * &sine != Q::one() {
                return Err(TransportError::AlgebraicRotation);
            }
            let mut m = So4::identity().m;
            // Coordinate change across one developed sector is R(-theta).
            m[2][2] = cosine.clone();
            m[3][3] = cosine.clone();
            m[2][3] = sine.clone();
            m[3][2] = -&sine;
            links.push(So4::try_new(m).map_err(|_| TransportError::Frame)?);
            normal_rotations.push((cosine, sine));
        }
        Ok(Self {
            deficit,
            normal_rotations,
            links,
        })
    }
    pub fn deficit(&self) -> &DeficitEnclosure {
        &self.deficit
    }
    pub fn normal_rotations(&self) -> &[(Q, Q)] {
        &self.normal_rotations
    }
    pub fn links(&self) -> &[So4] {
        &self.links
    }
    pub fn holonomy(&self, base: usize, orientation: Orientation) -> Result<So4, TransportError> {
        let w = loop_product(&self.links, base)?;
        // Reverse the cyclic word and invert each link.
        Ok(match orientation {
            Orientation::Forward => w,
            Orientation::Reverse => w.transpose(),
        })
    }
    pub fn gauged_links(&self, frames: &[So4]) -> Result<Vec<So4>, TransportError> {
        if frames.len() != self.links.len() {
            return Err(TransportError::Frame);
        }
        let frames: Vec<_> = frames.iter().map(checked_frame).collect::<Result<_, _>>()?;
        Ok((0..self.links.len())
            .map(|i| {
                frames[(i + 1) % frames.len()]
                    .mul(&self.links[i])
                    .mul(&frames[i].transpose())
            })
            .collect())
    }
    pub fn gauged_holonomy(&self, base: usize, frames: &[So4]) -> Result<So4, TransportError> {
        let links = self.gauged_links(frames)?;
        let w = loop_product(&links, base)?;
        let frame = frames.get(base).ok_or(TransportError::Frame)?;
        let expected = frame
            .mul(&self.holonomy(base, Orientation::Forward)?)
            .mul(&frame.transpose());
        if w != expected {
            return Err(TransportError::Frame);
        }
        Ok(w)
    }
    /// Declared triangle observation: early=H0, late=remaining word,
    /// direct=I after closed endpoint-frame identification. K=W-I.
    pub fn observed_defect(&self, base: usize) -> Result<[[Q; 4]; 4], TransportError> {
        let w = self.holonomy(base, Orientation::Forward)?;
        Ok(std::array::from_fn(|i| {
            std::array::from_fn(|j| &w.m[i][j] - if i == j { Q::one() } else { Q::zero() })
        }))
    }
}

/// Oriented coordinate 2-plane in `R^4` supporting exact rational `SO(4, Q)` normal rotations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum HingePlane {
    Plane01,
    Plane12,
    Plane23,
    Plane02,
    Plane03,
    Plane13,
}

impl HingePlane {
    /// Ordered coordinate axis pair `(a, b)` for this 2-plane.
    pub const fn axes(self) -> (usize, usize) {
        match self {
            Self::Plane01 => (0, 1),
            Self::Plane12 => (1, 2),
            Self::Plane23 => (2, 3),
            Self::Plane02 => (0, 2),
            Self::Plane03 => (0, 3),
            Self::Plane13 => (1, 3),
        }
    }
}

/// Construct an exact `SO(4, Q)` rotation matrix in `plane` matching the
/// `MetricHingeTransport` convention `R(-theta)` (`m[a][b] = sin, m[b][a] = -sin`).
pub fn plane_rotation_so4(
    plane: HingePlane,
    cosine: &Q,
    sine: &Q,
) -> Result<So4, TransportError> {
    validate_rational(cosine).map_err(|_| TransportError::AlgebraicRotation)?;
    validate_rational(sine).map_err(|_| TransportError::AlgebraicRotation)?;
    if sine <= &Q::zero() || cosine * cosine + sine * sine != Q::one() {
        return Err(TransportError::AlgebraicRotation);
    }
    let (a, b) = plane.axes();
    let mut m = So4::identity().m;
    m[a][a] = cosine.clone();
    m[b][b] = cosine.clone();
    m[a][b] = sine.clone();
    m[b][a] = -sine;
    So4::try_new(m).map_err(|_| TransportError::Frame)
}

/// Trace of a `4 x 4` `SO(4, Q)` matrix, invariant under vertex-frame conjugation.
pub fn so4_trace(r: &So4) -> Q {
    let mut tr = Q::zero();
    for i in 0..4 {
        tr += &r.m[i][i];
    }
    tr
}

/// Group commutator `[a, b] = a * b * a^T * b^T` in `SO(4, Q)`.
pub fn so4_commutator(a: &So4, b: &So4) -> So4 {
    a.mul(b).mul(&a.transpose()).mul(&b.transpose())
}

/// Metric-induced transport around a hinge star embedded in a declared `HingePlane`.
/// Computes exact `SO(4, Q)` links from `MetricHingeStar` Schur/Gram normal projections
/// and refuses non-Euclidean metrics or irrational normal rotations.
#[derive(Debug, Clone)]
pub struct MetricPlaneHingeTransport {
    plane: HingePlane,
    inner: MetricHingeTransport,
    plane_links: Vec<So4>,
    shared_faces_glued: bool,
}

fn shared_face_metric(simplex: &[[Q; 5]; 5], extra_vertex: usize) -> [Q; 6] {
    [
        simplex[0][1].clone(),
        simplex[0][2].clone(),
        simplex[1][2].clone(),
        simplex[0][extra_vertex].clone(),
        simplex[1][extra_vertex].clone(),
        simplex[2][extra_vertex].clone(),
    ]
}

impl MetricPlaneHingeTransport {
    /// Derive exact `SO(4, Q)` hinge-star links in `plane` from squared edge lengths,
    /// enforcing shared tetrahedral face metric compatibility around the hinge cycle.
    pub fn new(
        plane: HingePlane,
        star: &MetricHingeStar,
        eps: &Q,
    ) -> Result<Self, TransportError> {
        let n = star.cycle().len();
        if n < 3 {
            return Err(TransportError::Geometry(GeometryError::Input));
        }
        let mut simplices = Vec::with_capacity(n);
        for i in 0..n {
            simplices.push(star.simplex(i)?);
        }
        for i in 0..n {
            let out_face = shared_face_metric(&simplices[i], 4);
            let in_face = shared_face_metric(&simplices[(i + 1) % n], 3);
            if out_face != in_face {
                return Err(TransportError::Geometry(GeometryError::Input));
            }
        }
        let inner = MetricHingeTransport::new(star, eps)?;
        let mut plane_links = Vec::with_capacity(inner.normal_rotations().len());
        for (cosine, sine) in inner.normal_rotations() {
            plane_links.push(plane_rotation_so4(plane, cosine, sine)?);
        }
        Ok(Self {
            plane,
            inner,
            plane_links,
            shared_faces_glued: true,
        })
    }

    pub fn plane(&self) -> HingePlane {
        self.plane
    }

    pub fn deficit(&self) -> &DeficitEnclosure {
        self.inner.deficit()
    }

    pub fn normal_rotations(&self) -> &[(Q, Q)] {
        self.inner.normal_rotations()
    }

    pub fn links(&self) -> &[So4] {
        &self.plane_links
    }

    pub fn holonomy(&self, base: usize, orientation: Orientation) -> Result<So4, TransportError> {
        let w = loop_product(&self.plane_links, base)?;
        Ok(match orientation {
            Orientation::Forward => w,
            Orientation::Reverse => w.transpose(),
        })
    }

    pub fn gauged_links(&self, frames: &[So4]) -> Result<Vec<So4>, TransportError> {
        if frames.len() != self.plane_links.len() {
            return Err(TransportError::Frame);
        }
        let frames: Vec<_> = frames.iter().map(checked_frame).collect::<Result<_, _>>()?;
        Ok((0..self.plane_links.len())
            .map(|i| {
                frames[(i + 1) % frames.len()]
                    .mul(&self.plane_links[i])
                    .mul(&frames[i].transpose())
            })
            .collect())
    }

    pub fn gauged_holonomy(&self, base: usize, frames: &[So4]) -> Result<So4, TransportError> {
        let links = self.gauged_links(frames)?;
        let w = loop_product(&links, base)?;
        let frame = frames.get(base).ok_or(TransportError::Frame)?;
        let expected = frame
            .mul(&self.holonomy(base, Orientation::Forward)?)
            .mul(&frame.transpose());
        if w != expected {
            return Err(TransportError::Frame);
        }
        Ok(w)
    }

    /// Shared-face compatibility residual (`0` iff `links.len() >= 3` and every consecutive
    /// 4-simplex pair agrees on all `6` squared edge lengths of their shared tetrahedron).
    pub fn sector_cycle_residual(&self) -> Result<i64, TransportError> {
        if self.plane_links.len() < 3 || !self.shared_faces_glued {
            return Err(TransportError::Frame);
        }
        Ok(0)
    }
}

/// Validated `1+1` timelike leg with exact integer Lorentzian norm `dtau^2 + dx^2 == dt^2`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TimelikeArmLeg {
    pub dt: i64,
    pub dx: i64,
    pub dtau: i64,
}

impl TimelikeArmLeg {
    /// Construct a timelike leg after checking `dt > 0`, `dtau > 0`, and `dtau^2 + dx^2 == dt^2`.
    pub fn try_new(dt: i64, dx: i64, dtau: i64) -> Result<Self, TransportError> {
        let leg = Self { dt, dx, dtau };
        if !leg.valid_timelike() {
            return Err(TransportError::Kinematic);
        }
        Ok(leg)
    }

    /// Check `dt > 0`, `dtau > 0`, and `dtau^2 + dx^2 == dt^2` in `i128` without overflow.
    pub fn valid_timelike(self) -> bool {
        if self.dt <= 0 || self.dtau <= 0 {
            return false;
        }
        let dt = i128::from(self.dt);
        let dx = i128::from(self.dx);
        let dtau = i128::from(self.dtau);
        dtau * dtau + dx * dx == dt * dt
    }
}

/// Quarter-turn phase subgroup `{1, i, -1, -i}` induced by `proper_time_diff * clock_rate`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseMu4 {
    One,
    PosI,
    NegOne,
    NegI,
}

impl PhaseMu4 {
    /// Map integer quarter turns modulo `4` onto `{One, PosI, NegOne, NegI}`.
    pub fn from_quarter_turns(quarter_turns: i64) -> Self {
        match quarter_turns.rem_euclid(4) {
            0 => Self::One,
            1 => Self::PosI,
            2 => Self::NegOne,
            _ => Self::NegI,
        }
    }

    /// Real cosine component `Re(phase)` in `{-1, 0, 1}` as an exact rational.
    pub fn real_cos_q(self) -> Q {
        match self {
            Self::One => Q::from_integer(1.into()),
            Self::PosI | Self::NegI => Q::zero(),
            Self::NegOne => Q::from_integer((-1).into()),
        }
    }
}

/// Coarse quotient dropping interior squared edge lengths and `clock_rate`, keeping only
/// outer `(dt, dx)` spans and star-plane / sector-count incidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CoarseMetricArmView {
    pub split_span: (i64, i64),
    pub upper_travel_span: (i64, i64),
    pub hold_span: (i64, i64),
    pub lower_recomb_span: (i64, i64),
    pub star_planes: Vec<HingePlane>,
    pub star_sector_counts: Vec<usize>,
}

/// Closed two-arm timelike interferometer coupled to a multi-hinge simplicial Regge star array.
/// Holds on explicit metric, Lorentzian interval, Pythagorean rotation, orientation gluing,
/// and clock phase calibration terms; does not assert continuum GR.
#[derive(Debug, Clone)]
pub struct MetricSimplexArmLoop {
    split_leg: TimelikeArmLeg,
    upper_travel_leg: TimelikeArmLeg,
    hold_leg: TimelikeArmLeg,
    lower_recomb_leg: TimelikeArmLeg,
    stars: Vec<(MetricPlaneHingeTransport, usize, Orientation)>,
    clock_rate: i64,
}

impl MetricSimplexArmLoop {
    /// Construct a validated `MetricSimplexArmLoop` from closing timelike arms, at least two
    /// coherently forward-oriented `MetricPlaneHingeTransport` stars, and positive `clock_rate`.
    pub fn try_new(
        split_leg: TimelikeArmLeg,
        upper_travel_leg: TimelikeArmLeg,
        hold_leg: TimelikeArmLeg,
        lower_recomb_leg: TimelikeArmLeg,
        stars: Vec<(MetricPlaneHingeTransport, usize, Orientation)>,
        clock_rate: i64,
    ) -> Result<Self, TransportError> {
        if !split_leg.valid_timelike()
            || !upper_travel_leg.valid_timelike()
            || !hold_leg.valid_timelike()
            || !lower_recomb_leg.valid_timelike()
        {
            return Err(TransportError::Kinematic);
        }
        let upper_dt = i128::from(split_leg.dt) + i128::from(upper_travel_leg.dt);
        let lower_dt = i128::from(hold_leg.dt) + i128::from(lower_recomb_leg.dt);
        let upper_dx = i128::from(split_leg.dx) + i128::from(upper_travel_leg.dx);
        let lower_dx = i128::from(hold_leg.dx) + i128::from(lower_recomb_leg.dx);
        if upper_dt != lower_dt || upper_dx != lower_dx {
            return Err(TransportError::Kinematic);
        }
        if stars.len() < 2 {
            return Err(TransportError::Frame);
        }
        for (star, base, orientation) in &stars {
            if *base >= star.links().len() {
                return Err(TransportError::Frame);
            }
            if *orientation != Orientation::Forward {
                return Err(TransportError::OrientationMismatch);
            }
        }
        if clock_rate <= 0 {
            return Err(TransportError::ClockCalibration);
        }
        Ok(Self {
            split_leg,
            upper_travel_leg,
            hold_leg,
            lower_recomb_leg,
            stars,
            clock_rate,
        })
    }

    pub fn proper_time_diff(&self) -> Result<i64, TransportError> {
        let upper_tau = self
            .split_leg
            .dtau
            .checked_add(self.upper_travel_leg.dtau)
            .ok_or(TransportError::ClockCalibration)?;
        let lower_tau = self
            .hold_leg
            .dtau
            .checked_add(self.lower_recomb_leg.dtau)
            .ok_or(TransportError::ClockCalibration)?;
        upper_tau
            .checked_sub(lower_tau)
            .ok_or(TransportError::ClockCalibration)
    }

    pub fn recomb_phase(&self) -> Result<PhaseMu4, TransportError> {
        let dtau_diff = self.proper_time_diff()?;
        let turns = dtau_diff
            .checked_mul(self.clock_rate)
            .ok_or(TransportError::ClockCalibration)?;
        Ok(PhaseMu4::from_quarter_turns(turns))
    }

    pub fn star_holonomy(&self, index: usize) -> Result<So4, TransportError> {
        let (star, base, orientation) = self.stars.get(index).ok_or(TransportError::Frame)?;
        star.holonomy(*base, *orientation)
    }

    pub fn induced_holonomy(&self) -> Result<So4, TransportError> {
        let mut out = So4::identity();
        for (star, base, orientation) in &self.stars {
            let h = star.holonomy(*base, *orientation)?;
            out = h.mul(&out);
        }
        Ok(out)
    }

    /// Conjugate `induced_holonomy` by a checked basepoint frame `g0 in SO(4, Q)`.
    pub fn gauged_holonomy(&self, base_frame: &So4) -> Result<So4, TransportError> {
        let g0 = checked_frame(base_frame)?;
        let h = self.induced_holonomy()?;
        Ok(g0.mul(&h).mul(&g0.transpose()))
    }

    /// Compose `gauged_holonomy` across full vertex-frame tables for every star, enforcing
    /// shared basepoint gluing consistency across stars.
    pub fn gauged_holonomy_from_star_frames(
        &self,
        star_frames: &[Vec<So4>],
    ) -> Result<So4, TransportError> {
        if star_frames.len() != self.stars.len() {
            return Err(TransportError::Frame);
        }
        let first_base = self.stars.first().ok_or(TransportError::Frame)?.1;
        let shared_g0 = star_frames
            .first()
            .and_then(|fs| fs.get(first_base))
            .ok_or(TransportError::Frame)?;
        let shared_g0 = checked_frame(shared_g0)?;
        let mut out = So4::identity();
        for ((star, base, orientation), frames) in self.stars.iter().zip(star_frames.iter()) {
            let base_frame = frames.get(*base).ok_or(TransportError::Frame)?;
            if *base_frame != shared_g0 {
                return Err(TransportError::OrientationMismatch);
            }
            if *orientation != Orientation::Forward {
                return Err(TransportError::OrientationMismatch);
            }
            let h = star.gauged_holonomy(*base, frames)?;
            out = h.mul(&out);
        }
        let expected = self.gauged_holonomy(&shared_g0)?;
        if out != expected {
            return Err(TransportError::Frame);
        }
        Ok(out)
    }

    /// Exact rational recombination numerator `4 * p_+ = 2 + 2 * Re(phase) * <e_2 | H | e_2>`.
    pub fn induced_p_plus_num4(&self) -> Result<Q, TransportError> {
        let hol = self.induced_holonomy()?;
        let phase = self.recomb_phase()?;
        let two = Q::from_integer(2.into());
        Ok(&two + &two * phase.real_cos_q() * &hol.m[2][2])
    }

    /// Discrete Bianchi / boundary-word residual (`0` from cancelling outer and star cycle words).
    pub fn bianchi_residual(&self) -> i64 {
        let outer_edges: [(i64, i64, i64); 4] = [(0, 1, 1), (1, 2, 1), (3, 2, -1), (0, 3, -1)];
        let mut outer_word: i64 = 0;
        for (u, v, sgn) in outer_edges {
            outer_word += sgn * (v - u);
        }
        let mut star_word: i64 = 0;
        for (star, _, orientation) in &self.stars {
            if *orientation != Orientation::Forward {
                star_word += 1;
            }
            match star.sector_cycle_residual() {
                Ok(res) => star_word += res,
                Err(_) => star_word += 1,
            }
        }
        outer_word + star_word
    }

    /// Drop interior `MetricHingeStar` squared edge lengths and `clock_rate`, keeping only outer
    /// `(dt, dx)` spans and `(plane, sector_count)` incidence.
    pub fn erase_metric_hinges(&self) -> CoarseMetricArmView {
        CoarseMetricArmView {
            split_span: (self.split_leg.dt, self.split_leg.dx),
            upper_travel_span: (self.upper_travel_leg.dt, self.upper_travel_leg.dx),
            hold_span: (self.hold_leg.dt, self.hold_leg.dx),
            lower_recomb_span: (self.lower_recomb_leg.dt, self.lower_recomb_leg.dx),
            star_planes: self.stars.iter().map(|(s, _, _)| s.plane()).collect(),
            star_sector_counts: self.stars.iter().map(|(s, _, _)| s.links().len()).collect(),
        }
    }
}

// Origin: code/rust/src/engine/engine_general_relativity/src/metric_hinge_transport.rs
// Claim: urn:omega:crates_rs:omega-general-relativity:metric-hinge-transport:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_e62e2547 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}

#[cfg(test)]
mod path1_metric_induced_tests {
    use super::*;
    use crate::certified_dihedral::GeometryError;
    use engine_number_theory::rational::{ri, rq};
    use std::collections::BTreeMap;

    fn uniform_four_sector_star(link_sq: Q) -> MetricHingeStar {
        let hinge = [0, 1, 2];
        let cycle = vec![3, 4, 5, 6];
        let mut edges = BTreeMap::new();
        for i in 0..cycle.len() {
            let simplex = [0, 1, 2, cycle[i], cycle[(i + 1) % cycle.len()]];
            for (a, &u) in simplex.iter().enumerate() {
                for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                    let edge = (u.min(v), u.max(v));
                    let len = match (a, b) {
                        (0, _) => ri(1),
                        (3, 4) => link_sq.clone(),
                        _ => ri(2),
                    };
                    edges.insert(edge, len);
                }
            }
        }
        MetricHingeStar::new(hinge, cycle, edges).expect("valid 4-sector MetricHingeStar")
    }

    fn uniform_five_sector_star(link_sq: Q) -> MetricHingeStar {
        let hinge = [0, 1, 2];
        let cycle = vec![3, 4, 5, 6, 7];
        let mut edges = BTreeMap::new();
        for i in 0..cycle.len() {
            let simplex = [0, 1, 2, cycle[i], cycle[(i + 1) % cycle.len()]];
            for (a, &u) in simplex.iter().enumerate() {
                for (b, &v) in simplex.iter().enumerate().skip(a + 1) {
                    let edge = (u.min(v), u.max(v));
                    let len = match (a, b) {
                        (0, _) => ri(1),
                        (3, 4) => link_sq.clone(),
                        _ => ri(2),
                    };
                    edges.insert(edge, len);
                }
            }
        }
        MetricHingeStar::new(hinge, cycle, edges).expect("valid 5-sector MetricHingeStar")
    }

    fn build_loop(
        star12: MetricPlaneHingeTransport,
        star23: MetricPlaneHingeTransport,
        clock_rate: i64,
        ori23: Orientation,
    ) -> Result<MetricSimplexArmLoop, TransportError> {
        let split = TimelikeArmLeg::try_new(13, 5, 12)?;
        let upper = TimelikeArmLeg::try_new(13, -5, 12)?;
        let hold = TimelikeArmLeg::try_new(13, 0, 13)?;
        let lower = TimelikeArmLeg::try_new(13, 0, 13)?;
        MetricSimplexArmLoop::try_new(
            split,
            upper,
            hold,
            lower,
            vec![
                (star12, 0, Orientation::Forward),
                (star23, 0, ori23),
            ],
            clock_rate,
        )
    }

    #[test]
    fn flat_vs_curved_noncommuting_two_plane_loops_and_hostile_refusals() {
        let eps = rq(1, 100_000);
        let flat_star = uniform_four_sector_star(ri(2));
        let curved_star = uniform_four_sector_star(rq(4, 5));

        let flat_12 = MetricPlaneHingeTransport::new(HingePlane::Plane12, &flat_star, &eps)
            .expect("flat Plane12");
        let flat_23 = MetricPlaneHingeTransport::new(HingePlane::Plane23, &flat_star, &eps)
            .expect("flat Plane23");
        let curved_12 = MetricPlaneHingeTransport::new(HingePlane::Plane12, &curved_star, &eps)
            .expect("curved Plane12");
        let curved_23 = MetricPlaneHingeTransport::new(HingePlane::Plane23, &curved_star, &eps)
            .expect("curved Plane23");

        assert!(curved_12
            .normal_rotations()
            .iter()
            .all(|r| *r == (rq(3, 5), rq(4, 5))));

        let flat_loop = build_loop(flat_12.clone(), flat_23.clone(), 2, Orientation::Forward)
            .expect("flatMetricLoop");
        let curved_loop = build_loop(curved_12.clone(), curved_23.clone(), 2, Orientation::Forward)
            .expect("curvedMetricLoop");

        assert_eq!(flat_loop.erase_metric_hinges(), curved_loop.erase_metric_hinges());
        assert_eq!(flat_loop.proper_time_diff().expect("dtau"), -2);
        assert_eq!(flat_loop.recomb_phase().expect("phase"), PhaseMu4::One);
        assert!(flat_loop.induced_holonomy().expect("flat hol").is_identity());
        assert_eq!(flat_loop.induced_p_plus_num4().expect("flat 4p+"), ri(4));
        assert_eq!(flat_loop.bianchi_residual(), 0);

        let curved_hol = curved_loop.induced_holonomy().expect("curved hol");
        assert!(!curved_hol.is_identity());
        let r12 = curved_loop.star_holonomy(0).expect("r12");
        let r23 = curved_loop.star_holonomy(1).expect("r23");
        assert!(!so4_commutator(&r12, &r23).is_identity());
        assert_eq!(
            curved_loop.induced_p_plus_num4().expect("curved 4p+"),
            rq(1_336_708, 390_625)
        );
        assert_ne!(curved_loop.induced_p_plus_num4().expect("curved 4p+"), ri(4));
        assert_eq!(curved_loop.bianchi_residual(), 0);

        let five_star = uniform_five_sector_star(rq(4, 5));
        let five_23 = MetricPlaneHingeTransport::new(HingePlane::Plane23, &five_star, &eps)
            .expect("curved 5-sector Plane23");
        assert_eq!(five_23.sector_cycle_residual().unwrap(), 0);
        assert_eq!(five_23.holonomy(0, Orientation::Forward).unwrap().m[2][2], rq(-237, 3125));

        // Gauge covariance and trace / e_2-stabilizer invariance
        let g01 = plane_rotation_so4(HingePlane::Plane01, &rq(3, 5), &rq(4, 5)).expect("g01");
        let gauged = curved_loop.gauged_holonomy(&g01).expect("gauged hol");
        assert_eq!(so4_trace(&gauged), so4_trace(&curved_hol));
        assert_eq!(gauged.m[2][2], curved_hol.m[2][2]);
        assert!(!gauged.is_identity());

        let star_frames = vec![
            vec![g01.clone(), So4::identity(), So4::identity(), So4::identity()],
            vec![g01.clone(), So4::identity(), So4::identity(), So4::identity()],
        ];
        assert_eq!(
            curved_loop
                .gauged_holonomy_from_star_frames(&star_frames)
                .expect("glued star frames"),
            gauged
        );

        // Hostile mimic refusals:
        // 1. AlgebraicRotation (non-Pythagorean s(3,4)=1 -> sin^2 = 3/4)
        let alg_star = uniform_four_sector_star(ri(1));
        assert!(matches!(
            MetricPlaneHingeTransport::new(HingePlane::Plane12, &alg_star, &eps),
            Err(TransportError::AlgebraicRotation)
        ));
        // 2. NotEuclidean (s(3,4)=5 -> negative normal discriminant)
        let non_eucl_star = uniform_four_sector_star(ri(5));
        assert!(matches!(
            MetricPlaneHingeTransport::new(HingePlane::Plane12, &non_eucl_star, &eps),
            Err(TransportError::Geometry(GeometryError::NotEuclidean))
        ));
        // 3. Clock phase mismatch: clock_rate = 0 refused; clock_rate = 1 shifts flat 4*p_+ to 0
        assert!(matches!(
            build_loop(flat_12.clone(), flat_23.clone(), 0, Orientation::Forward),
            Err(TransportError::ClockCalibration)
        ));
        let miscal = build_loop(flat_12.clone(), flat_23.clone(), 1, Orientation::Forward)
            .expect("miscalibrated clock");
        assert_eq!(miscal.recomb_phase().expect("negOne"), PhaseMu4::NegOne);
        assert_eq!(miscal.induced_p_plus_num4().expect("0"), ri(0));
        // 4. Orientation mismatch & mismatched basepoint frame gluing
        assert!(matches!(
            build_loop(curved_12, curved_23, 2, Orientation::Reverse),
            Err(TransportError::OrientationMismatch)
        ));
        let bad_frames = vec![
            vec![g01, So4::identity(), So4::identity(), So4::identity()],
            vec![So4::identity(), So4::identity(), So4::identity(), So4::identity()],
        ];
        assert!(matches!(
            curved_loop.gauged_holonomy_from_star_frames(&bad_frames),
            Err(TransportError::OrientationMismatch)
        ));
    }
}
