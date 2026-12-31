//! One operation: average a unit phase over what the record leaves out, square the
//! modulus, subtract from one. `D[μ] = 1 − |∫ e^{iθ} dμ|²`.
//!
//! * Uniform `μ` on an arc of angle `2π/n` gives amplitude `sin(π/n)/(π/n)`. The
//!   archived script writes `3/π`, which is the `n = 6` arc. The `n = 3` arc of a
//!   three-step cycle gives `3√3/(2π)`.
//! * The two-point `μ` on the partner's energy bit gives `D = (1 − cos χ)/2`, the
//!   statistic the Bell score reads.
//!
//! The operation is shared. The measure is an input in both cases.

use crate::field::{rat, Cx, Surd, R};
use omega_general_relativity::alpha_from_topology::{pi_interval, Interval};

/// `n² sin²(π/n)` for the arcs whose squared sine is rational.
fn n2_sin2(n: u32) -> Option<R> {
    Some(match n {
        2 => rat(4, 1),
        3 => rat(27, 4),
        4 => rat(8, 1),
        6 => rat(9, 1),
        _ => return None,
    })
}

/// Deficit of the uniform average over one step of an `n`-step cycle.
pub fn arc_deficit(n: u32, terms: usize) -> Option<Interval> {
    let k = n2_sin2(n)?;
    let pi = pi_interval(terms);
    let at = |p: &R| rat(1, 1) - &k / (p * p);
    Some(Interval { lo: at(&pi.lo), hi: at(&pi.hi) })
}

/// The two solid-angle normalizations the archived text allows: it names a
/// four-dimensional hypersphere (`2π²`) and uses the ordinary sphere (`4π`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spread {
    TwoSphere,
    ThreeSphere,
}

/// `spread / D` for one step of an `n`-step cycle.
pub fn spread_over_deficit(n: u32, spread: Spread, terms: usize) -> Option<Interval> {
    let d = arc_deficit(n, terms)?;
    let pi = pi_interval(terms);
    let v = |p: &R| match spread {
        Spread::TwoSphere => rat(4, 1) * p,
        Spread::ThreeSphere => rat(2, 1) * p * p,
    };
    Some(Interval { lo: v(&pi.lo) / &d.hi, hi: v(&pi.hi) / &d.lo })
}

/// Deficit of a two-point average: weight ½ on phase `1` and ½ on `e^{iχ}`.
pub fn partner_bit_deficit(joint: &Cx) -> Surd {
    let mean = (&Cx::int(1) + joint).scale(&rat(1, 2));
    &Surd::one() - &mean.norm2()
}
