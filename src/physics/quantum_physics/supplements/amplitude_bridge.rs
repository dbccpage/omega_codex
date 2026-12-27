//! Amplitude readouts, the triangle holonomy exponent sum, and the half-exponent
//! obstruction for the unit phase `u = (3 + 4i)/5`.
//!
//! Port of `code/python/src/wdp/quantum_supplements/amplitude_bridge.py`.
//!
//! - [`quad_readout`] and [`quartic_readout`] are `sum |z_i|^2` and `sum |z_i|^4`.
//! - [`holonomy_gauge_invariant`] returns `theta1 + theta2 + theta3`. Gauge invariance
//!   of that sum (each vertex potential enters once with each sign) is not checked
//!   here; it only adds.
//! - [`verify_exponentiation_obstruction`] accepts `q` when `q^2 != 20`. That is a check
//!   of the one value given, as in the Python. The general statement, that `20` (or
//!   equivalently `4/5`) is not a rational square, is decided by
//!   [`half_exponent_obstruction`].
//! - [`unit_square_root`] and [`half_exponent_obstruction`] are adapted from anomalon
//!   `omega_engine/crates_rs/omega_wdp/src/amplitude_bridge.rs` at revision
//!   `cdbd787a9f` (same method; error type replaced by [`super::core::Refusal`]). They
//!   are not in the Python. A homomorphism `(Q, +) -> U(1)(Q(i))` with `1 -> u` would
//!   send `1/2` to a square root of `u`; a root `x + iy` needs `x^2 = (1 + Re u)/2 =
//!   4/5`, which is not a rational square.

use num_traits::{One, Zero};

use super::core::{q, qi, rational_sqrt, refuse, Gq, Outcome, RefusalCode, Q};

pub fn quad_readout(z: &[Gq]) -> Q {
    z.iter().map(Gq::norm_sq).sum()
}

pub fn quartic_readout(z: &[Gq]) -> Q {
    z.iter().map(|a| a.norm_sq() * a.norm_sq()).sum()
}

pub fn holonomy_gauge_invariant(theta1: &Q, theta2: &Q, theta3: &Q) -> Q {
    theta1 + theta2 + theta3
}

/// Accept when `q^2 != 20`; `CertificateMismatch` otherwise (which cannot happen for
/// a rational `q`, see [`half_exponent_obstruction`]).
pub fn verify_exponentiation_obstruction(q_val: &Q) -> Outcome<bool> {
    if q_val * q_val == qi(20) {
        return refuse(RefusalCode::CertificateMismatch, "False rational root found");
    }
    Ok(true)
}

/// The fixed unit phase `u = (3 + 4i)/5`.
pub fn unit_phase() -> Gq {
    Gq::new(q(3, 5), q(4, 5))
}

/// A square root of the norm-one `z` in `Q(i)` (the one with `x > 0`, or `i` when
/// `z = -1`), or `None` when it has none. `z` of norm other than one is refused.
pub fn unit_square_root(z: &Gq) -> Outcome<Option<Gq>> {
    if !z.norm_sq().is_one() {
        return refuse(RefusalCode::InvalidInput, format!("{z} is not of norm one"));
    }
    let x_squared = (Q::one() + &z.re) / qi(2);
    let Some(x) = rational_sqrt(&x_squared) else {
        return Ok(None);
    };
    let root = if x.is_zero() {
        Gq::i()
    } else {
        let y = &z.im / (&x + &x);
        Gq::new(x, y)
    };
    Ok((&root * &root == *z).then_some(root))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HalfExponentObstruction {
    pub u: Gq,
    /// `(1 + Re u)/2`, the square of the real part of any root.
    pub x_squared: Q,
    pub x_squared_is_rational_square: bool,
    /// Whether `20 = 25 * x_squared` is a rational square (the Python's test value).
    pub twenty_is_rational_square: bool,
    pub u_has_square_root_in_q_i: bool,
}

pub fn half_exponent_obstruction() -> Outcome<HalfExponentObstruction> {
    let u = unit_phase();
    let x_squared = (Q::one() + &u.re) / qi(2);
    Ok(HalfExponentObstruction {
        x_squared_is_rational_square: rational_sqrt(&x_squared).is_some(),
        twenty_is_rational_square: rational_sqrt(&qi(20)).is_some(),
        u_has_square_root_in_q_i: unit_square_root(&u)?.is_some(),
        x_squared,
        u,
    })
}
