//! Epistemic quotient 2x3 integer linear map kernel invariance (`NF-18`).
//!
//! Mirrors `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4376`).
//!
//! AuthorityEffect: None.

use std::error::Error;
use std::fmt;

pub type Vec3 = (i128, i128, i128);
pub type Vec2 = (i128, i128);

/// Typed error for checked integer epistemic quotient operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EpistemicError {
    Overflow,
}

impl fmt::Display for EpistemicError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "checked i128 overflow in epistemic quotient map")
    }
}

impl Error for EpistemicError {}

/// General 2x3 integer linear measurement map `M : Z^3 -> Z^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearMap2x3 {
    pub m11: i128,
    pub m12: i128,
    pub m13: i128,
    pub m21: i128,
    pub m22: i128,
    pub m23: i128,
}

fn dot3(a: i128, b: i128, c: i128, v: Vec3) -> Result<i128, EpistemicError> {
    let p1 = a.checked_mul(v.0).ok_or(EpistemicError::Overflow)?;
    let p2 = b.checked_mul(v.1).ok_or(EpistemicError::Overflow)?;
    let p3 = c.checked_mul(v.2).ok_or(EpistemicError::Overflow)?;
    p1.checked_add(p2)
        .and_then(|s| s.checked_add(p3))
        .ok_or(EpistemicError::Overflow)
}

impl LinearMap2x3 {
    pub fn apply(&self, v: Vec3) -> Result<Vec2, EpistemicError> {
        let r1 = dot3(self.m11, self.m12, self.m13, v)?;
        let r2 = dot3(self.m21, self.m22, self.m23, v)?;
        Ok((r1, r2))
    }

    pub fn in_kernel(&self, delta: Vec3) -> Result<bool, EpistemicError> {
        Ok(self.apply(delta)? == (0, 0))
    }
}

/// Canonical coordinate projection `(x, y, z) -> (x, y)`.
pub fn observer_projection(v: Vec3) -> Result<Vec2, EpistemicError> {
    let proj = LinearMap2x3 {
        m11: 1,
        m12: 0,
        m13: 0,
        m21: 0,
        m22: 1,
        m23: 0,
    };
    proj.apply(v)
}

