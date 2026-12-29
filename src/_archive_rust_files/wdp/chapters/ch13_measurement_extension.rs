//! Chapter 13: composed affine calibrations with a declared radius recurrence, and
//! strict separation of two intervals.
//!
//! Port of `ch13_measurement_extension.py` (reconstructed from the Python). The radius
//! recurrence r' = (|a| + alpha) r + alpha |x| + beta + eta is evaluated as declared;
//! this module does not prove that it encloses any true value.
//! `verify_interval_order_preservation` checks x1 + r1 < x2 - r2 only.
//! AuthorityEffect: None.

use num_traits::{Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, rint, Outcome, Rat, Value};

/// One stage: nominal x' = a x + b, error bounds alpha, beta, eta >= 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CalibrationStage {
    pub a: Rat,
    pub b: Rat,
    pub alpha: Rat,
    pub beta: Rat,
    pub eta: Rat,
}

impl CalibrationStage {
    pub fn new(a: Rat, b: Rat, alpha: Rat, beta: Rat, eta: Rat) -> Self {
        Self { a, b, alpha, beta, eta }
    }
}

/// Final (x, r) after all stages; refuses r0 < 0 and negative error bounds.
pub fn compose_affine_calibrations(stages: &[CalibrationStage], x0: &Rat, r0: &Rat) -> Outcome<(Rat, Rat)> {
    if r0.is_negative() {
        return Err(invalid("Initial radius must be non-negative"));
    }
    let (mut x, mut r) = (x0.clone(), r0.clone());
    for s in stages {
        if s.alpha.is_negative() || s.beta.is_negative() || s.eta.is_negative() {
            return Err(invalid("Error bounds must be non-negative"));
        }
        r = (s.a.abs() + &s.alpha) * &r + &s.alpha * x.abs() + &s.beta + &s.eta;
        x = &s.a * &x + &s.b;
    }
    Ok((x, r))
}

/// Whether [x1 - r1, x1 + r1] lies strictly before [x2 - r2, x2 + r2].
pub fn verify_interval_order_preservation(x1: &Rat, r1: &Rat, x2: &Rat, r2: &Rat) -> bool {
    x1 + r1 < x2 - r2
}

/// Two stages from (1, 0) give (9, 51/50); [3/4, 5/4] precedes [11/4, 13/4].
pub fn evaluate_ch13() -> Outcome<ChapterReport> {
    let stages = [
        CalibrationStage::new(rint(2), rint(1), rat(1, 10), rat(1, 20), rat(1, 20)),
        CalibrationStage::new(rint(3), rint(0), rat(1, 10), rat(1, 10), Rat::zero()),
    ];
    let (x, r) = compose_affine_calibrations(&stages, &rint(1), &rint(0))?;
    if x != rint(9) {
        return Err(mismatch(format!("Calibration nominal output mismatch: got {x}")));
    }
    if r != rat(51, 50) {
        return Err(mismatch(format!("Calibration radius recurrence mismatch: got {r}")));
    }
    let ordered = verify_interval_order_preservation(&rint(1), &rat(1, 4), &rint(3), &rat(1, 4));
    if !ordered {
        return Err(mismatch("Strict interval separation test failed"));
    }
    Ok(report([
        ("chapter", Value::from(13i64)),
        ("calibration_nominal_readout", Value::from(x)),
        ("calibration_error_radius", Value::from(r)),
        ("interval_order_preserved", Value::from(ordered)),
    ]))
}
