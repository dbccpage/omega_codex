//! Chapter 9: normalizing |a_i|^p for different p gives different distributions.
//!
//! Port of `ch09_probability_fences.py` (reconstructed from the Python). The report key
//! `born_rule_is_external_selection` is a statement of the chapter, not a computation,
//! and is not reproduced.
//! AuthorityEffect: None.

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, rint, Outcome, Rat, Value};

/// |a_i|^p / sum_j |a_j|^p for p >= 1; refuses p <= 0 and a zero total.
pub fn normalize_lp(amplitudes: &[Rat], p: i64) -> Outcome<Vec<Rat>> {
    if p <= 0 {
        return Err(invalid("Power p must be positive integer"));
    }
    let powers: Vec<Rat> = amplitudes
        .iter()
        .map(|a| (0..p).fold(Rat::one(), |acc, _| acc * a.abs()))
        .collect();
    let total = powers.iter().fold(Rat::zero(), |acc, x| acc + x);
    if total.is_zero() {
        return Err(invalid("Total weight must be positive"));
    }
    Ok(powers.iter().map(|x| x / &total).collect())
}

/// Whether the p- and q-normalizations of the amplitudes differ.
pub fn verify_lp_norms_distinct(amplitudes: &[Rat], p: i64, q: i64) -> Outcome<bool> {
    Ok(normalize_lp(amplitudes, p)? != normalize_lp(amplitudes, q)?)
}

/// Amplitudes (1, 2): p = 1 gives (1/3, 2/3), p = 2 gives (1/5, 4/5).
pub fn evaluate_ch09() -> Outcome<ChapterReport> {
    let amps = [rint(1), rint(2)];
    let l1 = normalize_lp(&amps, 1)?;
    let l2 = normalize_lp(&amps, 2)?;
    if l1 != vec![rat(1, 3), rat(2, 3)] {
        return Err(mismatch(format!(
            "L1 normalization mismatch: expected (1/3, 2/3), got {l1:?}"
        )));
    }
    if l2 != vec![rat(1, 5), rat(4, 5)] {
        return Err(mismatch(format!(
            "L2^2 normalization mismatch: expected (1/5, 4/5), got {l2:?}"
        )));
    }
    let distinct = verify_lp_norms_distinct(&amps, 1, 2)?;
    if !distinct {
        return Err(mismatch("L1 and L2^2 distributions failed to be distinct"));
    }
    Ok(report([
        ("chapter", Value::from(9i64)),
        ("l1_distribution", Value::from(l1)),
        ("l2sq_distribution", Value::from(l2)),
        ("lp_norms_distinct", Value::from(distinct)),
    ]))
}
