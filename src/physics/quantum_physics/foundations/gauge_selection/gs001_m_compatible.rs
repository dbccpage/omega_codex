//! GS-001: column-norm compatibility of a weight profile with declared linear
//! maps, and the order-reversal check.
//!
//! Ported from `code/python/src/gauge_selection/gs001_m_compatible.py`
//! (omega_codex, 2026-11-12). Reconstructed; no legacy Rust matched.
//!
//! [`is_m_compatible`] checks `sum_r w_r |G_ri| = w_i` for every column `i` of
//! every generator `G`, that is, `G` preserves the weighted l1 norm of each
//! basis vector. That is necessary for `G` to be an isometry of `||.||_{1,w}`
//! but not sufficient: `[[1,1],[0,0]]` with `w = (1,1)` passes and sends
//! `(1,-1)` to zero. The Python described it as invariance.
//!
//! [`order_reversal_check`] cannot return `false` once `M1` is a subset of
//! `M2`, because compatibility with `M2` is a conjunction over a superset of
//! generators. It checks the implementation's consistency, not a claim.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::BTreeSet;

use crate::po::core_types::{Outcome, Refused};

pub type Generator = Vec<Vec<BigRational>>;

/// See the module documentation. Refuses empty or non-positive weights and
/// generators whose shape is not `dim x dim`.
pub fn is_m_compatible<'a>(
    generators: impl IntoIterator<Item = &'a Generator>,
    weights: &[BigRational],
) -> Outcome<bool> {
    let dim = weights.len();
    if dim < 1 {
        return Err(Refused::invalid("gauge_weights cannot be empty"));
    }
    if weights.iter().any(|w| !w.is_positive()) {
        return Err(Refused::invalid("gauge_weights must be strictly positive"));
    }
    for g in generators {
        if g.len() != dim || g.iter().any(|row| row.len() != dim) {
            return Err(Refused::invalid(format!(
                "Symmetry generator dimension ({}x{}) does not match gauge weight dimension ({dim}x{dim})",
                g.len(),
                g.first().map_or(0, Vec::len)
            )));
        }
        for i in 0..dim {
            let col_norm = (0..dim)
                .map(|r| &weights[r] * g[r][i].abs())
                .fold(BigRational::zero(), |a, b| a + b);
            if col_norm != weights[i] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// For `M1` a subset of `M2` (refused otherwise), check that every candidate
/// compatible with `M2` is compatible with `M1`. Inputs are de-duplicated as
/// sets, as in the Python.
pub fn order_reversal_check(
    m1: &[Generator],
    m2: &[Generator],
    candidates: &[Vec<BigRational>],
) -> Outcome<bool> {
    let s1: BTreeSet<&Generator> = m1.iter().collect();
    let s2: BTreeSet<&Generator> = m2.iter().collect();
    if !s1.is_subset(&s2) {
        return Err(Refused::invalid("m1 must be a subset of m2 to test order reversal"));
    }
    let cands: BTreeSet<&Vec<BigRational>> = candidates.iter().collect();
    for w in cands {
        let in1 = is_m_compatible(s1.iter().copied(), w)?;
        let in2 = is_m_compatible(s2.iter().copied(), w)?;
        if in2 && !in1 {
            return Ok(false);
        }
    }
    Ok(true)
}
