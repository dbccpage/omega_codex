//! Differences of orthogonal projectors and a numerical check of a
//! Davis-Kahan-type inequality on given inputs.
//!
//! Port of `code/python/src/wdp/quantum_supplements/spectral_projectors.py`.
//!
//! [`verify_davis_kahan_bound`] compares `||P1 - P2||_1` with `||H1 - H2||_1 / gap` for
//! the matrices it is given. It does not derive the inequality, and does not check
//! that `gap` is a spectral gap of `H1` or `H2`. Added relative to the Python: `P1`
//! and `P2` must be orthogonal projectors commuting with `H1` and `H2` respectively
//! (necessary for being spectral projectors of them, not sufficient). The Python
//! applied no such check. Norms use the spectrum scope of
//! [`super::trace_norm_inequalities::hermitian_rational_spectrum`].

use num_traits::{Signed, Zero};

use super::core::{refuse, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{gmat_is_hermitian, gmat_mul, gmat_sub, gmat_trace};
use super::trace_norm_inequalities::schatten_1_norm_hermitian;

/// `P = P^dagger` and `P^2 = P`.
pub fn is_projector(p: &[Vec<Gq>]) -> bool {
    gmat_is_hermitian(p) && gmat_mul(p, p).map(|pp| pp == p).unwrap_or(false)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectorDifferenceReport {
    pub p1: GMatrix,
    pub p2: GMatrix,
    pub delta_p: GMatrix,
    pub norm_1_diff: Q,
    /// `tr P1 = tr P2`, i.e. equal rank for orthogonal projectors.
    pub rank_preserved: bool,
}

/// `P1 - P2` and its trace norm, for two orthogonal projectors of the same size.
pub fn spectral_projector_difference(
    p1: &[Vec<Gq>],
    p2: &[Vec<Gq>],
) -> Outcome<ProjectorDifferenceReport> {
    let n = square(p1, "P1")?;
    if n == 0 || square(p2, "P2")? != n {
        return refuse(
            RefusalCode::InvalidInput,
            "Projectors must have matching dimensions",
        );
    }
    if !is_projector(p1) || !is_projector(p2) {
        return refuse(
            RefusalCode::InvalidInput,
            "Both arguments must be Hermitian idempotent projectors (P^2 = P = P^dagger)",
        );
    }
    let delta_p = gmat_sub(p1, p2)?;
    let norm_1_diff = schatten_1_norm_hermitian(&delta_p)?;
    let rank_preserved = gmat_trace(p1)? == gmat_trace(p2)?;
    Ok(ProjectorDifferenceReport {
        p1: p1.to_vec(),
        p2: p2.to_vec(),
        delta_p,
        norm_1_diff,
        rank_preserved,
    })
}

/// Accept when `||P1 - P2||_1 <= ||H1 - H2||_1 / gap` holds for these inputs.
pub fn verify_davis_kahan_bound(
    h1: &[Vec<Gq>],
    h2: &[Vec<Gq>],
    p1: &[Vec<Gq>],
    p2: &[Vec<Gq>],
    gap: &Q,
) -> Outcome<bool> {
    if !gap.is_positive() || gap.is_zero() {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Spectral gap must be strictly positive: {gap}"),
        );
    }
    let n = square(h1, "H1")?;
    if square(h2, "H2")? != n || square(p1, "P1")? != n || square(p2, "P2")? != n {
        return refuse(RefusalCode::InvalidInput, "H1, H2, P1, P2 must share one dimension");
    }
    if !gmat_is_hermitian(h1) || !gmat_is_hermitian(h2) {
        return refuse(RefusalCode::InvalidInput, "Hamiltonians must be Hermitian");
    }
    if !is_projector(p1) || !is_projector(p2) {
        return refuse(
            RefusalCode::InvalidInput,
            "P1 and P2 must be orthogonal projectors",
        );
    }
    if gmat_mul(h1, p1)? != gmat_mul(p1, h1)? || gmat_mul(h2, p2)? != gmat_mul(p2, h2)? {
        return refuse(
            RefusalCode::InvalidInput,
            "P1 must commute with H1 and P2 with H2",
        );
    }
    let norm_h = schatten_1_norm_hermitian(&gmat_sub(h1, h2)?)?;
    let norm_p = schatten_1_norm_hermitian(&gmat_sub(p1, p2)?)?;
    let bound = norm_h / gap;
    if norm_p <= bound {
        Ok(true)
    } else {
        refuse(
            RefusalCode::CertificateMismatch,
            format!("Davis-Kahan bound violated: ||delta_P||_1={norm_p} > ||delta_H||/gap={bound}"),
        )
    }
}
