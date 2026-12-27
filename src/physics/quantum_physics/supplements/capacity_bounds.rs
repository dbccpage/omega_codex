//! A pigeonhole collision among unit phases, and the dimension bound on the Holevo
//! quantity.
//!
//! Port of `code/python/src/wdp/quantum_supplements/capacity_bounds.py`, with two
//! changes.
//!
//! Phase bins. The Python binned phases by a float `atan2`. Here the bin is computed
//! exactly from the pseudo-angle `t in [0, 4)`, which runs through the four quadrants
//! as `im/(re+im)`, `1 + (-re)/(-re+im)`, `2 + (-im)/(-re-im)`, `3 + re/(re-im)`. It is
//! strictly increasing in the true angle and agrees with it at quarter turns, so for 1,
//! 2 or 4 bins the bins are the same arcs as the Python's; for other counts the arcs
//! differ. `bin_width` is `1/bins` of the pseudo-angle range, not of arc length.
//! Because there are more phases than bins a collision always exists; the Python's
//! fallback pair `(0, 1)` was unreachable and is gone.
//!
//! Holevo bound. The Python computed an average state it did not use and returned
//! `chi_lower = 0` and `chi_upper = dim - 1` without computing `chi`. Those are the
//! bounds `0 <= chi <= log2(dim) <= dim - 1`, which hold for ensembles of density
//! matrices. This port returns the same two numbers and computes no `chi`. Added: the
//! states must be density matrices of one dimension and the probabilities
//! nonnegative, since otherwise the bounds do not apply (the Python accepted such
//! input or raised on a dimension mismatch).

use num_traits::{One, Signed, Zero};

use super::core::{refuse, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::gmat_is_density_matrix;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PigeonholeConflict {
    pub n_phases: usize,
    pub bins: usize,
    pub bin_width: Q,
    pub conflict_indices: (usize, usize),
    /// `|u_i - u_j|^2`.
    pub conflict_distance_sq: Q,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HolevoBoundReport {
    pub chi_lower: Q,
    pub chi_upper: Q,
    pub ensemble_size: usize,
    pub dim: usize,
}

/// The exact pseudo-angle of a nonzero `u`, in `[0, 4)`.
pub fn pseudo_angle(u: &Gq) -> Q {
    let (re, im) = (&u.re, &u.im);
    if re.is_positive() && !im.is_negative() {
        im / (re + im)
    } else if !re.is_positive() && im.is_positive() {
        Q::one() + (-re) / (im - re)
    } else if re.is_negative() && !im.is_positive() {
        Q::from_integer(2.into()) + (-im) / (-re - im)
    } else {
        Q::from_integer(3.into()) + re / (re - im)
    }
}

fn phase_bin(u: &Gq, bins: usize) -> usize {
    let scaled = pseudo_angle(u) * Q::from_integer(bins.into()) / Q::from_integer(4.into());
    let idx = scaled.floor().to_integer();
    usize::try_from(idx).map_or(bins - 1, |i| i.min(bins - 1))
}

pub fn phase_pigeonhole_conflict(phases: &[Gq], bins: usize) -> Outcome<PigeonholeConflict> {
    if bins == 0 {
        return refuse(RefusalCode::InvalidInput, "Bin count must be positive");
    }
    for (i, p) in phases.iter().enumerate() {
        if !p.norm_sq().is_one() {
            return refuse(
                RefusalCode::InvalidInput,
                format!("Phase at index {i} does not have unit norm"),
            );
        }
    }
    let n = phases.len();
    if n <= bins {
        return refuse(
            RefusalCode::NotRetained,
            format!("Pigeonhole principle requires n_phases ({n}) > bins ({bins})"),
        );
    }
    let mut first_in_bin: Vec<Option<usize>> = vec![None; bins];
    for (idx, p) in phases.iter().enumerate() {
        let b = phase_bin(p, bins);
        if let Some(i) = first_in_bin[b] {
            let d = &phases[i] - p;
            return Ok(PigeonholeConflict {
                n_phases: n,
                bins,
                bin_width: Q::new(1.into(), bins.into()),
                conflict_indices: (i, idx),
                conflict_distance_sq: d.norm_sq(),
            });
        }
        first_in_bin[b] = Some(idx);
    }
    // n > bins phases in bins slots: some slot is hit twice above.
    refuse(RefusalCode::CertificateMismatch, "no collision found")
}

pub fn holevo_difference_bounds(ensemble: &[(Q, GMatrix)]) -> Outcome<HolevoBoundReport> {
    let Some((_, first)) = ensemble.first() else {
        return refuse(RefusalCode::InvalidInput, "Ensemble cannot be empty");
    };
    let dim = square(first, "rho[0]")?;
    let mut total = Q::zero();
    for (i, (p, rho)) in ensemble.iter().enumerate() {
        if p.is_negative() {
            return refuse(
                RefusalCode::InvalidInput,
                format!("prob[{i}] = {p} is negative"),
            );
        }
        if square(rho, "rho")? != dim || !gmat_is_density_matrix(rho) {
            return refuse(
                RefusalCode::InvalidInput,
                format!("rho[{i}] must be a {dim}x{dim} density matrix"),
            );
        }
        total += p;
    }
    if !total.is_one() {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Ensemble probabilities must sum to 1, got {total}"),
        );
    }
    Ok(HolevoBoundReport {
        chi_lower: Q::zero(),
        chi_upper: Q::from_integer((dim as i64 - 1).into()),
        ensemble_size: ensemble.len(),
        dim,
    })
}
