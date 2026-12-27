//! Schatten norms of small Hermitian matrices, orthogonal additivity, and the trace
//! distance before and after a Kraus channel.
//!
//! Port of `code/python/src/wdp/quantum_supplements/trace_norm_inequalities.py`.
//!
//! Scope: [`hermitian_rational_spectrum`] handles a diagonal Hermitian matrix of any
//! size, or a 2x2 Hermitian matrix whose discriminant is a rational square. Anything
//! else is refused with `Unbounded`, where the Python raised `ValueError`.
//!
//! Changes from the Python:
//! - `schatten2_additive` was computed as "one of the two is zero", which is the
//!   answer only when `A` and `B` are orthogonal. It is now decided from the exact
//!   squared norms for any pair: `||A+B||_2 = ||A||_2 + ||B||_2` iff
//!   `s = ||A+B||_2^2 - ||A||_2^2 - ||B||_2^2 >= 0` and `s^2 = 4 ||A||_2^2 ||B||_2^2`.
//! - `schatten_inf_additive` was the literal `False`. It is now computed from the
//!   operator norms (largest absolute eigenvalue), within the spectrum scope above.
//! - Contractivity of the trace distance under a trace-preserving channel is a known
//!   theorem; [`verify_cptp_contractivity`] only computes both sides on the inputs. It
//!   checks Kraus completeness `sum K^dagger K = I`, nothing else about the channel.

use num_traits::{Signed, Zero};

use super::core::{rational_sqrt, refuse, shape, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{
    gmat_add, gmat_dagger, gmat_eye, gmat_is_diagonal, gmat_is_hermitian, gmat_mul, gmat_sub,
    gmat_zeros,
};

/// Exact eigenvalues of a Hermitian matrix that is diagonal, or 2x2 with a rational
/// discriminant. A non-Hermitian matrix is refused with `InvalidInput`; one outside
/// this scope with `Unbounded`.
pub fn hermitian_rational_spectrum(a: &[Vec<Gq>]) -> Outcome<Vec<Q>> {
    if !gmat_is_hermitian(a) {
        return refuse(RefusalCode::InvalidInput, "Matrix must be Hermitian");
    }
    let n = a.len();
    if gmat_is_diagonal(a) {
        return Ok((0..n).map(|i| a[i][i].re.clone()).collect());
    }
    if n == 2 {
        let (x, d, b) = (&a[0][0].re, &a[1][1].re, &a[0][1]);
        let tr = x + d;
        let det = x * d - b.norm_sq();
        let disc = &tr * &tr - det * Q::from_integer(4.into());
        let Some(s) = rational_sqrt(&disc) else {
            return refuse(
                RefusalCode::Unbounded,
                format!("Characteristic polynomial discriminant {disc} is not a rational square"),
            );
        };
        let two = Q::from_integer(2.into());
        return Ok(vec![(&tr + &s) / &two, (&tr - &s) / &two]);
    }
    refuse(
        RefusalCode::Unbounded,
        format!("Non-diagonal Hermitian spectrum needs an eigensystem solver (dim={n})"),
    )
}

/// `||A||_1 = sum |lambda_i|`, within the scope of [`hermitian_rational_spectrum`].
pub fn schatten_1_norm_hermitian(a: &[Vec<Gq>]) -> Outcome<Q> {
    Ok(hermitian_rational_spectrum(a)?.iter().map(|l| l.abs()).sum())
}

/// `||A||_inf = max |lambda_i|`, within the scope of [`hermitian_rational_spectrum`].
pub fn schatten_inf_norm_hermitian(a: &[Vec<Gq>]) -> Outcome<Q> {
    Ok(hermitian_rational_spectrum(a)?
        .iter()
        .map(|l| l.abs())
        .max()
        .unwrap_or_else(Q::zero))
}

/// `||A||_2^2 = tr(A^dagger A) = sum |a_ij|^2`, for any rectangular matrix.
pub fn schatten_2_norm_sq(a: &[Vec<Gq>]) -> Outcome<Q> {
    shape(a, "A")?;
    Ok(a.iter().flatten().map(Gq::norm_sq).sum())
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceNormAdditivityReport {
    pub norm_a_1: Q,
    pub norm_b_1: Q,
    pub norm_sum_1: Q,
    /// `A B^dagger = 0` and `A^dagger B = 0`.
    pub orthogonal: bool,
    pub additive_schatten1: bool,
    pub schatten2_additive: bool,
    pub schatten_inf_additive: bool,
}

/// Compute the Schatten 1-, 2- and operator-norm additivity of `A + B` for two
/// Hermitian matrices, and whether they are orthogonal. It reports; it does not
/// refuse a pair that is not orthogonal.
pub fn verify_orthogonal_additivity(
    a: &[Vec<Gq>],
    b: &[Vec<Gq>],
) -> Outcome<TraceNormAdditivityReport> {
    let n = square(a, "A")?;
    if n == 0 || square(b, "B")? != n {
        return refuse(
            RefusalCode::InvalidInput,
            "Matrices must have matching non-zero dimensions",
        );
    }
    let zero = gmat_zeros(n, n);
    let orthogonal = gmat_mul(a, &gmat_dagger(b)?)? == zero && gmat_mul(&gmat_dagger(a)?, b)? == zero;

    let sum = gmat_add(a, b)?;
    let norm_a_1 = schatten_1_norm_hermitian(a)?;
    let norm_b_1 = schatten_1_norm_hermitian(b)?;
    let norm_sum_1 = schatten_1_norm_hermitian(&sum)?;
    let additive_schatten1 = norm_sum_1 == &norm_a_1 + &norm_b_1;

    let (sa, sb, ss) = (
        schatten_2_norm_sq(a)?,
        schatten_2_norm_sq(b)?,
        schatten_2_norm_sq(&sum)?,
    );
    let cross = &ss - &sa - &sb;
    let schatten2_additive =
        !cross.is_negative() && &cross * &cross == &sa * &sb * Q::from_integer(4.into());

    let schatten_inf_additive = schatten_inf_norm_hermitian(&sum)?
        == schatten_inf_norm_hermitian(a)? + schatten_inf_norm_hermitian(b)?;

    Ok(TraceNormAdditivityReport {
        norm_a_1,
        norm_b_1,
        norm_sum_1,
        orthogonal,
        additive_schatten1,
        schatten2_additive,
        schatten_inf_additive,
    })
}

/// `E(rho) = sum_k K_k rho K_k^dagger`.
pub fn apply_cptp_channel(rho: &[Vec<Gq>], kraus_ops: &[GMatrix]) -> Outcome<GMatrix> {
    let mut out: Option<GMatrix> = None;
    for k in kraus_ops {
        let term = gmat_mul(&gmat_mul(k, rho)?, &gmat_dagger(k)?)?;
        out = Some(match out {
            None => term,
            Some(acc) => gmat_add(&acc, &term)?,
        });
    }
    match out {
        Some(m) => Ok(m),
        None => Ok(gmat_zeros(rho.len(), rho.len())),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContractivityReport {
    /// `1/2 ||rho - sigma||_1`.
    pub input_dist: Q,
    /// `1/2 ||E(rho) - E(sigma)||_1`.
    pub output_dist: Q,
    pub contractive: bool,
}

/// Check Kraus completeness, then compute the trace distance before and after the
/// channel. `InvalidInput` if `sum K^dagger K != I`.
pub fn verify_cptp_contractivity(
    rho: &[Vec<Gq>],
    sigma: &[Vec<Gq>],
    kraus_ops: &[GMatrix],
) -> Outcome<ContractivityReport> {
    let dim = square(rho, "rho")?;
    if square(sigma, "sigma")? != dim {
        return refuse(RefusalCode::InvalidInput, "rho and sigma must have the same dimension");
    }
    let mut completeness = gmat_zeros(dim, dim);
    for k in kraus_ops {
        completeness = gmat_add(&completeness, &gmat_mul(&gmat_dagger(k)?, k)?)?;
    }
    if completeness != gmat_eye(dim) {
        return refuse(
            RefusalCode::InvalidInput,
            "Kraus operators do not satisfy sum K_k^dagger K_k = I",
        );
    }
    let norm_in = schatten_1_norm_hermitian(&gmat_sub(rho, sigma)?)?;
    let out = gmat_sub(
        &apply_cptp_channel(rho, kraus_ops)?,
        &apply_cptp_channel(sigma, kraus_ops)?,
    )?;
    let norm_out = schatten_1_norm_hermitian(&out)?;
    let two = Q::from_integer(2.into());
    Ok(ContractivityReport {
        contractive: norm_out <= norm_in,
        input_dist: norm_in / &two,
        output_dist: norm_out / &two,
    })
}
