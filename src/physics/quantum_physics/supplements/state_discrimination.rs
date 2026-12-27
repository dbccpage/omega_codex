//! Two-state discrimination: the Helstrom success probability and a certificate
//! checker.
//!
//! Port of `code/python/src/wdp/quantum_supplements/state_discrimination.py`.
//!
//! With prior `p` on `rho` and `Delta = p rho - (1 - p) sigma`, the optimal success
//! probability is `(1 + ||Delta||_1) / 2`, attained by `Pi_+` = projector onto the
//! positive part of `Delta`. [`compute_helstrom_bound`] builds it when `Delta` is
//! diagonal (any size) or 2x2 with a rational discriminant; otherwise `Unbounded`. The
//! trace distance `1/2 ||rho - sigma||_1` has the same scope.
//!
//! [`verify_helstrom_certificate`] checks: both states are density matrices; `Pi_+ +
//! Pi_- = I` with both positive semidefinite; `delta` equals `p rho - (1 - p) sigma`;
//! `p_succ` equals `p Tr(Pi_+ rho) + (1 - p) Tr(Pi_- sigma)`; `Pi_+` commutes with
//! `Delta` and `Pi_+ Delta >= 0`, `-Pi_- Delta >= 0`; and the trace distance and
//! `p_succ` equal the recomputed values.
//!
//! Dropped from the Python: the field `gap_zero_witness`, a boolean the verifier only
//! required to be `True`. It carried no checked content; the commutation and
//! positivity checks above are what certify optimality.

use num_traits::{One, Signed, Zero};

use super::core::{rational_sqrt, refuse, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{
    gmat_add, gmat_eye, gmat_is_density_matrix, gmat_is_diagonal, gmat_is_hermitian, gmat_is_psd,
    gmat_mul, gmat_scale, gmat_sub, gmat_zeros, trace_product_re,
};
use super::trace_norm_inequalities::schatten_1_norm_hermitian;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HelstromCertificate {
    pub p: Q,
    pub rho: GMatrix,
    pub sigma: GMatrix,
    pub delta: GMatrix,
    pub pi_plus: GMatrix,
    pub pi_minus: GMatrix,
    pub p_succ: Q,
    pub trace_distance: Q,
}

/// `1/2 ||rho - sigma||_1`, refused with `Unbounded` outside the spectrum scope.
pub fn trace_distance(rho: &[Vec<Gq>], sigma: &[Vec<Gq>]) -> Outcome<Q> {
    Ok(schatten_1_norm_hermitian(&gmat_sub(rho, sigma)?)? / Q::from_integer(2.into()))
}

fn helstrom_delta(p: &Q, rho: &[Vec<Gq>], sigma: &[Vec<Gq>]) -> Outcome<GMatrix> {
    gmat_sub(
        &gmat_scale(&Gq::real(p.clone()), rho)?,
        &gmat_scale(&Gq::real(Q::one() - p), sigma)?,
    )
}

pub fn compute_helstrom_bound(
    rho: &[Vec<Gq>],
    sigma: &[Vec<Gq>],
    p: &Q,
) -> Outcome<HelstromCertificate> {
    if p.is_negative() || p > &Q::one() {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Prior p must be in [0, 1], got {p}"),
        );
    }
    let n = square(rho, "rho")?;
    if n == 0 || square(sigma, "sigma")? != n {
        return refuse(
            RefusalCode::InvalidInput,
            "State matrices must be square of identical dimension",
        );
    }
    if !gmat_is_hermitian(rho) || !gmat_is_hermitian(sigma) {
        return refuse(RefusalCode::InvalidInput, "Density matrices must be Hermitian");
    }
    if !gmat_is_density_matrix(rho) || !gmat_is_density_matrix(sigma) {
        return refuse(
            RefusalCode::InvalidInput,
            "Density matrices must be positive semidefinite with unit trace",
        );
    }
    let tr_dist = trace_distance(rho, sigma)?;
    let delta = helstrom_delta(p, rho, sigma)?;
    let eye = gmat_eye(n);
    let two = Q::from_integer(2.into());

    let (pi_plus, pi_minus, norm1) = if gmat_is_diagonal(&delta) {
        let mut pp = gmat_zeros(n, n);
        let mut pm = gmat_zeros(n, n);
        let mut norm1 = Q::zero();
        for i in 0..n {
            let d = &delta[i][i].re;
            norm1 += d.abs();
            if d.is_positive() {
                pp[i][i] = Gq::one();
            } else {
                pm[i][i] = Gq::one();
            }
        }
        (pp, pm, norm1)
    } else if n == 2 {
        let (a, d, b) = (&delta[0][0].re, &delta[1][1].re, &delta[0][1]);
        let tr = a + d;
        let det = a * d - b.norm_sq();
        let disc = &tr * &tr - det * Q::from_integer(4.into());
        let Some(s) = rational_sqrt(&disc) else {
            return refuse(
                RefusalCode::Unbounded,
                format!("Characteristic polynomial discriminant {disc} is not a rational square"),
            );
        };
        let lam_plus = (&tr + &s) / &two;
        let lam_minus = (&tr - &s) / &two;
        let norm1 = lam_plus.abs() + lam_minus.abs();
        let (pp, pm) = if lam_plus.is_positive() && lam_minus.is_negative() {
            let shift = gmat_sub(&delta, &gmat_scale(&Gq::real(lam_minus.clone()), &eye)?)?;
            let pp = gmat_scale(&Gq::real(Q::one() / (&lam_plus - &lam_minus)), &shift)?;
            let pm = gmat_sub(&eye, &pp)?;
            (pp, pm)
        } else if lam_plus.is_positive() {
            (eye.clone(), gmat_zeros(2, 2))
        } else {
            (gmat_zeros(2, 2), eye.clone())
        };
        (pp, pm, norm1)
    } else {
        return refuse(
            RefusalCode::Unbounded,
            format!("Higher dimension non-diagonal state discrimination needs an eigensystem solver (dim={n})"),
        );
    };

    Ok(HelstromCertificate {
        p: p.clone(),
        rho: rho.to_vec(),
        sigma: sigma.to_vec(),
        delta,
        pi_plus,
        pi_minus,
        p_succ: (Q::one() + norm1) / &two,
        trace_distance: tr_dist,
    })
}

pub fn verify_helstrom_certificate(cert: &HelstromCertificate) -> Outcome<bool> {
    let mismatch = |m: String| refuse(RefusalCode::CertificateMismatch, m);
    let p = &cert.p;
    if p.is_negative() || p > &Q::one() {
        return mismatch(format!("Prior p must lie in [0, 1], got {p}"));
    }
    let n = cert.rho.len();
    let all = [
        &cert.rho,
        &cert.sigma,
        &cert.delta,
        &cert.pi_plus,
        &cert.pi_minus,
    ];
    if n == 0 || all.iter().any(|m| square(m, "cert").ok() != Some(n)) {
        return mismatch("Certificate matrices must be square of identical dimension".into());
    }
    if !gmat_is_density_matrix(&cert.rho) || !gmat_is_density_matrix(&cert.sigma) {
        return mismatch(
            "States rho and sigma must be valid density matrices (Hermitian, PSD, trace 1)".into(),
        );
    }
    let eye = gmat_eye(n);
    if gmat_add(&cert.pi_plus, &cert.pi_minus)? != eye {
        return mismatch("Pi_+ + Pi_- != I".into());
    }
    if !gmat_is_hermitian(&cert.pi_plus) || !gmat_is_hermitian(&cert.pi_minus) {
        return mismatch("Projectors must be Hermitian".into());
    }
    if !gmat_is_psd(&cert.pi_plus) || !gmat_is_psd(&cert.pi_minus) {
        return mismatch("Measurement operators Pi_+ and Pi_- must be positive semidefinite".into());
    }
    let expected_delta = helstrom_delta(p, &cert.rho, &cert.sigma)?;
    if cert.delta != expected_delta {
        return mismatch(
            "Certificate delta does not match reconstructed p * rho - (1 - p) * sigma".into(),
        );
    }
    let p_primal = trace_product_re(&cert.pi_plus, &cert.rho)? * p
        + trace_product_re(&cert.pi_minus, &cert.sigma)? * (Q::one() - p);
    if p_primal != cert.p_succ {
        return mismatch(format!(
            "Primal value {p_primal} does not match cert.p_succ {}",
            cert.p_succ
        ));
    }
    let pi_p_delta = gmat_mul(&cert.pi_plus, &expected_delta)?;
    if pi_p_delta != gmat_mul(&expected_delta, &cert.pi_plus)? {
        return mismatch(
            "Measurement operator Pi_+ does not commute with Helstrom operator Delta".into(),
        );
    }
    let neg_pi_m_delta = gmat_scale(&Gq::int(-1), &gmat_mul(&cert.pi_minus, &expected_delta)?)?;
    if !gmat_is_psd(&pi_p_delta) || !gmat_is_psd(&neg_pi_m_delta) {
        return mismatch(
            "Measurement operators do not satisfy spectral optimality (Pi_+ Delta >= 0 and -Pi_- Delta >= 0)"
                .into(),
        );
    }
    let recomputed = trace_distance(&cert.rho, &cert.sigma)
        .map_err(|r| super::core::refusal(RefusalCode::CertificateMismatch, r.message))?;
    if cert.trace_distance != recomputed {
        return mismatch(format!(
            "Trace distance {} does not match exact 1/2 ||rho - sigma||_1 = {recomputed}",
            cert.trace_distance
        ));
    }
    let optimum = compute_helstrom_bound(&cert.rho, &cert.sigma, p)
        .map_err(|r| super::core::refusal(RefusalCode::CertificateMismatch, r.message))?;
    if cert.p_succ != optimum.p_succ {
        return mismatch(format!(
            "Suboptimal success probability {} != optimal Helstrom bound {}",
            cert.p_succ, optimum.p_succ
        ));
    }
    Ok(true)
}
