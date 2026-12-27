//! Short checks ported from seven one-function Python modules in
//! `code/python/src/wdp/quantum_supplements/`: `car_response.py`, `frame_rigidity.py`,
//! `hermitianization.py`, `interference.py`, `phase_boundary.py`, `state_effect.py` and
//! `trotter_filter.py`. Each doc comment says what the function checks; several are
//! narrower than their Python module names.
//!
//! [`sorkin_i3_from_amplitudes`] is not in the Python. It is adapted from
//! `verify_sorkin_i3_cancellation` in theory_of_finite_quantum_mechanics
//! `code/rust/src/wdp/bridges.rs` at revision `e45ed2e13`, extended from real to
//! Gaussian-rational amplitudes.

use num_traits::{Signed, Zero};

use super::core::{refuse, shape, square, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{gmat_dagger, gmat_eye, gmat_is_hermitian, gmat_mul, trace_product_re};

/// `car_response.py`: accept when the rows of `basis` are orthonormal (`B B^dagger = I`).
/// The rows form a basis only when `basis` is square. Nothing here concerns
/// canonical anticommutation relations, despite the module name.
pub fn verify_orthogonal_basis(basis: &[Vec<Gq>]) -> Outcome<bool> {
    let (n, _) = shape(basis, "basis")?;
    if gmat_mul(basis, &gmat_dagger(basis)?)? != gmat_eye(n) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Basis vectors are not mutually orthonormal",
        );
    }
    Ok(true)
}

/// `frame_rigidity.py`: accept when all given scalars are equal (and there is at
/// least one). It does not construct or test a ray-preserving map.
pub fn verify_frame_rigidity(scalars: &[Gq]) -> Outcome<bool> {
    let Some(first) = scalars.first() else {
        return refuse(RefusalCode::InvalidInput, "Scalars cannot be empty");
    };
    for s in &scalars[1..] {
        if s != first {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Scalar mismatch in projective frame: {s} != {first}"),
            );
        }
    }
    Ok(true)
}

/// `hermitianization.py`: accept when `M = M^dagger`.
pub fn verify_sesquilinear_symmetry(m: &[Vec<Gq>]) -> Outcome<bool> {
    shape(m, "M")?;
    if !gmat_is_hermitian(m) {
        return refuse(RefusalCode::CertificateMismatch, "Matrix fails conjugate symmetry");
    }
    Ok(true)
}

/// `interference.py`: `I3 = P(ABC) - P(AB) - P(BC) - P(AC) + P(A) + P(B) + P(C)` from
/// the seven given numbers. It evaluates the expression; it does not check that the
/// numbers are probabilities.
#[allow(clippy::too_many_arguments)]
pub fn evaluate_sorkin_i3(
    p_abc: &Q,
    p_ab: &Q,
    p_bc: &Q,
    p_ac: &Q,
    p_a: &Q,
    p_b: &Q,
    p_c: &Q,
) -> Q {
    p_abc - p_ab - p_bc - p_ac + p_a + p_b + p_c
}

/// `I3` when each `P(S) = |sum_{i in S} psi_i|^2` (squared-modulus readout). Returns the
/// value; the Born form makes it zero, and the tests check that on examples.
pub fn sorkin_i3_from_amplitudes(psi: &[Gq; 3]) -> Q {
    let p = |idx: &[usize]| -> Q { idx.iter().fold(Gq::zero(), |acc, &i| &acc + &psi[i]).norm_sq() };
    evaluate_sorkin_i3(
        &p(&[0, 1, 2]),
        &p(&[0, 1]),
        &p(&[1, 2]),
        &p(&[0, 2]),
        &p(&[0]),
        &p(&[1]),
        &p(&[2]),
    )
}

/// `phase_boundary.py`: `sum_i (p[i+1] - p[i])` over a path of at least two vertices.
/// It equals `p[last] - p[0]` for every input (the sum telescopes), so the refusal
/// branch of the Python is unreachable and is kept only as a consistency check.
pub fn verify_phase_boundary_telescoping(phases: &[Q]) -> Outcome<Q> {
    if phases.len() < 2 {
        return refuse(RefusalCode::InvalidInput, "Path requires at least 2 vertices");
    }
    let total: Q = phases.windows(2).map(|w| &w[1] - &w[0]).sum();
    if total != &phases[phases.len() - 1] - &phases[0] {
        return refuse(RefusalCode::CertificateMismatch, "Path cochain fails to telescope");
    }
    Ok(total)
}

/// `state_effect.py`: accept when each `Re Tr(E_i rho) >= 0` and they sum to one. It
/// checks `rho` and each `E_i` Hermitian and of one size; it does not check `rho >= 0`
/// or `E_i >= 0`, only the probabilities on this `rho`.
pub fn verify_state_effect_readout(rho: &[Vec<Gq>], povm: &[Vec<Vec<Gq>>]) -> Outcome<bool> {
    let n = square(rho, "rho")?;
    if !gmat_is_hermitian(rho) {
        return refuse(RefusalCode::InvalidInput, "State must be Hermitian");
    }
    let mut total = Q::zero();
    for (i, e) in povm.iter().enumerate() {
        if square(e, "effect")? != n || !gmat_is_hermitian(e) {
            return refuse(
                RefusalCode::InvalidInput,
                format!("Effect {i} must be Hermitian of the state's dimension"),
            );
        }
        let p = trace_product_re(e, rho)?;
        if p.is_negative() {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Negative probability at effect {i}: {p}"),
            );
        }
        total += p;
    }
    if total != Q::from_integer(1.into()) {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("Probabilities sum to {total} != 1"),
        );
    }
    Ok(true)
}

/// `trotter_filter.py`: returns `2 a b`, the right-hand side of
/// `||AB - BA||_1 <= 2 ||A||_1 ||B||_1` for given norms `a`, `b`. No commutator is
/// formed and no inequality is checked. Added: negative norms are refused.
pub fn verify_trotter_pair_normalization(norm_a: &Q, norm_b: &Q) -> Outcome<Q> {
    if norm_a.is_negative() || norm_b.is_negative() {
        return refuse(RefusalCode::InvalidInput, "Norms must be nonnegative");
    }
    Ok(Q::from_integer(2.into()) * norm_a * norm_b)
}
