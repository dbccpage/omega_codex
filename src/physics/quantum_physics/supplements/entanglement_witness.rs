//! Partial transpose, a decomposable entanglement witness for two qubits, and a
//! checker for witnesses of the form `W = P^{T_B}` with `P >= 0`.
//!
//! Port of `code/python/src/wdp/quantum_supplements/entanglement_witness.py`. The index
//! map of [`partial_transpose_b`] is the one in anomalon
//! `omega_engine/crates_rs/omega_linear_algebra/src/tensor/partial_transpose.rs` at
//! revision `cdbd787a9f` (`(a,b;c,d) -> (a,d;c,b)`), adapted to `Vec` rows over `Q(i)`.
//!
//! What [`construct_entanglement_witness`] does: for `d_A = d_B = 2` it looks at the two
//! 2x2 blocks of `rho^{T_B}` on indices `{0, 3}` and `{1, 2}`. When a block has a
//! rational discriminant and a negative smaller eigenvalue `lambda`, it takes the
//! rank-one projector `P` onto that eigenvector and returns `W = P^{T_B}`, with
//! `Tr(W rho) = Tr(P rho^{T_B}) = lambda < 0`. Such a `W` is a valid witness for any
//! `rho`, since `Tr(W sigma) = Tr(P sigma^{T_B}) >= 0` for every separable `sigma`.
//! When no block qualifies the result carries no witness. That is not a separability
//! verdict: the search covers only these two blocks and rational eigenvalues, so it is
//! complete only for states whose partial transpose is block diagonal on them
//! (X-shaped states).
//!
//! Changed from the Python: when nothing was found the Python returned
//! `witness_w = rho^{T_B}` and `entangled_value = 0`, which are not a witness and its
//! value. Here [`EntanglementWitnessCertificate::witness`] is `None` instead.
//!
//! [`verify_entanglement_witness`] checks: `rho` positive semidefinite; `W` Hermitian;
//! `Tr(W rho) < 0`; `W_kk >= 0`; and `W = P^{T_B}` with `P >= 0`, where `P` is the
//! supplied certificate or else `W^{T_B}`. The last condition makes `W` nonnegative on
//! every separable state.

use num_traits::{One, Signed};

use super::core::{rational_sqrt, refuse, shape, square, GMatrix, Gq, Outcome, RefusalCode, Q};
use super::linalg_utils::{gmat_is_hermitian, gmat_is_psd, gmat_zeros, trace_product_re};

/// Partial transpose on the second factor of `C^{d_A} (x) C^{d_B}` (basis index
/// `i_A * d_B + i_B`).
pub fn partial_transpose_b(rho: &[Vec<Gq>], da: usize, db: usize) -> Outcome<GMatrix> {
    let dim = da * db;
    let (r, c) = shape(rho, "rho")?;
    if r != dim || c != dim {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Matrix dimension {r}x{c} must match da * db = {dim}"),
        );
    }
    Ok((0..dim)
        .map(|row| {
            (0..dim)
                .map(|col| {
                    let (a, b, cc, d) = (row / db, row % db, col / db, col % db);
                    rho[a * db + d][cc * db + b].clone()
                })
                .collect()
        })
        .collect())
}

/// A constructed witness and the positive certificate it came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntanglementWitness {
    /// `W = P^{T_B}`.
    pub w: GMatrix,
    /// `P >= 0` (a rank-one projector).
    pub ppt_psd_witness: GMatrix,
    /// `Tr(W rho)`, strictly negative.
    pub value: Q,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntanglementWitnessCertificate {
    pub rho: GMatrix,
    pub rho_pt: GMatrix,
    pub separable_bound: Q,
    pub witness: Option<EntanglementWitness>,
}

impl EntanglementWitnessCertificate {
    /// True when a witness with negative value was constructed.
    pub fn is_entangled(&self) -> bool {
        self.witness.is_some()
    }
}

pub fn construct_entanglement_witness(
    rho: &[Vec<Gq>],
    da: usize,
    db: usize,
) -> Outcome<EntanglementWitnessCertificate> {
    if da == 0 || db == 0 {
        return refuse(RefusalCode::InvalidInput, "da and db must be positive");
    }
    let dim = da * db;
    let n = square(rho, "rho")?;
    if n != dim {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Matrix dimension {n} does not match da*db = {dim}"),
        );
    }
    if !gmat_is_hermitian(rho) {
        return refuse(RefusalCode::InvalidInput, "Density matrix must be Hermitian");
    }
    let rho_pt = partial_transpose_b(rho, da, db)?;
    let mut witness = None;

    if da == 2 && db == 2 {
        let two = Q::from_integer(2.into());
        let four = Q::from_integer(4.into());
        // (lambda_minus, lambda_plus, s, i, j)
        let mut best: Option<(Q, Q, Q, usize, usize)> = None;
        for (i, j) in [(0usize, 3usize), (1, 2)] {
            let (a, d, b) = (&rho_pt[i][i].re, &rho_pt[j][j].re, &rho_pt[i][j]);
            let disc = (a - d) * (a - d) + &four * b.norm_sq();
            if let Some(s) = rational_sqrt(&disc).filter(|s| s.is_positive()) {
                let lam_plus = (a + d + &s) / &two;
                let lam_minus = (a + d - &s) / &two;
                if lam_minus.is_negative() && best.as_ref().is_none_or(|bst| lam_minus < bst.0) {
                    best = Some((lam_minus, lam_plus, s, i, j));
                }
            }
        }
        if let Some((_, lam_plus, s, i, j)) = best {
            let inv_s = Q::one() / &s;
            let (a, d, b) = (&rho_pt[i][i].re, &rho_pt[j][j].re, &rho_pt[i][j]);
            let mut p = gmat_zeros(4, 4);
            p[i][i] = Gq::real((&lam_plus - a) * &inv_s);
            p[j][j] = Gq::real((&lam_plus - d) * &inv_s);
            p[i][j] = (-b).scale(&inv_s);
            p[j][i] = (-b.conj()).scale(&inv_s);
            let w = partial_transpose_b(&p, 2, 2)?;
            let value = trace_product_re(&w, rho)?;
            if value.is_negative() {
                witness = Some(EntanglementWitness {
                    w,
                    ppt_psd_witness: p,
                    value,
                });
            }
        }
    }

    Ok(EntanglementWitnessCertificate {
        rho: rho.to_vec(),
        rho_pt,
        separable_bound: Q::from_integer(0.into()),
        witness,
    })
}

pub fn verify_entanglement_witness(
    rho: &[Vec<Gq>],
    w: &[Vec<Gq>],
    da: usize,
    db: usize,
    ppt_psd_witness: Option<&[Vec<Gq>]>,
) -> Outcome<bool> {
    let mismatch = |m: String| refuse(RefusalCode::CertificateMismatch, m);
    let dim = da * db;
    let (rr, rc) = shape(rho, "rho")?;
    if da == 0 || db == 0 || rr != dim || rc != dim {
        return refuse(
            RefusalCode::InvalidInput,
            format!("State rho dimension must match da*db = {dim}"),
        );
    }
    let (wr, wc) = shape(w, "W")?;
    if wr != dim || wc != dim {
        return mismatch(format!("Witness W dimension must match da*db = {dim}"));
    }
    if !gmat_is_hermitian(w) {
        return mismatch("Witness W must be Hermitian".into());
    }
    if !gmat_is_psd(rho) {
        return mismatch("State rho must be Hermitian positive semidefinite".into());
    }
    let val = trace_product_re(w, rho)?;
    if !val.is_negative() {
        return mismatch(format!("Witness value Tr(W rho) = {val} is not strictly negative"));
    }
    for ia in 0..da {
        for ib in 0..db {
            let k = ia * db + ib;
            if w[k][k].re.is_negative() {
                return mismatch(format!(
                    "Witness is negative on separable state |{ia}{ib}>: {}",
                    w[k][k].re
                ));
            }
        }
    }
    let p = match ppt_psd_witness {
        Some(p) => p.to_vec(),
        None => partial_transpose_b(w, da, db)?,
    };
    let reconstructed = partial_transpose_b(&p, da, db)
        .map_err(|r| super::core::refusal(RefusalCode::CertificateMismatch, r.message))?;
    if reconstructed != w {
        return mismatch("PPT certificate mismatch: partial_transpose_b(P) != W".into());
    }
    if !gmat_is_psd(&p) {
        return mismatch(
            "Witness W does not admit a positive semidefinite PPT certificate P >= 0 with W = P^{T_B}; negative on separable state"
                .into(),
        );
    }
    Ok(true)
}
