//! Chapter 5: connection Laplacians over Q(i), commutator traces, the discrete Wigner
//! value at the origin, and the complete-MUB projector identity for a qubit.
//!
//! Port of `ch05_quantum_carriers.py` (reconstructed from the Python), with these
//! replacements of non-computations:
//! - PSD: Python reported PSD whenever all weights were nonnegative, which is only
//!   sufficient when every transport has |U| = 1, and it never checked that; it also
//!   used vertex labels directly as matrix indices. This port maps labels to indices
//!   and decides PSD exactly by Hermitian Schur-complement elimination over Q(i).
//! - Commutator: Python compared the literal 0 with dim * c, and returned true for
//!   c = 0. [`commutator_trace`] computes tr(AB - BA) for given matrices, and
//!   [`commutator_trace_obstruction`] reports whether dim * c != 0.
//! - Wigner: Python returned the literal -1/3 and ignored `dim`. [`wigner_origin_value`]
//!   computes W(0, 0) = tr(rho P)/d with P the parity x -> -x mod d (the
//!   Wootters-Gibbons phase-point operator at the origin for odd d); the fixture is
//!   psi = (0, 1, -1)/sqrt(2) in d = 3, whose rho is rational.
//! - MUB: Python checked (d+1)/d == 1/d + 1, a scalar identity true for every d. The
//!   d = 3 projectors need cube roots of unity, outside Q(i); this port computes
//!   sum_b sum_k tr(rho P_bk) P_bk = rho + tr(rho) I for the three qubit Pauli bases,
//!   whose projectors lie in Q(i).
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::{One, Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{
    invalid, mismatch, rat, require_square, rint, GMatrix, GaussianRational, Outcome, Rat, Value,
};

/// Hermitian test and exact PSD test of a square matrix over Q(i).
/// PSD is reported false for a non-Hermitian matrix.
pub fn hermitian_psd(m: &GMatrix) -> (bool, bool) {
    let n = m.len();
    let hermitian = (0..n).all(|i| (0..n).all(|j| m[i][j] == m[j][i].conj()));
    if !hermitian {
        return (false, false);
    }
    let mut a = m.clone();
    for k in 0..n {
        let p = a[k][k].re.clone();
        if p.is_negative() {
            return (true, false);
        }
        if p.is_zero() {
            if (k + 1..n).any(|j| !a[k][j].is_zero()) {
                return (true, false);
            }
            continue;
        }
        let inv = Rat::one() / &p;
        for i in k + 1..n {
            let f = a[i][k].scale(&inv);
            for j in k + 1..n {
                let t = &f * &a[k][j];
                a[i][j] = &a[i][j] - &t;
            }
        }
    }
    (true, true)
}

/// Builds L with L[u][u] = sum of incident weights and L[u][v] = -w U(u,v),
/// L[v][u] = -w conj(U(u,v)) (defaults: w = 1, U = 1), then returns
/// (Hermitian, PSD) by [`hermitian_psd`].
pub fn connection_laplacian_hermitian_psd(
    vertices: &[i64],
    edges: &[(i64, i64)],
    transports: &BTreeMap<(i64, i64), GaussianRational>,
    weights: &BTreeMap<(i64, i64), Rat>,
) -> Outcome<(bool, bool)> {
    let idx: BTreeMap<i64, usize> = vertices.iter().enumerate().map(|(i, v)| (*v, i)).collect();
    let n = vertices.len();
    let mut m: GMatrix = vec![vec![GaussianRational::zero(); n]; n];
    let mut deg = vec![Rat::zero(); n];
    for &(u, v) in edges {
        let (Some(&iu), Some(&iv)) = (idx.get(&u), idx.get(&v)) else {
            return Err(invalid(format!("Edge ({u}, {v}) names an unknown vertex")));
        };
        let w = weights.get(&(u, v)).cloned().unwrap_or_else(Rat::one);
        deg[iu] += &w;
        deg[iv] += &w;
        let t = transports
            .get(&(u, v))
            .cloned()
            .unwrap_or_else(GaussianRational::one);
        m[iu][iv] = t.scale(&-w.clone());
        m[iv][iu] = t.conj().scale(&-w);
    }
    for i in 0..n {
        m[i][i] = GaussianRational::from_rat(deg[i].clone());
    }
    Ok(hermitian_psd(&m))
}

/// tr(AB - BA) for square rational matrices of equal size.
pub fn commutator_trace(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Outcome<Rat> {
    let n = require_square(a, "a")?;
    if require_square(b, "b")? != n {
        return Err(invalid("Commutator operands must have the same size"));
    }
    let mut t = Rat::zero();
    for i in 0..n {
        for k in 0..n {
            t += &a[i][k] * &b[k][i] - &b[i][k] * &a[k][i];
        }
    }
    Ok(t)
}

/// Whether tr(c I_dim) = dim * c is nonzero, so that c I cannot be a commutator
/// (every commutator has trace 0). Refuses dim <= 0.
pub fn commutator_trace_obstruction(dim: i64, c: &Rat) -> Outcome<bool> {
    if dim <= 0 {
        return Err(invalid("Dimension must be positive"));
    }
    Ok(!(rint(dim) * c).is_zero())
}

/// W(0, 0) = tr(rho P) / d with P|x> = |-x mod d>.
pub fn wigner_origin_value(rho: &[Vec<Rat>]) -> Outcome<Rat> {
    let d = require_square(rho, "rho")?;
    let tr = (0..d).fold(Rat::zero(), |acc, x| acc + &rho[x][(d - x) % d]);
    Ok(tr / rint(d as i64))
}

/// Result of [`discrete_wigner_signed_valuation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WignerValuation {
    pub dimension: usize,
    pub wigner_origin_value: Rat,
    pub has_negative_quasiprobability: bool,
}

/// W(0, 0) for rho = |psi><psi|, psi = (0, 1, -1)/sqrt(2), d = 3.
pub fn discrete_wigner_signed_valuation() -> Outcome<WignerValuation> {
    let h = rat(1, 2);
    let rho = vec![
        vec![rint(0), rint(0), rint(0)],
        vec![rint(0), h.clone(), -h.clone()],
        vec![rint(0), -h.clone(), h],
    ];
    let w = wigner_origin_value(&rho)?;
    Ok(WignerValuation {
        dimension: 3,
        has_negative_quasiprobability: w.is_negative(),
        wigner_origin_value: w,
    })
}

fn g(re: Rat, im: Rat) -> GaussianRational {
    GaussianRational::new(re, im)
}

/// The six rank-one projectors of the Z, X, Y eigenbases of a qubit, by basis.
pub fn qubit_mub_projectors() -> Vec<[[[GaussianRational; 2]; 2]; 2]> {
    let (z, o, h) = (rint(0), rint(1), rat(1, 2));
    let r = |x: &Rat| g(x.clone(), rint(0));
    vec![
        [
            [[r(&o), r(&z)], [r(&z), r(&z)]],
            [[r(&z), r(&z)], [r(&z), r(&o)]],
        ],
        [
            [[r(&h), r(&h)], [r(&h), r(&h)]],
            [[r(&h), r(&-h.clone())], [r(&-h.clone()), r(&h)]],
        ],
        [
            [[r(&h), g(z.clone(), -h.clone())], [g(z.clone(), h.clone()), r(&h)]],
            [[r(&h), g(z.clone(), h.clone())], [g(z.clone(), -h.clone()), r(&h)]],
        ],
    ]
}

/// Computes sum_b sum_k tr(rho P_bk) P_bk over the three qubit MUBs and compares it
/// with rho + tr(rho) I.
pub fn mub_rank1_projector_sum_identity_qubit(rho: &[[GaussianRational; 2]; 2]) -> bool {
    let mut lhs = [[GaussianRational::zero(), GaussianRational::zero()], [
        GaussianRational::zero(),
        GaussianRational::zero(),
    ]];
    for basis in qubit_mub_projectors() {
        for p in basis.iter() {
            let mut tr = GaussianRational::zero();
            for i in 0..2 {
                for k in 0..2 {
                    tr = &tr + &(&rho[i][k] * &p[k][i]);
                }
            }
            for i in 0..2 {
                for j in 0..2 {
                    lhs[i][j] = &lhs[i][j] + &(&tr * &p[i][j]);
                }
            }
        }
    }
    let tr_rho = &rho[0][0] + &rho[1][1];
    (0..2).all(|i| {
        (0..2).all(|j| {
            let mut rhs = rho[i][j].clone();
            if i == j {
                rhs = &rhs + &tr_rho;
            }
            lhs[i][j] == rhs
        })
    })
}

/// Laplacian on one edge with U = i (Hermitian, PSD), the commutator obstruction at
/// d = 3, the Wigner fixture, and the qubit MUB identity at rho = diag(1/3, 2/3) plus
/// an off-diagonal coherence.
pub fn evaluate_ch05() -> Outcome<ChapterReport> {
    let transports: BTreeMap<(i64, i64), GaussianRational> =
        [((0, 1), GaussianRational::from_ints(0, 1))].into_iter().collect();
    let weights: BTreeMap<(i64, i64), Rat> = [((0, 1), rint(1))].into_iter().collect();
    let (herm, psd) = connection_laplacian_hermitian_psd(&[0, 1], &[(0, 1)], &transports, &weights)?;
    if !(herm && psd) {
        return Err(mismatch("Connection Laplacian failed Hermitian or PSD condition"));
    }
    let comm = commutator_trace_obstruction(3, &rint(1))?;
    if !comm {
        return Err(mismatch("Commutator trace obstruction failed"));
    }
    let wigner = discrete_wigner_signed_valuation()?;
    if !wigner.has_negative_quasiprobability {
        return Err(mismatch(
            "Discrete Wigner valuation did not exhibit negative quasiprobability",
        ));
    }
    let rho = [
        [g(rat(1, 3), rint(0)), g(rat(1, 6), rat(-1, 5))],
        [g(rat(1, 6), rat(1, 5)), g(rat(2, 3), rint(0))],
    ];
    let mub = mub_rank1_projector_sum_identity_qubit(&rho);
    if !mub {
        return Err(mismatch("MUB projector sum identity failed"));
    }
    Ok(report([
        ("chapter", Value::from(5i64)),
        ("laplacian_hermitian", Value::from(herm)),
        ("laplacian_psd", Value::from(psd)),
        ("commutator_trace_obstruction", Value::from(comm)),
        ("wigner_negative_valuation", Value::from(wigner.wigner_origin_value)),
        ("mub_projector_sum_identity_qubit", Value::from(mub)),
    ]))
}
