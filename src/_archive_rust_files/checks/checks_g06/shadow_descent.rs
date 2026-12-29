//! Exact check of classical population shadows of finite channels, the measure-and-prepare
//! lift, phase averaging as dephasing, the decoherence functional and the Gaussian preimages
//! of simplex points. Every figure is FINITE_COMPUTATION over exact rationals (`BigRational`)
//! and Gaussian rationals (pairs of them). A float entry is representable in the input type
//! `X` only so that it can be refused.
//!
//! Sources (read-only references, reconstructed from the stated claims; nothing is copied):
//! TFQM 127b1519ded2786543d727ecb666dcdf079c1795 (finite_quantum_foundations_proofs.md 3.3,
//! 3.4; tfq_2611_qi_classical_channel_lift.md; qm_122 4.1, 4.2; qm_043) and PFP
//! 8050c66900899771766f33e8f5fdd200b7dd9120, code/rust/core_quantum_physics
//! (population_shadow.rs, phase_averaged_shadow.rs, phase_blind_quotient.rs and the channel,
//! representation, measurement and superposition tests).
//!
//! Conventions. A channel is a weighted Kraus family [(w_k, A_k)] with w_k >= 0 rational and
//! A_k a matrix over Q(i): Phi(rho) = sum_k w_k A_k rho A_k*. It is admitted only if it is
//! trace preserving (sum_k w_k A_k* A_k = I, checked). Its population shadow is the
//! column-stochastic kernel K(j|i) = sum_k w_k |<j|A_k|i>|^2. The Choi matrix is
//! J = sum_(g,g') |g><g'| (x) Phi(|g><g'|), and K(h|g) is its diagonal entry at (g,h).
//!
//! Cases (valid controls; each compares a computed value against a literal expected value):
//!  1. shadow_does_not_fix_channel: Hadamard, completely depolarising and Hadamard-then-
//!     dephasing share K = J/2 and act differently on |0><0| or |+><+|; bit flip and bit flip
//!     then dephasing share the swap kernel; identity and dephasing share the identity kernel.
//!  2. shadow_is_choi_diagonal (five channels) and shadow_depends_on_basis (bit flip).
//!  3. composition_defect: R = [[3,-4],[4,3]]/5 then R^T is the identity channel while
//!     K(R^T)K(R) = [[337,288],[288,337]]/625; K_H K_H = K_H while K of H then H is I; the
//!     defect vanishes for the one tested pair with a permutation first.
//!  4. measure_prepare_lift: for K = (9/25, 16/25 | 0, 1) the Kraus operators sqrt(K(j|i))|j><i|
//!     are rational, trace preserving, have shadow K and Choi diag(9,16,0,25)/25, and erase
//!     coherence; for one 3 x 3 kernel the Choi-diagonal lift has a diagonal, exactly PSD Choi
//!     matrix with partial trace I and shadow K; the lift tensored with the identity on a
//!     qubit has a PSD Choi matrix and is trace preserving, while the signed column shear
//!     [[2,1],[-1,0]] tensored with the identity is not CP.
//!  5. amplitude_damping_shadow: decay probability 16/25 pushes (1, -1) to (9/25, -9/25),
//!     l1 norm 18/25.
//!  6. stochastic_l1_contraction_box: three 3 x 3 kernels on the 125 integer vectors in
//!     {-2..2}^3; contraction everywhere, strict somewhere for the two non-permutation kernels.
//!  7. phase_average_dephasing: summing D rho D* over all diagonal D with entries in {1,-1}
//!     or {1,i,-1,-i} equals |G|^n diag(rho) on every matrix unit for n = 1, 2, 3; one common
//!     phase keeps the cross term 96 at amplitudes (3, 4); diag(L A R) = L diag(A) R and
//!     Tr(diag(A) B) = Tr(A diag(B)) on one fixture each.
//!  8. decoherence_functional: D_jk = Tr(C_j rho C_k*) on integer fixtures (D = [[2,1],[1,3]],
//!     grouped weight 7, residual 2); z* D z = Tr(A rho A*) with A = sum_j conj(z_j) C_j and
//!     not with sum_j z_j C_j; trace 3 without completeness; (i b)^2 = -b^2.
//!  9. simplex_preimages: (1/4, 3/4) has no preimage in Q(i)^2, (1/3, 2/3) has a Gaussian
//!     preimage and none in Q^2. Existence is decided by the two-squares criterion; no lift is
//!     constructed, and one stated lift (i/3, (1+i)/3) is checked to project to (1/3, 2/3).
//!
//! Refusals (adversarial controls, each must return a `Refusal`): a leaky Kraus family, a
//! signed kernel offered for either CP lift, a float entry, a phase list with a non-unit, a
//! forged shadow, a forged dephasing claim for the trivial phase group, and a vector that is
//! not a probability vector.
//!
//! Not checked: anything beyond these finite matrices; no claim over the reals or the complex
//! numbers; the continuous Haar average is not computed. Lean counterparts are in
//! lean4/WitnessedDifference/ShadowPhaseBlindDescent.lean.

use crate::jobj;
use crate::pyjson::J;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;

/// An input or a claim was rejected.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal(pub String);

fn refuse<T>(msg: impl Into<String>) -> Result<T, Refusal> {
    Err(Refusal(msg.into()))
}

pub fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn qf(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

fn frac_repr(x: &Q) -> String {
    format!("Fraction({}, {})", x.numer(), x.denom())
}

// ---------------------------------------------------------------- exact carriers
/// A supplied scalar. `Float` exists only to be refused.
#[derive(Clone, Debug, PartialEq)]
pub enum X {
    Int(i64),
    Frac(Q),
    Float(f64),
}

impl X {
    fn repr(&self) -> String {
        match self {
            X::Int(i) => i.to_string(),
            X::Frac(x) => frac_repr(x),
            X::Float(f) => format!("{f:?}"),
        }
    }
}

impl From<i64> for X {
    fn from(n: i64) -> X {
        X::Int(n)
    }
}

impl From<Q> for X {
    fn from(x: Q) -> X {
        X::Frac(x)
    }
}

/// The exact rational value of a supplied scalar, or a refusal.
pub fn exact(x: &X) -> Result<Q, Refusal> {
    match x {
        X::Int(i) => Ok(q(*i)),
        X::Frac(f) => Ok(f.clone()),
        X::Float(_) => refuse(format!("entry {} is not an exact int or Fraction", x.repr())),
    }
}

/// A supplied matrix entry: a real scalar or a (re, im) pair.
#[derive(Clone, Debug, PartialEq)]
pub enum E {
    S(X),
    P(X, X),
}

/// An integer entry.
pub fn e(n: i64) -> E {
    E::S(X::Int(n))
}

/// A rational entry n/d.
pub fn ef(n: i64, d: i64) -> E {
    E::S(X::Frac(qf(n, d)))
}

/// A Gaussian integer entry re + im i.
pub fn ep(re: i64, im: i64) -> E {
    E::P(X::Int(re), X::Int(im))
}

/// Rows of integer entries.
pub fn ints(rows: &[&[i64]]) -> Vec<Vec<E>> {
    rows.iter().map(|r| r.iter().map(|n| e(*n)).collect()).collect()
}

/// An element re + im i of Q(i).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct G(pub Q, pub Q);

pub type M = Vec<Vec<G>>;
pub type Fam = Vec<(Q, M)>;
pub type Kernel = Vec<Vec<Q>>;

pub fn g(re: Q) -> G {
    G(re, Q::zero())
}

pub fn gi(n: i64) -> G {
    g(q(n))
}

pub fn gnorm(z: &G) -> Q {
    &z.0 * &z.0 + &z.1 * &z.1
}

pub fn gadd(z: &G, w: &G) -> G {
    G(&z.0 + &w.0, &z.1 + &w.1)
}

pub fn gmul(z: &G, w: &G) -> G {
    G(&z.0 * &w.0 - &z.1 * &w.1, &z.0 * &w.1 + &z.1 * &w.0)
}

pub fn gconj(z: &G) -> G {
    G(z.0.clone(), -&z.1)
}

fn z0() -> G {
    gi(0)
}

fn z1() -> G {
    gi(1)
}

fn zi() -> G {
    G(q(0), q(1))
}

fn gsum(items: impl IntoIterator<Item = G>) -> G {
    items.into_iter().fold(z0(), |acc, z| gadd(&acc, &z))
}

fn qsum(items: impl IntoIterator<Item = Q>) -> Q {
    items.into_iter().fold(Q::zero(), |acc, x| acc + x)
}

/// A matrix over Q(i) from supplied rows; refuses an inexact entry.
pub fn gm(rows: &[Vec<E>]) -> Result<M, Refusal> {
    rows.iter()
        .map(|row| {
            row.iter()
                .map(|entry| match entry {
                    E::S(x) => Ok(g(exact(x)?)),
                    E::P(re, im) => Ok(G(exact(re)?, exact(im)?)),
                })
                .collect()
        })
        .collect()
}

/// A matrix over Q(i) from integer rows.
pub fn gmi(rows: &[&[i64]]) -> M {
    rows.iter().map(|r| r.iter().map(|n| gi(*n)).collect()).collect()
}

/// A rational kernel from rows of (numerator, denominator).
pub fn kernel(rows: &[&[(i64, i64)]]) -> Kernel {
    rows.iter().map(|r| r.iter().map(|(n, d)| qf(*n, *d)).collect()).collect()
}

/// A rational kernel from integer rows.
pub fn kernel_i(rows: &[&[i64]]) -> Kernel {
    rows.iter().map(|r| r.iter().map(|n| q(*n)).collect()).collect()
}

fn as_supplied(k: &Kernel) -> Vec<Vec<X>> {
    k.iter().map(|r| r.iter().map(|x| X::Frac(x.clone())).collect()).collect()
}

pub fn dims(a: &M) -> (usize, usize) {
    (a.len(), a[0].len())
}

pub fn mmul(a: &M, b: &M) -> M {
    (0..a.len())
        .map(|i| (0..b[0].len()).map(|j| gsum((0..b.len()).map(|k| gmul(&a[i][k], &b[k][j])))).collect())
        .collect()
}

pub fn adj(a: &M) -> M {
    (0..a[0].len()).map(|j| (0..a.len()).map(|i| gconj(&a[i][j])).collect()).collect()
}

pub fn scale(c: &Q, a: &M) -> M {
    let c = g(c.clone());
    a.iter().map(|row| row.iter().map(|x| gmul(&c, x)).collect()).collect()
}

pub fn madd(a: &M, b: &M) -> M {
    a.iter().zip(b).map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| gadd(x, y)).collect()).collect()
}

pub fn eye(n: usize) -> M {
    (0..n).map(|i| (0..n).map(|j| if i == j { z1() } else { z0() }).collect()).collect()
}

/// The matrix unit |j><k| of size n.
pub fn unit(n: usize, j: usize, k: usize) -> M {
    (0..n).map(|r| (0..n).map(|c| if (r, c) == (j, k) { z1() } else { z0() }).collect()).collect()
}

pub fn zeros(n: usize, m: usize) -> M {
    vec![vec![z0(); m]; n]
}

pub fn trace(a: &M) -> G {
    gsum((0..a.len()).map(|i| a[i][i].clone()))
}

pub fn diag_part(a: &M) -> M {
    (0..a.len()).map(|i| (0..a.len()).map(|j| if i == j { a[i][j].clone() } else { z0() }).collect()).collect()
}

// ---------------------------------------------------------------- channels
/// Admit a weighted Kraus family of exact matrices; refuse negative weights or a leak.
pub fn channel_m(fam: Fam) -> Result<Fam, Refusal> {
    if fam.is_empty() {
        return refuse("empty Kraus family");
    }
    let n_in = dims(&fam[0].1).1;
    let mut tot = zeros(n_in, n_in);
    for (w, a) in &fam {
        if w.is_negative() {
            return refuse("negative Kraus weight");
        }
        tot = madd(&tot, &scale(w, &mmul(&adj(a), a)));
    }
    if tot != eye(n_in) {
        return refuse("Kraus family is not trace preserving");
    }
    Ok(fam)
}

/// Admit a weighted Kraus family [(w, A)] of supplied entries.
pub fn channel(family: &[(X, Vec<Vec<E>>)]) -> Result<Fam, Refusal> {
    if family.is_empty() {
        return refuse("empty Kraus family");
    }
    let mut fam = Vec::new();
    for (w, a) in family {
        fam.push((exact(w)?, gm(a)?));
    }
    channel_m(fam)
}

pub fn apply(fam: &Fam, rho: &M) -> M {
    let mut out: Option<M> = None;
    for (w, a) in fam {
        let t = scale(w, &mmul(&mmul(a, rho), &adj(a)));
        out = Some(match out {
            None => t,
            Some(acc) => madd(&acc, &t),
        });
    }
    out.expect("an admitted family is nonempty")
}

/// Column-stochastic K[j][i] = sum_k w_k |A_k[j][i]|^2.
pub fn shadow(fam: &Fam) -> Kernel {
    let (m, n) = dims(&fam[0].1);
    (0..m).map(|j| (0..n).map(|i| qsum(fam.iter().map(|(w, a)| w * gnorm(&a[j][i])))).collect()).collect()
}

/// Choi matrix J[(a, x), (b, y)] = phi(|a><b|)[x][y] of a linear map from n x n to m x m.
pub fn choi_of_map(phi: &dyn Fn(&M) -> Result<M, Refusal>, n: usize, m: usize) -> Result<M, Refusal> {
    let mut j = zeros(n * m, n * m);
    for a in 0..n {
        for b in 0..n {
            let blk = phi(&unit(n, a, b))?;
            for x in 0..m {
                for y in 0..m {
                    j[a * m + x][b * m + y] = blk[x][y].clone();
                }
            }
        }
    }
    Ok(j)
}

pub fn choi(fam: &Fam) -> M {
    let (m, n) = dims(&fam[0].1);
    choi_of_map(&|rho| Ok(apply(fam, rho)), n, m).expect("apply does not refuse")
}

/// Product of rational matrices.
pub fn rmul(a: &Kernel, b: &Kernel) -> Kernel {
    (0..a.len())
        .map(|i| (0..b[0].len()).map(|j| qsum((0..b.len()).map(|k| &a[i][k] * &b[k][j]))).collect())
        .collect()
}

fn isqrt_exact(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    let r = n.sqrt();
    if &r * &r == *n {
        Some(r)
    } else {
        None
    }
}

fn sqrt_q(x: &Q) -> Option<Q> {
    Some(Q::new(isqrt_exact(x.numer())?, isqrt_exact(x.denom())?))
}

/// Measure-and-prepare lift of a column-stochastic K with rational square roots.
pub fn lift(k: &[Vec<X>]) -> Result<Fam, Refusal> {
    let (m, n) = (k.len(), k[0].len());
    let mut kq: Kernel = Vec::new();
    for row in k {
        let mut out = Vec::new();
        for x in row {
            let v = exact(x)?;
            if v.is_negative() {
                return refuse("signed kernel: a negative entry has no CP lift");
            }
            out.push(v);
        }
        kq.push(out);
    }
    for i in 0..n {
        if !qsum((0..m).map(|j| kq[j][i].clone())).is_one() {
            return refuse("kernel column does not sum to one");
        }
    }
    let mut fam: Fam = Vec::new();
    for i in 0..n {
        for j in 0..m {
            let Some(r) = sqrt_q(&kq[j][i]) else {
                return refuse("entry is not a rational square; use the Choi-diagonal lift");
            };
            if !r.is_zero() {
                let mut a = zeros(m, n);
                a[j][i] = g(r);
                fam.push((q(1), a));
            }
        }
    }
    channel_m(fam)
}

/// Exact positive semidefiniteness of a Hermitian matrix over Q(i), by symmetric pivoting:
/// a negative pivot or a zero pivot with a nonzero row refutes it; a positive pivot is
/// eliminated by its Schur complement.
pub fn is_psd(a: &M) -> bool {
    let mut a = a.clone();
    if a.is_empty() || a != adj(&a) {
        return a.is_empty();
    }
    while !a.is_empty() {
        let d: Vec<Q> = (0..a.len()).map(|i| a[i][i].0.clone()).collect();
        if d.iter().any(|x| x.is_negative()) {
            return false;
        }
        let Some(piv) = d.iter().position(|x| x.is_positive()) else {
            return a.iter().all(|row| row.iter().all(|z| *z == z0()));
        };
        for i in 0..a.len() {
            if d[i].is_zero() && a[i].iter().any(|z| *z != z0()) {
                return false;
            }
        }
        let c = g(-d[piv].recip());
        let v: Vec<G> = (0..a.len()).map(|i| a[i][piv].clone()).collect();
        let keep: Vec<usize> = (0..a.len()).filter(|i| *i != piv).collect();
        a = keep
            .iter()
            .map(|&i| keep.iter().map(|&j| gadd(&a[i][j], &gmul(&c, &gmul(&v[i], &gconj(&v[j]))))).collect())
            .collect();
    }
    true
}

pub fn partial_trace_out(j: &M, n: usize, m: usize) -> M {
    (0..n).map(|a| (0..n).map(|b| gsum((0..m).map(|x| j[a * m + x][b * m + x].clone()))).collect()).collect()
}

/// phi (x) id_k applied to an (n k) x (n k) matrix, the first factor being the input of phi.
pub fn tensor_identity_apply(
    phi: &dyn Fn(&M) -> Result<M, Refusal>,
    n: usize,
    k: usize,
    rho: &M,
) -> Result<M, Refusal> {
    let mut res: Option<M> = None;
    for p in 0..k {
        for qq in 0..k {
            let blk: M = (0..n).map(|a| (0..n).map(|b| rho[a * k + p][b * k + qq].clone()).collect()).collect();
            let img = phi(&blk)?;
            let m = img.len();
            let out = res.get_or_insert_with(|| zeros(m * k, m * k));
            for x in 0..m {
                for y in 0..m {
                    out[x * k + p][y * k + qq] = img[x][y].clone();
                }
            }
        }
    }
    Ok(res.expect("k >= 1"))
}

fn kernel_repr(k: &[Vec<X>]) -> String {
    let rows: Vec<String> =
        k.iter().map(|r| format!("[{}]", r.iter().map(X::repr).collect::<Vec<_>>().join(", "))).collect();
    format!("[{}]", rows.join(", "))
}

/// Refuse a claimed population shadow that differs from the computed one.
pub fn claim_shadow(fam: &Fam, k: &[Vec<X>]) -> Result<bool, Refusal> {
    let got = shadow(fam);
    let mut claimed: Kernel = Vec::new();
    for row in k {
        claimed.push(row.iter().map(exact).collect::<Result<_, _>>()?);
    }
    if got != claimed {
        return refuse(format!(
            "claimed shadow {} differs from the computed shadow {}",
            kernel_repr(k),
            kernel_repr(&as_supplied(&got))
        ));
    }
    Ok(true)
}

/// The linear map with diagonal Choi matrix sum K(h|g) |g><g| (x) |h><h| (no sign check).
pub fn choi_diag_map(k: &Kernel, rho: &M) -> M {
    let (m, n) = (k.len(), k[0].len());
    (0..m)
        .map(|h| {
            (0..m)
                .map(|hh| {
                    if h == hh {
                        G(
                            qsum((0..n).map(|a| &k[h][a] * &rho[a][a].0)),
                            qsum((0..n).map(|a| &k[h][a] * &rho[a][a].1)),
                        )
                    } else {
                        z0()
                    }
                })
                .collect()
        })
        .collect()
}

/// `choi_diag_map`, refused for a kernel with a negative entry.
pub fn choi_diagonal_lift_apply(k: &[Vec<X>], rho: &M) -> Result<M, Refusal> {
    let mut kq: Kernel = Vec::new();
    for row in k {
        kq.push(row.iter().map(exact).collect::<Result<_, _>>()?);
    }
    if kq.iter().any(|row| row.iter().any(|x| x.is_negative())) {
        return refuse("signed kernel: Choi diagonal has a negative entry, not CP");
    }
    Ok(choi_diag_map(&kq, rho))
}

// ---------------------------------------------------------------- phase averages
/// A list of unit-modulus Gaussian rationals; refuses a non-unit.
pub fn phase_group(elems: &[(X, X)]) -> Result<Vec<G>, Refusal> {
    let mut els = Vec::new();
    for (re, im) in elems {
        els.push(G(exact(re)?, exact(im)?));
    }
    for t in &els {
        if !gnorm(t).is_one() {
            return refuse(format!("phase ({}, {}) is not a unit", frac_repr(&t.0), frac_repr(&t.1)));
        }
    }
    Ok(els)
}

/// All length-n index tuples over `0..base`, in lexicographic order.
fn index_tuples(base: usize, n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..n {
        out = out.into_iter().flat_map(|t| (0..base).map(move |i| [t.clone(), vec![i]].concat())).collect();
    }
    out
}

/// Sum of D rho D* over all diagonal D with entries in the phase list.
pub fn phase_sum(rho: &M, group: &[G]) -> M {
    let n = rho.len();
    let mut acc = zeros(n, n);
    for ds in index_tuples(group.len(), n) {
        let d: M = (0..n).map(|i| (0..n).map(|j| if i == j { group[ds[i]].clone() } else { z0() }).collect()).collect();
        acc = madd(&acc, &mmul(&mmul(&d, rho), &adj(&d)));
    }
    acc
}

/// Refuse a dephasing claim that fails on some matrix unit.
pub fn claim_dephases(group: &[G], n: usize) -> Result<bool, Refusal> {
    let factor = num_traits::pow(q(group.len() as i64), n);
    for j in 0..n {
        for k in 0..n {
            if phase_sum(&unit(n, j, k), group) != scale(&factor, &diag_part(&unit(n, j, k))) {
                return refuse(format!("phase list of size {} does not dephase at n = {}", group.len(), n));
            }
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------- two squares
/// Whether N = a^2 + b^2 for integers a, b (search over a with a^2 <= N).
pub fn is_two_squares_int(n: &BigInt) -> bool {
    if n.is_negative() {
        return false;
    }
    let mut a = BigInt::zero();
    while &a * &a <= *n {
        if isqrt_exact(&(n - &a * &a)).is_some() {
            return true;
        }
        a += 1;
    }
    false
}

/// Whether a rational n/d is a sum of two rational squares, decided on the integer n d.
pub fn is_two_rational_squares(x: &Q) -> bool {
    is_two_squares_int(&(x.numer() * x.denom()))
}

/// Existence criterion for a preimage in Q(i)^n: every product of two nonzero weights is a
/// sum of two rational squares. No preimage is constructed.
pub fn gaussian_preimage_exists(p: &[X]) -> Result<bool, Refusal> {
    let p: Vec<Q> = p.iter().map(exact).collect::<Result<_, _>>()?;
    if p.iter().any(|x| x.is_negative()) || !qsum(p.iter().cloned()).is_one() {
        return refuse("not a probability vector");
    }
    let nz: Vec<&Q> = p.iter().filter(|x| !x.is_zero()).collect();
    Ok(nz.iter().all(|a| nz.iter().all(|b| is_two_rational_squares(&(*a * *b)))))
}

/// Existence criterion for a preimage in Q^n: every product of two nonzero weights is a
/// rational square.
pub fn rational_preimage_exists(p: &[X]) -> Result<bool, Refusal> {
    let p: Vec<Q> = p.iter().map(exact).collect::<Result<_, _>>()?;
    let nz: Vec<&Q> = p.iter().filter(|x| !x.is_zero()).collect();
    Ok(nz.iter().all(|a| nz.iter().all(|b| sqrt_q(&(*a * *b)).is_some())))
}

/// The normalised squared moduli of a vector over Q(i).
pub fn projection(c: &[G]) -> Vec<Q> {
    let w: Vec<Q> = c.iter().map(gnorm).collect();
    let t = qsum(w.iter().cloned());
    w.iter().map(|x| x / &t).collect()
}

// ---------------------------------------------------------------- fixtures
fn h_mat() -> Vec<Vec<E>> {
    ints(&[&[1, 1], &[1, -1]])
}

fn x_mat() -> Vec<Vec<E>> {
    ints(&[&[0, 1], &[1, 0]])
}

fn y_mat() -> Vec<Vec<E>> {
    vec![vec![e(0), ep(0, -1)], vec![ep(0, 1), e(0)]]
}

fn z_mat() -> Vec<Vec<E>> {
    ints(&[&[1, 0], &[0, -1]])
}

fn i2() -> Vec<Vec<E>> {
    ints(&[&[1, 0], &[0, 1]])
}

fn p0() -> Vec<Vec<E>> {
    ints(&[&[1, 0], &[0, 0]])
}

fn p1() -> Vec<Vec<E>> {
    ints(&[&[0, 0], &[0, 1]])
}

fn plus() -> M {
    let h = g(qf(1, 2));
    vec![vec![h.clone(), h.clone()], vec![h.clone(), h]]
}

fn ket0() -> M {
    gmi(&[&[1, 0], &[0, 0]])
}

fn xf(n: i64, d: i64) -> X {
    X::Frac(qf(n, d))
}

fn hadamard() -> Result<Fam, Refusal> {
    channel(&[(xf(1, 2), h_mat())])
}

fn h_then_dephase() -> Result<Fam, Refusal> {
    channel(&[(xf(1, 2), ints(&[&[1, 1], &[0, 0]])), (xf(1, 2), ints(&[&[0, 0], &[1, -1]]))])
}

fn depolarising() -> Result<Fam, Refusal> {
    channel(&[(xf(1, 4), i2()), (xf(1, 4), x_mat()), (xf(1, 4), y_mat()), (xf(1, 4), z_mat())])
}

fn dephasing() -> Result<Fam, Refusal> {
    channel(&[(X::Int(1), p0()), (X::Int(1), p1())])
}

fn bit_flip() -> Result<Fam, Refusal> {
    channel(&[(X::Int(1), x_mat())])
}

fn rot() -> Vec<Vec<E>> {
    vec![vec![ef(3, 5), ef(-4, 5)], vec![ef(4, 5), ef(3, 5)]]
}

/// `first` followed by `second`, as an unadmitted family.
fn compose(first: &Fam, second: &Fam) -> Fam {
    let mut out = Vec::new();
    for (w1, a) in first {
        for (w2, b) in second {
            out.push((w1 * w2, mmul(b, a)));
        }
    }
    out
}

fn half_kernel() -> Kernel {
    kernel(&[&[(1, 2), (1, 2)], &[(1, 2), (1, 2)]])
}

/// Why a case did not return normally.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A stated condition was false.
    Assert(String),
    Refused(Refusal),
}

impl From<Refusal> for Fail {
    fn from(r: Refusal) -> Fail {
        Fail::Refused(r)
    }
}

macro_rules! ensure {
    ($cond:expr) => {
        if !($cond) {
            return Err(Fail::Assert(stringify!($cond).to_string()));
        }
    };
}

type CaseResult = Result<String, Fail>;

fn shadow_does_not_fix_channel() -> CaseResult {
    let half = half_kernel();
    let claimed = as_supplied(&half);
    let (hc, hd, dp) = (hadamard()?, h_then_dephase()?, depolarising()?);
    ensure!(claim_shadow(&hc, &claimed)? && claim_shadow(&dp, &claimed)? && claim_shadow(&hd, &claimed)?);
    ensure!(shadow(&hc) == half && shadow(&hd) == half && shadow(&dp) == half);
    let mixed = scale(&qf(1, 2), &eye(2));
    ensure!(apply(&hc, &ket0()) == plus() && apply(&dp, &ket0()) == mixed);
    ensure!(apply(&hd, &ket0()) == mixed);
    ensure!(apply(&hd, &plus()) == ket0() && apply(&dp, &plus()) == mixed);
    let flip = bit_flip()?;
    let flip_deph = channel(&[(X::Int(1), ints(&[&[0, 1], &[0, 0]])), (X::Int(1), ints(&[&[0, 0], &[1, 0]]))])?;
    let swap = kernel_i(&[&[0, 1], &[1, 0]]);
    ensure!(shadow(&flip) == swap && shadow(&flip_deph) == swap);
    ensure!(apply(&flip, &plus()) == plus() && apply(&flip_deph, &plus()) == mixed);
    let (ident, deph) = (channel(&[(X::Int(1), i2())])?, dephasing()?);
    let id_kernel = kernel_i(&[&[1, 0], &[0, 1]]);
    ensure!(shadow(&ident) == id_kernel && shadow(&deph) == id_kernel);
    ensure!(apply(&ident, &plus()) != apply(&deph, &plus()));
    Ok("one shadow J/2 for H, H-then-dephase, depolarising; pairwise different actions".to_string())
}

fn shadow_is_choi_diagonal() -> CaseResult {
    for fam in [hadamard()?, depolarising()?, bit_flip()?, dephasing()?, channel(&[(X::Int(1), rot())])?] {
        let (k, j) = (shadow(&fam), choi(&fam));
        let (n, m) = (k[0].len(), k.len());
        for a in 0..n {
            for h in 0..m {
                ensure!(j[a * m + h][a * m + h] == g(k[h][a].clone()));
            }
        }
        ensure!((0..n).all(|i| qsum((0..m).map(|jj| k[jj][i].clone())).is_one()));
    }
    Ok("K(h|g) = J_(g,h),(g,h) on five channels; columns sum to one".to_string())
}

fn shadow_depends_on_basis() -> CaseResult {
    let h = gm(&h_mat())?;
    let hn = scale(&qf(1, 2), &h); // H/2, and H H = 2 I, so H^-1 = H/2
    let flip = bit_flip()?;
    let rotated: Fam = flip.iter().map(|(w, a)| (w.clone(), mmul(&mmul(&hn, a), &h))).collect();
    ensure!(shadow(&flip) == kernel_i(&[&[0, 1], &[1, 0]]));
    ensure!(shadow(&channel_m(rotated)?) == kernel_i(&[&[1, 0], &[0, 1]]));
    Ok("bit flip: swap kernel in the standard basis, identity in the Hadamard basis".to_string())
}

fn composition_defect() -> CaseResult {
    let id_kernel = kernel_i(&[&[1, 0], &[0, 1]]);
    let half = half_kernel();
    let r = channel(&[(X::Int(1), rot())])?;
    let rt = channel(&[(X::Int(1), vec![vec![ef(3, 5), ef(4, 5)], vec![ef(-4, 5), ef(3, 5)]])])?;
    let both = channel_m(compose(&r, &rt))?;
    ensure!(shadow(&both) == id_kernel);
    ensure!(rmul(&shadow(&rt), &shadow(&r)) == kernel(&[&[(337, 625), (288, 625)], &[(288, 625), (337, 625)]]));
    let hh = channel_m(compose(&hadamard()?, &hadamard()?))?;
    ensure!(shadow(&hh) == id_kernel && rmul(&half, &half) == half);
    let flip = bit_flip()?;
    ensure!(shadow(&channel_m(compose(&flip, &r))?) == rmul(&shadow(&r), &shadow(&flip)));
    Ok("K(R^T R) = I but K(R^T)K(R) = [[337,288],[288,337]]/625; K_H^2 = K_H; permutation first composes"
        .to_string())
}

fn measure_prepare_lift() -> CaseResult {
    let k = kernel(&[&[(9, 25), (0, 1)], &[(16, 25), (1, 1)]]);
    let fam = lift(&[vec![xf(9, 25), X::Int(0)], vec![xf(16, 25), X::Int(1)]])?;
    ensure!(shadow(&fam) == k);
    let j = choi(&fam);
    ensure!((0..4).map(|i| j[i][i].clone()).collect::<Vec<G>>() == vec![g(qf(9, 25)), g(qf(16, 25)), gi(0), gi(1)]);
    ensure!((0..4).all(|a| (0..4).all(|b| a == b || j[a][b] == z0())));
    let out = apply(&fam, &plus());
    ensure!(out == diag_part(&out) && out[0][0] == g(qf(9, 50)) && out[1][1] == g(qf(41, 50)));
    let kg = kernel(&[&[(1, 2), (0, 1), (2, 5)], &[(1, 3), (3, 4), (0, 1)], &[(1, 6), (1, 4), (3, 5)]]);
    let kg_supplied = as_supplied(&kg);
    ensure!((0..3).all(|a| qsum((0..3).map(|h| kg[h][a].clone())).is_one()));
    let jg = choi_of_map(&|r| choi_diagonal_lift_apply(&kg_supplied, r), 3, 3)?;
    // CP: the Choi matrix is diagonal with entries K(h|g) >= 0, hence PSD (checked exactly);
    // TP: its partial trace over the output is the identity.
    ensure!(jg == diag_part(&jg) && is_psd(&jg) && partial_trace_out(&jg, 3, 3) == eye(3));
    for a in 0..3 {
        for h in 0..3 {
            ensure!(jg[a * 3 + h][a * 3 + h].0 == kg[h][a]);
        }
    }
    for a in 0..3 {
        let o = choi_diagonal_lift_apply(&kg_supplied, &unit(3, a, a))?;
        ensure!((0..3).all(|h| o[h][h].0 == kg[h][a]));
    }
    let hq = g(qf(1, 2));
    let coh: M = vec![
        vec![hq.clone(), hq.clone(), z0()],
        vec![hq.clone(), hq.clone(), z0()],
        vec![z0(), z0(), z0()],
    ];
    let o = choi_diagonal_lift_apply(&kg_supplied, &coh)?;
    ensure!(o == diag_part(&o));
    // lift (x) id_2: Choi PSD and trace preserving; the signed column shear [[2,1],[-1,0]]
    // (column sums 1) fails the same PSD test, and so does the transpose map (a control).
    let jt = choi_of_map(&|rho| tensor_identity_apply(&|r| Ok(apply(&fam, r)), 2, 2, rho), 4, 4)?;
    ensure!(is_psd(&jt) && partial_trace_out(&jt, 4, 4) == eye(4));
    let shear_c = kernel_i(&[&[2, 1], &[-1, 0]]);
    let js = choi_of_map(&|rho| tensor_identity_apply(&|r| Ok(choi_diag_map(&shear_c, r)), 2, 2, rho), 4, 4)?;
    ensure!(partial_trace_out(&js, 4, 4) == eye(4) && !is_psd(&js));
    let jtr = choi_of_map(&|r| Ok((0..2).map(|i| (0..2).map(|jj| r[jj][i].clone()).collect()).collect()), 2, 2)?;
    ensure!(!is_psd(&jtr) && is_psd(&choi(&depolarising()?)));
    Ok("Kraus sqrt(K)|j><i| rational, Choi diag(9,16,0,25)/25, coherence erased; \
        Choi-diagonal lift of a 3x3 kernel CPTP; lift (x) id_2 CPTP, signed shear (x) id_2 not CP"
        .to_string())
}

fn amplitude_damping_shadow() -> CaseResult {
    let damp = channel(&[
        (X::Int(1), vec![vec![e(1), e(0)], vec![e(0), ef(3, 5)]]),
        (X::Int(1), vec![vec![e(0), ef(4, 5)], vec![e(0), e(0)]]),
    ])?;
    let k = shadow(&damp);
    ensure!(k == kernel(&[&[(1, 1), (16, 25)], &[(0, 1), (9, 25)]]));
    let pushed = [&k[0][0] - &k[0][1], &k[1][0] - &k[1][1]];
    ensure!(pushed == [qf(9, 25), qf(-9, 25)] && pushed[0].abs() + pushed[1].abs() == qf(18, 25));
    let out = apply(&damp, &gm(&z_mat())?);
    ensure!(out[0][0] == g(qf(9, 25)) && out[1][1] == g(qf(-9, 25)));
    Ok("decay probability 16/25; (1,-1) -> (9/25,-9/25), l1 18/25".to_string())
}

fn stochastic_l1_contraction_box() -> CaseResult {
    let mixing = kernel(&[&[(1, 2), (0, 1), (2, 5)], &[(1, 3), (3, 4), (0, 1)], &[(1, 6), (1, 4), (3, 5)]]);
    let coarse = kernel(&[&[(1, 4), (1, 1), (1, 2)], &[(3, 4), (0, 1), (1, 2)], &[(0, 1), (0, 1), (0, 1)]]);
    let cycle = kernel_i(&[&[0, 0, 1], &[1, 0, 0], &[0, 1, 0]]);
    let mut strict: Vec<(&str, i64)> = Vec::new();
    for (name, t) in [("mixing", &mixing), ("coarse", &coarse), ("cycle", &cycle)] {
        let mut s = 0i64;
        for idx in index_tuples(5, 3) {
            let x: Vec<Q> = idx.iter().map(|i| q(*i as i64 - 2)).collect();
            let y: Vec<Q> = (0..3).map(|i| qsum((0..3).map(|j| &t[i][j] * &x[j]))).collect();
            let l1x = qsum(x.iter().map(|v| v.abs()));
            let l1y = qsum(y.iter().map(|v| v.abs()));
            ensure!(l1y <= l1x);
            if l1y < l1x {
                s += 1;
            }
        }
        strict.push((name, s));
    }
    ensure!(strict[0].1 > 0 && strict[1].1 > 0 && strict[2].1 == 0);
    let avg = half_kernel();
    ensure!((&avg[0][0] - &avg[0][1]).is_zero() && (&avg[1][0] - &avg[1][1]).is_zero());
    let counts: Vec<String> = strict.iter().map(|(n, s)| format!("'{n}': {s}")).collect();
    Ok(format!("contraction on 125 vectors; strict counts {{{}}}", counts.join(", ")))
}

fn phase_average_dephasing() -> CaseResult {
    let xi = |n: i64| X::Int(n);
    let mu2 = phase_group(&[(xi(1), xi(0)), (xi(-1), xi(0))])?;
    let mu4 = phase_group(&[(xi(1), xi(0)), (xi(0), xi(1)), (xi(-1), xi(0)), (xi(0), xi(-1))])?;
    for group in [&mu2, &mu4] {
        for n in [1, 2, 3] {
            claim_dephases(group, n)?;
        }
    }
    let c = [gi(3), gi(4)];
    let rho: M = c.iter().map(|a| c.iter().map(|b| gmul(a, &gconj(b))).collect()).collect();
    let u = [gi(1), gi(1)];
    let corr = gsum(mu4.iter().map(|t| g(gnorm(&gsum((0..2).map(|j| gmul(&gconj(&u[j]), &gmul(t, &c[j]))))))));
    let indep = gsum(index_tuples(4, 2).iter().map(|ds| {
        g(gnorm(&gsum((0..2).map(|j| gmul(&gconj(&u[j]), &gmul(&mu4[ds[j]], &c[j]))))))
    }));
    ensure!(corr == gi(196) && indep == gi(16 * 25) && &corr.0 - q(4 * 25) == q(4 * (2 * 3 * 4)));
    ensure!(4 * (2 * 3 * 4) == 96);
    ensure!(phase_sum(&rho, &mu4) == scale(&q(16), &diag_part(&rho)));
    let a = gm(&[vec![e(1), ep(2, 1)], vec![ep(0, -1), e(3)]])?;
    let b = gm(&[vec![ep(1, 1), e(2)], vec![e(5), ep(0, 2)]])?;
    let l = gm(&[vec![e(2), e(0)], vec![e(0), ep(0, 1)]])?;
    let r = gm(&[vec![ep(1, -1), e(0)], vec![e(0), e(3)]])?;
    ensure!(diag_part(&mmul(&mmul(&l, &a), &r)) == mmul(&mmul(&l, &diag_part(&a)), &r));
    ensure!(trace(&mmul(&diag_part(&a), &b)) == trace(&mmul(&a, &diag_part(&b))));
    ensure!(diag_part(&diag_part(&a)) == diag_part(&a));
    Ok("mu2, mu4 dephase for n = 1..3; common phase 196 vs 100 (gap 96); bimodule laws".to_string())
}

fn decoherence_functional() -> CaseResult {
    fn dfun(rho: &M, cs: &[&M]) -> M {
        cs.iter().map(|cj| cs.iter().map(|ck| trace(&mmul(&mmul(cj, rho), &adj(ck)))).collect()).collect()
    }
    fn sandwich(a: &M, rho: &M) -> G {
        trace(&mmul(&mmul(a, rho), &adj(a)))
    }
    let (c1, c2) = (gmi(&[&[1, 1], &[0, 0]]), gmi(&[&[1, 0], &[1, 1]]));
    let d = dfun(&eye(2), &[&c1, &c2]);
    ensure!(d == gmi(&[&[2, 1], &[1, 3]]));
    let grouped = sandwich(&madd(&c1, &c2), &eye(2));
    ensure!(grouped == gi(7) && &grouped.0 - q(5) == q(2) * &d[0][1].0);
    let (e1, e2) = (eye(2), gm(&[vec![ep(0, 1), e(0)], vec![e(0), e(0)]])?);
    let rho0 = gm(&p0())?;
    let dc = dfun(&rho0, &[&e1, &e2]);
    let z = [gi(1), zi()];
    let mut terms = Vec::new();
    for j in 0..2 {
        for k in 0..2 {
            terms.push(gmul(&gmul(&gconj(&z[j]), &z[k]), &dc[j][k]));
        }
    }
    let form = gsum(terms);
    let times = |c: &G, m: &M| -> M { m.iter().map(|r| r.iter().map(|x| gmul(c, x)).collect()).collect() };
    let aconj = madd(&times(&gconj(&z[0]), &e1), &times(&gconj(&z[1]), &e2));
    let bplain = madd(&times(&z[0], &e1), &times(&z[1], &e2));
    ensure!(form == gi(4) && sandwich(&aconj, &rho0) == gi(4));
    ensure!(sandwich(&bplain, &rho0) == gi(0) && gi(0) != form);
    let (k1, k2) = (gmi(&[&[1, 1], &[0, 0]]), gmi(&[&[0, -1], &[0, 1]]));
    ensure!(madd(&k1, &k2) == eye(2));
    ensure!(madd(&mmul(&adj(&k1), &k1), &mmul(&adj(&k2), &k2)) != eye(2));
    ensure!(trace(&dfun(&gm(&p1())?, &[&k1, &k2])) == gi(3) && trace(&dfun(&gm(&p0())?, &[&k1, &k2])) == gi(1));
    let b = qf(1, 4);
    let da = [[g(qf(1, 2)), G(q(0), b.clone())], [G(q(0), -&b), g(qf(1, 2))]];
    let prod = gmul(&da[0][1], &da[0][1]);
    ensure!(da[0][1].0.is_zero() && prod == g(-(&b * &b)) && q(2) * &prod.0 == qf(-1, 8));
    Ok("D = [[2,1],[1,3]], grouped 7, residual 2; conj form 4 vs plain 0; trace 3 without completeness; (ib)^2 = -b^2"
        .to_string())
}

fn simplex_preimages() -> CaseResult {
    ensure!(!gaussian_preimage_exists(&[xf(1, 4), xf(3, 4)])?);
    ensure!(gaussian_preimage_exists(&[xf(1, 3), xf(2, 3)])? && !rational_preimage_exists(&[xf(1, 3), xf(2, 3)])?);
    let lift13 = [G(q(0), qf(1, 3)), G(qf(1, 3), qf(1, 3))];
    ensure!(projection(&lift13) == vec![qf(1, 3), qf(2, 3)]);
    for p in [vec![xf(1, 2), xf(1, 2)], vec![X::Int(0), X::Int(1)], vec![xf(1, 7), xf(2, 7), xf(4, 7)]] {
        ensure!(gaussian_preimage_exists(&p)?);
    }
    ensure!(!gaussian_preimage_exists(&[xf(1, 10), xf(1, 5), xf(3, 10), xf(2, 5)])?);
    Ok("(1/4,3/4) no Gaussian preimage; (1/3,2/3) Gaussian, none in Q^2".to_string())
}

/// The valid controls, in name order.
pub fn valid_cases() -> Vec<(&'static str, fn() -> Result<String, Fail>)> {
    vec![
        ("amplitude_damping_shadow", amplitude_damping_shadow),
        ("composition_defect", composition_defect),
        ("decoherence_functional", decoherence_functional),
        ("measure_prepare_lift", measure_prepare_lift),
        ("phase_average_dephasing", phase_average_dephasing),
        ("shadow_depends_on_basis", shadow_depends_on_basis),
        ("shadow_does_not_fix_channel", shadow_does_not_fix_channel),
        ("shadow_is_choi_diagonal", shadow_is_choi_diagonal),
        ("simplex_preimages", simplex_preimages),
        ("stochastic_l1_contraction_box", stochastic_l1_contraction_box),
    ]
}

fn signed_kernel() -> Vec<Vec<X>> {
    vec![vec![xf(3, 2), X::Int(0)], vec![xf(-1, 2), X::Int(1)]]
}

/// The adversarial controls, in name order; each must return `Fail::Refused`.
pub fn refusal_cases() -> Vec<(&'static str, fn() -> Result<(), Fail>)> {
    fn float_entry() -> Result<(), Fail> {
        channel(&[(X::Int(1), vec![vec![E::S(X::Float(1.0)), e(0)], vec![e(0), e(1)]])])?;
        Ok(())
    }
    fn forged_shadow() -> Result<(), Fail> {
        claim_shadow(&hadamard()?, &[vec![X::Int(1), X::Int(0)], vec![X::Int(0), X::Int(1)]])?;
        Ok(())
    }
    fn leaky() -> Result<(), Fail> {
        channel(&[(X::Int(1), ints(&[&[2, 0], &[0, 1]]))])?;
        Ok(())
    }
    fn non_unit_phase() -> Result<(), Fail> {
        phase_group(&[(X::Int(1), X::Int(0)), (X::Int(1), X::Int(1))])?;
        Ok(())
    }
    fn not_probability() -> Result<(), Fail> {
        gaussian_preimage_exists(&[xf(1, 2), xf(1, 3)])?;
        Ok(())
    }
    fn signed_choi_lift() -> Result<(), Fail> {
        choi_diagonal_lift_apply(&signed_kernel(), &eye(2))?;
        Ok(())
    }
    fn signed_lift() -> Result<(), Fail> {
        lift(&signed_kernel())?;
        Ok(())
    }
    fn trivial_group_dephasing() -> Result<(), Fail> {
        claim_dephases(&phase_group(&[(X::Int(1), X::Int(0))])?, 2)?;
        Ok(())
    }
    vec![
        ("refusal:float_entry", float_entry),
        ("refusal:forged_shadow", forged_shadow),
        ("refusal:leaky", leaky),
        ("refusal:non_unit_phase", non_unit_phase),
        ("refusal:not_probability", not_probability),
        ("refusal:signed_choi_lift", signed_choi_lift),
        ("refusal:signed_lift", signed_lift),
        ("refusal:trivial_group_dephasing", trivial_group_dephasing),
    ]
}

/// The outcome of one control.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaseRow {
    pub case: String,
    /// `"accept"` or `"refuse"`.
    pub expect: &'static str,
    pub ok: bool,
    pub detail: String,
}

/// Run every control: a valid control is ok when it returns normally, an adversarial control
/// is ok exactly when it is refused (a false condition is not a refusal).
pub fn run_cases() -> Vec<CaseRow> {
    let mut out = Vec::new();
    for (name, case) in valid_cases() {
        let (detail, ok) = match case() {
            Ok(detail) => (detail, true),
            Err(Fail::Assert(cond)) => (format!("valid control failed: AssertionError: {cond}"), false),
            Err(Fail::Refused(r)) => (format!("valid control failed: Refusal: {}", r.0), false),
        };
        out.push(CaseRow { case: name.to_string(), expect: "accept", ok, detail });
    }
    for (name, case) in refusal_cases() {
        let (detail, ok) = match case() {
            Ok(()) => ("NOT refused".to_string(), false),
            Err(Fail::Refused(r)) => (format!("refused: {}", r.0), true),
            Err(Fail::Assert(cond)) => (format!("crashed instead of refusing: AssertionError: {cond}"), false),
        };
        out.push(CaseRow { case: name.to_string(), expect: "refuse", ok, detail });
    }
    out
}

/// The text printed for the given rows (JSON with indent 1, or one line per case and a
/// summary) and the exit code: 0 exactly when every row is ok.
pub fn render(rows: &[CaseRow], json: bool) -> (String, i32) {
    let good = rows.iter().all(|r| r.ok);
    let text = if json {
        let cases: Vec<J> = rows
            .iter()
            .map(|r| jobj! { "case" => r.case.as_str(), "expect" => r.expect, "ok" => r.ok, "detail" => r.detail.as_str() })
            .collect();
        jobj! { "label" => "FINITE_COMPUTATION", "ok" => good, "cases" => J::Arr(cases) }.dumps(Some(1), false)
    } else {
        let mut lines: Vec<String> = rows
            .iter()
            .map(|r| format!("{} {}: {}", if r.ok { "ok  " } else { "FAIL" }, r.case, r.detail))
            .collect();
        let na = rows.iter().filter(|r| r.expect == "accept").count();
        let nr = rows.iter().filter(|r| r.expect == "refuse").count();
        lines.push(format!(
            "summary: {}/{} cases ok ({} valid accepted, {} adversarial refused) FINITE_COMPUTATION: {}",
            rows.iter().filter(|r| r.ok).count(),
            rows.len(),
            na,
            nr,
            if good { "PASS" } else { "FAIL" }
        ));
        lines.join("\n")
    };
    (text, if good { 0 } else { 1 })
}

/// Port of tests/test_shadow_descent.py (the crate manifest has no separate test target
/// for it), plus a few checks of the helpers.
#[cfg(test)]
mod tests {
    use super::*;

    const VALID: [&str; 10] = [
        "amplitude_damping_shadow",
        "composition_defect",
        "decoherence_functional",
        "measure_prepare_lift",
        "phase_average_dephasing",
        "shadow_depends_on_basis",
        "shadow_does_not_fix_channel",
        "shadow_is_choi_diagonal",
        "simplex_preimages",
        "stochastic_l1_contraction_box",
    ];
    const REFUSALS: [&str; 8] = [
        "refusal:float_entry",
        "refusal:forged_shadow",
        "refusal:leaky",
        "refusal:non_unit_phase",
        "refusal:not_probability",
        "refusal:signed_choi_lift",
        "refusal:signed_lift",
        "refusal:trivial_group_dephasing",
    ];

    fn xi(n: i64) -> X {
        X::Int(n)
    }

    #[test]
    fn every_case_present_and_ok() {
        let rows = run_cases();
        let mut names: Vec<&str> = rows.iter().map(|r| r.case.as_str()).collect();
        names.sort();
        let mut want: Vec<&str> = VALID.iter().chain(REFUSALS.iter()).copied().collect();
        want.sort();
        assert_eq!(names, want);
        for r in &rows {
            assert!(r.ok, "{}: {}", r.case, r.detail);
            if REFUSALS.contains(&r.case.as_str()) {
                assert_eq!(r.expect, "refuse");
                assert!(r.detail.starts_with("refused:"));
            } else {
                assert_eq!(r.expect, "accept");
            }
        }
    }

    #[test]
    fn shared_shadow_values() {
        let half = half_kernel();
        assert_eq!(shadow(&hadamard().unwrap()), half);
        assert_eq!(shadow(&depolarising().unwrap()), half);
        assert_eq!(shadow(&h_then_dephase().unwrap()), half);
        assert_ne!(apply(&hadamard().unwrap(), &ket0()), apply(&depolarising().unwrap(), &ket0()));
    }

    #[test]
    fn composition_defect_value() {
        let r = channel(&[(xi(1), rot())]).unwrap();
        let k = shadow(&r);
        let kt: Kernel = (0..2).map(|i| (0..2).map(|j| k[j][i].clone()).collect()).collect();
        assert_eq!(rmul(&kt, &k), kernel(&[&[(337, 625), (288, 625)], &[(288, 625), (337, 625)]]));
    }

    #[test]
    fn lift_values() {
        let k = [vec![xf(9, 25), xi(0)], vec![xf(16, 25), xi(1)]];
        assert_eq!(shadow(&lift(&k).unwrap()), kernel(&[&[(9, 25), (0, 1)], &[(16, 25), (1, 1)]]));
        // 1/2 is not a rational square
        let non_square = [vec![xf(1, 2), xi(0)], vec![xf(1, 2), xi(1)]];
        assert_eq!(lift(&non_square).unwrap_err().0, "entry is not a rational square; use the Choi-diagonal lift");
        // column sum 1/2
        let bad_column = [vec![xf(1, 4), xi(0)], vec![xf(1, 4), xi(1)]];
        assert_eq!(lift(&bad_column).unwrap_err().0, "kernel column does not sum to one");
    }

    #[test]
    fn amplitude_damping_decay_probability() {
        let damp = channel(&[
            (xi(1), vec![vec![e(1), e(0)], vec![e(0), ef(3, 5)]]),
            (xi(1), vec![vec![e(0), ef(4, 5)], vec![e(0), e(0)]]),
        ])
        .unwrap();
        assert_eq!(shadow(&damp)[0][1], qf(16, 25));
    }

    #[test]
    fn dephasing_refusals() {
        let mu2 = phase_group(&[(xi(1), xi(0)), (xi(-1), xi(0))]).unwrap();
        assert!(claim_dephases(&mu2, 3).unwrap());
        let one = phase_group(&[(xi(1), xi(0))]).unwrap();
        assert!(claim_dephases(&one, 2).is_err());
        assert!(claim_dephases(&one, 1).unwrap()); // a 1 x 1 matrix has no off-diagonal part
        // unit entries whose sum is 2, not 0: the cross term survives
        let doubled = phase_group(&[(xi(1), xi(0)), (xi(1), xi(0))]).unwrap();
        assert!(claim_dephases(&doubled, 2).is_err());
    }

    #[test]
    fn preimages() {
        assert!(!gaussian_preimage_exists(&[xf(1, 4), xf(3, 4)]).unwrap());
        assert!(gaussian_preimage_exists(&[xf(1, 3), xf(2, 3)]).unwrap());
        assert!(!rational_preimage_exists(&[xf(1, 3), xf(2, 3)]).unwrap());
        assert!(!rational_preimage_exists(&[xf(1, 4), xf(1, 4), xf(1, 2)]).unwrap());
        assert!(rational_preimage_exists(&[xf(1, 9), xf(4, 9), xf(4, 9)]).unwrap());
        assert!(rational_preimage_exists(&[xf(1, 2), xf(1, 2)]).unwrap());
    }

    #[test]
    fn gaussian_helpers() {
        assert_eq!(gmul(&G(qf(1, 2), q(0)), &G(q(0), qf(1, 3))), G(q(0), qf(1, 6)));
        assert_eq!(gmul(&G(q(1), q(2)), &G(q(3), qf(-1, 2))), G(q(4), qf(11, 2)));
        assert_eq!(gadd(&G(qf(1, 2), q(1)), &G(qf(1, 3), q(-1))), G(qf(5, 6), q(0)));
        assert_eq!(gconj(&G(qf(2, 3), qf(5, 7))), G(qf(2, 3), qf(-5, 7)));
        assert_eq!(gnorm(&G(qf(3, 5), qf(4, 5))), q(1));
    }

    #[test]
    fn psd_and_claims() {
        assert!(is_psd(&gmi(&[&[1, 1], &[1, 1]])));
        assert!(!is_psd(&gmi(&[&[1, 2], &[2, 1]])));
        assert!(!is_psd(&gmi(&[&[0, 1], &[1, 0]])));
        // not Hermitian
        assert!(!is_psd(&gm(&[vec![e(1), ep(0, 1)], vec![ep(0, 1), e(1)]]).unwrap()));
        assert!(is_psd(&gm(&[vec![e(2), ep(0, 1)], vec![ep(0, -1), e(1)]]).unwrap()));
        assert!(is_psd(&zeros(2, 2)));
        let h = hadamard().unwrap();
        assert!(claim_shadow(&h, &as_supplied(&half_kernel())).unwrap());
        let forged = [vec![xi(1), xi(0)], vec![xi(0), xi(1)]];
        assert!(claim_shadow(&h, &forged).unwrap_err().0.starts_with("claimed shadow [[1, 0], [0, 1]]"));
    }

    #[test]
    fn float_refused() {
        assert_eq!(exact(&X::Float(0.5)).unwrap_err().0, "entry 0.5 is not an exact int or Fraction");
        assert!(gm(&[vec![E::P(xi(1), X::Float(0.5))]]).is_err());
    }

    #[test]
    fn json_report() {
        let rows = run_cases();
        let (text, code) = render(&rows, true);
        assert_eq!(code, 0);
        let data: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(data["label"], "FINITE_COMPUTATION");
        assert_eq!(data["ok"], true);
        assert_eq!(data["cases"].as_array().unwrap().len(), VALID.len() + REFUSALS.len());
    }

    #[test]
    fn a_failed_row_makes_the_run_fail() {
        let mut rows = run_cases();
        rows[0].ok = false;
        let (text, code) = render(&rows, false);
        assert_eq!(code, 1);
        assert!(text.ends_with("FINITE_COMPUTATION: FAIL"));
        assert!(text.starts_with("FAIL amplitude_damping_shadow"));
    }

    #[test]
    fn two_squares_and_square_roots() {
        assert!(is_two_squares_int(&BigInt::from(25)));
        assert!(!is_two_squares_int(&BigInt::from(3)));
        assert!(!is_two_squares_int(&BigInt::from(-1)));
        assert_eq!(sqrt_q(&qf(9, 25)), Some(qf(3, 5)));
        assert_eq!(sqrt_q(&qf(1, 2)), None);
        assert!(is_two_rational_squares(&qf(2, 9)));
        assert!(!is_two_rational_squares(&qf(3, 16)));
    }
}
