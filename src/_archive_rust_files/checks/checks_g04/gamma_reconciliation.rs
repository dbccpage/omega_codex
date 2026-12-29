//! Exact certificate checks for Gamma reconciliation, residual splitting, the closure premium
//! and the repair-policy refutation. Port of the former
//! `scripts/check_gamma_reconciliation.py`. Every figure is FINITE_COMPUTATION over the
//! rationals. The Lean statements are in lean4/WitnessedDifference/GammaReconciliation.lean.
//!
//! Sources (read-only references, reconstructed from the stated claims; nothing is copied):
//! TFQM 127b1519ded2786543d727ecb666dcdf079c1795 (functional/gamma_reconciliation.rs,
//! functional/residual_splitting.rs, wdp/solver_of_solvers.rs) and PFP
//! 8050c66900899771766f33e8f5fdd200b7dd9120 (core_functional, core_solvers, core_wdp).
//!
//! 1. Gamma reconciliation. Data D (m x n), A (m x k), weights w > 0.
//!    Gamma_raw(x) = ||D x||_{1,w}, Gamma_quot(x) = min_u ||D x + A u||_{1,w}. Checked: a
//!    dual certificate of one quotient value; a complete vertex table (all 2^m sign vectors,
//!    m <= 16, a resource fence); a Farkas certificate for one vertex, replayed to a value
//!    gap; a zero-test gap; raw and quotient descent. Not checked: the converse of the vertex
//!    criterion for general data.
//! 2. Residual splitting. A certificate (d0, B, N, S^-1, H, C, L, E, F) is replayed and the
//!    weighted operator norm max_j sum_i w_i |L_ij| / w_j returned; the sandwich
//!    Phi1(x) <= ||L x|| <= ||L|| Phi1(x) is replayed; the 13-row system for span(1,1,1) is
//!    checked as a Farkas certificate at tau = 1 and 1333/1000 and fails at 4/3.
//! 3. Closure premium. On a declared 2-complex, v* = min ||omega - [d0 | d2] g||_{1,w} and
//!    v_closed = the same minimum over closed residuals, both computed with `phi1` and then
//!    certified independently by replayed duals. The labels ExactRepair, ClosedResidual and
//!    ActiveClosureFailure compare these two values only.
//! 4. Repair policy. One-cell window and filled triangle with h_n = 2^-n: exact values up to
//!    index 40, the strict-decrease gate, the refused coboundary edit, R_cl undefined at 0,
//!    and, for each exact epsilon = p/q > 0, a step computed from epsilon that the gate
//!    accepts with a drop below epsilon (so no uniform decrement).
//!
//! TASK, CLASS, COST of each minimum: Gamma_quot(x): all rational u, cost
//! ||D x + A u||_{1,w}; Phi1(x): all rational potentials, cost ||x - d0 a||_{1,w}; v* and
//! v_closed: all rational gauges (closed residuals for v_closed), weighted l1 cost.
//!
//! Known limit: the projections use the active-set enumeration of `phi1` (cap 100000), so
//! the source's 30-edge carrier is refused, not checked.

use crate::cli::CaseRow;
use crate::exact::{dot, phi1, qi, qr, qv, rank_exact, refuse, sign_q, solve_exact_n, Fail, Mat, Phi1, Res, PHI1_CAP, Q};
use crate::pyjson::J;
use crate::req;
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

pub const MAX_VERTEX_ROWS: usize = 16;

// ---------------------------------------------------------------- exact data

fn vec_n(v: &[Q], n: usize, place: &str) -> Res<Vec<Q>> {
    if v.len() != n {
        return refuse(format!("{place}: expected {n} entries"));
    }
    Ok(v.to_vec())
}

fn mat_shape(m: &[Vec<Q>], rows: usize, cols: usize, place: &str) -> Res<Mat> {
    if m.len() != rows {
        return refuse(format!("{place}: expected {rows} rows"));
    }
    m.iter().map(|r| vec_n(r, cols, place)).collect()
}

fn apply(m: &[Vec<Q>], v: &[Q]) -> Vec<Q> {
    m.iter().map(|row| dot(row, v)).collect()
}

fn apply_t(m: &[Vec<Q>], z: &[Q], cols: usize) -> Vec<Q> {
    (0..cols).map(|j| (0..m.len()).fold(Q::zero(), |acc, i| acc + &m[i][j] * &z[i])).collect()
}

/// The product A B with `s` columns (B has `s` columns; it may have no rows).
fn mul(a: &[Vec<Q>], b: &[Vec<Q>], s: usize) -> Mat {
    a.iter().map(|row| (0..s).map(|j| (0..b.len()).fold(Q::zero(), |acc, t| acc + &row[t] * &b[t][j])).collect()).collect()
}

fn ident(m: usize) -> Mat {
    (0..m).map(|i| (0..m).map(|j| qi((i == j) as i64)).collect()).collect()
}

fn zeros(rows: usize, cols: usize) -> Mat {
    vec![vec![Q::zero(); cols]; rows]
}

fn wnorm(w: &[Q], v: &[Q]) -> Q {
    w.iter().zip(v).fold(Q::zero(), |acc, (wi, x)| acc + wi * x.abs())
}

fn all_zero(v: &[Q]) -> bool {
    v.iter().all(Zero::is_zero)
}

fn tuple_text(sign: &[i32]) -> String {
    match sign {
        [one] => format!("({one},)"),
        _ => format!("({})", sign.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")),
    }
}

pub struct Projection {
    pub value: Q,
    pub g: Vec<Q>,
    pub y: Vec<Q>,
}

pub type Solver<'a> = &'a dyn Fn(&Mat, &[Q]) -> Res<Phi1>;

/// min_g ||target - M g||_{1,w} through `phi1` (weights folded into the rows), with its
/// zero-gap dual. `solver` replaces `phi1` only in the negative control of the guard.
pub fn weighted_projection(m: &[Vec<Q>], w: &[Q], target: &[Q], solver: Option<Solver>) -> Res<Projection> {
    if m.is_empty() || m[0].is_empty() {
        return Ok(Projection { value: wnorm(w, target), g: Vec::new(), y: w.iter().zip(target).map(|(wi, x)| wi * sign_q(x)).collect() });
    }
    let rows: Mat = m.iter().zip(w).map(|(r, wi)| r.iter().map(|x| wi * x).collect()).collect();
    let rhs: Vec<Q> = w.iter().zip(target).map(|(wi, x)| wi * x).collect();
    let r = match solver {
        Some(f) => f(&rows, &rhs)?,
        None => phi1(&rows, &rhs, PHI1_CAP)?,
    };
    match (r.certified, r.y) {
        (true, Some(y)) => Ok(Projection { value: r.value, g: r.a, y: w.iter().zip(&y).map(|(wi, yi)| wi * yi).collect() }),
        _ => refuse("projection value has no zero-gap dual"),
    }
}

// ---------------------------------------------------------------- 1. Gamma reconciliation

pub fn all_sign_vectors(m: usize) -> Res<Vec<Vec<i32>>> {
    if m > MAX_VERTEX_ROWS {
        return refuse(format!("{m} rows exceed the vertex-table limit {MAX_VERTEX_ROWS}"));
    }
    Ok((0u32..(1 << m)).map(|bits| (0..m).map(|i| if bits >> (m - 1 - i) & 1 == 1 { 1 } else { -1 }).collect()).collect())
}

pub struct RepairQuotientProblem {
    pub m: usize,
    pub n: usize,
    pub k: usize,
    pub w: Vec<Q>,
    pub d: Mat,
    pub a: Mat,
}

#[derive(Clone)]
pub struct Farkas {
    pub sign: Vec<i32>,
    pub upper: Vec<Q>,
    pub lower: Vec<Q>,
    pub annihilator: Vec<Q>,
    pub restriction: Vec<Q>,
}

impl RepairQuotientProblem {
    pub fn new(n: usize, k: usize, d: &[Vec<Q>], a: &[Vec<Q>], w: &[Q]) -> Res<RepairQuotientProblem> {
        let m = w.len();
        if w.iter().any(|x| !x.is_positive()) {
            return refuse("a weight is not strictly positive");
        }
        Ok(RepairQuotientProblem { m, n, k, w: w.to_vec(), d: mat_shape(d, m, n, "D")?, a: mat_shape(a, m, k, "A")? })
    }

    /// Gamma_raw(x) = ||D x||_{1,w}.
    pub fn raw(&self, x: &[Q]) -> Res<Q> {
        Ok(wnorm(&self.w, &apply(&self.d, &vec_n(x, self.n, "x")?)))
    }

    pub fn residual(&self, x: &[Q], u: &[Q]) -> Res<Vec<Q>> {
        let dx = apply(&self.d, &vec_n(x, self.n, "x")?);
        let au = apply(&self.a, &vec_n(u, self.k, "u")?);
        Ok(dx.iter().zip(&au).map(|(p, q)| p + q).collect())
    }

    pub fn residual_norm(&self, x: &[Q], u: &[Q]) -> Res<Q> {
        Ok(wnorm(&self.w, &self.residual(x, u)?))
    }

    /// Gamma_quot(x) exactly (min over u of ||D x + A u||), with its zero-gap dual.
    pub fn quotient(&self, x: &[Q]) -> Res<Projection> {
        let dx = apply(&self.d, &vec_n(x, self.n, "x")?);
        let neg: Mat = self.a.iter().map(|r| r.iter().map(|v| -v).collect()).collect();
        weighted_projection(&neg, &self.w, &dx, None)
    }

    fn check_dual(&self, z: &[Q]) -> Res<Vec<Q>> {
        let z = vec_n(z, self.m, "dual")?;
        if z.iter().zip(&self.w).any(|(zi, wi)| &zi.abs() > wi) {
            return refuse("dual outside the weight box");
        }
        if !all_zero(&apply_t(&self.a, &z, self.k)) {
            return refuse("dual does not annihilate A");
        }
        Ok(z)
    }

    pub fn verify_quotient_certificate(&self, x: &[Q], u: &[Q], residual: &[Q], dual: &[Q], value: &Q) -> Res<Q> {
        if self.residual(x, u)? != vec_n(residual, self.m, "residual")? {
            return refuse("residual differs from D x + A u");
        }
        if &wnorm(&self.w, residual) != value {
            return refuse("value differs from the weighted norm of the residual");
        }
        let z = self.check_dual(dual)?;
        if &dot(&z, &apply(&self.d, &vec_n(x, self.n, "x")?)) != value {
            return refuse("dual pairing with D x differs from the value");
        }
        Ok(value.clone())
    }

    /// D^T (sign * w): the restriction a vertex extension must have.
    pub fn target(&self, sign: &[i32]) -> Res<Vec<Q>> {
        if sign.len() != self.m || sign.iter().any(|s| *s != 1 && *s != -1) {
            return refuse(format!("{} is not a sign vector of length {}", tuple_text(sign), self.m));
        }
        let signed: Vec<Q> = self.w.iter().zip(sign).map(|(wi, s)| if *s == 1 { wi.clone() } else { -wi }).collect();
        Ok(apply_t(&self.d, &signed, self.n))
    }

    pub fn verify_vertex_extension(&self, sign: &[i32], z: &[Q]) -> Res<()> {
        let t = self.target(sign)?;
        let z = vec_n(z, self.m, "extension")?;
        let name = tuple_text(sign);
        if z.iter().zip(&self.w).any(|(zi, wi)| &zi.abs() > wi) {
            return refuse(format!("extension for {name} leaves the weight box"));
        }
        if !all_zero(&apply_t(&self.a, &z, self.k)) {
            return refuse(format!("extension for {name} does not annihilate A"));
        }
        if apply_t(&self.d, &z, self.n) != t {
            return refuse(format!("extension for {name} misses the restriction to D"));
        }
        Ok(())
    }

    /// A complete vertex table: exactly one verified extension for each of the 2^m signs.
    pub fn verify_vertex_table(&self, entries: &[(Vec<i32>, Vec<Q>)]) -> Res<()> {
        let mut table: Vec<&(Vec<i32>, Vec<Q>)> = Vec::new();
        for entry in entries {
            if table.iter().any(|e| e.0 == entry.0) {
                return refuse(format!("vertex table repeats {}", tuple_text(&entry.0)));
            }
            table.push(entry);
        }
        let signs = all_sign_vectors(self.m)?;
        for sgn in &signs {
            match table.iter().find(|e| &e.0 == sgn) {
                None => return refuse(format!("vertex table has no entry for {}", tuple_text(sgn))),
                Some(e) => self.verify_vertex_extension(sgn, &e.1)?,
            }
        }
        if table.len() != signs.len() {
            return refuse("vertex table has a stray sign vector");
        }
        Ok(())
    }

    /// A Farkas certificate that one vertex has no extension, replayed to an explicit pair
    /// (x, u) with ||D x + A u|| < Gamma_raw(x). Returns (x, u, (raw, bound)).
    pub fn verify_vertex_farkas(&self, f: &Farkas) -> Res<(Vec<Q>, Vec<Q>, (Q, Q))> {
        let t = self.target(&f.sign)?;
        let up = vec_n(&f.upper, self.m, "upper")?;
        let lo = vec_n(&f.lower, self.m, "lower")?;
        let lam = vec_n(&f.annihilator, self.k, "annihilator")?;
        let mu = vec_n(&f.restriction, self.n, "restriction")?;
        if up.iter().chain(&lo).any(Signed::is_negative) {
            return refuse("a Farkas multiplier is negative");
        }
        let (al, dm) = (apply(&self.a, &lam), apply(&self.d, &mu));
        if (0..self.m).any(|i| !(&up[i] - &lo[i] + &al[i] + &dm[i]).is_zero()) {
            return refuse("Farkas combination is nonzero");
        }
        let cap = (0..self.m).fold(Q::zero(), |acc, i| acc + &self.w[i] * (&up[i] + &lo[i]));
        if !(cap + dot(&mu, &t)).is_negative() {
            return refuse("Farkas bound is not negative");
        }
        let x: Vec<Q> = mu.iter().map(|v| -v).collect();
        let u: Vec<Q> = lam.iter().map(|v| -v).collect();
        let gap = self.verify_value_gap(&x, &u)?;
        Ok((x, u, gap))
    }

    pub fn verify_value_gap(&self, x: &[Q], u: &[Q]) -> Res<(Q, Q)> {
        let (raw, bound) = (self.raw(x)?, self.residual_norm(x, u)?);
        if bound >= raw {
            return refuse("residual norm is not below Gamma_raw(x)");
        }
        Ok((raw, bound))
    }

    pub fn verify_zero_test_gap(&self, x: &[Q], u: &[Q]) -> Res<Q> {
        let dx = apply(&self.d, &vec_n(x, self.n, "x")?);
        if all_zero(&dx) || !all_zero(&self.residual(x, u)?) {
            return refuse("pair does not separate the zero tests");
        }
        self.raw(x)
    }

    pub fn verify_raw_descent(&self, d0: &[Vec<Q>], c: usize) -> Res<()> {
        let d0 = mat_shape(d0, self.n, c, "d0")?;
        if mul(&self.d, &d0, c).iter().any(|row| !all_zero(row)) {
            return refuse("D d0 is nonzero");
        }
        Ok(())
    }

    pub fn verify_quotient_descent(&self, d0: &[Vec<Q>], g: &[Vec<Q>], c: usize) -> Res<()> {
        let d0 = mat_shape(d0, self.n, c, "d0")?;
        let g = mat_shape(g, self.k, c, "G")?;
        if mul(&self.d, &d0, c) != mul(&self.a, &g, c) {
            return refuse("D d0 differs from A G");
        }
        Ok(())
    }
}

/// A one-column matrix.
pub fn col(v: &[i64]) -> Mat {
    v.iter().map(|&x| vec![qi(x)]).collect()
}

/// D = (1, 1)^T, A = (1, 0)^T: the second row is a duplicate the repair cannot reach.
pub fn duplicated(w: &[i64]) -> Res<RepairQuotientProblem> {
    RepairQuotientProblem::new(1, 1, &col(&[1, 1]), &col(&[1, 0]), &qv(w))
}

/// D = (1, 1)^T, A = (1, -1)^T.
pub fn opposite() -> Res<RepairQuotientProblem> {
    RepairQuotientProblem::new(1, 1, &col(&[1, 1]), &col(&[1, -1]), &qv(&[1, 1]))
}

pub fn opp_table() -> Vec<(Vec<i32>, Vec<Q>)> {
    vec![(vec![-1, -1], qv(&[-1, -1])), (vec![-1, 1], qv(&[0, 0])), (vec![1, -1], qv(&[0, 0])), (vec![1, 1], qv(&[1, 1]))]
}

pub fn dup_farkas() -> Farkas {
    Farkas { sign: vec![1, 1], upper: qv(&[0, 1]), lower: qv(&[0, 0]), annihilator: qv(&[1]), restriction: qv(&[-1]) }
}

// ---------------------------------------------------------------- 2. residual splitting

/// max_j sum_i w_i |M_ij| / w_j for a square operator on the weighted l1 space.
pub fn weighted_l1_operator_norm(m: &[Vec<Q>], w: &[Q]) -> Res<Q> {
    let n = w.len();
    if w.iter().any(|x| !x.is_positive()) {
        return refuse("a weight is not strictly positive");
    }
    let m = mat_shape(m, n, n, "operator")?;
    let mut best = Q::zero();
    for j in 0..n {
        let c = (0..n).fold(Q::zero(), |acc, i| acc + &w[i] * m[i][j].abs()) / &w[j];
        if c > best {
            best = c;
        }
    }
    Ok(best)
}

/// (C, L) = (B (U + H Q), (N - B H) Q) with S^-1 = [U; Q] split after the first r rows.
pub fn splitting_from_parameter(b: &Mat, n: &Mat, sinv: &Mat, h: &Mat) -> (Mat, Mat) {
    let m = b.len();
    let r = b.first().map_or(0, |row| row.len());
    let s = m - r;
    let (u, qr_rows) = sinv.split_at(r.min(sinv.len()));
    let c = if r > 0 {
        let hq = mul(h, qr_rows, m);
        let sum: Mat = (0..r).map(|i| u[i].iter().zip(&hq[i]).map(|(a, b)| a + b).collect()).collect();
        mul(b, &sum, m)
    } else {
        zeros(m, m)
    };
    let bh = if r > 0 { mul(b, h, s) } else { zeros(m, s) };
    let nb: Mat = (0..m).map(|i| (0..s).map(|j| &n[i][j] - &bh[i][j]).collect()).collect();
    let l = if s > 0 { mul(&nb, qr_rows, m) } else { zeros(m, m) };
    (c, l)
}

#[derive(Clone)]
pub struct Cert {
    pub d0: Mat,
    pub k: usize,
    pub b: Mat,
    pub n: Mat,
    pub sinv: Mat,
    pub h: Mat,
    pub c: Mat,
    pub l: Mat,
    pub e: Mat,
    pub f: Mat,
}

/// Replays every identity of the splitting certificate; returns ||L||_{1,w}.
pub fn verify_splitting(cert: &Cert, w: &[Q]) -> Res<Q> {
    let (m, k) = (w.len(), cert.k);
    let r = cert.b.first().map_or(0, |row| row.len());
    let s = m.checked_sub(r).ok_or_else(|| Fail::Refusal("B: more columns than rows".into()))?;
    let d0 = mat_shape(&cert.d0, m, k, "d0")?;
    let b = mat_shape(&cert.b, m, r, "B")?;
    let n = mat_shape(&cert.n, m, s, "N")?;
    let sinv = mat_shape(&cert.sinv, m, m, "S^-1")?;
    let h = mat_shape(&cert.h, r, s, "H")?;
    let e = mat_shape(&cert.e, r, k, "E")?;
    let f = mat_shape(&cert.f, k, r, "F")?;
    let c = mat_shape(&cert.c, m, m, "C")?;
    let l = mat_shape(&cert.l, m, m, "L")?;
    let smat: Mat = (0..m).map(|i| b[i].iter().chain(&n[i]).cloned().collect()).collect();
    let id = ident(m);
    if mul(&smat, &sinv, m) != id || mul(&sinv, &smat, m) != id {
        return refuse("S S^-1 = I fails");
    }
    if r > 0 && b != mul(&d0, &f, r) {
        return refuse("B = d0 F fails");
    }
    if k > 0 && d0 != (if r > 0 { mul(&b, &e, k) } else { zeros(m, k) }) {
        return refuse("d0 = B E fails");
    }
    let sum: Mat = (0..m).map(|i| (0..m).map(|j| &c[i][j] + &l[i][j]).collect()).collect();
    if sum != id {
        return refuse("C + L = I fails");
    }
    if mul(&c, &c, m) != c {
        return refuse("C C = C fails");
    }
    if k > 0 && mul(&l, &d0, k).iter().any(|row| !all_zero(row)) {
        return refuse("L d0 = 0 fails");
    }
    // With S S^-1 = I, B (U + H Q) + (N - B H) Q = B U + N Q = I, so C = B (U + H Q) and
    // C + L = I give L = (N - B H) Q.
    if c != splitting_from_parameter(&b, &n, &sinv, &h).0 {
        return refuse("C = B (U + H Q) fails");
    }
    weighted_l1_operator_norm(&l, w)
}

pub fn verify_transport(t: &Mat, c: &Mat, cp: &Mat) -> Res<()> {
    let m = t.len();
    let (t, c, cp) = (mat_shape(t, m, m, "T")?, mat_shape(c, m, m, "C")?, mat_shape(cp, m, m, "C'")?);
    if mul(&t, &c, m) != mul(&cp, &t, m) {
        return refuse("T C = C' T fails");
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub fn make_cert(d0: Mat, k: usize, b: Mat, n: Mat, sinv: Mat, h: Mat, e: Mat, f: Mat) -> Cert {
    let (c, l) = splitting_from_parameter(&b, &n, &sinv, &h);
    Cert { d0, k, b, n, sinv, h, c, l, e, f }
}

fn im(rows: &[&[i64]]) -> Mat {
    rows.iter().map(|r| qv(r)).collect()
}

/// The line span(1, 1) in Q^2 with complement parameter h.
pub fn line2(h: Q) -> Cert {
    make_cert(im(&[&[1], &[1]]), 1, im(&[&[1], &[1]]), im(&[&[0], &[1]]), im(&[&[1, 0], &[-1, 1]]), vec![vec![h]], im(&[&[1]]), im(&[&[1]]))
}

/// The line span(1, 1, 1) in Q^3 with the uniform parameter (1/3, 1/3).
pub fn line3_uniform() -> Cert {
    make_cert(
        im(&[&[1], &[1], &[1]]),
        1,
        im(&[&[1], &[1], &[1]]),
        im(&[&[0, 0], &[1, 0], &[0, 1]]),
        im(&[&[1, 0, 0], &[-1, 1, 0], &[-1, 0, 1]]),
        vec![vec![qr(1, 3), qr(1, 3)]],
        im(&[&[1]]),
        im(&[&[1]]),
    )
}

/// Phi1(x) <= ||L x||_{1,w} <= norm Phi1(x) on given data, with Phi1 from `phi1`.
pub fn sandwich_bounds(d0: &Mat, l: &Mat, w: &[Q], x: &[Q], norm: &Q) -> Res<(Q, Q)> {
    let m = w.len();
    let x = vec_n(x, m, "x")?;
    let p = weighted_projection(d0, w, &x, None)?.value;
    let lx = wnorm(w, &apply(&mat_shape(l, m, m, "L")?, &x));
    if p > lx {
        return refuse("sandwich left inequality Phi1(x) <= ||L x|| fails");
    }
    if lx > norm * &p {
        return refuse("sandwich right inequality ||L x|| <= ||L|| Phi1(x) fails");
    }
    Ok((p, lx))
}

/// The sandwich for a replayed splitting certificate: (Phi1(x), ||L x||, ||L||).
pub fn sandwich(cert: &Cert, w: &[Q], x: &[Q]) -> Res<(Q, Q, Q)> {
    let norm = verify_splitting(cert, w)?;
    let (p, lx) = sandwich_bounds(&cert.d0, &cert.l, w, x, &norm)?;
    Ok((p, lx, norm))
}

/// The 13-row system (unknowns a_0..a_2, then t_ij at 3 + 3 i + j) at s = 1, bound tau.
pub fn thirteen_rows(tau: &Q) -> Vec<(Vec<Q>, Q)> {
    let n = 12;
    let mut rows = Vec::new();
    let mut row = |entries: &[(usize, i64)], rhs: Q| {
        let mut v = vec![Q::zero(); n];
        for &(idx, c) in entries {
            v[idx] += qi(c);
        }
        rows.push((v, rhs));
    };
    for j in 0..3 {
        row(&[(j, -1), (3 + 4 * j, -1)], qi(-1));
        for i in 0..3 {
            if i != j {
                row(&[(j, 1), (3 + 3 * i + j, -1)], qi(0));
            }
        }
        row(&[(3 + j, 1), (6 + j, 1), (9 + j, 1)], tau.clone());
    }
    row(&[(0, -1), (1, -1), (2, -1)], qi(-1));
    rows
}

/// y >= 0, y^T M = 0, y^T b < 0: the system M z <= b has no solution. Returns y^T b.
pub fn verify_farkas(rows: &[(Vec<Q>, Q)], y: &[Q]) -> Res<Q> {
    if y.len() != rows.len() {
        return refuse("multiplier count differs from row count");
    }
    if y.iter().any(Signed::is_negative) {
        return refuse("a multiplier is negative");
    }
    let n = rows[0].0.len();
    if (0..n).any(|c| !(0..rows.len()).fold(Q::zero(), |acc, r| acc + &y[r] * &rows[r].0[c]).is_zero()) {
        return refuse("multiplier combination is nonzero");
    }
    let b = (0..rows.len()).fold(Q::zero(), |acc, r| acc + &y[r] * &rows[r].1);
    if !b.is_negative() {
        return refuse("combined right-hand side is not negative");
    }
    Ok(b)
}

// ---------------------------------------------------------------- 3. closure premium

pub type Edge = (i64, i64, i64);

pub struct Carrier {
    pub v: usize,
    pub d0: Mat,
    pub d1: Mat,
    /// [d0 | d2]: one row per edge, vertex columns then face columns.
    pub b: Mat,
    pub w: Vec<Q>,
    pub m: usize,
}

/// A 2-complex: oriented edges (tail, head, positive integer weight) and triangular faces.
pub fn carrier(num_vertices: i64, edges: &[Edge], faces: &[Vec<i64>]) -> Res<Carrier> {
    let inside = |x: i64| 0 <= x && x < num_vertices;
    let mut seen = Vec::new();
    for &(t, h, wt) in edges {
        if !(inside(t) && inside(h)) {
            return refuse("edge endpoint outside the carrier");
        }
        if t == h {
            return refuse("self-loop");
        }
        if wt <= 0 {
            return refuse("edge weight is not a positive int");
        }
        let key = (t.min(h), t.max(h));
        if seen.contains(&key) {
            return refuse("parallel or reversed duplicate edge");
        }
        seen.push(key);
    }
    let mut fseen: Vec<Vec<i64>> = Vec::new();
    let mut d1: Mat = Vec::new();
    for f in faces {
        let mut key = f.clone();
        key.sort();
        key.dedup();
        if f.len() != 3 || key.len() != 3 || f.iter().any(|&x| !inside(x)) {
            return refuse("degenerate face or face vertex outside the carrier");
        }
        if fseen.contains(&key) {
            return refuse("duplicate face");
        }
        fseen.push(key);
        let mut rowf = vec![Q::zero(); edges.len()];
        for (a, b) in [(f[0], f[1]), (f[1], f[2]), (f[2], f[0])] {
            let hit = edges.iter().enumerate().find_map(|(e, &(t, h, _))| {
                if (t, h) == (a, b) {
                    Some((e, 1))
                } else if (t, h) == (b, a) {
                    Some((e, -1))
                } else {
                    None
                }
            });
            match hit {
                Some((e, sgn)) => rowf[e] += qi(sgn),
                None => return refuse("face side is not a declared edge"),
            }
        }
        d1.push(rowf);
    }
    let d0: Mat = edges.iter().map(|&(t, h, _)| (0..num_vertices).map(|j| qi((j == h) as i64 - (j == t) as i64)).collect()).collect();
    let b: Mat = (0..edges.len()).map(|e| d0[e].iter().cloned().chain(d1.iter().map(|f| f[e].clone())).collect()).collect();
    let w = edges.iter().map(|&(_, _, wt)| qi(wt)).collect();
    Ok(Carrier { v: num_vertices as usize, d0, d1, b, w, m: edges.len() })
}

/// A basis of {k : M k = 0} over Q (M has n columns).
fn kernel(m: &[Vec<Q>], n: usize) -> Mat {
    if m.is_empty() {
        return ident(n);
    }
    let mut r: Mat = m.to_vec();
    let mut piv = Vec::new();
    let mut rk = 0;
    for c in 0..n {
        let Some(p) = (rk..r.len()).find(|&i| !r[i][c].is_zero()) else { continue };
        r.swap(rk, p);
        let lead = r[rk][c].clone();
        for x in r[rk].iter_mut() {
            *x = &*x / &lead;
        }
        for i in 0..r.len() {
            if i != rk && !r[i][c].is_zero() {
                let f = r[i][c].clone();
                for j in 0..n {
                    let t = &f * &r[rk][j];
                    r[i][j] -= t;
                }
            }
        }
        piv.push(c);
        rk += 1;
    }
    let mut basis = Vec::new();
    for fcol in (0..n).filter(|c| !piv.contains(c)) {
        let mut v = vec![Q::zero(); n];
        v[fcol] = Q::one();
        for (i, &pc) in piv.iter().enumerate() {
            v[pc] = -&r[i][fcol];
        }
        basis.push(v);
    }
    basis
}

fn residual_of(k: &Carrier, omega: &[Q], g: &[Q]) -> Vec<Q> {
    (0..k.m).map(|e| &omega[e] - dot(&k.b[e], g)).collect()
}

/// Certifies v* = value: the residual omega - B g has that norm, and the dual Y (|Y| <= w,
/// B^T Y = 0) gives Y . omega = value, a lower bound for every g'.
pub fn verify_span_certificate(k: &Carrier, omega: &[Q], g: &[Q], y: &[Q], value: &Q) -> Res<()> {
    let r = residual_of(k, omega, g);
    if &wnorm(&k.w, &r) != value {
        return refuse("span certificate: value differs from the residual norm");
    }
    if (0..k.m).any(|e| y[e].abs() > k.w[e]) {
        return refuse("span certificate: dual outside the weight box");
    }
    if !all_zero(&apply_t(&k.b, y, k.b[0].len())) {
        return refuse("span certificate: dual does not annihilate [d0 | d2]");
    }
    if &dot(y, omega) != value {
        return refuse("span certificate: dual value differs");
    }
    Ok(())
}

/// Certifies v_closed = value: the residual is closed with that norm, and with
/// Z = Y - d1^T lam annihilating B, every closed r' = omega - B g' has
/// ||r'|| >= Y . r' = Z . omega = value.
pub fn verify_closed_certificate(k: &Carrier, omega: &[Q], g: &[Q], y: &[Q], lam: &[Q], value: &Q) -> Res<()> {
    let r = residual_of(k, omega, g);
    if k.d1.iter().any(|f| !dot(f, &r).is_zero()) {
        return refuse("closed certificate: residual is not closed");
    }
    if &wnorm(&k.w, &r) != value {
        return refuse("closed certificate: value differs from the residual norm");
    }
    if (0..k.m).any(|e| y[e].abs() > k.w[e]) {
        return refuse("closed certificate: dual outside the weight box");
    }
    let z: Vec<Q> = (0..k.m).map(|e| &y[e] - (0..k.d1.len()).fold(Q::zero(), |acc, f| acc + &lam[f] * &k.d1[f][e])).collect();
    if !all_zero(&apply_t(&k.b, &z, k.b[0].len())) {
        return refuse("closed certificate: Y - d1^T lam does not annihilate [d0 | d2]");
    }
    if &dot(&z, omega) != value {
        return refuse("closed certificate: dual value differs");
    }
    Ok(())
}

pub struct Window {
    /// min over potentials only (gauge repairs).
    pub phi1: Q,
    pub v_star: Q,
    pub v_closed: Q,
    pub premium: Q,
    pub b1: i64,
    pub rank: usize,
    pub status: &'static str,
    /// d1 omega.
    pub curl: Vec<Q>,
}

pub fn solve_window(k: &Carrier, omega: &[Q]) -> Res<Window> {
    let omega = vec_n(omega, k.m, "omega")?;
    let cols = k.b[0].len();
    let gauge = weighted_projection(&k.d0, &k.w, &omega, None)?.value;
    let span = weighted_projection(&k.b, &k.w, &omega, None)?;
    verify_span_certificate(k, &omega, &span.g, &span.y, &span.value)?;
    let rank_b = rank_exact(&k.b);
    let b1 = k.m as i64 - rank_exact(&k.d0) as i64 - rank_exact(&k.d1) as i64;
    let v_closed = if k.d1.is_empty() {
        span.value.clone()
    } else {
        let d1b: Mat = k.d1.iter().map(|f| (0..cols).map(|c| (0..k.m).fold(Q::zero(), |acc, e| acc + &f[e] * &k.b[e][c])).collect()).collect();
        let rhs: Vec<Q> = k.d1.iter().map(|f| dot(f, &omega)).collect();
        // d1 B = [0 | d1 d1^T] and d1 omega lies in the image of the Gram matrix d1 d1^T, so
        // the system is always consistent; an inconsistent one is a defect of the checker.
        let g0 = solve_exact_n(&d1b, &rhs, cols).ok_or_else(|| Fail::Internal("closed system (d1 B) g = d1 omega is inconsistent".into()))?;
        let y0 = apply(&k.b, &g0);
        let shifted: Vec<Q> = (0..k.m).map(|e| &omega[e] - &y0[e]).collect();
        let ker = kernel(&d1b, cols);
        let v: Mat = (0..k.m).map(|e| ker.iter().map(|kv| dot(&k.b[e], kv)).collect()).collect();
        let cl = weighted_projection(&v, &k.w, &shifted, None)?;
        let g: Vec<Q> = (0..cols).map(|c| &g0[c] + (0..cl.g.len()).fold(Q::zero(), |acc, j| acc + &cl.g[j] * &ker[j][c])).collect();
        let bty = apply_t(&k.b, &cl.y, cols);
        let transposed: Mat = (0..cols).map(|c| (0..k.d1.len()).map(|f| d1b[f][c].clone()).collect()).collect();
        // The closed dual annihilates B ker(d1 B), so B^T y lies in the row space of d1 B.
        let lam = solve_exact_n(&transposed, &bty, k.d1.len()).ok_or_else(|| Fail::Internal("no multiplier for the closed dual".into()))?;
        verify_closed_certificate(k, &omega, &g, &cl.y, &lam, &cl.value)?;
        cl.value
    };
    let status = if span.value.is_zero() {
        "ExactRepair"
    } else if v_closed == span.value {
        "ClosedResidual"
    } else {
        "ActiveClosureFailure"
    };
    Ok(Window {
        phi1: gauge,
        premium: &v_closed - &span.value,
        v_star: span.value,
        v_closed,
        b1,
        rank: rank_b,
        status,
        curl: k.d1.iter().map(|f| dot(f, &omega)).collect(),
    })
}

pub fn unit(pairs: &[(i64, i64)]) -> Vec<Edge> {
    pairs.iter().map(|&(t, h)| (t, h, 1)).collect()
}

pub type CarrierSpec = (i64, Vec<Edge>, Vec<Vec<i64>>);

fn build(spec: &CarrierSpec) -> Res<Carrier> {
    carrier(spec.0, &spec.1, &spec.2)
}

/// A filled triangle with a heavy pendant path (weights 5) closing a second cycle.
pub fn premium_spec() -> CarrierSpec {
    (4, vec![(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 5), (3, 1, 5)], vec![vec![0, 1, 2]])
}
pub const PREMIUM_OMEGA: [i64; 5] = [-1, 0, 0, 1, 1];

pub fn review_spec() -> CarrierSpec {
    (5, unit(&[(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]), vec![vec![0, 1, 2], vec![2, 3, 4]])
}
pub const REVIEW_OMEGA: [i64; 8] = [0, 1, 3, 2, 0, -2, -1, 3];

pub fn bowtie_filled_spec() -> CarrierSpec {
    (5, unit(&[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]), vec![vec![0, 1, 2]])
}

pub fn filled_triangle_spec() -> CarrierSpec {
    (3, unit(&[(0, 1), (1, 2), (2, 0)]), vec![vec![0, 1, 2]])
}

pub fn wheel13() -> (CarrierSpec, Vec<Q>) {
    let mut edges: Vec<(i64, i64)> = (1..7).map(|sp| (0, sp)).collect();
    edges.extend((1..7).map(|r| (r, if r == 6 { 1 } else { r + 1 })));
    edges.push((1, 4));
    let omega = (0..13).map(|e| qi((6..12).contains(&e) as i64)).collect();
    ((7, unit(&edges), vec![vec![0, 1, 2]]), omega)
}

fn thirty_edge() -> Res<()> {
    let n = 15i64;
    let mut edges: Vec<(i64, i64)> = (0..n).map(|i| (i, (i + 1) % n)).collect();
    edges.extend((0..n).map(|i| (i, (i + 2) % n)));
    let faces: Vec<Vec<i64>> = (0..n).map(|i| vec![i, (i + 1) % n, (i + 2) % n]).collect();
    let omega: Vec<Q> = (0..2 * n).map(|e| qi((e < n) as i64)).collect();
    solve_window(&carrier(n, &unit(&edges), &faces)?, &omega).map(|_| ())
}

// ---------------------------------------------------------------- 4. repair policy

fn pow2_inv(n: u64) -> Q {
    Q::new(BigInt::one(), BigInt::one() << n)
}

#[derive(Clone, Debug)]
pub struct PolicyState {
    pub phi: Q,
    pub gamma: Q,
    pub r_cl: Q,
}

pub fn one_cell(n: i64) -> Res<PolicyState> {
    if !(0..=40).contains(&n) {
        return refuse("index outside the checked window 0..40");
    }
    let h = pow2_inv(n as u64);
    Ok(PolicyState { phi: h.abs(), gamma: h.abs(), r_cl: Q::one() })
}

/// d0 on the triangle 0->1, 1->2, 0->2.
pub fn tri_d0(f: &[Q]) -> Vec<Q> {
    vec![&f[1] - &f[0], &f[2] - &f[1], &f[2] - &f[0]]
}

pub fn tri_curl(x: &[Q]) -> Q {
    &x[0] + &x[1] - &x[2]
}

/// Certifies min_f' ||x - d0 f'||_1 = ||x - d0 f||_1 on the filled triangle: |y_i| <= 1,
/// y annihilates d0, and y . x = ||x - d0 f||_1.
pub fn verify_tri_phi(x: &[Q], f: &[Q], y: &[Q]) -> Res<Q> {
    let (x, f, y) = (vec_n(x, 3, "x")?, vec_n(f, 3, "repair")?, vec_n(y, 3, "dual")?);
    if y.iter().any(|v| v.abs() > Q::one()) {
        return refuse("triangle Phi1 certificate: dual outside the unit box");
    }
    if !all_zero(&[-&y[0] - &y[2], &y[0] - &y[1], &y[1] + &y[2]]) {
        return refuse("triangle Phi1 certificate: dual does not annihilate d0");
    }
    let value = x.iter().zip(tri_d0(&f)).fold(Q::zero(), |acc, (a, b)| acc + (a - b).abs());
    if dot(&y, &x) != value {
        return refuse("triangle Phi1 certificate: dual value differs from the residual norm");
    }
    Ok(value)
}

/// Phi1 on the filled triangle with gauge repairs: |d1 x|, certified by the repair
/// f = (0, x01, x01 + x12) and the dual y = sign(d1 x) (1, 1, -1).
pub fn tri_phi(x: &[Q]) -> Res<Q> {
    let sg = if tri_curl(x).is_negative() { -1 } else { 1 };
    verify_tri_phi(x, &[Q::zero(), x[0].clone(), &x[0] + &x[1]], &qv(&[sg, sg, -sg]))
}

pub fn tri_state(n: i64) -> Res<PolicyState> {
    if !(0..=40).contains(&n) {
        return refuse("index outside the checked window 0..40");
    }
    let sv = pow2_inv(n as u64);
    let x = [sv.clone(), sv, Q::zero()];
    let phi = tri_phi(&x)?;
    let gamma = tri_curl(&x).abs();
    Ok(PolicyState { r_cl: &gamma / &phi, phi, gamma })
}

/// The strict-decrease gate on Phi1.
pub fn gate(cur_phi: &Q, next_phi: &Q) -> bool {
    next_phi < cur_phi
}

pub fn r_cl(phi: &Q, gamma: &Q) -> Res<Q> {
    if phi.is_zero() {
        return refuse("R_cl is undefined when Phi1 = 0");
    }
    Ok(gamma / phi)
}

/// Phi1(h_n) = 2^-n on the one-cell window, exact for every index n >= 0.
pub fn one_cell_phi(n: i64) -> Res<Q> {
    if n < 0 {
        return refuse("index is not a nonnegative int");
    }
    Ok(pow2_inv(n as u64))
}

/// Refuses every candidate uniform drop epsilon = p/q > 0: the step
/// n = max(0, bits(q) - bits(p)) is accepted by the gate and drops by 2^-(n+1) < eps, since
/// p 2^(n+1) >= 2^(bits(p) + n) >= 2^bits(q) > q. Never returns Ok.
pub fn uniform_decrement(eps: &Q) -> Res<()> {
    if !eps.is_positive() {
        return refuse("a nonpositive epsilon is not a uniform drop");
    }
    let n = eps.denom().bits().saturating_sub(eps.numer().bits()) as i64;
    let (a, b) = (one_cell_phi(n)?, one_cell_phi(n + 1)?);
    let drop = &a - &b;
    if b < a && &drop < eps {
        return refuse(format!("no uniform decrement: drop 2^-{} < {eps} at accepted step {n}", n + 1));
    }
    Err(Fail::Internal("the chosen step does not undercut epsilon".into()))
}

// ---------------------------------------------------------------- cases

type Valid = fn() -> Res<String>;
type Refused = Box<dyn Fn() -> Res<()>>;

fn v(x: &[i64]) -> Vec<Q> {
    qv(x)
}

fn valid_dup_two_vs_one() -> Res<String> {
    let p = duplicated(&[1, 1])?;
    req!(p.raw(&v(&[1]))? == qi(2));
    let val = p.verify_quotient_certificate(&v(&[1]), &v(&[-1]), &v(&[0, 1]), &v(&[0, 1]), &qi(1))?;
    req!(val == qi(1) && p.quotient(&v(&[1]))?.value == qi(1));
    Ok("raw 2, quot 1, dual (0, 1)".into())
}

fn valid_dup_weighted() -> Res<String> {
    let p = duplicated(&[2, 3])?;
    req!(p.raw(&v(&[1]))? == qi(5));
    req!(p.verify_quotient_certificate(&v(&[1]), &v(&[-1]), &v(&[0, 1]), &v(&[0, 3]), &qi(3))? == qi(3));
    req!(p.quotient(&v(&[1]))?.value == qi(3));
    Ok("weights (2, 3): raw 5, quot 3, dual (0, 3)".into())
}

fn valid_dup_farkas() -> Res<String> {
    let (x, u, gap) = duplicated(&[1, 1])?.verify_vertex_farkas(&dup_farkas())?;
    req!(x == v(&[1]) && u == v(&[-1]) && gap == (qi(2), qi(1)), "x = {x:?}, u = {u:?}, gap = {gap:?}");
    Ok("vertex (1, 1) Farkas certificate gives x = 1, u = -1, raw 2 > 1".into())
}

fn valid_opp_table() -> Res<String> {
    let p = opposite()?;
    p.verify_vertex_table(&opp_table())?;
    for a in -6..7 {
        let x = [qr(a, 2)];
        req!(p.raw(&x)? == p.quotient(&x)?.value, "raw differs from quot at {a}/2");
    }
    Ok("complete table; raw = quot on 13 grid points".into())
}

fn valid_dup_no_table_by_gap() -> Res<String> {
    let p = duplicated(&[1, 1])?;
    for x in 1..4 {
        req!(p.quotient(&v(&[x]))?.value < p.raw(&v(&[x]))?, "no gap at x = {x}");
    }
    Ok("raw > quot at x = 1, 2, 3, so no complete table exists (sufficiency)".into())
}

fn identity_problem() -> Res<RepairQuotientProblem> {
    RepairQuotientProblem::new(1, 1, &col(&[1]), &col(&[1]), &v(&[1]))
}

fn valid_zero_and_descent() -> Res<String> {
    let p = identity_problem()?;
    req!(p.verify_zero_test_gap(&v(&[1]), &v(&[-1]))? == qi(1));
    p.verify_quotient_descent(&col(&[1]), &col(&[1]), 1)?;
    p.verify_raw_descent(&col(&[0]), 1)?;
    Ok("zero-test gap 1; quotient descent with G = (1); raw descent for d0 = 0".into())
}

fn valid_line2_family() -> Res<String> {
    let w = v(&[1, 1]);
    let hs = [qi(0), qr(1, 2), qi(1), qi(2)];
    let mut norms = Vec::new();
    for h in &hs {
        norms.push(format!("'{h}': '{}'", verify_splitting(&line2(h.clone()), &w)?));
    }
    let norms = format!("{{{}}}", norms.join(", "));
    req!(norms == "{'0': '1', '1/2': '1', '1': '1', '2': '3'}", "{norms}");
    req!(apply(&line2(qr(1, 2)).l, &v(&[3, 1])) == v(&[1, -1]));
    req!(sandwich(&line2(qi(2)), &w, &v(&[1, 0]))? == (qi(1), qi(3), qi(3)));
    for h in &hs {
        for x in [v(&[3, 1]), v(&[1, 0]), vec![qr(-2, 3), qi(5)]] {
            sandwich(&line2(h.clone()), &w, &x)?;
        }
    }
    Ok(format!("norms {norms}; L(3, 1) = (1, -1) at H = 1/2; H = 2 attains 3 at e1"))
}

fn valid_weighted_seven() -> Res<String> {
    req!(weighted_l1_operator_norm(&im(&[&[1, 0], &[2, 1]]), &v(&[1, 3]))? == qi(7));
    req!(weighted_l1_operator_norm(&[], &[])? == qi(0));
    Ok("||[[1,0],[2,1]]||_(1,3) = 7".into())
}

fn valid_transport() -> Res<String> {
    verify_transport(&im(&[&[0, 1], &[1, 0]]), &line2(qi(0)).c, &line2(qi(1)).c)?;
    Ok("swap carries H = 0 to H = 1".into())
}

fn valid_extremes() -> Res<String> {
    let id = ident(2);
    let empty_cols: Mat = vec![vec![], vec![]];
    let full = make_cert(id.clone(), 2, id.clone(), empty_cols.clone(), id.clone(), empty_cols.clone(), id.clone(), id.clone());
    let zero = make_cert(empty_cols.clone(), 0, empty_cols, id.clone(), id, vec![], vec![], vec![]);
    req!(verify_splitting(&full, &v(&[1, 5]))? == qi(0));
    req!(verify_splitting(&zero, &v(&[1, 5]))? == qi(1));
    Ok("full image distortion 0, zero image distortion 1".into())
}

fn ones13() -> Vec<Q> {
    vec![Q::one(); 13]
}

fn valid_line3() -> Res<String> {
    let cert = line3_uniform();
    let n = verify_splitting(&cert, &v(&[1, 1, 1]))?;
    let (p, l, _) = sandwich(&cert, &v(&[1, 1, 1]), &v(&[1, 0, 0]))?;
    req!(n == qr(4, 3) && p == qi(1) && l == qr(4, 3));
    let b1 = verify_farkas(&thirteen_rows(&qi(1)), &ones13())?;
    let b2 = verify_farkas(&thirteen_rows(&qr(1333, 1000)), &ones13())?;
    req!(thirteen_rows(&qi(1)).len() == 13 && b1 == qi(-1) && b2 == qr(-1, 1000));
    Ok("uniform splitting attains 4/3 at e1; 13-row certificate at tau = 1 (rhs -1) and 1333/1000".into())
}

fn valid_premium() -> Res<String> {
    let r = solve_window(&build(&premium_spec())?, &v(&PREMIUM_OMEGA))?;
    req!(r.v_star == qi(4) && r.v_closed == qr(16, 3) && r.premium == qr(4, 3) && r.status == "ActiveClosureFailure", "v* = {}, v_closed = {}, {}", r.v_star, r.v_closed, r.status);
    req!(r.curl == v(&[-1]));
    Ok("v* = 4, v_closed = 16/3, premium 4/3, ActiveClosureFailure; d1 omega = -1".into())
}

fn premium_hand() -> (Vec<Q>, Vec<Q>, Vec<Q>, Vec<Q>, Vec<Q>) {
    let span_y = vec![qi(-1), qr(1, 2), qr(1, 2), qr(3, 2), qr(3, 2)];
    let span_g = v(&[0, 2, 1, 1, 1]);
    let closed_g = vec![qi(0), qi(2), qi(1), qi(1), qr(-1, 3)];
    (span_g, span_y, closed_g, v(&[-1, 1, 1, 2, 2]), vec![qr(1, 3)])
}

fn valid_premium_hand_certificates() -> Res<String> {
    let k = build(&premium_spec())?;
    let om = v(&PREMIUM_OMEGA);
    let (span_g, span_y, closed_g, closed_y, closed_lam) = premium_hand();
    verify_span_certificate(&k, &om, &span_g, &span_y, &qi(4))?;
    verify_closed_certificate(&k, &om, &closed_g, &closed_y, &closed_lam, &qr(16, 3))?;
    Ok("hand certificates: (alpha, t) = (0,2,1,1; 1) and (0,2,1,1; -1/3), duals Y, lam = 1/3".into())
}

fn valid_review() -> Res<String> {
    let r = solve_window(&build(&review_spec())?, &v(&REVIEW_OMEGA))?;
    req!(r.v_star == qi(3) && r.v_closed == qi(3) && r.b1 == 2 && r.status == "ClosedResidual", "v* = {}, v_closed = {}, b1 = {}, {}", r.v_star, r.v_closed, r.b1, r.status);
    Ok("v* = v_closed = 3, b1 = 2, ClosedResidual".into())
}

fn valid_bowtie() -> Res<String> {
    let r = solve_window(&build(&bowtie_filled_spec())?, &v(&[1; 6]))?;
    req!(r.phi1 == qi(6) && r.v_star == qi(3) && r.v_closed == qi(3) && r.b1 == 1 && r.status == "ClosedResidual", "Phi1 = {}, v* = {}, v_closed = {}, b1 = {}, {}", r.phi1, r.v_star, r.v_closed, r.b1, r.status);
    Ok("bowtie, one lobe filled: Phi1 = 6, v* = v_closed = 3, b1 = 1".into())
}

fn valid_filled_triangle() -> Res<String> {
    let r = solve_window(&build(&filled_triangle_spec())?, &v(&[1, 1, 1]))?;
    req!(r.phi1 == qi(3) && r.v_star == qi(0) && r.status == "ExactRepair", "Phi1 = {}, v* = {}, {}", r.phi1, r.v_star, r.status);
    Ok("filled triangle, cyclic omega: Phi1 = 3, v* = 0, ExactRepair".into())
}

fn valid_wheel() -> Res<String> {
    let (spec, omega) = wheel13();
    let r = solve_window(&build(&spec)?, &omega)?;
    req!(r.v_star == qi(6) && r.premium == qi(0) && r.status == "ClosedResidual" && r.curl == v(&[1]), "v* = {}, premium = {}, {}", r.v_star, r.premium, r.status);
    Ok("13-edge carrier: d1 omega = 1 (not closed), v* = 6, premium 0, ClosedResidual".into())
}

fn valid_one_cell_run() -> Res<String> {
    for n in 0..40 {
        let (a, b) = (one_cell(n)?, one_cell(n + 1)?);
        req!(gate(&a.phi, &b.phi) && a.phi == pow2_inv(n as u64) && a.r_cl == qi(1));
        req!(&a.phi - &b.phi == pow2_inv(n as u64 + 1));
    }
    for n in 0..41 {
        req!(!one_cell(n)?.phi.is_zero());
    }
    Ok("Phi1 = Gamma2 = 2^-n for n <= 40, every step accepted, never 0, R_cl = 1".into())
}

fn valid_tri_run() -> Res<String> {
    for n in 0..40 {
        let (a, b) = (tri_state(n)?, tri_state(n + 1)?);
        req!(gate(&a.phi, &b.phi) && a.phi == qi(2) * pow2_inv(n as u64) && a.r_cl == qi(1));
    }
    Ok("triangle: Phi1(delta_n) = 2^(1-n), R_cl = 1, every step accepted".into())
}

fn valid_coboundary_edit() -> Res<String> {
    let base = v(&[1, 1, 0]);
    let shifted: Vec<Q> = base.iter().zip(tri_d0(&v(&[0, 0, 5]))).map(|(a, b)| a + b).collect();
    req!(shifted == v(&[1, 6, 5]));
    req!(tri_phi(&shifted)? == qi(2) && tri_phi(&base)? == qi(2));
    let l1 = |x: &[Q]| x.iter().fold(Q::zero(), |acc, t| acc + t.abs());
    req!(l1(&shifted) == qi(12) && l1(&base) == qi(2));
    req!(!gate(&tri_phi(&base)?, &tri_phi(&shifted)?));
    Ok("(1,1,0) + d0(0,0,5) = (1,6,5): Phi1 stays 2, raw l1 2 -> 12, gate refuses".into())
}

pub fn valid_cases() -> Vec<(&'static str, Valid)> {
    vec![
        ("fixture:gamma_duplicated_raw2_quot1", valid_dup_two_vs_one),
        ("fixture:gamma_weighted_raw5_quot3", valid_dup_weighted),
        ("fixture:gamma_farkas_gap", valid_dup_farkas),
        ("fixture:gamma_opposite_vertex_table", valid_opp_table),
        ("fixture:gamma_duplicated_has_gaps", valid_dup_no_table_by_gap),
        ("fixture:gamma_zero_test_and_descent", valid_zero_and_descent),
        ("fixture:splitting_line2_family", valid_line2_family),
        ("fixture:splitting_weighted_norm_seven", valid_weighted_seven),
        ("fixture:splitting_transport", valid_transport),
        ("fixture:splitting_extreme_images", valid_extremes),
        ("fixture:splitting_line3_four_thirds", valid_line3),
        ("fixture:solver_closure_premium", valid_premium),
        ("fixture:solver_closure_premium_hand_certificates", valid_premium_hand_certificates),
        ("fixture:solver_review_counterexample", valid_review),
        ("fixture:solver_bowtie_one_lobe", valid_bowtie),
        ("fixture:solver_filled_triangle_exact", valid_filled_triangle),
        ("fixture:solver_wheel13_zero_premium", valid_wheel),
        ("fixture:policy_one_cell_zeno", valid_one_cell_run),
        ("fixture:policy_triangle_zeno", valid_tri_run),
        ("fixture:policy_coboundary_edit_refused", valid_coboundary_edit),
    ]
}

fn tampered(cert: Cert, c: Mat, l: Mat) -> Cert {
    Cert { c, l, ..cert }
}

/// Each case breaks one condition; the second entry is the start of the refusal its guard
/// raises, so a case refused by any other guard counts as a failure. The Python original
/// had three more cases (a float matrix entry, a float omega entry and a bool sign vector);
/// exact entry types make those inputs unrepresentable here.
pub fn refusal_cases() -> Vec<(&'static str, &'static str, Refused)> {
    // the good quotient certificate of the duplicated problem, with one field replaced
    fn qcert(residual: &[i64], dual: &[i64], value: i64) -> Res<()> {
        duplicated(&[1, 1])?.verify_quotient_certificate(&v(&[1]), &v(&[-1]), &v(residual), &v(dual), &qi(value)).map(|_| ())
    }
    fn opp_with(extra: Option<(Vec<i32>, Vec<Q>)>, keep: usize) -> Res<()> {
        let mut t: Vec<_> = opp_table().into_iter().take(keep).collect();
        t.extend(extra);
        opposite()?.verify_vertex_table(&t)
    }
    fn farkas_with(change: fn(&mut Farkas)) -> Res<()> {
        let mut f = dup_farkas();
        change(&mut f);
        duplicated(&[1, 1])?.verify_vertex_farkas(&f).map(|_| ())
    }
    fn split(cert: Cert, w: &[i64]) -> Res<()> {
        verify_splitting(&cert, &v(w)).map(|_| ())
    }
    fn span(g: Vec<Q>, y: Vec<Q>, value: Q) -> Res<()> {
        verify_span_certificate(&build(&premium_spec())?, &v(&PREMIUM_OMEGA), &g, &y, &value)
    }
    fn closed(g: Vec<Q>, y: Vec<Q>, lam: Vec<Q>, value: Q) -> Res<()> {
        verify_closed_certificate(&build(&premium_spec())?, &v(&PREMIUM_OMEGA), &g, &y, &lam, &value)
    }
    fn car(nv: i64, edges: Vec<Edge>, faces: Vec<Vec<i64>>) -> Res<()> {
        carrier(nv, &edges, &faces).map(|_| ())
    }
    let half = || qr(1, 2);
    let tri = || unit(&[(0, 1), (1, 2), (2, 0)]);
    let cases: Vec<(&'static str, &'static str, Refused)> = vec![
        ("quotient_dual_outside_box", "dual outside the weight box", Box::new(|| qcert(&[0, 1], &[0, 2], 1))),
        ("quotient_dual_not_annihilating", "dual does not annihilate A", Box::new(|| qcert(&[0, 1], &[1, 1], 1))),
        ("quotient_dual_pairing", "dual pairing with D x differs", Box::new(|| qcert(&[0, 1], &[0, 0], 1))),
        ("quotient_value_understated", "value differs from the weighted norm", Box::new(|| qcert(&[0, 1], &[0, 1], 0))),
        ("quotient_residual_mismatch", "residual differs from D x + A u", Box::new(|| qcert(&[1, 1], &[0, 1], 1))),
        ("vector_wrong_length", "x: expected 1 entries", Box::new(|| duplicated(&[1, 1])?.raw(&v(&[1, 2])).map(|_| ()))),
        (
            "matrix_wrong_rows",
            "D: expected 2 rows",
            Box::new(|| RepairQuotientProblem::new(1, 1, &col(&[1]), &col(&[1, 0]), &v(&[1, 1])).map(|_| ())),
        ),
        (
            "projection_uncertified",
            "projection value has no zero-gap dual",
            Box::new(|| {
                let uncertified = |_: &Mat, _: &[Q]| -> Res<Phi1> { Ok(Phi1 { value: Q::zero(), certified: false, a: vec![], y: None, active_sets: 0, rank: 0 }) };
                weighted_projection(&im(&[&[1]]), &v(&[1]), &v(&[1]), Some(&uncertified)).map(|_| ())
            }),
        ),
        ("vertex_table_missing", "vertex table has no entry", Box::new(|| opp_with(None, 3))),
        ("vertex_table_not_annihilating", "extension for (1, 1) does not annihilate A", Box::new(|| opp_with(Some((vec![1, 1], v(&[1, 0]))), 3))),
        ("vertex_table_misses_restriction", "extension for (1, 1) misses the restriction", Box::new(|| opp_with(Some((vec![1, 1], v(&[0, 0]))), 3))),
        ("vertex_table_duplicate", "vertex table repeats", Box::new(|| opp_with(Some((vec![1, 1], v(&[1, 1]))), 4))),
        ("vertex_table_stray_sign", "vertex table has a stray sign vector", Box::new(|| opp_with(Some((vec![0, 1], v(&[0, 0]))), 4))),
        (
            "vertex_table_outside_box_for_duplicated",
            "extension for (-1, -1) leaves the weight box",
            Box::new(|| {
                duplicated(&[1, 1])?.verify_vertex_table(&[
                    (vec![-1, -1], v(&[0, -2])),
                    (vec![-1, 1], v(&[0, 0])),
                    (vec![1, -1], v(&[0, 0])),
                    (vec![1, 1], v(&[0, 2])),
                ])
            }),
        ),
        ("vertex_rows_over_limit", "17 rows exceed", Box::new(|| all_sign_vectors(MAX_VERTEX_ROWS + 1).map(|_| ()))),
        ("farkas_combination_nonzero", "Farkas combination is nonzero", Box::new(|| farkas_with(|f| f.upper = v(&[0, 2])))),
        ("farkas_negative_multiplier", "a Farkas multiplier is negative", Box::new(|| farkas_with(|f| f.lower = v(&[-1, 0])))),
        ("farkas_on_extendable_vertex", "Farkas bound is not negative", Box::new(|| farkas_with(|f| f.sign = vec![1, -1]))),
        ("no_value_gap_opposite", "residual norm is not below", Box::new(|| opposite()?.verify_value_gap(&v(&[1]), &v(&[0])).map(|_| ()))),
        ("no_zero_test_gap", "pair does not separate", Box::new(|| identity_problem()?.verify_zero_test_gap(&v(&[0]), &v(&[0])).map(|_| ()))),
        ("raw_descent_fails", "D d0 is nonzero", Box::new(|| identity_problem()?.verify_raw_descent(&col(&[1]), 1))),
        ("quotient_descent_fails", "D d0 differs from A G", Box::new(|| identity_problem()?.verify_quotient_descent(&col(&[1]), &col(&[2]), 1))),
        ("zero_weight", "a weight is not strictly positive", Box::new(|| duplicated(&[1, 0]).map(|_| ()))),
        ("splitting_inverse_tampered", "S S^-1 = I fails", Box::new(move || split(Cert { sinv: ident(2), ..line2(half()) }, &[1, 1]))),
        ("splitting_basis_outside_image", "B = d0 F fails", Box::new(|| split(Cert { d0: im(&[&[1], &[2]]), ..line2(qi(0)) }, &[1, 1]))),
        ("splitting_d0_not_in_basis_span", "d0 = B E fails", Box::new(|| split(Cert { e: im(&[&[2]]), ..line2(qi(0)) }, &[1, 1]))),
        (
            "splitting_residual_tampered",
            "C + L = I fails",
            Box::new(move || {
                let good = line2(half());
                let l = vec![vec![qi(0), good.l[0][1].clone()], good.l[1].clone()];
                split(tampered(good.clone(), good.c, l), &[1, 1])
            }),
        ),
        ("splitting_not_idempotent", "C C = C fails", Box::new(|| split(tampered(line2(qi(0)), im(&[&[2, 0], &[0, 0]]), im(&[&[-1, 0], &[0, 1]])), &[1, 1]))),
        (
            "splitting_residual_does_not_kill_d0",
            "L d0 = 0 fails",
            Box::new(|| split(tampered(line2(qi(0)), im(&[&[1, 0], &[0, 0]]), im(&[&[0, 0], &[0, 1]])), &[1, 1])),
        ),
        (
            "splitting_projection_of_another_parameter",
            "C = B (U + H Q) fails",
            Box::new(|| split(tampered(line2(qi(0)), line2(qi(1)).c, line2(qi(1)).l), &[1, 1])),
        ),
        ("splitting_zero_weight", "a weight is not strictly positive", Box::new(|| split(line2(qi(0)), &[1, 0]))),
        (
            "sandwich_without_image_condition",
            "sandwich left inequality",
            Box::new(|| sandwich_bounds(&im(&[&[0]]), &im(&[&[0]]), &v(&[1]), &v(&[1]), &qi(1)).map(|_| ())),
        ),
        (
            "sandwich_norm_understated",
            "sandwich right inequality",
            Box::new(|| sandwich_bounds(&line2(qi(2)).d0, &line2(qi(2)).l, &v(&[1, 1]), &v(&[1, 0]), &qi(2)).map(|_| ())),
        ),
        ("transport_fails", "T C = C' T fails", Box::new(|| verify_transport(&im(&[&[0, 1], &[1, 0]]), &line2(qi(0)).c, &line2(qi(0)).c))),
        ("farkas13_count", "multiplier count differs", Box::new(|| verify_farkas(&thirteen_rows(&qi(1)), &v(&[1; 12])).map(|_| ()))),
        (
            "farkas13_negative",
            "a multiplier is negative",
            Box::new(|| {
                let mut y = ones13();
                y[12] = qi(-1);
                verify_farkas(&thirteen_rows(&qi(1)), &y).map(|_| ())
            }),
        ),
        (
            "farkas13_tampered",
            "multiplier combination is nonzero",
            Box::new(|| {
                let mut y = ones13();
                y[12] = qi(0);
                verify_farkas(&thirteen_rows(&qi(1)), &y).map(|_| ())
            }),
        ),
        (
            "farkas13_at_four_thirds",
            "combined right-hand side is not negative",
            Box::new(|| verify_farkas(&thirteen_rows(&qr(4, 3)), &ones13()).map(|_| ())),
        ),
        (
            "premium_span_value_off_residual",
            "span certificate: value differs from the residual norm",
            Box::new(|| {
                let h = premium_hand();
                span(h.0, h.1, qi(5))
            }),
        ),
        (
            "premium_span_dual_outside_box",
            "span certificate: dual outside the weight box",
            Box::new(|| span(vec![qi(0), qr(6, 7), qr(3, 7), qr(3, 7), qr(3, 7)], v(&[-2, 1, 1, 3, 3]), qi(8))),
        ),
        (
            "premium_span_dual_not_annihilating",
            "span certificate: dual does not annihilate",
            Box::new(|| span(premium_hand().0, vec![qi(-1), qi(0), qi(0), qr(3, 2), qr(3, 2)], qi(4))),
        ),
        ("premium_span_dual_value_off", "span certificate: dual value differs", Box::new(|| span(v(&[0; 5]), premium_hand().1, qi(11)))),
        (
            "premium_unclosed_residual_as_closed",
            "closed certificate: residual is not closed",
            Box::new(|| {
                let h = premium_hand();
                closed(h.0, h.3, h.4, qi(4))
            }),
        ),
        (
            "premium_closed_value_understated",
            "closed certificate: value differs from the residual norm",
            Box::new(|| {
                let h = premium_hand();
                closed(h.2, h.3, h.4, qi(5))
            }),
        ),
        (
            "premium_closed_dual_outside_box",
            "closed certificate: dual outside the weight box",
            Box::new(|| closed(premium_hand().2, v(&[0, 2, 2, 2, 2]), vec![qr(4, 3)], qr(16, 3))),
        ),
        (
            "premium_closed_dual_not_annihilating",
            "closed certificate: Y - d1^T lam does not annihilate",
            Box::new(|| {
                let h = premium_hand();
                closed(h.2, v(&[-1, 1, 1, 3, 1]), h.4, qr(16, 3))
            }),
        ),
        (
            "premium_closed_dual_value_off",
            "closed certificate: dual value differs",
            Box::new(|| {
                let h = premium_hand();
                closed(vec![qi(0), qi(0), qi(0), qi(0), qr(-1, 3)], h.3, h.4, qr(34, 3))
            }),
        ),
        ("carrier_endpoint_outside", "edge endpoint outside", Box::new(|| car(2, vec![(0, 2, 1)], vec![]))),
        ("carrier_self_loop", "self-loop", Box::new(|| car(2, vec![(0, 0, 1), (0, 1, 1)], vec![]))),
        ("carrier_zero_weight", "edge weight is not a positive int", Box::new(|| car(2, vec![(0, 1, 0)], vec![]))),
        ("carrier_reversed_duplicate", "parallel or reversed duplicate edge", Box::new(|| car(3, unit(&[(0, 1), (1, 0), (1, 2)]), vec![]))),
        ("carrier_degenerate_face", "degenerate face", Box::new(move || car(3, tri(), vec![vec![0, 1, 1]]))),
        ("carrier_duplicate_face", "duplicate face", Box::new(move || car(3, tri(), vec![vec![0, 1, 2], vec![1, 2, 0]]))),
        ("carrier_face_side_missing", "face side is not a declared edge", Box::new(|| car(3, unit(&[(0, 1), (1, 2)]), vec![vec![0, 1, 2]]))),
        (
            "triangle_phi_dual_outside_box",
            "triangle Phi1 certificate: dual outside the unit box",
            Box::new(|| verify_tri_phi(&v(&[1, 1, 0]), &v(&[0, 1, 2]), &v(&[2, 2, -2])).map(|_| ())),
        ),
        (
            "triangle_phi_dual_not_annihilating",
            "triangle Phi1 certificate: dual does not annihilate d0",
            Box::new(|| verify_tri_phi(&v(&[1, 1, 0]), &v(&[0, 1, 2]), &v(&[1, 1, 0])).map(|_| ())),
        ),
        (
            "triangle_phi_repair_not_optimal",
            "triangle Phi1 certificate: dual value differs",
            Box::new(|| verify_tri_phi(&v(&[1, 1, 0]), &v(&[0, 0, 5]), &v(&[1, 1, -1])).map(|_| ())),
        ),
        ("r_cl_at_zero", "R_cl is undefined when Phi1 = 0", Box::new(|| r_cl(&qi(0), &qi(0)).map(|_| ()))),
        ("policy_uniform_decrement", "no uniform decrement: drop 2^-4 < 1/8", Box::new(|| uniform_decrement(&qr(1, 8)))),
        (
            "policy_uniform_decrement_below_any_window",
            "no uniform decrement: drop 2^-51 < 1/1125899906842624",
            Box::new(|| uniform_decrement(&pow2_inv(50))),
        ),
        ("policy_uniform_decrement_huge_epsilon", "no uniform decrement: drop 2^-1 < 7", Box::new(|| uniform_decrement(&qi(7)))),
        ("policy_nonpositive_epsilon", "a nonpositive epsilon is not a uniform drop", Box::new(|| uniform_decrement(&qi(0)))),
        ("policy_index_not_int", "index is not a nonnegative int", Box::new(|| one_cell_phi(-1).map(|_| ()))),
        ("policy_index_window", "index outside the checked window 0..40", Box::new(|| one_cell(41).map(|_| ()))),
        ("policy_triangle_index_window", "index outside the checked window 0..40", Box::new(|| tri_state(41).map(|_| ()))),
        ("solver_thirty_edge_over_active_set_cap", "active-set cap exceeded", Box::new(thirty_edge)),
    ];
    cases
}

pub fn run_cases() -> Vec<CaseRow> {
    let mut out = Vec::new();
    for (name, f) in valid_cases() {
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            // a valid control that fails is a failure
            Err(e) => (format!("valid control failed: {}: {}", e.kind(), e.message()), false),
        };
        out.push(CaseRow { case: name.to_string(), expect_accept: true, code: None, ok, detail: J::Str(detail) });
    }
    for (name, expect, f) in refusal_cases() {
        let (detail, ok) = match f() {
            Ok(()) => ("NOT refused".to_string(), false),
            Err(Fail::Refusal(m)) if m.starts_with(expect) => (format!("refused: {m}"), true),
            Err(Fail::Refusal(m)) => (format!("refused by another guard: {m} (expected: {expect})"), false),
            // a wrong failure type is not a refusal
            Err(e) => (format!("crashed instead of refusing: {}: {}", e.kind(), e.message()), false),
        };
        out.push(CaseRow { case: format!("refusal:{name}"), expect_accept: false, code: None, ok, detail: J::Str(detail) });
    }
    out
}
