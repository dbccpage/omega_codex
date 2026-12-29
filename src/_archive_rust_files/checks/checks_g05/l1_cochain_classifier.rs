//! Exact rational cochain classifier and weighted-L1 certificate checker, with
//! fixtures and adversarial controls. Every figure is FINITE_COMPUTATION.
//!
//! Port of the former `scripts/check_l1_cochain_classifier.py`.
//!
//! Layer: operational specification (a checker over supplied data). It is not a
//! solver for the L1 problem, it searches for no certificate, and it asserts no
//! cohomology class unless the caller supplies the complete list of 2-cells.
//!
//! Source (read-only, reconstructed from the stated claims; nothing is copied and no
//! legacy data file is read): LGGR 0b026fac77076df047bcc77f2dfd6533d9e91f11,
//! lggr/linear.py (`classify_cochain`, `verify_l1_certificate`), tests/test_linear.py and
//! tests/test_stress_multicycle_and_merges.py (the instance formulas of the complete
//! graph K9 with three tied weight values and of the 6x6 torus grid).
//!
//! Setting. D0 is a matrix with one row per edge and one column per vertex (the
//! coboundary of 0-cochains), h is a 1-cochain (one rational per edge), D1 is an
//! optional matrix with one row per 2-cell and one column per edge.
//!
//! `classify_cochain(D0, h, D1)`: exact Gaussian elimination over the RATIONALS solves
//! D0 x = h.
//! - a supplied D1 is checked for D1 D0 = 0 FIRST, before any solve (NOT_A_COMPLEX
//!   otherwise, even when h is exact);
//! - EXACT: a potential x exists; it is re-verified by substitution;
//! - otherwise, with D1 given: CLOSURE_FAILURE when D1 h != 0, CLOSED_NONEXACT when D1 h = 0;
//! - otherwise, with no D1: NONEXACT_NO_H1_CLAIM (no class is asserted without 2-cells).
//! Scope. The classifier is over Q. It does not decide integer potentials or integer
//! torsion (fixture `rational_not_integral`: D0 = [[2]], h = [1], potential 1/2). The
//! label CLOSED_NONEXACT is an H1 statement only if D1 lists ALL 2-cells (admission); a
//! D1 with fewer rows can move a CLOSURE_FAILURE to CLOSED_NONEXACT, and can also remove
//! a NOT_A_COMPLEX refusal.
//!
//! `verify_l1_certificate(D0, w, h, x, z)`: task: lower-bound (and possibly certify the
//! optimum of) min over potentials x of sum_e w_e |h_e - (D0 x)_e|. Comparison class:
//! all rational potentials. Cost measure: weighted L1 norm of the residual with strictly
//! positive rational weights w. Conditions, each with a typed refusal: weights strictly
//! positive; |z_e| <= w_e for every edge; D0^T z = 0. Then z.h is a lower bound for every
//! potential (weak duality), and the primal value of the supplied x is recomputed. Equal
//! values give OPTIMALITY_VERIFIED; otherwise a strictly positive bound gives
//! NONREPAIRABLE; otherwise LOWER_BOUND_ONLY. The certificates are supplied, not
//! searched. Soundness is `WitnessedDifference.Obstruction.dual_certificate_lower_bound`
//! and `matching_certificate_is_optimal`; the Lean theorems are stated on Int, and this
//! module works over the rationals. The passage from rational data to Int by clearing
//! denominators is a scaling argument that is not formalised. Nothing is claimed for
//! real data.
//!
//! Larger fixtures. K9 (9 vertices, 36 edges, cycle rank 28) and the 6x6 torus grid (36
//! vertices, 72 edges, cycle rank 37) are rebuilt from the legacy instance formulas. Their
//! certificates (a potential and a dual vector each) are literals below. They were found
//! once, outside this check, with the repository's exact solver (`exact_quotient_l1`) and
//! are accepted here only through `verify_l1_certificate`, which gives
//! OPTIMALITY_VERIFIED with optimum 61/12 for K9 and 29/20 for the torus.
//!
//! Differences from the Python script: entries are `BigRational` by type, so the controls
//! that injected a float, a bool or a string (`float_in_dual`, `float_in_cochain`,
//! `float_in_boundary_matrix`, `string_entry`; refusal codes FLOAT_INPUT and BAD_ENTRY)
//! have no counterpart and are dropped. The counts are 17 valid and 15 adversarial.
//!
//! Usage: `check_l1_cochain_classifier [--json]`.

use crate::cycle_balance_phi1::{parse_json_flag, q, qf, qmat, qvec, QMat, Q};
use crate::jsonw::{self, frac_str, J};
use num_traits::{Signed, Zero};
use std::fmt;

/// Typed refusal: `code` names the violated condition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub code: &'static str,
    pub detail: String,
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.detail.is_empty() {
            f.write_str(self.code)
        } else {
            write!(f, "{}: {}", self.code, self.detail)
        }
    }
}

fn refused<T>(code: &'static str, detail: impl Into<String>) -> Result<T, Refused> {
    Err(Refused { code, detail: detail.into() })
}

// ---------------------------------------------------------------- input hygiene

/// Rectangular check. `cols` fixes the width; None takes it from the first row.
fn check_mat(m: &QMat, name: &str, cols: Option<usize>) -> Result<(), Refused> {
    let cols = cols.or_else(|| m.first().map(|r| r.len()));
    for (i, r) in m.iter().enumerate() {
        if Some(r.len()) != cols {
            return refused(
                "SHAPE",
                format!("{name} row {i} has {} entries, expected {}", r.len(), cols.unwrap_or(0)),
            );
        }
    }
    Ok(())
}

/// M v.
pub fn apply(m: &QMat, v: &[Q]) -> Vec<Q> {
    m.iter().map(|r| r.iter().zip(v).fold(Q::zero(), |s, (a, b)| s + a * b)).collect()
}

/// M^T v, with the number of columns given (M may be empty).
pub fn apply_t(m: &QMat, v: &[Q], ncols: usize) -> Vec<Q> {
    (0..ncols).map(|j| (0..m.len()).fold(Q::zero(), |s, i| s + &m[i][j] * &v[i])).collect()
}

// ---------------------------------------------------------------- elimination

/// Exact solution of A x = b (free variables set to 0), or None if inconsistent.
fn solve(a: &QMat, b: &[Q], ncols: usize) -> Option<Vec<Q>> {
    let mut m: QMat = a
        .iter()
        .zip(b)
        .map(|(row, bi)| {
            let mut r = row.clone();
            r.push(bi.clone());
            r
        })
        .collect();
    let mut pivots = Vec::new();
    let mut r = 0;
    for c in 0..ncols {
        let p = match (r..m.len()).find(|&i| !m[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        m.swap(r, p);
        let lead = m[r][c].clone();
        for x in m[r].iter_mut() {
            *x = &*x / &lead;
        }
        let prow = m[r].clone();
        for i in 0..m.len() {
            if i != r && !m[i][c].is_zero() {
                let f = m[i][c].clone();
                for (x, s) in m[i].iter_mut().zip(&prow) {
                    *x = &*x - &f * s;
                }
            }
        }
        pivots.push(c);
        r += 1;
    }
    if m.iter().any(|row| !row[ncols].is_zero() && row[..ncols].iter().all(|a| a.is_zero())) {
        return None;
    }
    let mut x = vec![Q::zero(); ncols];
    for (i, &c) in pivots.iter().enumerate() {
        x[c] = m[i][ncols].clone();
    }
    Some(x)
}

/// Refuse unless D0 x = h holds exactly (a forged EXACT claim is caught here).
pub fn check_potential(d0: &QMat, h: &[Q], x: &[Q]) -> Result<(), Refused> {
    check_mat(d0, "D0", None)?;
    let n = d0.first().map_or(0, |r| r.len());
    if x.len() != n || h.len() != d0.len() {
        return refused("SHAPE", "potential or cochain length");
    }
    if apply(d0, x) != h {
        return refused("FORGED_POTENTIAL", "D0 x != h");
    }
    Ok(())
}

/// Result of `classify_cochain`. `potential` is present exactly for EXACT; `d1h` is
/// present exactly for CLOSURE_FAILURE and CLOSED_NONEXACT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Classification {
    pub label: &'static str,
    pub potential: Option<Vec<Q>>,
    pub d1h: Option<Vec<Q>>,
}

pub fn classify_cochain(d0: &QMat, h: &[Q], d1: Option<&QMat>) -> Result<Classification, Refused> {
    check_mat(d0, "D0", None)?;
    let n = d0.first().map_or(0, |r| r.len());
    if h.len() != d0.len() {
        return refused("SHAPE", "h length differs from the number of rows of D0");
    }
    if let Some(d1) = d1 {
        check_mat(d1, "D1", Some(d0.len()))?;
        for row in d1 {
            if apply_t(d0, row, n).iter().any(|a| !a.is_zero()) {
                return refused("NOT_A_COMPLEX", "D1 D0 != 0");
            }
        }
    }
    if let Some(x) = solve(d0, h, n) {
        check_potential(d0, h, &x)?;
        return Ok(Classification { label: "EXACT", potential: Some(x), d1h: None });
    }
    let d1 = match d1 {
        None => return Ok(Classification { label: "NONEXACT_NO_H1_CLAIM", potential: None, d1h: None }),
        Some(d1) => d1,
    };
    let closure = apply(d1, h);
    let label = if closure.iter().any(|a| !a.is_zero()) { "CLOSURE_FAILURE" } else { "CLOSED_NONEXACT" };
    Ok(Classification { label, potential: None, d1h: Some(closure) })
}

// ---------------------------------------------------------------- certificate

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertificateReport {
    pub status: &'static str,
    pub lower_bound: Q,
    pub primal_value: Q,
    /// True exactly when the lower bound is strictly positive.
    pub nonrepairable: bool,
}

fn weighted_l1(d0: &QMat, w: &[Q], h: &[Q], x: &[Q]) -> Q {
    let dx = apply(d0, x);
    (0..d0.len()).fold(Q::zero(), |s, e| s + &w[e] * (&h[e] - &dx[e]).abs())
}

pub fn verify_l1_certificate(d0: &QMat, w: &[Q], h: &[Q], x: &[Q], z: &[Q]) -> Result<CertificateReport, Refused> {
    check_mat(d0, "D0", None)?;
    let m = d0.len();
    let n = d0.first().map_or(0, |r| r.len());
    if w.len() != m || h.len() != m || z.len() != m || x.len() != n {
        return refused("SHAPE", "lengths of w, h, z, x against D0");
    }
    if w.iter().any(|a| !a.is_positive()) {
        return refused("BAD_WEIGHT", "weights must be strictly positive");
    }
    if z.iter().zip(w).any(|(a, b)| a.abs() > *b) {
        return refused("DUAL_OUT_OF_BOX", "|z_e| > w_e for some edge");
    }
    if apply_t(d0, z, n).iter().any(|a| !a.is_zero()) {
        return refused("NOT_ANNIHILATOR", "D0^T z != 0");
    }
    let bound = z.iter().zip(h).fold(Q::zero(), |s, (a, b)| s + a * b);
    let primal = weighted_l1(d0, w, h, x);
    let status = if primal == bound {
        "OPTIMALITY_VERIFIED"
    } else if bound.is_positive() {
        "NONREPAIRABLE"
    } else {
        "LOWER_BOUND_ONLY"
    };
    let nonrepairable = bound.is_positive();
    Ok(CertificateReport { status, lower_bound: bound, primal_value: primal, nonrepairable })
}

// ---------------------------------------------------------------- fixtures

/// Triangle: vertices 0,1,2; edges (0,1),(1,2),(0,2); (D0 x)_(a,b) = x_b - x_a.
pub fn tri_d0() -> QMat {
    qmat(&[[-1, 1, 0], [0, -1, 1], [-1, 0, 1]])
}
/// Unit cochain.
pub fn tri_h() -> Vec<Q> {
    qvec(&[1, 0, 0])
}
pub fn tri_w() -> Vec<Q> {
    qvec(&[1, 1, 1])
}
/// The oriented cycle, in the box and annihilating D0^T.
pub fn tri_z() -> Vec<Q> {
    qvec(&[1, 1, -1])
}
/// The single 2-cell, D1 D0 = 0.
pub fn tri_d1_filled() -> QMat {
    qmat(&[[1, 1, -1]])
}
/// No 2-cells listed.
pub fn tri_d1_unfilled() -> QMat {
    Vec::new()
}

/// Square: vertices 0..3; edges (0,1),(1,2),(2,3),(0,3).
pub fn sq_d0() -> QMat {
    qmat(&[[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [-1, 0, 0, 1]])
}
pub fn sq_h() -> Vec<Q> {
    qvec(&[1, 1, 1, 0])
}
pub fn sq_w() -> Vec<Q> {
    qvec(&[2, 1, 3, 1])
}
pub fn sq_z() -> Vec<Q> {
    qvec(&[1, 1, 1, -1])
}
/// Residual (0,3,0,0), value 3 = z.h.
pub fn sq_x() -> Vec<Q> {
    qvec(&[0, 1, -1, 0])
}

/// D0 of a directed graph: row (a, b) has -1 at a and +1 at b.
fn incidence(n: usize, edges: &[(usize, usize)]) -> QMat {
    edges
        .iter()
        .map(|&(a, b)| {
            let mut row = vec![Q::zero(); n];
            row[a] -= q(1);
            row[b] += q(1);
            row
        })
        .collect()
}

/// Complete graph on 9 vertices, edges (i, j) with i < j in lexicographic order,
/// weight one of 1/3, 1/2, 1 by (i + j) mod 3. Returns (D0, w, h).
pub fn k9_instance() -> (QMat, Vec<Q>, Vec<Q>) {
    let edges: Vec<(usize, usize)> = (0..9).flat_map(|i| (i + 1..9).map(move |j| (i, j))).collect();
    let tied = [qf(1, 3), qf(1, 2), q(1)];
    let w = edges.iter().map(|&(i, j)| tied[(i + j) % 3].clone()).collect();
    let h = edges
        .iter()
        .map(|&(i, j)| {
            if (i + j) % 2 == 0 {
                // Python: ((i - j) % 4 - 1) / 2 with a non-negative remainder.
                qf((i as i64 - j as i64).rem_euclid(4) - 1, 2)
            } else {
                q(0)
            }
        })
        .collect();
    (incidence(9, &edges), w, h)
}

/// 6x6 torus grid: vertex (r, c) has index 6 r + c; for each vertex the edge to its
/// right neighbour, then the edge to its lower neighbour, indices mod 6.
/// Returns (D0, w, h).
pub fn torus6_instance() -> (QMat, Vec<Q>, Vec<Q>) {
    let n = 6usize;
    let (mut edges, mut w, mut h) = (Vec::new(), Vec::new(), Vec::new());
    for r in 0..n {
        for c in 0..n {
            let u = n * r + c;
            edges.push((u, n * r + (c + 1) % n));
            w.push(if (r + c) % 2 == 0 { qf(1, 2) } else { qf(1, 4) });
            h.push(if r == c { qf(1, 3) } else { q(0) });
            edges.push((u, n * ((r + 1) % n) + c));
            w.push(if (r * c) % 2 == 0 { qf(1, 2) } else { qf(1, 4) });
            h.push(if r + c == 5 { qf(-1, 5) } else { q(0) });
        }
    }
    (incidence(n * n, &edges), w, h)
}

fn fracs(text: &str) -> Vec<Q> {
    text.split_whitespace()
        .map(|t| match t.split_once('/') {
            Some((p, d)) => qf(p.parse().expect("numerator"), d.parse().expect("denominator")),
            None => q(t.parse().expect("integer")),
        })
        .collect()
}

// Supplied certificates (see "Larger fixtures" in the module doc).
pub fn k9_x() -> Vec<Q> {
    qvec(&[0; 9])
}
pub fn k9_z() -> Vec<Q> {
    fracs(
        "1/2 1 1/6 -1/2 -1/2 1/3 0 -1 -1/3 1/2 -2/3 -1/3 \
         1/2 1 -1/6 0 1/3 1/2 -1 1/3 1/2 0 1 1/6 \
         -1/2 0 -1/3 1/2 -2/3 -1/3 0 1/3 0 -1/2 1 0",
    )
}
pub fn k9_opt() -> Q {
    qf(61, 12)
}
pub fn torus6_x() -> Vec<Q> {
    (0..36).map(|i| if i == 15 || i == 30 { qf(1, 5) } else { q(0) }).collect()
}
pub fn torus6_z() -> Vec<Q> {
    fracs(
        "1/2 -1/2 0 1/2 0 -1/2 0 -1/4 -1/4 -1/4 1/4 -1/2 \
         -1/4 -1/2 1/2 -1/4 0 0 0 -1/4 1/4 -1/2 -1/4 0 \
         1/4 -1/2 1/4 -1/4 1/2 -1/4 1/4 0 1/4 -1/2 1/4 0 \
         0 -1/2 0 -1/4 1/4 -1/2 1/2 -1/4 0 0 0 0 \
         0 -1/2 1/4 -1/2 0 -1/4 0 -1/4 1/2 -1/2 0 1/2 \
         1/4 -1/4 -1/4 0 0 -1/2 0 -1/4 0 -1/2 1/2 0",
    )
}
pub fn torus6_opt() -> Q {
    qf(29, 20)
}

/// Independent search: least weighted L1 residual over potentials with x_0 = 0 and
/// the other entries in [-span, span] on a grid of the given step (span / step is
/// truncated to an integer number of steps).
pub fn brute_min(d0: &QMat, w: &[Q], h: &[Q], span: &Q, step: &Q) -> Q {
    let n = d0[0].len();
    let k = (span / step).to_integer();
    let mut grid = Vec::new();
    let mut i = -k.clone();
    while i <= k {
        grid.push(step * Q::from_integer(i.clone()));
        i += 1;
    }
    let mut idx = vec![0usize; n - 1];
    let mut best: Option<Q> = None;
    loop {
        let mut x = vec![Q::zero()];
        x.extend(idx.iter().map(|&t| grid[t].clone()));
        let val = weighted_l1(d0, w, h, &x);
        if best.as_ref().map_or(true, |b| val < *b) {
            best = Some(val);
        }
        let mut pos = idx.len();
        loop {
            if pos == 0 {
                return best.expect("the grid is nonempty");
            }
            pos -= 1;
            idx[pos] += 1;
            if idx[pos] < grid.len() {
                break;
            }
            idx[pos] = 0;
        }
    }
}

// ---------------------------------------------------------------- cases

/// One control and its outcome.
#[derive(Clone, Debug)]
pub struct CaseReport {
    pub case: String,
    pub kind: &'static str,
    pub expected: String,
    pub observed: String,
    pub ok: bool,
}

type CaseFn = Box<dyn Fn() -> Result<(bool, String), Refused>>;

fn cls(d0: QMat, h: Vec<Q>, d1: Option<QMat>, label: &'static str, potential: Option<Vec<Q>>) -> CaseFn {
    Box::new(move || {
        let r = classify_cochain(&d0, &h, d1.as_ref())?;
        let ok = r.label == label && (potential.is_none() || r.potential == potential);
        Ok((ok, r.label.to_string()))
    })
}

type CertArgs = (QMat, Vec<Q>, Vec<Q>, Vec<Q>, Vec<Q>);

fn cert(args: CertArgs, status: &'static str, bound: Q, primal: Q) -> CaseFn {
    Box::new(move || {
        let r = verify_l1_certificate(&args.0, &args.1, &args.2, &args.3, &args.4)?;
        let ok = r.status == status && r.lower_bound == bound && r.primal_value == primal;
        Ok((ok, r.status.to_string()))
    })
}

fn brute(d0: QMat, w: Vec<Q>, h: Vec<Q>, optimum: Q, span: Q, step: Q) -> CaseFn {
    Box::new(move || {
        let best = brute_min(&d0, &w, &h, &span, &step);
        Ok((best == optimum, frac_str(&best)))
    })
}

/// A control that must be refused with exactly `code`.
fn refusal<T: 'static>(code: &'static str, f: impl Fn() -> Result<T, Refused> + 'static) -> CaseFn {
    Box::new(move || match f() {
        Err(e) => Ok((e.code == code, e.code.to_string())),
        Ok(_) => Ok((false, "ACCEPTED".to_string())),
    })
}

/// Each case: (name, kind, expectation text, the check).
pub fn build_cases() -> Vec<(&'static str, &'static str, &'static str, CaseFn)> {
    let mut cases: Vec<(&'static str, &'static str, &'static str, CaseFn)> = Vec::new();
    let z3 = || qvec(&[0, 0, 0]);
    let tri = |w: Vec<Q>, h: Vec<Q>, x: Vec<Q>, z: Vec<Q>| -> CertArgs { (tri_d0(), w, h, x, z) };

    // valid fixtures
    cases.push((
        "triangle_unfilled_closed_nonexact",
        "valid",
        "CLOSED_NONEXACT",
        cls(tri_d0(), tri_h(), Some(tri_d1_unfilled()), "CLOSED_NONEXACT", None),
    ));
    cases.push((
        "triangle_filled_closure_failure",
        "valid",
        "CLOSURE_FAILURE",
        cls(tri_d0(), tri_h(), Some(tri_d1_filled()), "CLOSURE_FAILURE", None),
    ));
    cases.push((
        "triangle_missing_D1_no_h1_claim",
        "valid",
        "NONEXACT_NO_H1_CLAIM",
        cls(tri_d0(), tri_h(), None, "NONEXACT_NO_H1_CLAIM", None),
    ));
    cases.push((
        "exact_cochain_with_potential",
        "valid",
        "EXACT",
        // free vertex 2 set to 0
        cls(tri_d0(), qvec(&[1, 2, 3]), Some(tri_d1_filled()), "EXACT", Some(qvec(&[-3, -2, 0]))),
    ));
    cases.push((
        "rational_not_integral",
        "valid",
        "EXACT with potential 1/2 (not integral)",
        cls(qmat(&[[2]]), qvec(&[1]), None, "EXACT", Some(vec![qf(1, 2)])),
    ));
    cases.push((
        "triangle_certificate_optimum_1",
        "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 1",
        cert(tri(tri_w(), tri_h(), z3(), tri_z()), "OPTIMALITY_VERIFIED", q(1), q(1)),
    ));
    cases.push((
        "square_certificate_optimum_3",
        "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 3",
        cert((sq_d0(), sq_w(), sq_h(), sq_x(), sq_z()), "OPTIMALITY_VERIFIED", q(3), q(3)),
    ));
    cases.push((
        "square_unfilled_closed_nonexact",
        "valid",
        "CLOSED_NONEXACT",
        cls(sq_d0(), sq_h(), Some(Vec::new()), "CLOSED_NONEXACT", None),
    ));
    cases.push((
        "triangle_search_half_grid",
        "valid",
        "no potential on the 1/2-grid in [-3,3] beats 1",
        brute(tri_d0(), tri_w(), tri_h(), q(1), q(3), qf(1, 2)),
    ));
    cases.push((
        "square_search_integer_box",
        "valid",
        "no potential in the integer box [-4,4] beats 3",
        brute(sq_d0(), sq_w(), sq_h(), q(3), q(4), q(1)),
    ));
    cases.push((
        "fractional_weights_exact",
        "valid",
        "OPTIMALITY_VERIFIED, optimum 1/3",
        cert(
            tri(vec![qf(1, 3); 3], tri_h(), z3(), vec![qf(1, 3), qf(1, 3), qf(-1, 3)]),
            "OPTIMALITY_VERIFIED",
            qf(1, 3),
            qf(1, 3),
        ),
    ));
    cases.push((
        "exact_repair_zero_optimum",
        "valid",
        "OPTIMALITY_VERIFIED, optimum 0",
        cert(tri(tri_w(), qvec(&[1, 1, 2]), qvec(&[0, 1, 2]), z3()), "OPTIMALITY_VERIFIED", q(0), q(0)),
    ));
    cases.push((
        "row_swap_needed",
        "valid",
        "EXACT with potential (1/2, 1/2)",
        cls(qmat(&[[0, 2], [1, 1]]), qvec(&[1, 1]), None, "EXACT", Some(vec![qf(1, 2), qf(1, 2)])),
    ));

    // K9 with tied weights and the 6x6 torus grid (supplied certificates)
    let (k9_d0, k9_w, k9_h) = k9_instance();
    let (t6_d0, t6_w, t6_h) = torus6_instance();
    let k9 = |x: Vec<Q>, z: Vec<Q>| -> CertArgs { (k9_d0.clone(), k9_w.clone(), k9_h.clone(), x, z) };
    let t6 = |x: Vec<Q>, z: Vec<Q>| -> CertArgs { (t6_d0.clone(), t6_w.clone(), t6_h.clone(), x, z) };
    cases.push((
        "k9_tied_weights_certificate_optimum_61_12",
        "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 61/12",
        cert(k9(k9_x(), k9_z()), "OPTIMALITY_VERIFIED", k9_opt(), k9_opt()),
    ));
    cases.push((
        "torus6_certificate_optimum_29_20",
        "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 29/20",
        cert(t6(torus6_x(), torus6_z()), "OPTIMALITY_VERIFIED", torus6_opt(), torus6_opt()),
    ));
    cases.push((
        "k9_no_2cells_closed_nonexact",
        "valid",
        "CLOSED_NONEXACT",
        cls(k9_d0.clone(), k9_h.clone(), Some(Vec::new()), "CLOSED_NONEXACT", None),
    ));
    cases.push((
        "torus6_no_2cells_closed_nonexact",
        "valid",
        "CLOSED_NONEXACT",
        cls(t6_d0.clone(), t6_h.clone(), Some(Vec::new()), "CLOSED_NONEXACT", None),
    ));

    // nonrepairable but not matching, and downgrades
    cases.push((
        "nonmatching_primal_gives_nonrepairable_not_optimal",
        "adversarial",
        "primal 3 != bound 1: NONREPAIRABLE, optimum not verified",
        cert(tri(tri_w(), tri_h(), qvec(&[1, 0, 0]), tri_z()), "NONREPAIRABLE", q(1), q(3)),
    ));
    cases.push((
        "zero_bound_not_nonrepairable",
        "adversarial",
        "bound 0: LOWER_BOUND_ONLY",
        cert(tri(tri_w(), tri_h(), z3(), z3()), "LOWER_BOUND_ONLY", q(0), q(1)),
    ));
    cases.push((
        "negative_bound_not_nonrepairable",
        "adversarial",
        "bound -1: LOWER_BOUND_ONLY",
        cert(tri(tri_w(), tri_h(), z3(), qvec(&[-1, -1, 1])), "LOWER_BOUND_ONLY", q(-1), q(1)),
    ));
    cases.push((
        "torus6_zero_potential_not_optimal",
        "adversarial",
        "primal 8/5 != bound 29/20: NONREPAIRABLE, optimum not verified",
        cert(t6(qvec(&[0; 36]), torus6_z()), "NONREPAIRABLE", torus6_opt(), qf(8, 5)),
    ));

    // refusals, one violated condition each
    let tri_cert = |w: Vec<Q>, z: Vec<Q>| move || verify_l1_certificate(&tri_d0(), &w, &tri_h(), &qvec(&[0, 0, 0]), &z);
    cases.push((
        "wrong_annihilator",
        "adversarial",
        "NOT_ANNIHILATOR",
        refusal("NOT_ANNIHILATOR", tri_cert(tri_w(), qvec(&[1, 0, 0]))),
    ));
    cases.push((
        "dual_entry_outside_box",
        "adversarial",
        "DUAL_OUT_OF_BOX",
        refusal("DUAL_OUT_OF_BOX", tri_cert(tri_w(), qvec(&[2, 2, -2]))),
    ));
    cases.push((
        "zero_weight_with_zero_dual",
        "adversarial",
        "BAD_WEIGHT (z = 0, so only the weight check stands in the way)",
        refusal("BAD_WEIGHT", tri_cert(qvec(&[1, 0, 1]), z3())),
    ));
    {
        // edge (0,3): 1/6 -> 1/3, weight 1/3
        let mut moved = k9_z();
        moved[2] = qf(1, 3);
        let a = k9(k9_x(), moved);
        cases.push((
            "k9_dual_one_entry_moved_in_box",
            "adversarial",
            "NOT_ANNIHILATOR (the moved entry stays in the box)",
            refusal("NOT_ANNIHILATOR", move || verify_l1_certificate(&a.0, &a.1, &a.2, &a.3, &a.4)),
        ));
        let doubled: Vec<Q> = torus6_z().iter().map(|v| v * q(2)).collect();
        let b = t6(torus6_x(), doubled);
        cases.push((
            "torus6_dual_doubled",
            "adversarial",
            "DUAL_OUT_OF_BOX (twice the dual still annihilates D0^T)",
            refusal("DUAL_OUT_OF_BOX", move || verify_l1_certificate(&b.0, &b.1, &b.2, &b.3, &b.4)),
        ));
    }
    cases.push(("short_dual_vector", "adversarial", "SHAPE", refusal("SHAPE", tri_cert(tri_w(), qvec(&[1, 1])))));
    cases.push((
        "ragged_D0",
        "adversarial",
        "SHAPE",
        refusal("SHAPE", || classify_cochain(&vec![qvec(&[1, 0]), qvec(&[1])], &qvec(&[1, 1]), None)),
    ));
    cases.push(("zero_weight", "adversarial", "BAD_WEIGHT", refusal("BAD_WEIGHT", tri_cert(qvec(&[1, 0, 1]), tri_z()))));
    cases.push((
        "negative_weight",
        "adversarial",
        "BAD_WEIGHT",
        refusal("BAD_WEIGHT", tri_cert(qvec(&[1, -1, 1]), tri_z())),
    ));
    cases.push((
        "D1_not_annihilating_D0",
        "adversarial",
        "NOT_A_COMPLEX",
        refusal("NOT_A_COMPLEX", || classify_cochain(&tri_d0(), &tri_h(), Some(&qmat(&[[1, 0, 0]])))),
    ));
    cases.push((
        "forged_potential",
        "adversarial",
        "FORGED_POTENTIAL",
        refusal("FORGED_POTENTIAL", || check_potential(&tri_d0(), &qvec(&[1, 2, 3]), &qvec(&[0, 1, 2]))),
    ));
    cases
}

pub fn run_all() -> Vec<CaseReport> {
    build_cases()
        .into_iter()
        .map(|(name, kind, expect, f)| {
            // a valid control must not be refused
            let (ok, observed) = f().unwrap_or_else(|e| (false, format!("REFUSED {}", e.code)));
            CaseReport { case: name.to_string(), kind, expected: expect.to_string(), observed, ok }
        })
        .collect()
}

/// The report text (without the trailing newline) and the exit status.
pub fn render(results: &[CaseReport], json: bool) -> (String, i32) {
    let failed: Vec<&CaseReport> = results.iter().filter(|r| !r.ok).collect();
    let count = |kind: &str, only_ok: bool| results.iter().filter(|r| r.kind == kind && (!only_ok || r.ok)).count();
    let (valid, valid_ok) = (count("valid", false), count("valid", true));
    let (adv, adv_ok) = (count("adversarial", false), count("adversarial", true));
    let code = if failed.is_empty() { 0 } else { 1 };
    if json {
        let cases = J::arr(results.iter().map(|r| {
            J::obj([
                ("case", J::s(r.case.clone())),
                ("kind", J::s(r.kind)),
                ("expected", J::s(r.expected.clone())),
                ("observed", J::s(r.observed.clone())),
                ("ok", J::Bool(r.ok)),
            ])
        }));
        let summary = J::obj([
            ("valid", J::i(valid)),
            ("valid_accepted", J::i(valid_ok)),
            ("adversarial", J::i(adv)),
            ("adversarial_refused", J::i(adv_ok)),
            ("failed", J::arr(failed.iter().map(|r| J::s(r.case.clone())))),
            ("label", J::s("FINITE_COMPUTATION")),
        ]);
        let rep = J::obj([("cases", cases), ("summary", summary)]);
        let opts = jsonw::Opts { indent: Some(1), ensure_ascii: true, sort_keys: true };
        return (jsonw::dumps(&rep, opts), code);
    }
    let mut lines: Vec<String> = results
        .iter()
        .map(|r| {
            format!(
                "{} [{}] {}: expected {}; observed {}",
                if r.ok { "OK  " } else { "FAIL" },
                r.kind,
                r.case,
                r.expected,
                r.observed
            )
        })
        .collect();
    lines.push(format!(
        "SUMMARY: {valid_ok}/{valid} valid controls accepted, {adv_ok}/{adv} adversarial controls \
         refused or downgraded, {}",
        if failed.is_empty() { "PASS" } else { "FAIL" }
    ));
    (lines.join("\n"), code)
}

pub fn main(args: &[String]) -> i32 {
    match parse_json_flag("check_l1_cochain_classifier", args) {
        Ok(json) => {
            let (text, code) = render(&run_all(), json);
            println!("{text}");
            code
        }
        Err(code) => code,
    }
}
