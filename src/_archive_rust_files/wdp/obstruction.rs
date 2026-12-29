//! Exact two-phase simplex over Q, the weighted L1 quotient Phi1 with a primal-dual
//! certificate, its verifier, and the three-way diagnostic signature.
//!
//! Port of `code/python/src/wdp/obstruction.py` (reconstructed from the Python; the
//! legacy LP in `omega_solvers` was not reused). Pivot rules are kept as in the Python
//! so the same optimal vertex is returned: the entering column is the first with
//! positive reduced cost, and the leaving row is the first row attaining the minimum
//! ratio. The second rule breaks ties by row, not by basic-variable index, so this is
//! not strictly Bland's rule and termination is not guaranteed in general. Python
//! returned a possibly non-optimal Accepted when `max_pivots` ran out; this port
//! refuses with `BUDGET_EXHAUSTED` instead.
//!
//! The verifier checks primal feasibility, primal value, dual bounds |y_e| <= w_e,
//! d0* y = 0 and a zero duality gap; together these certify optimality of the value
//! by weak duality. AuthorityEffect: None.

use num_traits::{One, Signed, Zero};

use super::cochains::{d0_adjoint, d0_matrix, d1_matrix, d1_operator_norm_1to1, FiniteComplex};
use super::core_types::{
    invalid, mismatch, AuthorityEffect, Matrix, Outcome, Rat, RefusalCode, Refused,
};

/// The three exhaustive classes of a degree-1 cochain by (Phi1, Gamma2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiagnosticClass {
    ExactClass,
    ClosedResidual,
    ActiveClosureFailure,
}

impl DiagnosticClass {
    pub fn as_str(&self) -> &'static str {
        match self {
            DiagnosticClass::ExactClass => "exact_class",
            DiagnosticClass::ClosedResidual => "closed_residual",
            DiagnosticClass::ActiveClosureFailure => "active_closure_failure",
        }
    }
}

/// Exact LP solution. `dual` is left empty by [`solve_standard_lp`], as in the Python.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinearProgramSolution {
    pub primal: Vec<Rat>,
    pub dual: Vec<Rat>,
    pub value: Rat,
    pub pivots: usize,
}

/// Primal-dual receipt for the weighted L1 quotient minimization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientCertificate {
    pub complex: FiniteComplex,
    pub cochain: Vec<Rat>,
    pub weights: Vec<Rat>,
    pub potential: Vec<Rat>,
    pub residual: Vec<Rat>,
    pub value: Rat,
    pub dual: Vec<Rat>,
}

/// Diagnostic signature of a degree-1 cochain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObstructionSignature {
    pub phi1: Rat,
    pub gamma2: Rat,
    pub closure_ratio: Option<Rat>,
    pub d1_opnorm: Rat,
    pub diagnostic_class: DiagnosticClass,
    pub certificate: QuotientCertificate,
    pub authority_effect: AuthorityEffect,
}

/// Default pivot budget of the Python solver.
pub const DEFAULT_MAX_PIVOTS: usize = 10_000;

fn pivot(tab: &mut [Vec<Rat>], leave: usize, enter: usize) {
    let p = tab[leave][enter].clone();
    for v in tab[leave].iter_mut() {
        *v = &*v / &p;
    }
    let pivot_row = tab[leave].clone();
    for (i, row) in tab.iter_mut().enumerate() {
        if i != leave && !row[enter].is_zero() {
            let factor = row[enter].clone();
            for (v, pv) in row.iter_mut().zip(&pivot_row) {
                *v = &*v - &factor * pv;
            }
        }
    }
}

/// Runs simplex pivots on `tab` (constraint rows `0..m`, cost row `m`, rhs last column)
/// over candidate entering columns `0..n_cols`. Returns `Ok(())` at optimality.
fn run_phase(
    tab: &mut [Vec<Rat>],
    basis: &mut [usize],
    m: usize,
    n_cols: usize,
    pivots: &mut usize,
    max_pivots: usize,
    phase: &str,
) -> Outcome<()> {
    loop {
        let enter = (0..n_cols).find(|&j| tab[m][j].is_positive());
        let Some(enter) = enter else {
            return Ok(());
        };
        if *pivots >= max_pivots {
            return Err(Refused::new(
                RefusalCode::BudgetExhausted,
                format!("{phase} LP pivot budget {max_pivots} exhausted before optimality"),
            ));
        }
        let mut leave: Option<usize> = None;
        let mut min_ratio: Option<Rat> = None;
        for i in 0..m {
            if tab[i][enter].is_positive() {
                let last = tab[i].len() - 1;
                let ratio = &tab[i][last] / &tab[i][enter];
                if min_ratio.as_ref().map_or(true, |mr| ratio < *mr) {
                    min_ratio = Some(ratio);
                    leave = Some(i);
                }
            }
        }
        let Some(leave) = leave else {
            return Err(Refused::new(
                RefusalCode::Unbounded,
                format!("{phase} LP is unbounded"),
            ));
        };
        pivot(tab, leave, enter);
        basis[leave] = enter;
        *pivots += 1;
    }
}

/// Solves min c^T x subject to A x = b, x >= 0 by exact two-phase simplex over Q.
///
/// Refuses `INVALID_INPUT` when the dimensions disagree, `NO_RULE` when infeasible,
/// `UNBOUNDED` when unbounded, `BUDGET_EXHAUSTED` when `max_pivots` runs out, and
/// `CERTIFICATE_MISMATCH` if the point it reached fails `verify_standard_lp` (a guard;
/// no input is known to reach it). Dimensions are checked before anything else. With
/// no variables the program is feasible iff every rhs entry is zero; with no rows it is
/// unbounded iff some cost is negative, and otherwise x = 0 is optimal.
///
/// After Phase 1 every artificial still basic (at value zero) is pivoted out on a
/// nonzero original coefficient of its row; a row with no such coefficient has all
/// original coefficients and rhs zero in the current tableau, so it is redundant and is
/// dropped. Phase 2 then runs on original columns only. Before this cleanup a basic
/// artificial could survive into Phase 2 with its column removed, and later pivots
/// could leave its row violated (review of 2026-11-17, cases in
/// tests/port/wdp/cochains_obstruction.rs). Cleanup pivots are charged to the
/// same max_pivots budget as both optimization phases.
pub fn solve_standard_lp(
    costs: &[Rat],
    matrix: &[Vec<Rat>],
    rhs: &[Rat],
    max_pivots: usize,
) -> Outcome<LinearProgramSolution> {
    let m = rhs.len();
    let n = costs.len();
    if matrix.len() != m {
        return Err(invalid(format!(
            "LP matrix has {} rows, rhs has {m}",
            matrix.len()
        )));
    }
    for (i, row) in matrix.iter().enumerate() {
        if row.len() != n {
            return Err(invalid(format!(
                "LP matrix row {i} has {} columns, costs has {n}",
                row.len()
            )));
        }
    }
    if n == 0 {
        if let Some(i) = rhs.iter().position(|b| !b.is_zero()) {
            return Err(Refused::new(
                RefusalCode::NoRule,
                format!("LP is infeasible (no variables, rhs[{i}] = {})", rhs[i]),
            ));
        }
        return Ok(LinearProgramSolution {
            primal: Vec::new(),
            dual: Vec::new(),
            value: Rat::zero(),
            pivots: 0,
        });
    }
    if m == 0 {
        if let Some(j) = costs.iter().position(|c| c.is_negative()) {
            return Err(Refused::new(
                RefusalCode::Unbounded,
                format!("LP is unbounded (no constraints, cost[{j}] = {})", costs[j]),
            ));
        }
        return Ok(LinearProgramSolution {
            primal: vec![Rat::zero(); n],
            dual: Vec::new(),
            value: Rat::zero(),
            pivots: 0,
        });
    }
    let mut a: Matrix = matrix.to_vec();
    let mut b: Vec<Rat> = rhs.to_vec();
    for i in 0..m {
        if b[i].is_negative() {
            b[i] = -b[i].clone();
            for v in a[i].iter_mut() {
                *v = -v.clone();
            }
        }
    }

    // Phase 1: columns x_0..x_{n-1}, artificials a_0..a_{m-1}, rhs.
    let mut tab: Matrix = Vec::with_capacity(m + 1);
    for i in 0..m {
        let mut row = a[i].clone();
        row.extend((0..m).map(|j| if i == j { Rat::one() } else { Rat::zero() }));
        row.push(b[i].clone());
        tab.push(row);
    }
    let mut cost1 = vec![Rat::zero(); n + m + 1];
    for j in 0..n {
        cost1[j] = a.iter().fold(Rat::zero(), |acc, row| acc + &row[j]);
    }
    cost1[n + m] = b.iter().fold(Rat::zero(), |acc, x| acc + x);
    tab.push(cost1);

    let mut basis: Vec<usize> = (0..m).map(|i| n + i).collect();
    let mut pivots = 0usize;
    run_phase(&mut tab, &mut basis, m, n + m, &mut pivots, max_pivots, "Phase 1")?;

    if tab[m][n + m].is_positive() {
        return Err(Refused::new(
            RefusalCode::NoRule,
            format!("LP is infeasible (Phase 1 objective = {})", tab[m][n + m]),
        ));
    }

    // Drive basic artificials (all at value zero now) out of the basis. Pivoting on any
    // nonzero entry of a row whose rhs is zero keeps every rhs unchanged, so the basis
    // stays feasible. A row with no nonzero original coefficient is redundant.
    let mut keep = vec![true; m];
    for i in 0..m {
        if basis[i] < n {
            continue;
        }
        match (0..n).find(|&j| !tab[i][j].is_zero()) {
            Some(j) => {
                // Cleanup is a real simplex pivot and consumes the same shared budget
                // as Phase 1 and Phase 2. A zero-cost Phase 1 can still need it.
                if pivots >= max_pivots {
                    return Err(Refused::new(
                        RefusalCode::BudgetExhausted,
                        format!("Phase 1 cleanup LP pivot budget {max_pivots} exhausted"),
                    ));
                }
                pivot(&mut tab, i, j);
                basis[i] = j;
                pivots += 1;
            }
            None => keep[i] = false,
        }
    }
    let rows: Vec<usize> = (0..m).filter(|&i| keep[i]).collect();
    let m2 = rows.len();
    let mut basis2: Vec<usize> = rows.iter().map(|&i| basis[i]).collect();

    // Phase 2: reduced-cost row z - c^T x with basic variables eliminated.
    let mut cost2 = vec![Rat::zero(); n + 1];
    for j in 0..n {
        cost2[j] = -costs[j].clone();
    }
    for (r, &i) in rows.iter().enumerate() {
        let bv = basis2[r];
        let factor = cost2[bv].clone();
        if factor.is_zero() {
            continue;
        }
        for j in 0..n {
            cost2[j] = &cost2[j] - &factor * &tab[i][j];
        }
        cost2[n] = &cost2[n] - &factor * &tab[i][n + m];
    }
    let mut tab2: Matrix = Vec::with_capacity(m2 + 1);
    for &i in &rows {
        let mut r: Vec<Rat> = tab[i][..n].to_vec();
        r.push(tab[i][n + m].clone());
        tab2.push(r);
    }
    tab2.push(cost2);
    run_phase(&mut tab2, &mut basis2, m2, n, &mut pivots, max_pivots, "Phase 2")?;

    let mut primal = vec![Rat::zero(); n];
    for r in 0..m2 {
        primal[basis2[r]] = tab2[r][n].clone();
    }
    let value = costs
        .iter()
        .zip(&primal)
        .fold(Rat::zero(), |acc, (c, x)| acc + c * x);
    let sol = LinearProgramSolution {
        primal,
        dual: Vec::new(),
        value,
        pivots,
    };
    if !verify_standard_lp(costs, matrix, rhs, &sol) {
        return Err(mismatch(format!(
            "LP solver reached a point that fails A x = b, x >= 0: {:?}",
            sol.primal
        )));
    }
    Ok(sol)
}

/// Checks x >= 0, A x = b, and c^T x = value for a claimed solution.
pub fn verify_standard_lp(
    costs: &[Rat],
    matrix: &[Vec<Rat>],
    rhs: &[Rat],
    sol: &LinearProgramSolution,
) -> bool {
    let n = costs.len();
    if sol.primal.len() != n || matrix.len() != rhs.len() {
        return false;
    }
    if sol.primal.iter().any(|x| x.is_negative()) {
        return false;
    }
    for (row, bi) in matrix.iter().zip(rhs) {
        if row.len() != n {
            return false;
        }
        let ax = row
            .iter()
            .zip(&sol.primal)
            .fold(Rat::zero(), |acc, (a, x)| acc + a * x);
        if &ax != bi {
            return false;
        }
    }
    let val = costs
        .iter()
        .zip(&sol.primal)
        .fold(Rat::zero(), |acc, (c, x)| acc + c * x);
    val == sol.value
}

/// Computes Phi1([h]) = min over potentials f of sum_e w_e |h_e - (d0 f)_e| with a
/// potential, residual, and dual circulation.
///
/// The last vertex's potential is fixed at 0. The dual is first taken from
/// complementary slackness; if that fails to be a zero-gap circulation it is re-solved
/// as the circulation LP max sum h_e y_e, d0* y = 0, |y_e| <= w_e. If that LP is refused,
/// the slackness dual is kept and the certificate will not verify, as in the Python.
pub fn exact_quotient_l1(
    c: &FiniteComplex,
    cochain: &[Rat],
    weights: Option<&[Rat]>,
) -> Outcome<QuotientCertificate> {
    let h = cochain.to_vec();
    let n_e = c.edges.len();
    let n_v = c.vertices.len();
    if h.len() != n_e {
        return Err(invalid(format!(
            "Cochain length {} != edge count {n_e}",
            h.len()
        )));
    }
    let w: Vec<Rat> = match weights {
        Some(ws) => {
            if ws.len() != n_e {
                return Err(invalid(format!(
                    "Weight length {} != edge count {n_e}",
                    ws.len()
                )));
            }
            ws.to_vec()
        }
        None => vec![Rat::one(); n_e],
    };
    for weight in &w {
        if !weight.is_positive() {
            return Err(invalid(format!(
                "Weights must be strictly positive: {weight}"
            )));
        }
    }
    if n_e == 0 {
        return Ok(QuotientCertificate {
            complex: c.clone(),
            cochain: Vec::new(),
            weights: Vec::new(),
            potential: vec![Rat::zero(); n_v],
            residual: Vec::new(),
            value: Rat::zero(),
            dual: Vec::new(),
        });
    }
    let d0 = d0_matrix(c)?;
    let k_v = n_v.saturating_sub(1);
    let n_vars = 2 * n_e + 2 * k_v;

    let mut costs: Vec<Rat> = Vec::with_capacity(n_vars);
    costs.extend(w.iter().cloned());
    costs.extend(w.iter().cloned());
    costs.extend((0..2 * k_v).map(|_| Rat::zero()));

    let mut lp_matrix: Matrix = Vec::with_capacity(n_e);
    for e in 0..n_e {
        let mut row = vec![Rat::zero(); n_vars];
        row[e] = Rat::one();
        row[n_e + e] = -Rat::one();
        for k in 0..k_v {
            row[2 * n_e + k] = d0[e][k].clone();
            row[2 * n_e + k_v + k] = -d0[e][k].clone();
        }
        lp_matrix.push(row);
    }
    let sol = solve_standard_lp(&costs, &lp_matrix, &h, DEFAULT_MAX_PIVOTS)?;
    let x = &sol.primal;
    let mut potential: Vec<Rat> = (0..k_v)
        .map(|k| &x[2 * n_e + k] - &x[2 * n_e + k_v + k])
        .collect();
    if n_v > 0 {
        potential.push(Rat::zero());
    }
    let residual: Vec<Rat> = (0..n_e).map(|e| &x[e] - &x[n_e + e]).collect();
    let phi1 = (0..n_e).fold(Rat::zero(), |acc, e| acc + &w[e] * residual[e].abs());

    let mut dual_y: Vec<Rat> = (0..n_e)
        .map(|e| {
            if residual[e].is_positive() {
                w[e].clone()
            } else if residual[e].is_negative() {
                -w[e].clone()
            } else {
                Rat::zero()
            }
        })
        .collect();
    let div = d0_adjoint(c, &dual_y)?;
    let pair_val = (0..n_e).fold(Rat::zero(), |acc, e| acc + &h[e] * &dual_y[e]);
    if div.iter().any(|d| !d.is_zero()) || pair_val != phi1 {
        // Circulation LP over y_p, y_m, s_p, s_m (4 n_e variables), min -h.y_p + h.y_m.
        let d_vars = 4 * n_e;
        let mut d_rows: Matrix = Vec::new();
        let mut d_rhs: Vec<Rat> = Vec::new();
        for &vx in &c.vertices {
            let mut r = vec![Rat::zero(); d_vars];
            for (e_idx, &(e_u, e_v)) in c.edges.iter().enumerate() {
                if e_v == vx {
                    r[e_idx] = &r[e_idx] + Rat::one();
                    r[n_e + e_idx] = &r[n_e + e_idx] - Rat::one();
                }
                if e_u == vx {
                    r[e_idx] = &r[e_idx] - Rat::one();
                    r[n_e + e_idx] = &r[n_e + e_idx] + Rat::one();
                }
            }
            d_rows.push(r);
            d_rhs.push(Rat::zero());
        }
        for e_idx in 0..n_e {
            let mut r = vec![Rat::zero(); d_vars];
            r[e_idx] = Rat::one();
            r[2 * n_e + e_idx] = Rat::one();
            d_rows.push(r);
            d_rhs.push(w[e_idx].clone());
            let mut r2 = vec![Rat::zero(); d_vars];
            r2[n_e + e_idx] = Rat::one();
            r2[3 * n_e + e_idx] = Rat::one();
            d_rows.push(r2);
            d_rhs.push(w[e_idx].clone());
        }
        let mut d_costs: Vec<Rat> = h.iter().map(|v| -v.clone()).collect();
        d_costs.extend(h.iter().cloned());
        d_costs.extend((0..2 * n_e).map(|_| Rat::zero()));
        if let Ok(ds) = solve_standard_lp(&d_costs, &d_rows, &d_rhs, DEFAULT_MAX_PIVOTS) {
            dual_y = (0..n_e)
                .map(|e| &ds.primal[e] - &ds.primal[n_e + e])
                .collect();
        }
    }
    Ok(QuotientCertificate {
        complex: c.clone(),
        cochain: h,
        weights: w,
        potential,
        residual,
        value: phi1,
        dual: dual_y,
    })
}

fn check_len(vals: &[Rat], expected: usize, role: &str) -> Outcome<()> {
    if vals.len() != expected {
        return Err(mismatch(format!(
            "Certificate field '{role}' has length {}, expected {expected}",
            vals.len()
        )));
    }
    Ok(())
}

/// Verifies a quotient certificate: field lengths (`CERTIFICATE_MISMATCH`), strictly
/// positive weights (`INVALID_INPUT`), residual = h - d0 f, value = sum w|r|,
/// |y_e| <= w_e, d0* y = 0, and sum h_e y_e = value (each `CERTIFICATE_MISMATCH`).
pub fn verify_quotient_certificate(cert: &QuotientCertificate) -> Outcome<QuotientCertificate> {
    let n_e = cert.complex.edges.len();
    let n_v = cert.complex.vertices.len();
    check_len(&cert.cochain, n_e, "cochain")?;
    check_len(&cert.weights, n_e, "weights")?;
    check_len(&cert.potential, n_v, "potential")?;
    check_len(&cert.residual, n_e, "residual")?;
    check_len(&cert.dual, n_e, "dual")?;
    let (h, w, f, r, y) = (
        &cert.cochain,
        &cert.weights,
        &cert.potential,
        &cert.residual,
        &cert.dual,
    );
    for (e, weight) in w.iter().enumerate() {
        if !weight.is_positive() {
            return Err(invalid(format!(
                "Weights must be strictly positive: weights[{e}] = {weight}"
            )));
        }
    }
    let d0 = d0_matrix(&cert.complex)?;
    for e in 0..n_e {
        let d0_f = (0..n_v).fold(Rat::zero(), |acc, k| acc + &d0[e][k] * &f[k]);
        if r[e] != &h[e] - &d0_f {
            return Err(mismatch(format!(
                "Residual mismatch at edge {e}: {} != {} - {d0_f}",
                r[e], h[e]
            )));
        }
    }
    let primal_val = (0..n_e).fold(Rat::zero(), |acc, e| acc + &w[e] * r[e].abs());
    if primal_val != cert.value {
        return Err(mismatch(format!(
            "Primal cost mismatch: {primal_val} != certificate value {}",
            cert.value
        )));
    }
    for e in 0..n_e {
        if y[e].abs() > w[e] {
            return Err(mismatch(format!(
                "Dual bound violated at edge {e}: |{}| > {}",
                y[e], w[e]
            )));
        }
    }
    let div = d0_adjoint(&cert.complex, y)?;
    for (v_i, d) in div.iter().enumerate() {
        if !d.is_zero() {
            return Err(mismatch(format!(
                "Dual divergence non-zero at vertex {v_i}: {d}"
            )));
        }
    }
    let dual_val = (0..n_e).fold(Rat::zero(), |acc, e| acc + &h[e] * &y[e]);
    if dual_val != cert.value {
        return Err(mismatch(format!(
            "Duality gap non-zero: dual {dual_val} != primal {}",
            cert.value
        )));
    }
    Ok(cert.clone())
}

/// Classifies (phi, gamma) as exact (0, 0), closed residual (+, 0), or active closure
/// failure (+, +). Negative charges and (0, +) are refused with `INVALID_INPUT`.
pub fn classify_signature(phi: &Rat, gamma: &Rat) -> Outcome<DiagnosticClass> {
    if phi.is_negative() || gamma.is_negative() {
        return Err(invalid(format!(
            "Charges cannot be negative: phi={phi}, gamma={gamma}"
        )));
    }
    match (phi.is_zero(), gamma.is_zero()) {
        (true, true) => Ok(DiagnosticClass::ExactClass),
        (false, true) => Ok(DiagnosticClass::ClosedResidual),
        (false, false) => Ok(DiagnosticClass::ActiveClosureFailure),
        (true, false) => Err(invalid(format!(
            "Fourth quadrant (phi=0, gamma={gamma} > 0) is mathematically obstructed"
        ))),
    }
}

/// Phi1 with certificate, Gamma2 = ||d1 h||_1, Gamma2/Phi1 when Phi1 > 0, the d1 1-to-1
/// norm under the same weights, and the diagnostic class.
pub fn compute_obstruction_signature(
    c: &FiniteComplex,
    cochain: &[Rat],
    weights: Option<&[Rat]>,
) -> Outcome<ObstructionSignature> {
    let cert = exact_quotient_l1(c, cochain, weights)?;
    let phi1 = cert.value.clone();
    let d1 = d1_matrix(c)?;
    let h = &cert.cochain;
    let gamma2 = if !d1.is_empty() && !h.is_empty() {
        d1.iter().fold(Rat::zero(), |acc, row| {
            acc + row
                .iter()
                .zip(h)
                .fold(Rat::zero(), |s, (a, x)| s + a * x)
                .abs()
        })
    } else {
        Rat::zero()
    };
    let opnorm = d1_operator_norm_1to1(c, Some(&cert.weights))?;
    let ratio = if phi1.is_positive() {
        Some(&gamma2 / &phi1)
    } else {
        None
    };
    let diagnostic_class = classify_signature(&phi1, &gamma2)?;
    Ok(ObstructionSignature {
        phi1,
        gamma2,
        closure_ratio: ratio,
        d1_opnorm: opnorm,
        diagnostic_class,
        certificate: cert,
        authority_effect: AuthorityEffect::None,
    })
}
