//! Exact two-phase simplex for `min c·x s.t. A x = b, x >= 0`, and an
//! independent primal-dual certificate check.
//!
//! Port of `code/python/src/wdp/standalone_calculi/dual_witness_lps.py`.
//! Reconstructed from the Python; no legacy Rust ancestor was used.
//!
//! The solver uses Bland's rule in both phases over `BigRational`. It tracks
//! the row-operation matrix `M` to read off `y = s ∘ (c_B^T M)`, where `s` are
//! the row signs used to make `b >= 0`. The returned flags `duality_gap_zero`
//! and `complementary_slackness` are computed from the returned vectors, not
//! assumed; dual feasibility `A^T y <= c` is not checked by the solver. Use
//! [`verify_dual_witness_certificate`] for the full check.
//!
//! Difference from the Python: the Python tested the pivot budget only after
//! the pivot loop, so a problem that became optimal on exactly the last
//! allowed pivot was refused as exhausted. Here the budget is checked before
//! each pivot, so a refusal means another pivot was needed.

use super::outcome::{refuse, Outcome, RefusalCode};
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

/// Primal-dual pair with the computed cost and slackness flags.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DualWitnessCertificate {
    pub primal_x: Vec<BigRational>,
    pub dual_y: Vec<BigRational>,
    pub primal_cost: BigRational,
    pub dual_cost: BigRational,
    pub duality_gap_zero: bool,
    pub complementary_slackness: bool,
}

fn check_shape(c: &[BigRational], a: &[Vec<BigRational>], b: &[BigRational]) -> Outcome<()> {
    let m = a.len();
    if m == 0 {
        return refuse(RefusalCode::InvalidInput, "Constraint matrix cannot be empty");
    }
    let n = c.len();
    if n == 0 {
        return refuse(RefusalCode::InvalidInput, "Cost vector cannot be empty");
    }
    let width = a[0].len();
    if let Some((r, row)) = a.iter().enumerate().find(|(_, row)| row.len() != width) {
        return refuse(
            RefusalCode::InvalidInput,
            format!(
                "Non-uniform row length in 'A': expected {width}, got {} at row {r}",
                row.len()
            ),
        );
    }
    if b.len() != m || width != n {
        return refuse(
            RefusalCode::InvalidInput,
            format!(
                "Dimension mismatch: A is {m}x{width}, b is {}, c is {n}",
                b.len()
            ),
        );
    }
    Ok(())
}

/// Bland ratio test: the row with the least ratio, ties to the least basic variable.
fn bland_leave(rows: &[Vec<BigRational>], basis: &[usize], enter: usize) -> Option<usize> {
    let mut best: Option<(BigRational, usize, usize)> = None;
    for (i, row) in rows.iter().enumerate() {
        if row[enter].is_positive() {
            let ratio = row.last().expect("rhs") / &row[enter];
            let better = match &best {
                None => true,
                Some((r, _, bv)) => ratio < *r || (ratio == *r && basis[i] < *bv),
            };
            if better {
                best = Some((ratio, i, basis[i]));
            }
        }
    }
    best.map(|(_, i, _)| i)
}

/// Pivot `rows` (constraint rows plus any objective rows) and `mmat` on `(leave, enter)`.
fn pivot(
    rows: &mut [Vec<BigRational>],
    constraint_rows: usize,
    mmat: &mut [Vec<BigRational>],
    leave: usize,
    enter: usize,
) {
    let p = rows[leave][enter].clone();
    for v in rows[leave].iter_mut() {
        *v = &*v / &p;
    }
    for v in mmat[leave].iter_mut() {
        *v = &*v / &p;
    }
    let pivot_row = rows[leave].clone();
    let pivot_m = mmat[leave].clone();
    for i in 0..rows.len() {
        if i != leave && !rows[i][enter].is_zero() {
            let f = rows[i][enter].clone();
            for (v, pv) in rows[i].iter_mut().zip(&pivot_row) {
                *v = &*v - &f * pv;
            }
            if i < constraint_rows {
                for (v, pv) in mmat[i].iter_mut().zip(&pivot_m) {
                    *v = &*v - &f * pv;
                }
            }
        }
    }
}

/// Solve `min c·x s.t. A x = b, x >= 0` exactly.
///
/// Refusals: `InvalidInput` (empty or mis-shaped input), `ScopeViolation`
/// (phase-1 optimum positive: infeasible), `Unbounded`, `BudgetExhausted`
/// (another pivot needed beyond `max_pivots`).
pub fn solve_exact_primal_dual_lp(
    c: &[BigRational],
    a: &[Vec<BigRational>],
    b: &[BigRational],
    max_pivots: usize,
) -> Outcome<DualWitnessCertificate> {
    check_shape(c, a, b)?;
    let m = a.len();
    let n = c.len();
    let zero = BigRational::zero;
    let one = BigRational::one;

    let mut b_n: Vec<BigRational> = b.to_vec();
    let mut a_n: Vec<Vec<BigRational>> = a.to_vec();
    let mut s = vec![one(); m];
    for i in 0..m {
        if b_n[i].is_negative() {
            b_n[i] = -&b_n[i];
            s[i] = -one();
            for v in a_n[i].iter_mut() {
                *v = -&*v;
            }
        }
    }

    let mut mmat: Vec<Vec<BigRational>> = (0..m)
        .map(|i| (0..m).map(|k| if i == k { one() } else { zero() }).collect())
        .collect();

    // Phase 1 tableau: x (n), artificials (m), rhs; last row is the phase-1 objective.
    let mut tab: Vec<Vec<BigRational>> = (0..m)
        .map(|i| {
            let mut row = a_n[i].clone();
            row.extend((0..m).map(|j| if i == j { one() } else { zero() }));
            row.push(b_n[i].clone());
            row
        })
        .collect();
    let mut obj1 = vec![zero(); n + m + 1];
    for (j, slot) in obj1.iter_mut().enumerate().take(n) {
        *slot = a_n.iter().fold(zero(), |acc, row| acc + &row[j]);
    }
    obj1[n + m] = b_n.iter().fold(zero(), |acc, v| acc + v);
    tab.push(obj1);

    let mut basis: Vec<usize> = (n..n + m).collect();
    let mut pivots = 0usize;

    loop {
        let Some(enter) = (0..n + m).find(|&j| tab[m][j].is_positive()) else {
            break;
        };
        if pivots >= max_pivots {
            return refuse(
                RefusalCode::BudgetExhausted,
                format!("Simplex pivot budget exhausted ({max_pivots} pivots)"),
            );
        }
        let Some(leave) = bland_leave(&tab[..m], &basis, enter) else {
            return refuse(RefusalCode::Unbounded, "Phase 1 LP is unbounded");
        };
        pivot(&mut tab, m, &mut mmat, leave, enter);
        basis[leave] = enter;
        pivots += 1;
    }

    if tab[m][n + m].is_positive() {
        return refuse(RefusalCode::ScopeViolation, "Primal problem is strictly infeasible");
    }

    // Drive artificial variables out of the basis where a structural column allows it.
    for i in 0..m {
        if basis[i] >= n {
            if let Some(j) = (0..n).find(|&j| !tab[i][j].is_zero()) {
                // The phase-1 objective row is not needed any more; pivot constraint rows only.
                pivot(&mut tab[..m], m, &mut mmat, i, j);
                basis[i] = j;
            }
        }
    }

    // Phase 2: structural columns and rhs, with the cost row in canonical form.
    let mut tab2: Vec<Vec<BigRational>> = (0..m)
        .map(|i| {
            let mut row: Vec<BigRational> = tab[i][..n].to_vec();
            row.push(tab[i][n + m].clone());
            row
        })
        .collect();
    let mut cost: Vec<BigRational> = c.iter().map(|v| -v).collect();
    cost.push(zero());
    for i in 0..m {
        let bv = basis[i];
        if bv < n {
            let f = cost[bv].clone();
            for j in 0..=n {
                cost[j] = &cost[j] - &f * &tab2[i][j];
            }
        }
    }
    tab2.push(cost);

    loop {
        let Some(enter) = (0..n).find(|&j| tab2[m][j].is_positive()) else {
            break;
        };
        if pivots >= max_pivots {
            return refuse(
                RefusalCode::BudgetExhausted,
                format!("Simplex pivot budget exhausted ({max_pivots} pivots)"),
            );
        }
        let Some(leave) = bland_leave(&tab2[..m], &basis, enter) else {
            return refuse(RefusalCode::Unbounded, "Primal LP is unbounded");
        };
        pivot(&mut tab2, m, &mut mmat, leave, enter);
        basis[leave] = enter;
        pivots += 1;
    }

    let mut primal = vec![zero(); n];
    for i in 0..m {
        if basis[i] < n {
            primal[basis[i]] = tab2[i][n].clone();
        }
    }
    let dual: Vec<BigRational> = (0..m)
        .map(|k| {
            let v = (0..m)
                .filter(|&i| basis[i] < n)
                .fold(zero(), |acc, i| acc + &c[basis[i]] * &mmat[i][k]);
            &s[k] * v
        })
        .collect();
    let p_cost = (0..n).fold(zero(), |acc, j| acc + &c[j] * &primal[j]);
    let d_cost = (0..m).fold(zero(), |acc, i| acc + &b[i] * &dual[i]);
    let slackness = (0..n).all(|j| {
        let aty = (0..m).fold(zero(), |acc, r| acc + &a[r][j] * &dual[r]);
        (&primal[j] * (&c[j] - aty)).is_zero()
    });
    Ok(DualWitnessCertificate {
        duality_gap_zero: p_cost == d_cost,
        primal_x: primal,
        dual_y: dual,
        primal_cost: p_cost,
        dual_cost: d_cost,
        complementary_slackness: slackness,
    })
}

/// Check a certificate against `(c, A, b)`: `x >= 0`, `A x = b`, `A^T y <= c`,
/// `c·x = b·y`, and `x_j (c_j - (A^T y)_j) = 0` for every `j`. The certificate's
/// own cost and flag fields are not trusted.
pub fn verify_dual_witness_certificate(
    cert: &DualWitnessCertificate,
    c: &[BigRational],
    a: &[Vec<BigRational>],
    b: &[BigRational],
) -> Outcome<bool> {
    if !a.is_empty() || !b.is_empty() {
        check_shape(c, a, b)?;
    }
    let m = a.len();
    let n = c.len();
    let x = &cert.primal_x;
    let y = &cert.dual_y;
    let zero = BigRational::zero;

    if x.len() != n || x.iter().any(|v| v.is_negative()) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Primal feasibility violated: x < 0 or dim mismatch",
        );
    }
    for i in 0..m {
        let ax = (0..n).fold(zero(), |acc, j| acc + &a[i][j] * &x[j]);
        if ax != b[i] {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Primal constraint violated at row {i}: {ax} != {}", b[i]),
            );
        }
    }
    if y.len() != m {
        return refuse(RefusalCode::CertificateMismatch, "Dual dimension mismatch");
    }
    let aty: Vec<BigRational> = (0..n)
        .map(|j| (0..m).fold(zero(), |acc, i| acc + &a[i][j] * &y[i]))
        .collect();
    for j in 0..n {
        if aty[j] > c[j] {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Dual constraint violated at col {j}: {} > {}", aty[j], c[j]),
            );
        }
    }
    let cx = (0..n).fold(zero(), |acc, j| acc + &c[j] * &x[j]);
    let by = (0..m).fold(zero(), |acc, i| acc + &b[i] * &y[i]);
    if cx != by {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("Duality gap is non-zero: c^T x={cx} != b^T y={by}"),
        );
    }
    for j in 0..n {
        if !(&x[j] * (&c[j] - &aty[j])).is_zero() {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Complementary slackness failed at index {j}"),
            );
        }
    }
    Ok(true)
}
