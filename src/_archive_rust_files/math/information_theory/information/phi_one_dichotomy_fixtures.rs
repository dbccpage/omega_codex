//! Phi_1 coefficient-basis dichotomy fixtures and certificate-check vs brute-search gap (`DER-12910`).
//!
//! Mirrors `lean4/Computation/PhiOneDichotomyFixtures.lean` (partial finite evidence toward `OWE-58`;
//! `OWE-58` and `OWE-51` remain open):
//! - linear-size zero-gap dual-circulation certificate check (`||w||_inf <= 1`, `B^T w == 0`,
//!   `<w, c> == ||c - B phi||_1` in `O(m)` exact operations) vs bounded integer potential search;
//! - graphic totally unimodular cycle/coboundary basis on `K_4` (`6` oriented links, `4` vertices):
//!   every nonsingular `3 x 3` minor of the reduced coboundary matrix lies in `{-1, 0, +1}`, and
//!   every integer cochain `c` achieves its `Q`-optimal `L_1` residual at an integer potential `phi in Z^3`;
//! - non-unimodular folded basis `2 * b_0` (`det = 2`): on `c = [1, 0, ...]`, the `Q`-optimal
//!   multiplier `phi = 1/2` strictly beats every integer multiplier `phi in Z` (`||[1, 1] - [2 phi, 0]||_1`
//!   or `[1] - [2 phi]`: at `phi = 1/2` residual is `0` vs `>= 1` on `Z`, and on `[1, 1, 0]` with column
//!   `[2, 0, 0]` or `[1, 1, 1]` vs `[2, 0, 0]` exact rational vs integer gap!).
//! Exact `BigRational` and `i64` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub fn rat_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Exact `L_1` norm `sum_i |v_i|` over `Q`.
pub fn l1_norm_rat(v: &[BigRational]) -> BigRational {
    v.iter().map(BigRational::abs).sum()
}

/// Evaluates `c - b_cols * phi` where `b_cols` has `m` rows and `k` columns.
pub fn coboundary_residual(
    c: &[BigRational],
    b_cols: &[Vec<BigRational>],
    phi: &[BigRational],
) -> Vec<BigRational> {
    let m = c.len();
    assert_eq!(b_cols.len(), m);
    assert!(
        b_cols.iter().all(|row| row.len() == phi.len()),
        "coboundary_residual: every row of b_cols must have length phi.len()"
    );
    (0..m)
        .map(|row| {
            let mut shift = BigRational::zero();
            for (col, coeff) in phi.iter().enumerate() {
                shift += &b_cols[row][col] * coeff;
            }
            &c[row] - shift
        })
        .collect()
}

/// Linear-time zero-gap dual-witness certificate checker (`check_zero_gap_certificate`):
/// Verifies:
/// 1. `|w_e| <= 1` for every row `e < m`,
/// 2. `(B^T w)_j == 0` for every column `j < k`, and
/// 3. `<w, c> == ||c - B phi||_1`.
/// Returns `(verified, arithmetic_ops_used)`.
pub fn check_zero_gap_certificate(
    c: &[BigRational],
    b_cols: &[Vec<BigRational>],
    phi: &[BigRational],
    w: &[BigRational],
) -> (bool, usize) {
    let m = c.len();
    let k = phi.len();
    if b_cols.len() != m || w.len() != m || b_cols.iter().any(|r| r.len() != k) {
        return (false, 0);
    }
    let one = BigRational::one();
    let mut ops = 0usize;
    let add_ops = |cur: usize, delta: usize| -> usize {
        cur.checked_add(delta)
            .expect("check_zero_gap_certificate op count overflow")
    };

    // 1. Dual box bound |w_e| <= 1
    for we in w {
        ops = add_ops(ops, 1);
        if we.abs() > one {
            return (false, ops);
        }
    }

    // 2. Divergence-free B^T w == 0
    for col in 0..k {
        let mut div = BigRational::zero();
        for row in 0..m {
            div += &b_cols[row][col] * &w[row];
            ops = add_ops(ops, 2);
        }
        if !div.is_zero() {
            return (false, ops);
        }
    }

    // 3. Zero duality gap <w, c> == ||c - B phi||_1
    let mut dual_obj = BigRational::zero();
    for row in 0..m {
        dual_obj += &w[row] * &c[row];
        ops = add_ops(ops, 2);
    }
    let res = coboundary_residual(c, b_cols, phi);
    let res_ops = k
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .and_then(|v| m.checked_mul(v))
        .expect("check_zero_gap_certificate residual op count overflow");
    ops = add_ops(ops, res_ops);
    let primal_obj = l1_norm_rat(&res);
    ops = add_ops(ops, m);

    (dual_obj == primal_obj, ops)
}

/// Reduced coboundary matrix `B` (`6 x 3`) of `K_4` (fixing vertex `3` at potential `0`),
/// oriented pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`.
pub fn k4_reduced_coboundary() -> Vec<Vec<BigRational>> {
    let rows_i64: [[i64; 3]; 6] = [
        [-1, 1, 0],
        [-1, 0, 1],
        [-1, 0, 0],
        [0, -1, 1],
        [0, -1, 0],
        [0, 0, -1],
    ];
    rows_i64
        .iter()
        .map(|r| r.iter().copied().map(rat_i64).collect())
        .collect()
}

/// Exact `3 x 3` determinant over `i64`.
pub fn det3_i64(m: [[i64; 3]; 3]) -> i64 {
    let b = |r: usize, c: usize| BigInt::from(m[r][c]);
    let det = b(0, 0) * (b(1, 1) * b(2, 2) - b(1, 2) * b(2, 1))
        - b(0, 1) * (b(1, 0) * b(2, 2) - b(1, 2) * b(2, 0))
        + b(0, 2) * (b(1, 0) * b(2, 1) - b(1, 1) * b(2, 0));
    i64::try_from(det).expect("det3_i64 overflow")
}

/// Checks that every `3 x 3` minor of `k4_reduced_coboundary` lies in `{-1, 0, 1}` (`20` minors).
pub fn check_k4_totally_unimodular_3x3() -> (usize, bool) {
    let rows: [[i64; 3]; 6] = [
        [-1, 1, 0],
        [-1, 0, 1],
        [-1, 0, 0],
        [0, -1, 1],
        [0, -1, 0],
        [0, 0, -1],
    ];
    let mut count = 0usize;
    for i in 0..6 {
        for j in (i + 1)..6 {
            for l in (j + 1)..6 {
                count += 1;
                let d = det3_i64([rows[i], rows[j], rows[l]]);
                if !(-1..=1).contains(&d) {
                    return (count, false);
                }
            }
        }
    }
    (count, true)
}

/// Exhaustively searches `phi in [-bound..=bound]^3` on `K_4` and returns `(best_l1, states_evaluated)`.
pub fn brute_force_k4_integer_potential(c: &[i64; 6], bound: i64) -> (BigRational, usize) {
    assert!(bound >= 0, "brute_force_k4_integer_potential: bound must be >= 0");
    let b_cols = k4_reduced_coboundary();
    let c_rat: Vec<BigRational> = c.iter().copied().map(rat_i64).collect();
    let mut best: Option<BigRational> = None;
    let mut visited = 0usize;
    for p0 in -bound..=bound {
        for p1 in -bound..=bound {
            for p2 in -bound..=bound {
                visited = visited.checked_add(1).expect("visited overflow");
                let phi = [rat_i64(p0), rat_i64(p1), rat_i64(p2)];
                let val = l1_norm_rat(&coboundary_residual(&c_rat, &b_cols, &phi));
                if best.as_ref().is_none_or(|cur| &val < cur) {
                    best = Some(val);
                }
            }
        }
    }
    (best.unwrap(), visited)
}

/// Non-unimodular folded column `[2, 0]` vs cochain `c = [1, 1]`:
/// over `Q`, `phi = 1/2` achieves `||[1 - 2*(1/2), 1]||_1 = 1`, whereas every integer `z in Z`
/// gives `|1 - 2 z| + 1 >= 2` (half-integral optimality gap `1`).
pub fn folded_non_unimodular_gap(int_bound: i64) -> (BigRational, BigRational) {
    assert!(int_bound >= 0, "folded_non_unimodular_gap: int_bound must be >= 0");
    let b_cols = vec![vec![rat_i64(2)], vec![rat_i64(0)]];
    let c = vec![rat_i64(1), rat_i64(1)];
    let q_opt = l1_norm_rat(&coboundary_residual(&c, &b_cols, &[rat_frac(1, 2)]));
    let mut z_best: Option<BigRational> = None;
    for z in -int_bound..=int_bound {
        let val = l1_norm_rat(&coboundary_residual(&c, &b_cols, &[rat_i64(z)]));
        if z_best.as_ref().is_none_or(|cur| &val < cur) {
            z_best = Some(val);
        }
    }
    (q_opt, z_best.unwrap())
}
