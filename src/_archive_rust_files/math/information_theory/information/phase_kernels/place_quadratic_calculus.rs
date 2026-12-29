//! DER-11511 (`OWE-9502`). General quadratic place-indexed cost calculus on `Z/p`.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/PlaceQuadraticCalculus.lean`:
//! Row `y` and column `x` carry the full degree-2 polynomial exponent
//! `e(y, x) = alpha(y) x^2 + beta(y) x y + gamma(y) y^2 + delta(y) x + eps(y) y + zeta(y) - v(x) mod p`.
//! Distinct rows pair to zero in `Z[z]` (`z` of exact odd prime order `p`) iff:
//! 1. `alpha(y) == alpha(0) mod p` for all `y < p`, and
//! 2. the coupling-plus-drift map `pi(y) = beta(y) * y + delta(y) mod p` is a bijection on `Z/p`.
//! In particular, `beta` need NOT be constant (`alpha = 1, beta = [0, 1, 1], delta = [0, 0, 0]` at `p = 3`).
//! Exact integer arithmetic only; zero floating point.

use super::place_cost_p5::{keeps_mass, Table};

/// Constructs the `p x p` exponent table for the general place-indexed degree-2 cost:
/// `e[y][x] = alpha[y] x^2 + beta[y] x y + gamma[y] y^2 + delta[y] x + eps[y] y + zeta[y] - v[x] mod p`.
pub fn place_quad_table(
    p: usize,
    alpha: &[i64],
    beta: &[i64],
    gamma: &[i64],
    delta: &[i64],
    eps: &[i64],
    zeta: &[i64],
    v: &[i64],
) -> Table {
    assert!(p >= 1, "place_quad_table: p must be >= 1");
    for (name, s) in [
        ("alpha", alpha),
        ("beta", beta),
        ("gamma", gamma),
        ("delta", delta),
        ("eps", eps),
        ("zeta", zeta),
        ("v", v),
    ] {
        assert_eq!(s.len(), p, "place_quad_table: {name} length must equal p");
    }
    let n = i128::try_from(p).expect("place_quad_table p overflow");
    (0..p)
        .map(|y| {
            let yi = (i128::try_from(y).expect("y overflow")).rem_euclid(n);
            let ay = i128::from(alpha[y]).rem_euclid(n);
            let by = i128::from(beta[y]).rem_euclid(n);
            let gy = i128::from(gamma[y]).rem_euclid(n);
            let dy = i128::from(delta[y]).rem_euclid(n);
            let ey = i128::from(eps[y]).rem_euclid(n);
            let zy = i128::from(zeta[y]).rem_euclid(n);
            let yi2 = (yi * yi).rem_euclid(n);
            (0..p)
                .map(|x| {
                    let xi = (i128::try_from(x).expect("x overflow")).rem_euclid(n);
                    let xi2 = (xi * xi).rem_euclid(n);
                    let xiyi = (xi * yi).rem_euclid(n);
                    let vx = i128::from(v[x]).rem_euclid(n);
                    let val = (ay * xi2).rem_euclid(n)
                        + (by * xiyi).rem_euclid(n)
                        + (gy * yi2).rem_euclid(n)
                        + (dy * xi).rem_euclid(n)
                        + (ey * yi).rem_euclid(n)
                        + zy
                        - vx;
                    usize::try_from(val.rem_euclid(n)).expect("mod p fits in usize")
                })
                .collect()
        })
        .collect()
}

/// Coupling-plus-drift map `pi(y) = beta[y] * y + delta[y] mod p`.
pub fn coupling_drift(p: usize, beta: &[i64], delta: &[i64], y: usize) -> usize {
    assert!(p >= 1, "coupling_drift: p must be >= 1");
    assert_eq!(beta.len(), p, "coupling_drift: beta length must equal p");
    assert_eq!(delta.len(), p, "coupling_drift: delta length must equal p");
    assert!(y < p, "coupling_drift: y out of bounds");
    let n = i128::try_from(p).expect("coupling_drift p overflow");
    let by = i128::from(beta[y]).rem_euclid(n);
    let yi = i128::try_from(y).expect("y overflow").rem_euclid(n);
    let dy = i128::from(delta[y]).rem_euclid(n);
    usize::try_from(((by * yi).rem_euclid(n) + dy).rem_euclid(n)).expect("mod p fits in usize")
}

/// Exact Lean characterization (`place_quad_mass_keeping_iff`):
/// `alpha` is constant mod `p` and `y -> beta[y] * y + delta[y] mod p` is injective on `0..p-1`.
pub fn predicted_place_quad(p: usize, alpha: &[i64], beta: &[i64], delta: &[i64]) -> bool {
    assert!(p >= 1, "predicted_place_quad: p must be >= 1");
    assert_eq!(alpha.len(), p, "predicted_place_quad: alpha length must equal p");
    assert_eq!(beta.len(), p, "predicted_place_quad: beta length must equal p");
    assert_eq!(delta.len(), p, "predicted_place_quad: delta length must equal p");
    let n = i128::try_from(p).expect("predicted_place_quad p overflow");
    let a0 = i128::from(alpha[0]).rem_euclid(n);
    let uniform_alpha = (0..p).all(|y| i128::from(alpha[y]).rem_euclid(n) == a0);
    let mut seen = vec![false; p];
    let bij = (0..p).all(|y| {
        let img = coupling_drift(p, beta, delta, y);
        !std::mem::replace(&mut seen[img], true)
    });
    uniform_alpha && bij
}

/// Verifies `keeps_mass(&table, p) == predicted_place_quad(p, alpha, beta, delta)` for one tuple.
pub fn check_place_quad_instance(
    p: usize,
    alpha: &[i64],
    beta: &[i64],
    gamma: &[i64],
    delta: &[i64],
    eps: &[i64],
    zeta: &[i64],
    v: &[i64],
) -> bool {
    let tbl = place_quad_table(p, alpha, beta, gamma, delta, eps, zeta, v);
    keeps_mass(&tbl, p) == predicted_place_quad(p, alpha, beta, delta)
}
