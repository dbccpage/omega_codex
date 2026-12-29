//! DER-11500. The quadratic step cost keeps mass at every odd prime.
//!
//! Lean module mirrored: `PhaseKernels.QuadraticMassKeeping` (`row_orth`, `row_diag`,
//! `plane_wave`). Shift-invariant kernel `K(y, x) = z^(c(x - y))` on `Z/p`, `z` of exact order
//! `p`. By shift invariance, `K K† = p I` exactly when, for every shift `s != 0`, the pairing
//! of row `s` with row 0, `sum_x z^(c(x - s) - c(x))`, is zero in `Z[z]`.

use super::ring::{cyclotomic, md, rotate, vanishes};
use std::collections::BTreeSet;

/// Does the cost table `c` (length `p`, `p` prime) keep mass? Zero is read as "all counts equal".
pub fn keeps_mass(c: &[usize], p: usize) -> bool {
    let pi = p as i64;
    (1..p).all(|s| {
        let mut n = vec![0i64; p];
        for x in 0..p {
            let e = c[md(x as i64 - s as i64, pi)] as i64 - c[x] as i64;
            n[md(e, pi)] += 1;
        }
        n.iter().all(|&v| v == n[0])
    })
}

/// The same decision for any modulus `n`, zero read as divisibility by `Phi_n`.
pub fn keeps_mass_cyclotomic(c: &[usize], n: usize) -> bool {
    let phi = cyclotomic(n);
    let ni = n as i64;
    (1..n).all(|s| {
        let mut v = vec![0i64; n];
        for x in 0..n {
            let e = c[md(x as i64 - s as i64, ni)] as i64 - c[x] as i64;
            v[md(e, ni)] += 1;
        }
        vanishes(&v, &phi)
    })
}

/// The cost table of `c(d) = alpha d^2 + beta d + gamma` on `Z/n`.
pub fn quadratic(n: usize, alpha: i64, beta: i64, gamma: i64) -> Vec<usize> {
    let ni = n as i64;
    (0..ni).map(|d| md(alpha * d * d + beta * d + gamma, ni)).collect()
}

/// Every cost table `alpha d^2 + beta d + gamma` with `alpha != 0 mod p`.
pub fn quadratic_tables(p: usize) -> BTreeSet<Vec<usize>> {
    let pi = p as i64;
    let mut set = BTreeSet::new();
    for a in 1..pi {
        for b in 0..pi {
            for e in 0..pi {
                set.insert(quadratic(p, a, b, e));
            }
        }
    }
    set
}

/// Census over all `p^p` cost tables: (all costs, mass keeping, quadratic,
/// mass keeping and not quadratic, quadratic and not mass keeping).
pub fn census(p: usize) -> (usize, usize, usize, usize, usize) {
    let quad = quadratic_tables(p);
    let total = p.pow(p as u32);
    let (mut keep, mut keep_not_quad) = (0, 0);
    let mut c = vec![0usize; p];
    for code in 0..total {
        let mut r = code;
        for slot in c.iter_mut() {
            *slot = r % p;
            r /= p;
        }
        if keeps_mass(&c, p) {
            keep += 1;
            if !quad.contains(&c) {
                keep_not_quad += 1;
            }
        }
    }
    let quad_not_keep = quad.iter().filter(|t| !keeps_mass(t, p)).count();
    (total, keep, quad.len(), keep_not_quad, quad_not_keep)
}

/// `w` with `4 a w = 1 mod p`, by search (`a != 0`, `p` odd prime).
pub fn inverse_of_four_a(a: i64, p: i64) -> i64 {
    (1..p).find(|&w| md(4 * a * w, p) == 1).expect("4a is invertible mod an odd prime")
}

/// Count vector of `G(a) = sum_x z^(a x^2)`.
pub fn gauss_counts(p: usize, a: i64) -> Vec<i64> {
    let pi = p as i64;
    let mut g = vec![0i64; p];
    for x in 0..pi {
        g[md(a * x * x, pi)] += 1;
    }
    g
}

/// Left side of the plane-wave law, `sum_x z^(c(x - y) + k x)` with
/// `c(d) = a d^2 + b d + e`.
pub fn plane_wave_lhs(p: usize, a: i64, b: i64, e: i64, k: i64, y: i64) -> Vec<i64> {
    let pi = p as i64;
    let mut v = vec![0i64; p];
    for x in 0..pi {
        let d = x - y;
        v[md(a * d * d + b * d + e + k * x, pi)] += 1;
    }
    v
}

/// Right side, `G(a) z^(k y + e - w (k + b)^2)` with `4 a w = 1 mod p`. With `b = e = 0` this
/// is the Lean `plane_wave`, `G(a) z^(k y - w k^2)`.
pub fn plane_wave_rhs(p: usize, a: i64, b: i64, e: i64, k: i64, y: i64) -> Vec<i64> {
    let pi = p as i64;
    let w = inverse_of_four_a(a, pi);
    rotate(&gauss_counts(p, a), md(k * y + e - w * (k + b) * (k + b), pi))
}
