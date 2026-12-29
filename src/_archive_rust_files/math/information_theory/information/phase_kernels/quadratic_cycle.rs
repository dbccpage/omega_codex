//! DER-11502. The quadratic step returns after exactly `p` steps, up to the Gauss scalar.
//!
//! Lean module mirrored: `PhaseKernels.QuadraticCycle` (`realign_iff`, `mode_period`,
//! `all_modes_period`, `least_period`, `eigen_is_wave`, `eigen_root`, `wave_is_eigen`, and the
//! decided patterns `p3_a1` .. `p2_a1_never`). Rows of circulant operators on `Z/p` with
//! entries in `Z[z]` are `p * p` integer arrays: entry `(d, j)` is the coefficient of `z^j`
//! in `K(x, x + d)`.

use super::ring::{cyclic_mul, is_zero_prime, md, monomial};

/// The row of `K_a`, `K_a(x, x + d) = z^(a d^2)`.
pub fn row(p: usize, a: i64) -> Vec<i64> {
    let mut r = vec![0i64; p * p];
    for d in 0..p {
        r[d * p + md(a * (d * d) as i64, p as i64)] += 1;
    }
    r
}

/// Composition of two circulant rows.
pub fn conv(p: usize, u: &[i64], v: &[i64]) -> Vec<i64> {
    let mut w = vec![0i64; p * p];
    for d1 in 0..p {
        for j1 in 0..p {
            let c = u[d1 * p + j1];
            if c == 0 {
                continue;
            }
            for d2 in 0..p {
                for j2 in 0..p {
                    w[((d1 + d2) % p) * p + (j1 + j2) % p] += c * v[d2 * p + j2];
                }
            }
        }
    }
    w
}

/// Is the circulant row a scalar (every off-diagonal entry zero in `Z[z]`)?
pub fn is_scalar(p: usize, u: &[i64]) -> bool {
    (1..p).all(|d| is_zero_prime(&u[d * p..d * p + p]))
}

/// Least `t` in `1..=bound` with `K_a^t` a scalar, or `None`.
pub fn least_period(p: usize, a: i64, bound: usize) -> Option<usize> {
    let r = row(p, a);
    let mut cur = r.clone();
    for t in 1..=bound {
        if is_scalar(p, &cur) {
            return Some(t);
        }
        cur = conv(p, &cur, &r);
    }
    None
}

/// `K_a^t` for `t >= 1`.
pub fn kpow(p: usize, a: i64, t: usize) -> Vec<i64> {
    let r = row(p, a);
    let mut cur = r.clone();
    for _ in 1..t {
        cur = conv(p, &cur, &r);
    }
    cur
}

/// Eigenvalue of `K_a` on `e_k(x) = z^(k x)`: `lam_k = sum_d z^(a d^2 + k d)`.
pub fn eigenvalue(p: usize, a: i64, k: i64) -> Vec<i64> {
    let mut v = vec![0i64; p];
    for d in 0..p as i64 {
        v[md(a * d * d + k * d, p as i64)] += 1;
    }
    v
}

/// `e` with `4 a e + k^2 = 0 mod p`, by search: `lam_k = z^e lam_0`.
pub fn eigenphase(p: usize, a: i64, k: i64) -> usize {
    (0..p).find(|&e| md(4 * a * e as i64 + k * k, p as i64) == 0).expect("4a is invertible")
}

/// Order of the relative phase `z^(t e)`: least `t > 0` with `p | t e`.
pub fn mode_order(p: usize, e: usize) -> usize {
    (1..=p).find(|&t| (t * e) % p == 0).expect("t = p works")
}

/// Every `lam` in `Z[z]` with coefficients of `1 .. z^(p-2)` in `[-2, 2]` and `lam^p = 1`.
pub fn roots_census(p: usize) -> Vec<Vec<i64>> {
    let n = p - 1;
    let total = 5usize.pow(n as u32);
    let mut out = vec![];
    for code in 0..total {
        let mut c = code;
        let mut lam = vec![0i64; p];
        for slot in lam.iter_mut().take(n) {
            *slot = (c % 5) as i64 - 2;
            c /= 5;
        }
        let mut pw = monomial(p, 0);
        for _ in 0..p {
            pw = cyclic_mul(&pw, &lam);
        }
        if super::ring::eq_prime(&pw, &monomial(p, 0)) {
            out.push(lam);
        }
    }
    out
}
