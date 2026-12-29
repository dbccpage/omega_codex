//! DER-11503. Which root order mass keeping forces.
//!
//! Lean module mirrored: `PhaseKernels.RootOrderForced` (decided censuses `phi_checks`,
//! `two_sites_force_quarter_turn`, `three_sites_force_order_three`,
//! `five_sites_force_order_five`, `five_sixth_roots_can_vanish`,
//! `four_sites_no_self_composition`, `four_sites_real_rival`). Kernel `K(x, y) = z^(c(y - x))`
//! on `Z/N`, `z` of exact order `M`, `c : Z/N -> Z/M` with `c(0) = 0`. Mass keeping: for every
//! `d != 0`, `sum_x z^(c(x + d) - c(x)) = 0`, decided as divisibility by `Phi_M`.
//! Self-composition: `K K = lam K'` with `K'` a shift-invariant phase kernel.

use super::ring::{cyclotomic, vanishes};

/// Mass keeping of the cost table `c` on `Z/n`, phases of order dividing `m`.
pub fn mass_keep(n: usize, m: usize, phi: &[i64], c: &[usize]) -> bool {
    (1..n).all(|d| {
        let mut v = vec![0i64; m];
        for x in 0..n {
            v[(c[(x + d) % n] + m - c[x]) % m] += 1;
        }
        vanishes(&v, phi)
    })
}

/// `K K = lam K'` with `lam != 0` and `K'` a shift-invariant phase kernel.
pub fn self_compose(n: usize, m: usize, phi: &[i64], c: &[usize]) -> bool {
    let s: Vec<Vec<i64>> = (0..n)
        .map(|d| {
            let mut v = vec![0i64; m];
            for k in 0..n {
                v[(c[k] + c[(d + n - k) % n]) % m] += 1;
            }
            v
        })
        .collect();
    if vanishes(&s[0], phi) {
        return false;
    }
    (1..n).all(|d| {
        (0..m).any(|j| {
            let mut w = s[d].clone();
            for e in 0..m {
                w[(e + j) % m] -= s[0][e];
            }
            vanishes(&w, phi)
        })
    })
}

/// Every phase lies in the subgroup of order `k` (needs `k | m`).
pub fn in_order(k: usize, m: usize, c: &[usize]) -> bool {
    m % k == 0 && c.iter().all(|&v| v % (m / k) == 0)
}

/// Over all `m^(n-1)` tables with `c(0) = 0`: (mass keeping, mass keeping and self-composing,
/// mass keeping with a phase outside order `k`).
pub fn census(n: usize, m: usize, k: usize) -> (u64, u64, u64) {
    let phi = cyclotomic(m);
    let mut c = vec![0usize; n];
    let (mut a, mut b, mut o) = (0, 0, 0);
    for idx in 0..(m as u64).pow((n - 1) as u32) {
        let mut t = idx;
        for slot in c.iter_mut().skip(1) {
            *slot = (t % m as u64) as usize;
            t /= m as u64;
        }
        if mass_keep(n, m, &phi, &c) {
            a += 1;
            if self_compose(n, m, &phi, &c) {
                b += 1;
            }
            if !in_order(k, m, &c) {
                o += 1;
            }
        }
    }
    (a, b, o)
}
