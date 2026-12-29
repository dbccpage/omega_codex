//! DER-11510 (`OWE-9501`). Root-order forcing across all moduli `M >= 1` in `Z[z]`.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/RootOrderAllModuli.lean`:
//! - `N = 2` for every modulus `M >= 1`: a shift-invariant cost `[0, c1]` (`c1 < M`) keeps mass in
//!   `Z[z]` (`z` of exact order `M`) iff `4 | M` and `c1` is `M/4` or `3 M/4`, and every such
//!   kernel has zero diagonal in `K^2`;
//! - odd prime `p` (`p = 3, 5, ...`) for every modulus `M >= 1`: `prime_to_p_eliminated`,
//!   `coset_quotient_single_spike`, and `odd_prime_cyclic_product_pins_subgroup` force `p | M`
//!   and restrict `z^(c(x))` to the exact-order-`p` subgroup `z^(M/p)`;
//! - `N = 4` even-modulus rival: for every even modulus `M = 2 q` (`q >= 1`, including odd `q`
//!   where `4` does not divide `M`), `c = [0, 0, 0, q]` keeps mass in `Z[z]`.
//! Exact integer arithmetic in `Z[x]/(Phi_M(x))` only; zero floating point.

use super::ring::{cyclotomic, vanishes};

/// Checks whether the shift-invariant cost `c` (`c.len() == n_sites`, `c[x] < m_mod`) keeps mass
/// on `Z / n_sites` in `Z[z]` where `z` has exact order `m_mod`.
pub fn shift_cost_keeps_mass(n_sites: usize, m_mod: usize, c: &[usize]) -> bool {
    assert_eq!(c.len(), n_sites);
    assert!(m_mod >= 1);
    assert!(
        c.iter().all(|&cx| cx < m_mod),
        "shift_cost_keeps_mass: every c[x] must be < m_mod"
    );
    if m_mod == 1 {
        // In Z[1] = Z, off-diagonal pairing sums `n_sites` copies of `1`, never `0` for `n_sites >= 2`.
        return n_sites <= 1;
    }
    let phi = cyclotomic(m_mod);
    let m_u128 = u128::try_from(m_mod).expect("m_mod fits in u128");
    for d in 1..n_sites {
        let mut counts = vec![0i64; m_mod];
        for x in 0..n_sites {
            let next_idx = ((u128::try_from(x).unwrap() + u128::try_from(d).unwrap())
                % u128::try_from(n_sites).unwrap()) as usize;
            let exp = ((u128::try_from(c[next_idx]).unwrap() + m_u128
                - u128::try_from(c[x]).unwrap())
                % m_u128) as usize;
            counts[exp] += 1;
        }
        if !vanishes(&counts, &phi) {
            return false;
        }
    }
    true
}

/// Lean criterion at `N = 2` (`n2_mass_keeping_iff_order_four`):
/// `[0, c1]` (`c1 < m_mod`) keeps mass iff `m_mod % 4 == 0` and `c1 == m_mod / 4 || c1 == 3 * (m_mod / 4)`.
pub fn predicted_n2(m_mod: usize, c1: usize) -> bool {
    if m_mod == 0 || m_mod % 4 != 0 {
        return false;
    }
    let q = m_mod / 4;
    c1 == q || c1 == 3 * q
}

/// Checks whether the diagonal entry `K^2(0, 0) = 1 + z^(2 c1)` vanishes in `Z[z]` at `N = 2`.
pub fn n2_self_compose_diag_vanishes(m_mod: usize, c1: usize) -> bool {
    if m_mod <= 1 {
        return false;
    }
    let phi = cyclotomic(m_mod);
    let mut counts = vec![0i64; m_mod];
    let m_u128 = u128::try_from(m_mod).expect("m_mod fits in u128");
    let two_c1 = ((u128::try_from(c1).expect("c1 fits in u128") % m_u128) * 2 % m_u128) as usize;
    counts[0] += 1;
    counts[two_c1] += 1;
    vanishes(&counts, &phi)
}

/// Exhaustive anchored (`c[0] = 0`) cost lists on `n_sites` with values in `0..m_mod`.
pub fn anchored_costs(n_sites: usize, m_mod: usize) -> Vec<Vec<usize>> {
    assert!(n_sites >= 1 && m_mod >= 1);
    let mut out = vec![vec![0usize]];
    for _ in 1..n_sites {
        let cap = out
            .len()
            .checked_mul(m_mod)
            .expect("anchored_costs capacity overflow");
        let mut next = Vec::with_capacity(cap);
        for prefix in out {
            for v in 0..m_mod {
                let mut g = prefix.clone();
                g.push(v);
                next.push(g);
            }
        }
        out = next;
    }
    out
}

/// Factor `m_mod >= 1` into `(a, m_rem)` with `m_mod = p^a * m_rem` and `m_rem % p != 0`.
pub fn strip_prime(p: usize, mut m_mod: usize) -> (u32, usize) {
    assert!(p >= 2 && m_mod >= 1);
    let mut a = 0u32;
    while m_mod % p == 0 {
        m_mod /= p;
        a += 1;
    }
    (a, m_mod)
}

/// Even-modulus `N = 4` rival `c = [0, 0, 0, q]` for `M = 2 q` (`n4_even_modulus_rival`).
pub fn n4_even_rival_cost(q: usize) -> [usize; 4] {
    [0, 0, 0, q]
}
