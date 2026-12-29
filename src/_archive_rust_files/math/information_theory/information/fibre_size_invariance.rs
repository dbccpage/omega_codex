//! Report-fibre size invariance under reversible hidden steps and non-reversible merge growth (`DER-12802`, `OWE-10800`).
//!
//! Mirrors `fm/lean/Math/BlackHoles/FibreSizeInvariance.lean`:
//! - for any duplication-free state list `states`, visible readout `r`, hidden bijection `pi`,
//!   and visible relabelling bijection `tau`, every report fibre keeps its exact cardinality:
//!   `fibre_size(tau . r . pi^-1, tau(y)) == fibre_size(r, y)`, keeping total collision pairs,
//!   maximum fibre size, and zero-loss injectivity;
//! - non-reversible merge control (`merge(x) = 0` on `8` hidden states with `r(x) = x / 2`):
//!   collision pairs jump from `4` (`4` fibres of size `2`) to `28` (`1` fibre of size `8`).
//! Exact integer counting only; zero floating point.

/// Counts hidden states `x` in `states` producing visible report `r(x) == y`.
pub fn fibre_size<F>(states: &[usize], r: F, y: usize) -> usize
where
    F: Fn(usize) -> usize,
{
    states.iter().copied().filter(|&x| r(x) == y).count()
}

/// Counts unordered distinct collision pairs `{x1 != x2}` in `states` with `r(x1) == r(x2)`.
pub fn collision_pairs<F>(states: &[usize], r: F) -> usize
where
    F: Fn(usize) -> usize,
{
    let mut pairs = 0usize;
    for i in 0..states.len() {
        for j in (i + 1)..states.len() {
            if r(states[i]) == r(states[j]) {
                pairs += 1;
            }
        }
    }
    pairs
}

/// Maximum fibre cardinality across `visible_alphabet`.
pub fn max_fibre_size<F>(states: &[usize], visible_alphabet: &[usize], r: F) -> usize
where
    F: Fn(usize) -> usize,
{
    visible_alphabet
        .iter()
        .copied()
        .map(|y| fibre_size(states, &r, y))
        .max()
        .unwrap_or(0)
}

/// Checks that `pi` is a permutation of `0..n` and returns its inverse table `pi_inv`.
pub fn invert_permutation(pi: &[usize]) -> Option<Vec<usize>> {
    let n = pi.len();
    let mut inv = vec![usize::MAX; n];
    for (x, &px) in pi.iter().enumerate() {
        if px >= n || inv[px] != usize::MAX {
            return None;
        }
        inv[px] = x;
    }
    Some(inv)
}

/// Conjugates readout `r` by hidden permutation `pi` and visible permutation `tau`:
/// `r'(x) = tau[r(pi_inv[x])]`.
pub fn conjugate_readout<F>(r: F, pi_inv: &[usize], tau: &[usize], x: usize) -> usize
where
    F: Fn(usize) -> usize,
{
    tau[r(pi_inv[x])]
}
