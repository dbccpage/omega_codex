//! DER-11512 (`OWE-9503`). Destination-indexed quadratic step cost on `Z/p`.
//!
//! Mirrors `fm/lean/Math/PhaseKernels/DestinationCost.lean` (`dest_mass_keeping_iff`,
//! `dest_uniform_coefficient`, `dest_nonzero_coefficient`):
//! For odd prime `p`, `K(y, x) = z^(alpha(x) * (x - y)^2)` (`z` of exact order `p` in `Z[z]`)
//! keeps mass iff `alpha(x) == alpha(0) mod p` for all `x < p` and `alpha(0) != 0 mod p`
//! (`p - 1` maps out of `p^p`).
//! Exact integer arithmetic only; zero floating point.

use super::place_cost_p5::keeps_mass;
use super::site_cost::{column_table, functions};

/// Exact Lean characterization (`dest_mass_keeping_iff`):
/// `alpha` is constant mod `p` on `0..p-1` and `alpha[0] % p != 0`.
pub fn predicted_dest_cost(p: usize, alpha: &[i64]) -> bool {
    assert!(p >= 1, "predicted_dest_cost: modulus p must be >= 1");
    assert_eq!(alpha.len(), p, "predicted_dest_cost: alpha length must equal p");
    let n = i128::try_from(p).expect("predicted_dest_cost p overflow");
    let a0 = i128::from(alpha[0]).rem_euclid(n);
    a0 != 0 && (0..p).all(|x| i128::from(alpha[x]).rem_euclid(n) == a0)
}

/// Checks pointwise equivalence `keeps_mass(column_table(p, alpha), p) == predicted_dest_cost(p, alpha)`
/// across all `p^p` functions `alpha : Z/p -> Z/p`, returning `(total_checked, keepers_found)`.
pub fn exhaustive_dest_equivalence(p: usize) -> (usize, usize) {
    let mut total = 0usize;
    let mut keepers = 0usize;
    for alpha in functions(p) {
        let actual = keeps_mass(&column_table(p, &alpha), p);
        let pred = predicted_dest_cost(p, &alpha);
        assert_eq!(actual, pred, "mismatch at p={p}, alpha={alpha:?}");
        total += 1;
        if actual {
            keepers += 1;
        }
    }
    (total, keepers)
}
