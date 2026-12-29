//! DER-336. A finite Fisher form on a chain of integers: the exact change when one entry
//! moves, and three ways to write one term.
//!
//! Lean module mirrored: `WitnessedDifference.DiscreteFisher`
//! (`fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`): `pair`, `energy`, `bump`, `amp_step`,
//! `first_order_zero_iff`, `amp_step_min`, `amp_step_min_strict`, `amp_step_not_flat`,
//! `rho_step`, `energy_bump`, `mid_exact`, `forward_split`, `forward_defect_positive`,
//! `forward_defect_negative`, `mean_split`, `mean_le`.
//!
//! Legacy source: new, no legacy source (the Lean module states that nothing is copied
//! from a legacy repository; its outside source is Smolin, arXiv:1506.02938 v1, eqs. (31)
//! and (52), recorded in `docs/wdp_discrete_fisher.md`).
//!
//! The one minimum here (task, comparison class, cost measure). Task: choose the middle
//! entry `c` given its two neighbours `p`, `q`. Comparison class: all integer moves
//! `c + e` of that one entry. Cost measure: the two terms `pair p c + pair c q` that
//! contain it. When `p + q = 2c` no move lowers the cost and every nonzero move raises it.
//!
//! These are formal identities on finite integer tables, checked here on bounded grids.
//! Not a proof, and no statement about an integral, a limit or a physical system.

/// Lean `pair x y = (y - x)^2`.
pub fn pair(x: i64, y: i64) -> i64 {
    (y - x) * (y - x)
}

/// Lean `energy a n`: the sum of `pair (a k) (a (k+1))` for `k < n` (needs `a.len() > n`).
pub fn energy(a: &[i64], n: usize) -> i64 {
    (0..n).map(|k| pair(a[k], a[k + 1])).sum()
}

/// Lean `bump a j e`: move entry `j` by `e`.
pub fn bump(a: &[i64], j: usize, e: i64) -> Vec<i64> {
    a.iter().enumerate().map(|(k, &v)| if k == j { v + e } else { v }).collect()
}

/// The exact change of `amp_step` / `energy_bump`: `e * (2 * (2c - p - q)) + 2 e^2`.
/// The coefficient of `e` is minus twice the second difference at the moved entry.
pub fn step_change(p: i64, c: i64, q: i64, e: i64) -> i64 {
    e * (2 * (2 * c - p - q)) + 2 * (e * e)
}

/// The third-order remainder of `forward_split`: `(b - a)^3 (b + 3a)`.
pub fn forward_defect(a: i64, b: i64) -> i64 {
    (b - a) * (b - a) * (b - a) * (b + 3 * a)
}

#[cfg(test)]
mod tests {
    use super::*;

    const R: std::ops::RangeInclusive<i64> = -4..=4;

    #[test]
    fn amp_step_grid() {
        // amp_step, first_order_zero_iff, amp_step_min, amp_step_min_strict, amp_step_not_flat.
        for p in R {
            for c in R {
                for q in R {
                    let base = pair(p, c) + pair(c, q);
                    assert_eq!(2 * (2 * c - p - q) == 0, p + q == 2 * c);
                    for e in R {
                        let moved = pair(p, c + e) + pair(c + e, q);
                        assert_eq!(moved, base + step_change(p, c, q, e));
                        if p + q == 2 * c {
                            assert!(base <= moved);
                            assert!(e == 0 || base < moved);
                        }
                    }
                    if p + q != 2 * c {
                        assert_ne!(pair(p, c + 1) + pair(c + 1, q), pair(p, c - 1) + pair(c - 1, q));
                    }
                }
            }
        }
    }

    #[test]
    fn rho_step_grid() {
        for c in R {
            for e in R {
                assert_eq!((c + e) * (c + e), c * c + e * (2 * c) + e * e);
            }
        }
    }

    #[test]
    fn energy_bump_on_chains() {
        // energy_bump: on every chain of 5 entries in -2..=2, moving an interior entry
        // i + 1 (with i + 1 < n = 4) changes the whole sum by the amp_step amount.
        let n = 4usize;
        for code in 0..5usize.pow(5) {
            let a: Vec<i64> = (0..5).map(|k| (code / 5usize.pow(k) % 5) as i64 - 2).collect();
            for i in 0..n - 1 {
                for e in [-3i64, -1, 0, 1, 2] {
                    let b = bump(&a, i + 1, e);
                    assert_eq!(b[i + 1], a[i + 1] + e);
                    assert_eq!(energy(&b, n), energy(&a, n) + step_change(a[i], a[i + 1], a[i + 2], e));
                }
            }
        }
        assert_eq!(energy(&[0, 1, 3, 2], 3), 1 + 4 + 1);
    }

    #[test]
    fn three_forms() {
        // mid_exact, forward_split, mean_split, mean_le.
        for a in -6i64..=6 {
            for b in -6i64..=6 {
                let d2 = (b * b - a * a) * (b * b - a * a);
                assert_eq!(d2, pair(a, b) * ((a + b) * (a + b)));
                assert_eq!(d2, 4 * (pair(a, b) * (a * a)) + forward_defect(a, b));
                assert_eq!(2 * d2, 4 * (pair(a, b) * (a * a + b * b)) - 2 * (pair(a, b) * pair(a, b)));
                assert!(2 * d2 <= 4 * (pair(a, b) * (a * a + b * b)));
            }
        }
    }

    #[test]
    fn forward_defect_signs() {
        // forward_defect_positive (a = 1, b = 2) and forward_defect_negative (a = 2, b = 1).
        assert_eq!(forward_defect(1, 2), 5);
        assert_eq!(forward_defect(2, 1), -7);
    }
}
