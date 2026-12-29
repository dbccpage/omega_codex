//! DER-110, DER-151. Observer visibility (passivity, joint kernel, an unbounded all-green
//! mass gap) and the observer-bundle coverage bound with its blind-mode countermodels.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.ObserverVisibility` (DER-110): `sumNu`, `Jobs`, `jobs_le_mass`,
//!   `allGreen`, `inJointKer`, `Jwatch`, `unwatched_slot_strict`,
//!   `non_contractive_breaks_passivity`, `joint_kernel_depends_on_watchers`,
//!   `three_patch_cob`, `three_patch_all_green`, `three_patch_mass`, `scaled_mass`,
//!   `scaled_all_green`, `unbounded_all_green_gap`, `no_recovery_modulus`,
//!   `trivial_kernel_needed`, `gap_split_needs_observed_le_mass`,
//!   `gap_split_needs_max_le_observed`.
//! * `WitnessedDifference.ObserverCoverage` (DER-151): `wnorm`, `Observer`,
//!   `ObsAdmissible`, `BundleAdmissible`, `JointlyAdequate`, `observer_bounds_coordinate`,
//!   `bundle_non_tearing_unit_bound`, `blindBundle_unmonitored_coord2`,
//!   `blind_transfer_admitted`, `adequateBundle_is_jointly_adequate`,
//!   `adequate_bundle_rejects_transfer`, `blindBundle_bound_fails`,
//!   `blindBundle_not_jointly_adequate`, `wnorm_truncates_to_shorter_list`, `worstPhi`,
//!   `quotient_zero_for_every_t`, `quotient_residual_bounds_no_raw_coordinate`,
//!   `raw_bundle_rejects_shift`.
//!
//! Legacy source: new, no legacy Rust source ported. DER-110 reconstructs
//! 19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b; DER-151 reconstructs LGGR at
//! 0b026fac77076df047bcc77f2dfd6533d9e91f11 (Lean and prose). The legacy Rust
//! `local_green_global_red_lggr/` tree of TFQM (e45ed2e133920aa3790af8c5e072ee9829898490)
//! was not used.
//!
//! Bounds (task, comparison class, cost measure). `jobs_le_mass`: task, read a list of
//! values through watchers; comparison class, contractive watchers (each reading has
//! gauge at most the gauge of what it reads), any slot possibly unwatched; measure, the
//! summed gauge of the readings; it never exceeds the summed gauge of the values. The
//! gap is unbounded: readings can all be zero while the mass is `6 |lam|`.
//! `bundle_non_tearing_unit_bound`: task, bound each coordinate of an admitted successor
//! `c'`; comparison class, bundles in which every coordinate below `m` has an observer
//! with positive weight; measure, `|c'_k|`, at most `wnorm(weights, c) + tol` of some
//! observer.
//!
//! A mechanised mirror on fixtures and bounded ranges, not a proof.

/// A point of the gauge carrier `V = Int x Int`.
pub type V2 = (i64, i64);

/// Lean `vnu p = |p.1| + |p.2|`.
pub fn vnu(p: V2) -> u64 {
    p.0.unsigned_abs() + p.1.unsigned_abs()
}

/// Lean `sumNu vGauge xs`.
pub fn mass(xs: &[V2]) -> u64 {
    xs.iter().map(|&p| vnu(p)).sum()
}

/// A watcher into the integers: the first coordinate, the second, or none on this slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Watch {
    Coord,
    Coord2,
    Unwatched,
}

/// Lean `Jobs vGauge zGauge fs xs`: the summed gauge of what the watchers read.
pub fn jobs(fs: &[Watch], xs: &[V2]) -> u64 {
    fs.iter()
        .zip(xs)
        .map(|(f, p)| match f {
            Watch::Coord => p.0.unsigned_abs(),
            Watch::Coord2 => p.1.unsigned_abs(),
            Watch::Unwatched => 0,
        })
        .sum()
}

/// Lean `allGreen fs xs` for coordinate watchers: every watcher reads zero everywhere.
pub fn all_green(fs: &[Watch], xs: &[V2]) -> bool {
    fs.iter().all(|f| jobs(&vec![*f; xs.len()], xs) == 0)
}

/// Lean `patch3_edges`.
pub const PATCH3_EDGES: [(usize, usize); 6] = [(3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)];

/// Lean `scaled_s lam` (with `patch3_s = scaled_s 1`).
pub fn scaled_s(lam: i64, v: usize) -> V2 {
    if v <= 2 { (0, 0) } else { (0, lam) }
}

/// Lean `cob s e = s e.2 - s e.1`, mapped over the three-patch edges.
pub fn patch_cob(lam: i64) -> Vec<V2> {
    PATCH3_EDGES
        .iter()
        .map(|&(a, b)| {
            let (sa, sb) = (scaled_s(lam, a), scaled_s(lam, b));
            (sb.0 - sa.0, sb.1 - sa.1)
        })
        .collect()
}

/// Lean `wnorm ws cs` (truncating to the shorter list).
pub fn wnorm(ws: &[u64], cs: &[i64]) -> u64 {
    ws.iter().zip(cs).map(|(w, c)| w * c.unsigned_abs()).sum()
}

/// Lean `Observer`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observer {
    pub weights: Vec<u64>,
    pub tol: u64,
}

/// Lean `ObsAdmissible o c c'`.
pub fn obs_admissible(o: &Observer, c: &[i64], c2: &[i64]) -> bool {
    wnorm(&o.weights, c2) <= wnorm(&o.weights, c) + o.tol
}

/// Lean `BundleAdmissible b c c'`.
pub fn bundle_admissible(b: &[Observer], c: &[i64], c2: &[i64]) -> bool {
    b.iter().all(|o| obs_admissible(o, c, c2))
}

/// Lean `JointlyAdequate b m`.
pub fn jointly_adequate(b: &[Observer], m: usize) -> bool {
    (0..m).all(|k| b.iter().any(|o| o.weights.get(k).is_some_and(|&w| w > 0)))
}

/// Lean `worstPhi b c`.
pub fn worst_phi(b: &[Observer], c: &[i64]) -> u64 {
    b.iter().map(|o| wnorm(&o.weights, c)).max().unwrap_or(0)
}

/// Lean `resid c p = |c - (p.2 - p.1)|`.
pub fn resid(c: i64, p: (i64, i64)) -> u64 {
    (c - (p.1 - p.0)).unsigned_abs()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(k: usize) -> Observer {
        Observer { weights: (0..3).map(|i| u64::from(i == k)).collect(), tol: 0 }
    }

    #[test]
    fn passivity() {
        // jobs_le_mass on all watcher assignments over a small list; unwatched_slot_strict.
        let xs = [(3i64, 4i64), (1, 1), (-2, 5)];
        let ws = [Watch::Coord, Watch::Coord2, Watch::Unwatched];
        for a in ws {
            for b in ws {
                for c in ws {
                    assert!(jobs(&[a, b, c], &xs) <= mass(&xs));
                }
            }
        }
        assert_eq!(jobs(&[Watch::Coord, Watch::Unwatched], &[(3, 4), (1, 1)]), 3);
        assert_eq!(mass(&[(3, 4), (1, 1)]), 9);
        // non_contractive_breaks_passivity: reading 2x of 1 exceeds the mass 1.
        assert!(1 < (2i64 * 1).unsigned_abs());
    }

    #[test]
    fn joint_kernel_depends_on_watchers() {
        let p = [(0i64, -1i64)];
        assert!(all_green(&[Watch::Coord], &p));
        assert!(!all_green(&[Watch::Coord, Watch::Coord2], &p));
        // trivial_kernel_needed: a nonzero value the first coordinate cannot see.
        assert!(mass(&p) != 0 && jobs(&[Watch::Coord], &p) == 0);
    }

    #[test]
    fn three_patch_and_unbounded_gap() {
        // three_patch_cob, three_patch_all_green, three_patch_mass, scaled_mass,
        // scaled_all_green, unbounded_all_green_gap, no_recovery_modulus (instances).
        assert!(patch_cob(1).iter().all(|&e| e == (0, -1)));
        assert_eq!(mass(&patch_cob(1)), 6);
        for lam in -50i64..=50 {
            let es = patch_cob(lam);
            assert!(all_green(&[Watch::Coord], &es));
            assert_eq!(jobs(&[Watch::Coord; 6], &es), 0);
            assert_eq!(mass(&es), 6 * lam.unsigned_abs());
        }
        // for each bound B below 300 the witness lam = B + 1 exceeds it with J = 0
        for b in 0u64..300 {
            assert!(b < mass(&patch_cob(b as i64 + 1)));
        }
    }

    #[test]
    fn gap_split_needs_hypotheses() {
        // gap_split_needs_observed_le_mass, gap_split_needs_max_le_observed (truncated
        // subtraction on the naturals).
        let sub = |a: u64, b: u64| a.saturating_sub(b);
        assert_ne!(sub(1, 2), sub(1, 3) + sub(3, 2));
        assert_ne!(sub(5, 4), sub(5, 3) + sub(3, 4));
        // with obs <= I and maxJ <= obs the split holds
        for i in 0u64..8 {
            for obs in 0..=i {
                for mx in 0..=obs {
                    assert_eq!(i - mx, (i - obs) + (obs - mx));
                }
            }
        }
    }

    #[test]
    fn blind_and_adequate_bundles() {
        // blindBundle_unmonitored_coord2, blind_transfer_admitted,
        // adequateBundle_is_jointly_adequate, adequate_bundle_rejects_transfer,
        // blindBundle_bound_fails, blindBundle_not_jointly_adequate.
        let blind = vec![unit(0), unit(1)];
        let adequate = vec![unit(0), unit(1), unit(2)];
        assert!(blind.iter().all(|o| o.weights[2] == 0));
        assert!(jointly_adequate(&adequate, 3) && !jointly_adequate(&blind, 3));
        assert!(!jointly_adequate(&[], 1));
        let c = [1i64, 1, 0];
        for k in 0i64..=40 {
            let c2 = [0i64, 0, k];
            assert!(bundle_admissible(&blind, &c, &c2));
            assert_eq!(bundle_admissible(&adequate, &c, &c2), k < 1);
            if k >= 2 {
                assert!(blind.iter().all(|o| k.unsigned_abs() > wnorm(&o.weights, &c) + o.tol));
            }
        }
    }

    #[test]
    fn coverage_bound_grid() {
        // bundle_non_tearing_unit_bound / observer_bounds_coordinate for the adequate
        // bundle with tolerance 1, over c, c' in -2..=2 cubed.
        let b: Vec<Observer> = (0..3).map(|k| Observer { tol: 1, ..unit(k) }).collect();
        let pts: Vec<[i64; 3]> = (0..125)
            .map(|code: i64| [code % 5 - 2, code / 5 % 5 - 2, code / 25 - 2])
            .collect();
        for c in &pts {
            for c2 in &pts {
                if bundle_admissible(&b, c, c2) {
                    for k in 0..3 {
                        assert!(b.iter().any(|o| c2[k].unsigned_abs() <= wnorm(&o.weights, c) + o.tol));
                        assert!(b[k].weights[k] * c2[k].unsigned_abs() <= wnorm(&b[k].weights, c) + b[k].tol);
                    }
                    assert!(worst_phi(&b, c2) <= worst_phi(&b, c) + 1);
                }
            }
        }
    }

    #[test]
    fn truncation_and_quotient_fixture() {
        // wnorm_truncates_to_shorter_list; quotient_zero_for_every_t,
        // raw_coordinate_of_every_t, quotient_residual_bounds_no_raw_coordinate,
        // raw_bundle_rejects_shift.
        assert_eq!((wnorm(&[1, 5], &[3]), wnorm(&[2], &[1, 7, 9])), (3, 2));
        let raw = Observer { weights: vec![1], tol: 0 };
        for t in -30i64..=30 {
            assert_eq!(resid(t, (0, t)), 0);
            assert_eq!(wnorm(&raw.weights, &[t]), t.unsigned_abs());
            if t >= 1 {
                assert!(!bundle_admissible(std::slice::from_ref(&raw), &[0], &[t]));
            }
        }
    }
}
