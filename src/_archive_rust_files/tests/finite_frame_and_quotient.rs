//! Exact runnable controls for two PROVED_LEAN DAG nodes whose Python tests were removed.
//! AuthorityEffect: None.
//!
//! - FQ-GLEASON-D2-RATIONAL-PLANE-OBSTRUCTION: on nonzero rational 2-vectors the binary ray
//!   function is scale invariant and additive on every orthogonal pair, yet no quadratic form
//!   represents it. The Lean theorem is `no_quadratic_representation`; this is a finite replay.
//! - FQ-PRIMDIFF-QUOTIENT-KERNEL: on a finite presented carrier X -> Q, "same report" is an
//!   equivalence whose classes are exactly the distinct reports (the finite case of
//!   `sameReport_iff`). The report map is an input; nothing selects it.
//!
//! Scope fence: bounded integer grids only; the general statements are the Lean theorems.

use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeSet;

type Q = BigRational;

fn q(n: i64) -> Q {
    Q::from_integer(n.into())
}

/// 1 on the closed first/third quadrant ray class {xy > 0} and the x-axis, 0 elsewhere.
fn binary_ray(x: i64, y: i64) -> i64 {
    i64::from(x * y > 0 || (x * y == 0 && y == 0))
}

fn grid() -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    for x in -6..=6 {
        for y in -6..=6 {
            if (x, y) != (0, 0) {
                out.push((x, y));
            }
        }
    }
    out
}

#[test]
fn rational_plane_binary_frame_function_is_additive_and_scale_invariant() {
    for (x, y) in grid() {
        // The orthogonal frame {(x, y), (-y, x)} always sums to one.
        assert_eq!(binary_ray(x, y) + binary_ray(-y, x), 1, "frame at ({x}, {y})");
        for k in [-3, -1, 2, 5] {
            assert_eq!(binary_ray(k * x, k * y), binary_ray(x, y), "scale {k} at ({x}, {y})");
        }
    }
    // The function is genuinely two-valued on the grid, so additivity is not vacuous.
    let values: BTreeSet<i64> = grid().into_iter().map(|(x, y)| binary_ray(x, y)).collect();
    assert_eq!(values, BTreeSet::from([0, 1]));
}

/// The quadratic readout (a x^2 + 2 b x y + c y^2) / (x^2 + y^2).
fn quadratic(a: &Q, b: &Q, c: &Q, x: i64, y: i64) -> Q {
    (a * q(x * x) + q(2) * b * q(x * y) + c * q(y * y)) / q(x * x + y * y)
}

#[test]
fn rational_plane_binary_frame_function_has_no_quadratic_representation() {
    // Four rays force the form: (1,0) gives a = 1, (0,1) gives c = 0, (1,1) gives b = 1/2.
    let (a, c) = (q(1), q(0));
    let b = Q::new(1.into(), 2.into());
    for (x, y) in [(1, 0), (0, 1), (1, 1), (1, -1)] {
        assert_eq!(quadratic(&a, &b, &c, x, y), q(binary_ray(x, y)), "forced ray ({x}, {y})");
    }
    // The forced form then misses the ray (1, 2): 3/5 instead of 1.
    assert_eq!(quadratic(&a, &b, &c, 1, 2), Q::new(3.into(), 5.into()));
    assert_eq!(binary_ray(1, 2), 1);
    // And no form fits every grid ray: the forced one is the only candidate.
    let misses = grid().into_iter().filter(|&(x, y)| quadratic(&a, &b, &c, x, y) != q(binary_ray(x, y))).count();
    assert!(misses > 0);
    // Uniqueness of the candidate: a one-step change of any coefficient breaks a forcing ray.
    let step = Q::new(1.into(), 7.into());
    assert_ne!(quadratic(&(&a + &step), &b, &c, 1, 0), Q::one());
    assert_ne!(quadratic(&a, &b, &(&c + &step), 0, 1), Q::zero());
    assert_ne!(quadratic(&a, &(&b + &step), &c, 1, 1), Q::one());
}

/// Classes of the same-report relation on a finite carrier with report map `report`.
fn classes(report: &[i64]) -> Vec<BTreeSet<usize>> {
    let mut out: Vec<BTreeSet<usize>> = Vec::new();
    for i in 0..report.len() {
        match out.iter_mut().find(|cls| cls.iter().next().is_some_and(|&j| report[j] == report[i])) {
            Some(cls) => {
                cls.insert(i);
            }
            None => out.push(BTreeSet::from([i])),
        }
    }
    out
}

#[test]
fn report_quotient_classes_are_the_distinct_reports() {
    for report in [vec![0, 0, 1, 2], vec![-1, 2, -1], vec![5], vec![3, 3, 3], vec![1, 2, 3, 4]] {
        let same = |i: usize, j: usize| report[i] == report[j];
        let n = report.len();
        for i in 0..n {
            assert!(same(i, i));
            for j in 0..n {
                assert_eq!(same(i, j), same(j, i));
                for k in 0..n {
                    assert!(!(same(i, j) && same(j, k)) || same(i, k));
                }
            }
        }
        let cls = classes(&report);
        let distinct: BTreeSet<i64> = report.iter().copied().collect();
        assert_eq!(cls.len(), distinct.len(), "one class per distinct report in {report:?}");
        assert_eq!(cls.iter().map(BTreeSet::len).sum::<usize>(), n, "classes partition the carrier");
        for c in &cls {
            let reports: BTreeSet<i64> = c.iter().map(|&i| report[i]).collect();
            assert_eq!(reports.len(), 1, "a class carries one report");
        }
    }
}
