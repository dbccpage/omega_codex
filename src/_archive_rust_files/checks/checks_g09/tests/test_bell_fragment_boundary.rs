use std::collections::BTreeSet;

// Enumerate the masses of complementary three-bit assignment pairs.
// Averaging any joint with its global bit flip preserves all pair reports
// and enforces uniform singles. Pair masses have total 4*d.
fn direct_reports(d: i32) -> BTreeSet<[i32; 3]> {
    let assignments = [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1]];
    let mut reports = BTreeSet::new();
    for a in 0..=4 * d {
        for b in 0..=4 * d - a {
            for c in 0..=4 * d - a - b {
                let masses = [a, b, c, 4 * d - a - b - c];
                let mut disagreements = [0; 3];
                for ([x, y, z], mass) in assignments.into_iter().zip(masses) {
                    for (i, bit) in [x ^ y, y ^ z, x ^ z].into_iter().enumerate() {
                        disagreements[i] += mass * bit;
                    }
                }
                reports.insert(disagreements);
            }
        }
    }
    reports
}

fn check_constructed_joint(d: i32, p: i32, t: i32, direction: i32) {
    let mut total = 0;
    let mut singles = [0; 3];
    let mut moments = [0; 3];
    let mut cells = [[0; 4]; 3];
    for a in [-1, 1] {
        for b0 in [-1, 1] {
            for b1 in [-1, 1] {
                let weight = d + p * a * (b0 + direction * b1) + t * b0 * b1;
                assert!(weight >= 0);
                total += weight;
                for (i, sign) in [a, b0, b1].into_iter().enumerate() {
                    singles[i] += weight * sign;
                }
                for (i, [x, y]) in [[a, b0], [b0, b1], [a, b1]].into_iter().enumerate() {
                    moments[i] += weight * x * y;
                    cells[i][((x + 1) + (y + 1) / 2) as usize] += weight;
                }
            }
        }
    }
    assert_eq!(total, 8 * d);
    assert_eq!(singles, [0; 3]);
    assert_eq!(moments, [8 * p, 8 * t, 8 * direction * p]);
    for (observed, correlation) in cells.into_iter().zip([p, t, direction * p]) {
        assert_eq!(
            observed,
            [
                2 * (d + correlation),
                2 * (d - correlation),
                2 * (d - correlation),
                2 * (d + correlation)
            ]
        );
    }
}

#[test]
fn all_502_fragment_comparisons_match_direct_assignments() {
    let mut comparisons = 0;
    let mut overlap_cases = 0;
    for d in 1..=6 {
        let direct = direct_reports(d);
        for p in 0..=d {
            let mut shared_boundary = false;
            for t in -d..=d {
                let first = direct.contains(&[2 * (d - p), 2 * (d - t), 2 * (d - p)]);
                let second = direct.contains(&[2 * (d - p), 2 * (d - t), 2 * (d + p)]);
                assert_eq!(first, 2 * p - d <= t && t <= d, "first {d} {p} {t}");
                assert_eq!(second, -d <= t && t <= d - 2 * p, "second {d} {p} {t}");
                comparisons += 2;
                shared_boundary |= first && second;
                if first {
                    check_constructed_joint(d, p, t, 1);
                }
                if second {
                    check_constructed_joint(d, p, t, -1);
                }
            }
            assert_eq!(shared_boundary, 2 * p <= d);
            overlap_cases += 1;
        }
    }
    assert_eq!((comparisons, overlap_cases), (502, 27));
}

#[test]
fn separate_feasibility_and_full_support_lose_compatibility() {
    let direct = direct_reports(5);
    // At c=3/5 the first boundary contains r=1 and the second contains r=-1.
    assert!(direct.contains(&[4, 0, 4]));
    assert!(direct.contains(&[4, 20, 16]));
    assert!((-5..=5).all(
        |t| !(direct.contains(&[4, 2 * (5 - t), 4]) && direct.contains(&[4, 2 * (5 - t), 16]))
    ));
    // The four supplied pair tables all have strictly positive cells.
    assert!([5 + 3, 5 - 3].into_iter().all(|numerator| numerator > 0));
    // Keeping only separate success bits also identifies this compatible pair.
    assert!(direct.contains(&[8, 10, 8]));
    assert!(direct.contains(&[8, 10, 12]));
}
