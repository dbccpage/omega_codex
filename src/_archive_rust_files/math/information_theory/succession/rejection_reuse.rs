//! TFQ-0696 (WDP-STANDALONE-REJECTION-REUSE) and TFQ-0574 (PGW-WDP-OUT-4-REJECTION-RULE-REUSE).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/WitnessedDifference/RejectionReuse.lean`: `g10_f01`, `g21_f12`, `f12_g21`,
//!   `decode_encode2`, `f01_g10_image`, `encode_decode_image`, `decoder_carrier1`,
//!   `decoder_carrier2`, `validity1`, `validity2`, `backward_forward`, `forward_backward`,
//!   `soundness_iff`, `coverage_iff`, `finite_soundness`, `finite_coverage`, `safe_union`,
//!   `guard_coverage_iff`, `rule_pullback0`, `rule_pullback2`, `bare_formula`,
//!   `guarded_formula`, `operating_threshold`, `setup_threshold`, `maximal_guard_formula`,
//!   `successful_trace_within_budget`, `nonreset_step`, `fuel_reset_excess`,
//!   `fixed_rule_blocks_task2`, `installation_unnecessary_witness`.
//! * `fm/lean/WitnessedDifference/WdpBatch3.lean`, the reuse block only: `reuse_g10_f01`,
//!   `reuse_g21_f12`, `reuse_decode_encode2`, `reuse_encode_decode_image`,
//!   `reuse_soundness_iff`, `reuse_coverage_iff`, `reuse_scan_thresholds_and_task2_trap`
//!   (the same definitions under `reuse*` names). The other theorems of `WdpBatch3.lean`
//!   belong to other nodes and are not mirrored here.
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! The Lean identities over all of `Int × Int` are checked here on the box `[-6, 6]²`; the
//! carrier statements are checked on the whole 9-point carrier `c0`. Costs in the scan
//! formulas are the declared integers of the Lean; no reading is attached. A mirror, not a
//! proof.

/// `Point := Int × Int`.
pub type Point = (i64, i64);

/// `c0`: the 3 × 3 carrier.
pub fn c0(p: Point) -> bool {
    (-1..=1).contains(&p.0) && (-1..=1).contains(&p.1)
}

/// `f01`.
pub fn f01(p: Point) -> Point {
    (p.0 + p.1, p.0 - p.1)
}

/// `g10Int`, with Lean's integer division.
pub fn g10_int(p: Point) -> Point {
    ((p.0 + p.1).div_euclid(2), (p.0 - p.1).div_euclid(2))
}

/// `f12`.
pub fn f12(p: Point) -> Point {
    (p.0, p.1 + p.0)
}

/// `g21`.
pub fn g21(p: Point) -> Point {
    (p.0, p.1 - p.0)
}

/// `encode2 = f12 ∘ f01`.
pub fn encode2(p: Point) -> Point {
    f12(f01(p))
}

/// `decode2 = g10Int ∘ g21`.
pub fn decode2(p: Point) -> Point {
    g10_int(g21(p))
}

/// The nine points of `c0`.
pub fn carrier0() -> Vec<Point> {
    (-1..=1).flat_map(|a| (-1..=1).map(move |b| (a, b))).collect()
}

/// `c1 q`: `q` is an `f01` image of a carrier point.
pub fn c1(q: Point) -> bool {
    carrier0().into_iter().any(|p| f01(p) == q)
}

/// `c2 q`: `q` is an `encode2` image of a carrier point.
pub fn c2(q: Point) -> bool {
    carrier0().into_iter().any(|p| encode2(p) == q)
}

/// `good0 d p`.
pub fn good0(d: i64, p: Point) -> bool {
    p.0 + p.1 == d
}

/// `good1 d p`.
pub fn good1(d: i64, p: Point) -> bool {
    p.0 == d
}

/// `bare2 v`.
pub fn bare2(v: i64) -> i64 {
    (9 - v) * 6 + 8
}

/// `guarded2 v s`.
pub fn guarded2(v: i64, s: i64) -> i64 {
    (9 - v - s) * 7 + s * 3 + 9
}

#[cfg(test)]
mod tests {
    use super::*;

    fn boxed() -> Vec<Point> {
        (-6..=6).flat_map(|a| (-6..=6).map(move |b| (a, b))).collect()
    }

    #[test]
    fn retraction_chain() {
        for p in boxed() {
            assert_eq!(g10_int(f01(p)), p);
            assert_eq!(g21(f12(p)), p);
            assert_eq!(f12(g21(p)), p);
            assert_eq!(decode2(encode2(p)), p);
            for d in -6..=6 {
                // rule_pullback0, rule_pullback2
                assert_eq!(f01(p).0 != d, p.0 + p.1 != d);
                assert_eq!(g21(p).0 != d, p.0 != d);
            }
        }
        // f01 ∘ g10Int is not the identity off the image: a non-retraction counterexample.
        assert_eq!(f01(g10_int((1, 0))), (0, 0));
        assert!(!c1((1, 0)));
    }

    #[test]
    fn image_carriers_and_validity() {
        let (mut n1, mut n2) = (0, 0);
        for q in boxed() {
            if c1(q) {
                n1 += 1;
                assert_eq!(f01(g10_int(q)), q);
                assert!(c0(g10_int(q)));
                for d in -6..=6 {
                    assert_eq!(good1(d, q), good0(d, g10_int(q)));
                }
            }
            if c2(q) {
                n2 += 1;
                assert_eq!(encode2(decode2(q)), q);
                assert!(c0(decode2(q)));
                for d in -6..=6 {
                    assert_eq!(good1(d, q), good0(d, decode2(q)));
                }
            }
        }
        // backward_forward / forward_backward: Original and Level2 are in bijection.
        assert_eq!((n1, n2), (9, 9));
    }

    #[test]
    fn finite_soundness_and_coverage_over_every_rule_set() {
        // E ranges over all 2^9 subsets of Level2; d over the attainable sums.
        let level2: Vec<Point> = carrier0().into_iter().map(encode2).collect();
        for d in -2..=2 {
            for e in 0u32..512 {
                let in_e = |i: usize| e >> i & 1 == 1;
                // finite_soundness
                let lhs = (0..9).all(|i| !in_e(i) || good0(d, decode2(level2[i])));
                let rhs = (0..9).all(|i| !in_e(i) || good1(d, level2[i]));
                assert_eq!(lhs, rhs);
                // finite_coverage
                let cover_x = carrier0()
                    .into_iter()
                    .all(|p| !good0(d, p) || (0..9).any(|i| in_e(i) && decode2(level2[i]) == p));
                let cover_y = (0..9).all(|i| !good1(d, level2[i]) || in_e(i));
                assert_eq!(cover_x, cover_y);
            }
        }
    }

    #[test]
    fn safe_union_and_guard_coverage_on_a_four_point_carrier() {
        for g in 0u32..16 {
            for r in 0u32..16 {
                // guard_coverage_iff is a propositional identity; check the bit form.
                let lhs = (0..4).all(|x| g >> x & 1 == 0 || (g >> x & 1 == 1 && r >> x & 1 == 0));
                assert_eq!(lhs, g & r == 0);
                for s in 0u32..16 {
                    if g & r == 0 && g & s == 0 {
                        assert_eq!(g & (r | s), 0);
                    }
                }
            }
        }
    }

    #[test]
    fn scan_formulas_thresholds_and_fixtures() {
        for v in -12..=12 {
            assert_eq!(bare2(v), 62 - 6 * v);
            assert_eq!(guarded2(v, 9 - v), 36 - 3 * v);
            for s in -12..=12 {
                assert_eq!(guarded2(v, s), 72 - 7 * v - 4 * s);
                assert_eq!(guarded2(v, s) <= bare2(v), 10 - v <= 4 * s);
                assert_eq!(guarded2(v, s) + 6 <= bare2(v), 16 - v <= 4 * s);
            }
        }
        // successful_trace_within_budget
        let trace = (2 + 4 + 2) + (2 + 2 + 2) + 2 + (2 + 1 + 4 + 2) + (2 + 1 + 4 + 2);
        assert_eq!(trace, 34);
        assert!(trace <= 36);
        // fuel_reset_excess
        assert_eq!((18 - 5, 5 + 18), (13, 23));
        // fixed_rule_blocks_task2
        assert!(c2((2, 2)) && good1(2, (2, 2)));
        assert_eq!(decode2((2, 2)), (1, 1));
        // installation_unnecessary_witness
        assert!(c0((1, 1)) && good0(2, (1, 1)));
        assert_eq!(1 + 2 + 1, 4);
    }
}
