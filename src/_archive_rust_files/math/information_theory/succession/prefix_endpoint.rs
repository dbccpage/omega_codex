//! DER-208 (WDP-PREFIX-ENDPOINT-ADMISSIBILITY).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/Math/WitnessedDifference/PrefixEndpointAdmissibility.lean` (`endpoint_mem`,
//! `prefix_implies_endpoint`, `endpoint_not_implies_prefix`,
//! `prefixBounded_iff_every_prefix_endpoint`, `prefix_breach_persists`,
//! `endpoint_breach_not_persistent`, `steps_endpoint_bound`, `steps_not_endpoint`,
//! `ramp_steps_endpoint`, `steps_endpoint_bound_attained`, `endpoint_splice`,
//! `splice_endpoint_add`, `splice_breach`, `unsigned_report_collision`,
//! `unsigned_report_not_fiber_constant`, `sum_signedSteps`,
//! `signed_report_fiber_constant`, `signed_report_negative_budget`,
//! `prefix_implies_checkpoint`, `checkpoint_cover_implies_prefix`,
//! `coarsened_stage_masks_breach`, `regrouping_prefix_scope`, `triExact_iff`,
//! `chainExact_all`, `chord_drop_masks`, `chord_drop_exactness_collision`,
//! `chord_drop_no_left_inverse`).
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only reconstruction
//! of LGGR@0b026fa `lean4/LggrVIII.lean` and `lean4/LggrVII.lean`; a Rust crate of that
//! lineage exists at anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_local_green_global_red_lggr` and was not read.
//!
//! Layer: formal distinction with structural obstruction (two admissibility notions and
//! reports that cannot decide one of them). No physical or institutional reading. The bound
//! `|endpoint - start| ≤ steps · B` states: task = bound the endpoint displacement of a
//! history; comparison class = histories whose every step is within `B`; cost measure =
//! number of steps; it is attained by the unit ramp. Universal statements are checked on all
//! histories over `{-2..2}` of length at most 5. A mirror, not a proof.

/// `endpoint H`: the last state, `0` for the empty history.
pub fn endpoint(h: &[i64]) -> i64 {
    h.last().copied().unwrap_or(0)
}

/// `EndpointBounded B H`.
pub fn endpoint_bounded(b: i64, h: &[i64]) -> bool {
    h.first().is_none_or(|&x0| (endpoint(h) - x0).abs() <= b)
}

/// `PrefixBounded B H`.
pub fn prefix_bounded(b: i64, h: &[i64]) -> bool {
    h.first().is_none_or(|&x0| h.iter().all(|&x| (x - x0).abs() <= b))
}

/// `StepsBounded B H`.
pub fn steps_bounded(b: i64, h: &[i64]) -> bool {
    h.windows(2).all(|w| (w[1] - w[0]).abs() <= b)
}

/// `CheckpointBounded B H idx`; an index past the end reads the start state, as `stateAt`.
pub fn checkpoint_bounded(b: i64, h: &[i64], idx: &[usize]) -> bool {
    h.first().is_none_or(|&x0| idx.iter().all(|&i| (h.get(i).copied().unwrap_or(x0) - x0).abs() <= b))
}

/// `unsignedReport`.
pub fn unsigned_report(h: &[i64]) -> Vec<i64> {
    h.windows(2).map(|w| (w[1] - w[0]).abs()).collect()
}

/// `signedReport`.
pub fn signed_report(h: &[i64]) -> Vec<i64> {
    h.windows(2).map(|w| w[1] - w[0]).collect()
}

/// `a :: rampTail (a + 1) n`: the unit ramp of `n` steps from `a`.
pub fn ramp(a: i64, n: usize) -> Vec<i64> {
    (0..=n as i64).map(|k| a + k).collect()
}

/// `TriExact h`, by its Lean characterisation `h.1 + h.2.1 = h.2.2` (`triExact_iff`).
pub fn tri_exact(h: (i64, i64, i64)) -> bool {
    h.0 + h.1 == h.2
}

/// `chordDrop`.
pub fn chord_drop(h: (i64, i64, i64)) -> (i64, i64) {
    (h.0, h.1)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn histories(max_len: usize) -> Vec<Vec<i64>> {
        let mut out = vec![vec![]];
        let mut frontier: Vec<Vec<i64>> = vec![vec![]];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for h in &frontier {
                for v in -2..=2 {
                    let mut g = h.clone();
                    g.push(v);
                    next.push(g);
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }

    #[test]
    fn decided_fixtures() {
        // endpoint_not_implies_prefix
        assert!(endpoint_bounded(1, &[0, 1, 2, 1]) && !prefix_bounded(1, &[0, 1, 2, 1]));
        // endpoint_breach_not_persistent
        assert!(!endpoint_bounded(1, &[0, 2]) && endpoint_bounded(1, &[0, 2, 1]));
        // steps_not_endpoint
        assert!(steps_bounded(1, &[0, 1, 2]) && !endpoint_bounded(1, &[0, 1, 2]));
        assert_eq!((endpoint(&[0, 1, 2]) - 0).abs(), 2);
        // splice_breach
        assert!(endpoint_bounded(3, &[0, 2]) && endpoint_bounded(3, &[2, 4]) && !endpoint_bounded(3, &[0, 2, 4]));
        // unsigned_report_collision
        assert_eq!(unsigned_report(&[0, 1, 0]), vec![1, 1]);
        assert_eq!(unsigned_report(&[0, 1, 2]), vec![1, 1]);
        assert!(endpoint_bounded(1, &[0, 1, 0]) && !endpoint_bounded(1, &[0, 1, 2]));
        // signed_report_negative_budget
        assert_eq!(signed_report(&[]), signed_report(&[0]));
        assert!(endpoint_bounded(-1, &[]) && !endpoint_bounded(-1, &[0]));
        // coarsened_stage_masks_breach
        assert!(checkpoint_bounded(2, &[0, 1, 3, 1], &[1, 3]) && !prefix_bounded(2, &[0, 1, 3, 1]));
        // regrouping_prefix_scope
        assert!(checkpoint_bounded(2, &[0, 2, 4, 2], &[1, 3]));
        assert!(!checkpoint_bounded(2, &[0, 2, 4, 2], &[1, 2, 3]));
        assert!(endpoint_bounded(2, &[0, 2, 4, 2]));
        // chord_drop_masks
        assert!(!tri_exact((1, 1, 1)) && tri_exact((1, 1, 2)));
        assert_eq!(chord_drop((1, 1, 1)), chord_drop((1, 1, 2)));
    }

    #[test]
    fn prefix_and_endpoint_laws_on_all_short_histories() {
        let hs = histories(5);
        for h in &hs {
            for b in -1..=4 {
                let p = prefix_bounded(b, h);
                // prefix_implies_endpoint
                assert!(!p || endpoint_bounded(b, h));
                // prefixBounded_iff_every_prefix_endpoint
                if !h.is_empty() {
                    assert_eq!(p, (1..=h.len()).all(|k| endpoint_bounded(b, &h[..k])));
                    assert!(h.contains(&endpoint(h)));
                }
                // prefix_implies_checkpoint, checkpoint_cover_implies_prefix
                let all: Vec<usize> = (0..h.len()).collect();
                assert_eq!(p, checkpoint_bounded(b, h, &all));
                assert!(!p || checkpoint_bounded(b, h, &[0, 2, 7]));
                // steps_endpoint_bound
                if steps_bounded(b, h) && !h.is_empty() {
                    assert!((endpoint(h) - h[0]).abs() <= (h.len() as i64 - 1) * b);
                }
            }
            // sum_signedSteps
            if let Some(&x0) = h.first() {
                assert_eq!(signed_report(h).iter().sum::<i64>(), endpoint(h) - x0);
            }
        }
        // prefix_breach_persists and splice laws, on histories of length <= 3
        let short = histories(3);
        for h in &short {
            for g in &short {
                let cat: Vec<i64> = h.iter().chain(g).copied().collect();
                for b in 0..=3 {
                    assert!(prefix_bounded(b, h) || !prefix_bounded(b, &cat));
                }
                if let Some(&x0) = h.first() {
                    // endpoint_splice
                    let tail: Vec<i64> = std::iter::once(endpoint(h)).chain(g.iter().copied()).collect();
                    assert_eq!(endpoint(&cat), endpoint(&tail));
                    // splice_endpoint_add
                    for b1 in 0..=3 {
                        for b2 in 0..=3 {
                            if endpoint_bounded(b1, h) && endpoint_bounded(b2, &tail) {
                                assert!((endpoint(&cat) - x0).abs() <= b1 + b2);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn signed_report_decides_the_endpoint_query_and_unsigned_does_not() {
        let hs = histories(4);
        let mut unsigned_collision = false;
        for h in &hs {
            for g in &hs {
                if signed_report(h) == signed_report(g) {
                    // signed_report_fiber_constant, for budgets B >= 0
                    for b in 0..=4 {
                        assert_eq!(endpoint_bounded(b, h), endpoint_bounded(b, g));
                    }
                }
                if unsigned_report(h) == unsigned_report(g) && endpoint_bounded(1, h) != endpoint_bounded(1, g) {
                    unsigned_collision = true;
                }
            }
        }
        assert!(unsigned_collision);
    }

    #[test]
    fn ramp_attains_the_step_bound() {
        for n in 0..40usize {
            for a in [-3i64, 0, 5] {
                let r = ramp(a, n);
                assert!(steps_bounded(1, &r));
                assert_eq!(endpoint(&r), a + n as i64);
                assert_eq!(r.len() - 1, n);
                assert_eq!((endpoint(&r) - r[0]).abs(), n as i64);
            }
        }
    }

    #[test]
    fn chord_drop_has_no_left_inverse_on_a_box() {
        // Every chain (e1, e2) is exact with x0 = 0 (chainExact_all); the dropped chord is
        // not recoverable: two triangles over the same chain differ in exactness.
        for e1 in -3..=3i64 {
            for e2 in -3..=3i64 {
                let exact = (e1, e2, e1 + e2);
                let inexact = (e1, e2, e1 + e2 + 1);
                assert!(tri_exact(exact) && !tri_exact(inexact));
                assert_eq!(chord_drop(exact), chord_drop(inexact));
            }
        }
    }
}
