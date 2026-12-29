//! DER-157, DER-160. Detector admission lemmas (panel screening, two-signal tables, the
//! cleared-denominator Hill threshold and its sensor-count minimum) and the
//! record-relative determination operator.
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.DetectorAdmissionLemmas` (DER-157): `admits`, `fires`,
//!   `soundOn`, `keepsHarmless`, `sound_all_iff`, `both_all_iff`, `falsePositives`,
//!   `zero_false_positives_iff_admitted`, `self_panel_sound`, `name_screen_admits`,
//!   `name_screen_fires_once`, `name_screen_not_sound`, `gateBaseline`, `gateCurrent`,
//!   `tables_differ_iff`, `tables_differ_example`, `derived`, `sameSeverity`,
//!   `lemma_a_two_outcomes_current`, `lemma_a_two_outcomes_baseline`, `hillFires`,
//!   `hill_iff_difference`, `hill_half_iff`, `hill_zero_threshold`,
//!   `hill_one_threshold_never`, `hill_monotone`, `hill_one_sensor_suffices`, `posCount`,
//!   `sum_bounded_count`, `hill_half_bounded_count`, `hill_half_count_minimum`,
//!   `hill_half_count_attained`, `hill_iff_needs_p_le_q`,
//!   `hill_half_needs_positive_exponent`, `bounded_count_needs_cap`,
//!   `bounded_count_one_fewer_fails`, `bounded_count_two_reach`,
//!   `zero_padding_separates_counts`, `hill_one_needs_positive_K`.
//! * `WitnessedDifference.RecordDetermination` (DER-160): `Determined`,
//!   `determined_factive`, `determined_positive_introspection`, `own_record_determined`,
//!   `determined_refinement`, `gate_sound_determined`, `gate_sound_greatest`,
//!   `determined_negative_introspection`, `determined_and`, `determined_mono`,
//!   `truth_without_determination`, `finer_determines_more`,
//!   `unsound_gate_not_determined`.
//!
//! Legacy source: new, no legacy Rust source ported. DER-157 reconstructs PFP at
//! 8050c66900899771766f33e8f5fdd200b7dd9120 (PFP is not among the legacy Rust references
//! of this slice); DER-160 reconstructs CW@15df75f8c153e30a7f5902447fef7e310ed10b2d.
//!
//! Minimum, DER-157 (task, comparison class, cost measure). Task: make the Hill detector
//! fire at threshold 1/2 (`K <= sum of signals`, exponent `n >= 1`). Comparison class:
//! lists of natural-number sensor signals each capped at `u`. Cost measure: the number
//! of sensors with a positive signal. Minimum `ceil(K / u)`, attained by that many
//! sensors at the cap. For other thresholds only the sum bound is stated.
//!
//! A mechanised mirror on finite carriers and bounded ranges, not a proof.

/// Lean `hillFires p q K n S`: `p (K^n + S^n) <= q S^n`, the threshold `p/q` with the
/// denominator cleared.
pub fn hill_fires(p: u64, q: u64, k: u64, n: u32, s: u64) -> bool {
    p * (k.pow(n) + s.pow(n)) <= q * s.pow(n)
}

/// Lean `posCount xs`.
pub fn pos_count(xs: &[u64]) -> usize {
    xs.iter().filter(|x| **x > 0).count()
}

/// The least positive-sensor count that fires at threshold 1/2 with cap `u`:
/// `ceil(K / u)` (Lean `hill_half_count_minimum`, `hill_half_count_attained`).
pub fn min_sensors(k: u64, u: u64) -> u64 {
    (k + u - 1) / u
}

/// Lean `Severity` as `0..4` (low, medium, high, critical) and `isSevere`.
pub fn is_severe(s: u8) -> bool {
    s >= 2
}

/// Lean `Decision`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    Tolerated,
    DiagnosticOnly,
    DefensiveLockdown,
    Quarantined,
}

/// Lean `bothOutcome`.
pub fn both_outcome(s: u8) -> Decision {
    if is_severe(s) { Decision::Quarantined } else { Decision::DefensiveLockdown }
}

/// Lean `gateBaseline` (`baseline = true`) and `gateCurrent` (`baseline = false`).
pub fn gate(baseline: bool, signal1: bool, signal2: Option<u8>) -> Decision {
    match (signal1, signal2) {
        (false, None) => Decision::Tolerated,
        (true, None) => Decision::DiagnosticOnly,
        (false, Some(s)) => {
            if baseline && is_severe(s) { Decision::DefensiveLockdown } else { Decision::DiagnosticOnly }
        }
        (true, Some(s)) => both_outcome(s),
    }
}

/// Lean `derived tbl g m` with `g = sameSeverity sigma`.
pub fn derived_same_severity(baseline: bool, sigma: u8, m: u64) -> Decision {
    gate(baseline, m > 0, if m > 0 { Some(sigma) } else { None })
}

/// Lean `Determined r p x` on the states `0..n`: `p` holds at every state with the
/// record of `x`.
pub fn determined(n: usize, r: &dyn Fn(usize) -> usize, p: &dyn Fn(usize) -> bool, x: usize) -> bool {
    (0..n).all(|y| r(y) != r(x) || p(y))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn screening_lemmas() {
        // sound_all_iff and both_all_iff on a 3-point carrier: soundness on every panel
        // (all 8 sub-lists) iff E implies P; with harmlessness iff E = P.
        // zero_false_positives_iff_admitted, self_panel_sound.
        for pc in 0..8usize {
            for ec in 0..8usize {
                let p = |x: usize| (pc >> x) & 1 == 1;
                let e = |x: usize| (ec >> x) & 1 == 1;
                let panels: Vec<Vec<usize>> = (0..8usize).map(|m| (0..3).filter(|i| (m >> i) & 1 == 1).collect()).collect();
                let admits = |d: &dyn Fn(usize) -> bool, s: &[usize]| s.iter().all(|&x| !d(x));
                let fires = |d: &dyn Fn(usize) -> bool, s: &[usize]| s.iter().any(|&x| d(x));
                let sound_all = panels.iter().all(|s| !admits(&p, s) || !fires(&e, s));
                let keeps_all = panels.iter().all(|s| fires(&e, s) || admits(&p, s));
                assert_eq!(sound_all, (0..3).all(|x| !e(x) || p(x)));
                assert_eq!(sound_all && keeps_all, pc == ec);
                for s in &panels {
                    let false_pos = s.iter().filter(|&&x| p(x)).count();
                    assert_eq!(false_pos == 0, admits(&p, s));
                    assert!(!admits(&p, s) || !fires(&p, s));
                }
            }
        }
        // name_screen_*: a screen that never rejects admits the bare claim, which the
        // executed check then flags once.
        let screen_by_name = |_: usize| false;
        let executed_no_witness = |x: usize| x == 0;
        assert!(!screen_by_name(0) && executed_no_witness(0));
        assert_eq!([0usize].iter().filter(|&&x| executed_no_witness(x)).count(), 1);
    }

    #[test]
    fn two_signal_tables() {
        // tables_differ_iff, tables_differ_example, lemma_a_two_outcomes_current/baseline.
        for a in [false, true] {
            for o in std::iter::once(None).chain((0..4u8).map(Some)) {
                let differ = gate(true, a, o) != gate(false, a, o);
                assert_eq!(differ, !a && o.is_some_and(is_severe));
            }
        }
        assert_eq!(gate(true, false, Some(3)), Decision::DefensiveLockdown);
        assert_eq!(gate(false, false, Some(3)), Decision::DiagnosticOnly);
        for sigma in 0..4u8 {
            for baseline in [false, true] {
                for m in 0..6u64 {
                    let d = derived_same_severity(baseline, sigma, m);
                    assert!(d == Decision::Tolerated || d == both_outcome(sigma));
                }
                assert_eq!(derived_same_severity(baseline, sigma, 0), Decision::Tolerated);
                assert_eq!(derived_same_severity(baseline, sigma, 1), both_outcome(sigma));
            }
            assert!(both_outcome(sigma) != Decision::Tolerated && both_outcome(sigma) != Decision::DiagnosticOnly);
        }
    }

    #[test]
    fn hill_threshold() {
        // hill_iff_difference (p <= q), hill_half_iff (n >= 1), hill_zero_threshold,
        // hill_one_threshold_never (q > 0, K > 0), hill_monotone, on K, S <= 6, n <= 3.
        for k in 0..=6u64 {
            for s in 0..=6u64 {
                for n in 0..=3u32 {
                    for q in 0..=3u64 {
                        assert!(hill_fires(0, q, k, n, s));
                        if q > 0 && k > 0 {
                            assert!(!hill_fires(q, q, k, n, s));
                        }
                        for p in 0..=q {
                            assert_eq!(hill_fires(p, q, k, n, s), p * k.pow(n) <= (q - p) * s.pow(n));
                            if hill_fires(p, q, k, n, s) {
                                assert!(hill_fires(p, q, k, n, s + 1));
                            }
                        }
                    }
                    if n >= 1 {
                        assert_eq!(hill_fires(1, 2, k, n, s), k <= s);
                    }
                }
            }
        }
        // hill_iff_needs_p_le_q, hill_half_needs_positive_exponent, hill_one_needs_positive_K.
        assert!(!hill_fires(2, 1, 0, 1, 1));
        assert!(hill_fires(1, 2, 1, 0, 0));
        assert!(hill_fires(1, 1, 0, 1, 0));
    }

    #[test]
    fn sensor_count_minimum() {
        // hill_half_count_minimum and hill_half_count_attained: over every list of 3
        // signals capped at u (u <= 3) and every K <= 9, firing at threshold 1/2 needs at
        // least ceil(K/u) positive sensors, and that many sensors at the cap fire.
        for u in 1..=3u64 {
            for k in 0..=9u64 {
                let need = min_sensors(k, u);
                let w = u + 1;
                for code in 0..w.pow(3) {
                    let xs = [code % w, code / w % w, code / (w * w)];
                    let sum: u64 = xs.iter().sum();
                    if hill_fires(1, 2, k, 1, sum) {
                        assert!(k <= pos_count(&xs) as u64 * u);
                        assert!(need <= pos_count(&xs) as u64);
                    }
                }
                let at_cap = vec![u; need as usize];
                assert!(hill_fires(1, 2, k, 1, at_cap.iter().sum()));
                assert_eq!(pos_count(&at_cap) as u64, need);
            }
        }
    }

    #[test]
    fn sensor_count_fixtures() {
        // bounded_count_needs_cap, bounded_count_one_fewer_fails, bounded_count_two_reach,
        // zero_padding_separates_counts, hill_one_sensor_suffices.
        assert!(5 <= 10 && !(5 <= pos_count(&[10]) * 3));
        assert!((0..=3u64).all(|x| !hill_fires(1, 2, 5, 1, x)));
        assert!(hill_fires(1, 2, 5, 1, 3 + 2));
        assert_eq!(pos_count(&[3, 2]) * 3, 6);
        assert_eq!(([3u64, 2, 0, 0].len(), pos_count(&[3, 2, 0, 0])), (4, 2));
        assert!(hill_fires(1, 2, 5, 1, [3u64, 2, 0, 0].iter().sum()));
        assert!(hill_fires(1, 2, 4, 2, [1u64, 4, 0].iter().sum()));
        assert_eq!((min_sensors(5, 3), min_sensors(6, 3), min_sensors(0, 3)), (2, 2, 0));
    }

    #[test]
    fn determination_operator() {
        // DER-160 on 4 states with every record r : 4 -> 2, s : 4 -> 4 and every
        // predicate: factivity, positive and negative introspection, own record,
        // refinement, conjunction, monotonicity, and the gate statements.
        let n = 4usize;
        for rc in 0..16usize {
            let r = |x: usize| (rc >> x) & 1;
            for pc in 0..16usize {
                let p = |x: usize| (pc >> x) & 1 == 1;
                let det = |x: usize| determined(n, &r, &p, x);
                for x in 0..n {
                    assert!(!det(x) || p(x));
                    assert!(!det(x) || determined(n, &r, &det, x));
                    assert!(det(x) || determined(n, &r, &|y| !det(y), x));
                    assert!(determined(n, &r, &|y| r(y) == r(x), x));
                    // refinement: the identity record is finer than r
                    assert!(!det(x) || determined(n, &|y| y, &p, x));
                    for qc in [0b0101usize, 0b0011, 0b1110] {
                        let q = |y: usize| (qc >> y) & 1 == 1;
                        let both = determined(n, &r, &|y| p(y) && q(y), x);
                        assert_eq!(both, det(x) && determined(n, &r, &q, x));
                        if (0..n).all(|y| !p(y) || q(y)) {
                            assert!(!det(x) || determined(n, &r, &q, x));
                        }
                    }
                }
                // gate_sound_determined / gate_sound_greatest: every sound gate on records
                // lies below "p holds along the whole record".
                for gc in 0..4usize {
                    let gate = |o: usize| (gc >> o) & 1 == 1;
                    if (0..n).all(|x| !gate(r(x)) || p(x)) {
                        assert!((0..n).all(|x| !gate(r(x)) || det(x)));
                    }
                }
            }
        }
    }

    #[test]
    fn determination_fixtures() {
        // truth_without_determination, finer_determines_more, unsound_gate_not_determined
        // (states false = 0, true = 1; constant record against the identity record).
        let is_true = |b: usize| b == 1;
        let const_rec = |_: usize| 0usize;
        assert!(is_true(1) && !determined(2, &const_rec, &is_true, 1));
        assert!(determined(2, &|b| b, &is_true, 1));
        assert!(!determined(2, &const_rec, &is_true, 0));
    }
}
