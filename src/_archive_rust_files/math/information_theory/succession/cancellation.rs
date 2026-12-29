//! DER-129 (L57-CANCELLATION-CERTIFICATE-DOMINATION) and DER-156
//! (PFP-SIGN-REVERSING-INVOLUTION-CANCELLATION-SURVIVORS).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/Math/WitnessedDifference/CancellationCertificate.lean`: `cnt_append`,
//!   `cnt_pairBlock_balanced`, `cnt_del`, `findNeg_some`, `findNeg_none`,
//!   `certificate_dominated`, `step_dominated`, `step_rearr`, `descent_pos`,
//!   `dominated_certificate_pos`, `dominated_certificate_neg`, `certificate_iff_dominated`,
//!   `wedge_total`, `refusal_total`, `wedge_no_certificate`, `refusal_no_certificate`,
//!   `control_certificate`, `control_has_certificate`, `signless_certificate_trivial`,
//!   `single_sign_needed`, `pos_not_neg`, `neg_not_pos`.
//! * `fm/lean/Math/WitnessedDifference/InvolutionCancellation.lean`: `sumL_append`, `sumL_neg`,
//!   `sgn_not`, `sign_reversing_not_fixed`, `signed_sum_zero`, `signed_sum_survivors`,
//!   `pairing_gate_sound`, `pns_verified`, `pns_identity_refused`, `pns_survivors`,
//!   `needs_closed`, `needs_weight`, `needs_sign_reversal`, `needs_nodup`,
//!   `needs_involutive`, `survivors_need_nonneg`, `gate_needs_nodup_check`,
//!   `two_minus_one_minus_one_sum`, `two_minus_one_minus_one_no_pairing`,
//!   `two_minus_one_minus_one_no_partial_certificate`.
//!
//! Legacy source: new, no legacy Rust source. The two Lean modules are core-only
//! reconstructions of 19L57G1@217130a `research/natural_sections/lean/NaturalSections/SignRepair.lean`
//! and of PFP@8050c66 (paper 002 Sec 5, `InvolutionLaws.lean`, `code/certificate_gate.py`);
//! those were not read here. anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_quantum_physics/src/cancellation_certificates.rs` certifies
//! cyclotomic phase cancellation, a different object, and is not used.
//!
//! This is a structural-obstruction layer: a certificate either exists or the domination
//! test names why it cannot. No performed witnessing is claimed. A mirror, not a proof.

/// `cnt v l`.
pub fn cnt(v: i64, l: &[i64]) -> usize {
    l.iter().filter(|&&x| x == v).count()
}

/// `del a l`: remove the first occurrence.
pub fn del(a: i64, l: &[i64]) -> Vec<i64> {
    match l.iter().position(|&x| x == a) {
        Some(i) => [&l[..i], &l[i + 1..]].concat(),
        None => l.to_vec(),
    }
}

/// `pairBlock`: `[x, -x, ...]`.
pub fn pair_block(pairs: &[i64]) -> Vec<i64> {
    pairs.iter().flat_map(|&x| [x, -x]).collect()
}

/// `Rearr l m`: equal counts at every integer.
pub fn rearr(l: &[i64], m: &[i64]) -> bool {
    l.len() == m.len() && l.iter().chain(m).all(|&v| cnt(v, l) == cnt(v, m))
}

/// `DominatedPos l`.
pub fn dominated_pos(l: &[i64]) -> bool {
    l.iter().all(|&x| cnt(-x.abs(), l) <= cnt(x.abs(), l) || x == 0)
}

/// `DominatedNeg l`.
pub fn dominated_neg(l: &[i64]) -> bool {
    l.iter().all(|&x| cnt(x.abs(), l) <= cnt(-x.abs(), l) || x == 0)
}

/// `Dominated l`.
pub fn dominated(l: &[i64]) -> bool {
    dominated_pos(l) || dominated_neg(l)
}

/// Checks a proposed certificate `(pairs, res)` for `l`.
pub fn is_certificate(l: &[i64], pairs: &[i64], res: &[i64]) -> bool {
    let block: Vec<i64> = pair_block(pairs).into_iter().chain(res.iter().copied()).collect();
    rearr(l, &block) && (res.iter().all(|&x| x >= 0) || res.iter().all(|&x| x <= 0))
}

/// The descent of `descent_pos` (and its mirror image): builds a certificate when `l` is
/// dominated, and returns `None` otherwise.
pub fn build_certificate(l: &[i64]) -> Option<(Vec<i64>, Vec<i64>)> {
    if dominated_pos(l) {
        let (mut rest, mut pairs) = (l.to_vec(), Vec::new());
        // findNeg: the first negative entry, paired with its opposite.
        while let Some(&x) = rest.iter().find(|&&y| y < 0) {
            rest = del(-x, &del(x, &rest));
            pairs.push(-x);
        }
        Some((pairs, rest))
    } else if dominated_neg(l) {
        let negated: Vec<i64> = l.iter().map(|x| -x).collect();
        let (pairs, res) = build_certificate(&negated)?;
        Some((pairs, res.iter().map(|x| -x).collect()))
    } else {
        None
    }
}

/// `Certificate l`, decided by exhaustive search over pair multisets drawn from `l`.
pub fn certificate_exists_brute(l: &[i64]) -> bool {
    fn go(rest: &[i64]) -> bool {
        if rest.iter().all(|&x| x >= 0) || rest.iter().all(|&x| x <= 0) {
            return true;
        }
        let mut tried = Vec::new();
        for &x in rest {
            if x > 0 && !tried.contains(&x) && cnt(-x, rest) > 0 {
                tried.push(x);
                if go(&del(-x, &del(x, rest))) {
                    return true;
                }
            }
        }
        // A zero may also be paired with a zero; that never helps a sign condition.
        false
    }
    go(l)
}

/// `sgn`.
pub fn sgn(b: bool) -> i64 {
    if b {
        1
    } else {
        -1
    }
}

/// `sumL (contrib sigma w) L`.
pub fn signed_sum(sigma: &dyn Fn(usize) -> bool, w: &dyn Fn(usize) -> i64, l: &[usize]) -> i64 {
    l.iter().map(|&x| sgn(sigma(x)) * w(x)).sum()
}

/// `pairingLawsOk sigma w I L`.
pub fn pairing_laws_ok(
    sigma: &dyn Fn(usize) -> bool,
    w: &dyn Fn(usize) -> i64,
    inv: &dyn Fn(usize) -> usize,
    l: &[usize],
) -> bool {
    l.iter().all(|&x| {
        l.contains(&inv(x)) && inv(inv(x)) == x && sigma(inv(x)) != sigma(x) && w(inv(x)) == w(x)
    })
}

/// `pairingOk`: the laws together with the no-duplicates check.
pub fn pairing_ok(
    sigma: &dyn Fn(usize) -> bool,
    w: &dyn Fn(usize) -> i64,
    inv: &dyn Fn(usize) -> usize,
    l: &[usize],
) -> bool {
    nodup(l) && pairing_laws_ok(sigma, w, inv, l)
}

/// `List.Nodup`.
pub fn nodup(l: &[usize]) -> bool {
    (0..l.len()).all(|i| !l[..i].contains(&l[i]))
}

#[cfg(test)]
mod tests {
    use super::*;

    const WEDGE: [i64; 6] = [-2, -2, -1, 2, 2, 2];
    const REFUSAL: [i64; 3] = [2, -1, -1];

    #[test]
    fn fixtures_wedge_refusal_control() {
        assert_eq!(WEDGE.iter().sum::<i64>(), 1);
        assert_eq!(REFUSAL.iter().sum::<i64>(), 0);
        assert!(!dominated(&WEDGE) && build_certificate(&WEDGE).is_none());
        assert!(!certificate_exists_brute(&WEDGE));
        assert!(!dominated(&REFUSAL) && !certificate_exists_brute(&REFUSAL));
        // control_certificate
        assert!(rearr(&[1, 2, -1], &[pair_block(&[1]), vec![2]].concat()));
        assert_eq!(build_certificate(&[1, 2, -1]), Some((vec![1], vec![2])));
        // signless_certificate_trivial / single_sign_needed
        assert!(rearr(&WEDGE, &[pair_block(&[]), WEDGE.to_vec()].concat()));
        // pos_not_neg, neg_not_pos
        assert!(dominated_pos(&[1]) && !dominated_neg(&[1]));
        assert!(dominated_neg(&[-1]) && !dominated_pos(&[-1]));
    }

    #[test]
    fn certificate_iff_dominated_on_all_short_lists() {
        // Every list over {-2, ..., 2} of length <= 6.
        let mut lists: Vec<Vec<i64>> = vec![vec![]];
        let mut frontier: Vec<Vec<i64>> = vec![vec![]];
        for _ in 0..6 {
            let mut next = Vec::new();
            for l in &frontier {
                // sorted lists suffice: every notion here depends on counts only
                for v in l.last().copied().unwrap_or(-2)..=2 {
                    let mut m = l.clone();
                    m.push(v);
                    next.push(m);
                }
            }
            lists.extend(next.iter().cloned());
            frontier = next;
        }
        let (mut yes, mut no) = (0, 0);
        for l in &lists {
            let d = dominated(l);
            assert_eq!(d, certificate_exists_brute(l));
            match build_certificate(l) {
                Some((pairs, res)) => {
                    assert!(d && is_certificate(l, &pairs, &res));
                    yes += 1;
                }
                None => {
                    assert!(!d);
                    no += 1;
                }
            }
            for v in -2..=2 {
                // cnt_pairBlock_balanced, cnt_del
                assert_eq!(cnt(v, &pair_block(l)), cnt(-v, &pair_block(l)));
                for a in -2..=2 {
                    assert_eq!(cnt(v, &del(a, l)), cnt(v, l) - usize::from(v == a && cnt(a, l) > 0));
                }
            }
        }
        assert!(yes > 100 && no > 100);
    }

    fn pns_sign(x: usize) -> bool {
        x != 1
    }
    fn pns_weight(x: usize) -> i64 {
        if x == 2 {
            2
        } else {
            1
        }
    }
    fn swap01(x: usize) -> usize {
        match x {
            0 => 1,
            1 => 0,
            k => k,
        }
    }
    fn alt_sign(x: usize) -> bool {
        x == 0
    }
    fn unit_w(_: usize) -> i64 {
        1
    }

    #[test]
    fn pns_fixtures() {
        assert!(pairing_ok(&pns_sign, &pns_weight, &swap01, &[0, 1]));
        assert_eq!(signed_sum(&pns_sign, &pns_weight, &[0, 1]), 0);
        assert_eq!(signed_sum(&pns_sign, &pns_weight, &[2]), 2);
        assert_eq!(signed_sum(&pns_sign, &pns_weight, &[0, 1, 2]), 2);
        // pns_identity_refused
        assert!(!pairing_ok(&pns_sign, &pns_weight, &|x| x, &[0, 1]));
    }

    #[test]
    fn each_hypothesis_is_needed() {
        // needs_closed
        assert!(!pairing_laws_ok(&alt_sign, &unit_w, &swap01, &[0]));
        assert_eq!(signed_sum(&alt_sign, &unit_w, &[0]), 1);
        // needs_weight
        let skew = |x: usize| if x == 0 { 1 } else { 2 };
        assert!(!pairing_ok(&alt_sign, &skew, &swap01, &[0, 1]));
        assert_eq!(signed_sum(&alt_sign, &skew, &[0, 1]), -1);
        // needs_sign_reversal
        assert!(!pairing_ok(&|_| true, &unit_w, &swap01, &[0, 1]));
        assert_eq!(signed_sum(&|_| true, &unit_w, &[0, 1]), 2);
        // needs_nodup / gate_needs_nodup_check
        assert!(pairing_laws_ok(&alt_sign, &unit_w, &swap01, &[0, 1, 0]));
        assert!(!pairing_ok(&alt_sign, &unit_w, &swap01, &[0, 1, 0]));
        assert_eq!(signed_sum(&alt_sign, &unit_w, &[0, 1, 0]), 1);
        // needs_involutive
        let tri = |x: usize| usize::from(x == 0);
        assert!(!pairing_ok(&alt_sign, &unit_w, &tri, &[0, 1, 2]));
        assert!([0, 1, 2].iter().all(|&x| alt_sign(tri(x)) != alt_sign(x)));
        assert_eq!(signed_sum(&alt_sign, &unit_w, &[0, 1, 2]), -1);
        // survivors_need_nonneg
        assert!(pairing_ok(&alt_sign, &unit_w, &swap01, &[0, 1]));
        assert!(signed_sum(&alt_sign, &unit_w, &[0, 1, 1]) < 0);
    }

    #[test]
    fn pairing_gate_is_sound_on_all_small_instances() {
        // Carrier {0,1,2,3}: every map I, every sign, weights in {1,2}, L = the carrier.
        let l = [0usize, 1, 2, 3];
        let mut accepted = 0;
        for im in 0..256usize {
            let inv = |x: usize| im >> (2 * x) & 3;
            for sm in 0..16usize {
                let sigma = |x: usize| sm >> x & 1 == 1;
                for wm in 0..16usize {
                    let w = |x: usize| 1 + (wm >> x & 1) as i64;
                    if pairing_ok(&sigma, &w, &inv, &l) {
                        accepted += 1;
                        // pairing_gate_sound / signed_sum_zero
                        assert_eq!(signed_sum(&sigma, &w, &l), 0);
                        // sign_reversing_not_fixed
                        assert!(l.iter().all(|&x| inv(x) != x));
                        // signed_sum_survivors with one non-negative survivor
                        let ext = |x: usize| if x == 4 { true } else { sigma(x) };
                        let wext = |x: usize| if x == 4 { 3 } else { w(x) };
                        assert_eq!(signed_sum(&ext, &wext, &[0, 1, 2, 3, 4]), 3);
                    }
                }
            }
        }
        assert!(accepted > 0);
    }

    #[test]
    fn two_minus_one_minus_one_sums_to_zero_without_any_pairing() {
        let tm_sign = |x: usize| x == 0;
        let tm_weight = |x: usize| if x == 0 { 2 } else { 1 };
        let all = [0usize, 1, 2];
        assert_eq!(signed_sum(&tm_sign, &tm_weight, &all), 0);
        for code in 0..27usize {
            let img = |x: usize| code / 3usize.pow(x as u32) % 3;
            // two_minus_one_minus_one_no_pairing
            assert!(!pairing_laws_ok(&tm_sign, &tm_weight, &img, &all));
            // two_minus_one_minus_one_no_partial_certificate
            for pm in 0..8usize {
                let p: Vec<usize> = all.iter().copied().filter(|x| pm >> x & 1 == 1).collect();
                let s: Vec<usize> = all.iter().copied().filter(|x| pm >> x & 1 == 0).collect();
                let survivors_nonneg = s.iter().all(|&x| sgn(tm_sign(x)) * tm_weight(x) >= 0);
                assert!(!(pairing_laws_ok(&tm_sign, &tm_weight, &img, &p) && survivors_nonneg));
            }
        }
    }
}
