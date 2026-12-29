//! Cases for the OQ-05 Regime4 transition-to-class-count growth and the RT-09
//! boundary cases. Ported from `tests/test_oq05_regime4_class_count.py`; the
//! functions under test are the Rust rendering in `checks_g10::oq05_regime4`,
//! not the audit script the Python test imported.

use checks_g10::oq05_regime4::*;

#[test]
fn empty_and_singleton_carrier_edge_cases() {
    let r0 = Regime4::new(0, &[], &[], &[]);
    assert_eq!(all_wf_ctxs4(&r0), vec![]);
    assert_eq!(regime_class_count4(&r0), 0);

    let r0_unary = Regime4::new(0, &[1], &[], &[]);
    assert_eq!(all_wf_ctxs4(&r0_unary), vec![(0, vec![None])]);
    assert_eq!(regime_class_count4(&r0_unary), 0);

    let r1 = Regime4::new(1, &[], &[], &[]);
    assert_eq!(all_wf_ctxs4(&r1), vec![]);
    assert_eq!(regime_class_count4(&r1), 1);
    assert!(is_rep4(&r1, 0));
}

#[test]
fn all_wf_ctxs4_enumeration_for_unary_and_binary_forms() {
    // data = 2, forms = (1, 2):
    // form 0 (arity 1): one context, the single hole.
    // form 1 (arity 2): slots over {hole, 0, 1} with at least one hole: 3^2 - 2^2 = 5.
    let r = Regime4::new(2, &[1, 2], &[], &[]);
    let ctxs = all_wf_ctxs4(&r);
    assert_eq!(ctxs.len(), 6);
    assert_eq!(ctxs.iter().filter(|c| c.0 == 0).count(), 1);
    assert_eq!(ctxs.iter().filter(|c| c.0 == 1).count(), 5);
    for (f, slots) in &ctxs {
        assert!(slots.contains(&None));
        assert_eq!(slots.len(), r.forms[*f]);
    }
}

#[test]
fn step_fresh_unary4_strict_class_count_trajectories() {
    for n in [2usize, 3, 4, 5] {
        let mut r = Regime4::new(n, &[], &[], &[]);
        let mut counts = vec![regime_class_count4(&r)];
        assert_eq!(counts[0], 1);
        for t in 0..n - 1 {
            assert!(collapsed4_bool(&r, t, t + 1));
            r = step_fresh_unary4(&r, t);
            assert!(!collapsed4_bool(&r, t, t + 1));
            counts.push(regime_class_count4(&r));
        }
        assert_eq!(counts, (1..=n).collect::<Vec<_>>());
    }

    // Non-consecutive separation order on n = 4.
    let mut r4 = Regime4::new(4, &[], &[], &[]);
    let mut counts4 = vec![regime_class_count4(&r4)];
    for target in [3, 1, 2] {
        assert!(collapsed4_bool(&r4, 0, target));
        r4 = step_fresh_unary4(&r4, target);
        assert!(!collapsed4_bool(&r4, 0, target));
        counts4.push(regime_class_count4(&r4));
    }
    assert_eq!(counts4, [1, 2, 3, 4]);
}

#[test]
fn rt09_existing_form_recollapse_vs_fresh_form_strict_refinement() {
    let round1 = Regime4::new(3, &[1], &[(0, &[0])], &[(0, 1)]);
    let round2_recollapse = Regime4::new(3, &[1], &[(0, &[0]), (0, &[2])], &[(0, 1)]);
    let round2_fresh = Regime4::new(3, &[1, 1], &[(0, &[0]), (1, &[1])], &[(0, 1)]);
    assert_eq!(regime_class_count4(&round1), 2);
    assert_eq!(regime_class_count4(&round2_recollapse), 2);
    assert_eq!(regime_class_count4(&round2_fresh), 3);
    // The existing-form update separates (1, 2) but re-collapses (0, 2).
    assert!(!collapsed4_bool(&round2_recollapse, 1, 2));
    assert!(collapsed4_bool(&round2_recollapse, 0, 2));
    // The fresh-form update separates all three pairs.
    assert!(!collapsed4_bool(&round2_fresh, 0, 1));
    assert!(!collapsed4_bool(&round2_fresh, 0, 2));
    assert!(!collapsed4_bool(&round2_fresh, 1, 2));
}

#[test]
fn apply_delta4_fresh_unary_delta4_and_mixed_regime_refinement() {
    // n = 4 with a binary form already separating 0 from {1, 2, 3}.
    let r_bin = Regime4::new(4, &[2], &[(0, &[0, 0])], &[]);
    assert_eq!(regime_class_count4(&r_bin), 2);
    assert!(!collapsed4_bool(&r_bin, 0, 1));
    assert!(collapsed4_bool(&r_bin, 1, 2));
    assert!(collapsed4_bool(&r_bin, 2, 3));

    // A target inside the carrier matches step_fresh_unary4 and raises the class count.
    let delta_1 = fresh_unary_delta4(&r_bin, 1);
    let r_next = apply_delta4(&r_bin, &delta_1).unwrap();
    assert_eq!(r_next, step_fresh_unary4(&r_bin, 1));
    assert_eq!(regime_class_count4(&r_next), 3);
    assert!(!collapsed4_bool(&r_next, 0, 1));
    assert!(!collapsed4_bool(&r_next, 1, 2));
    assert!(collapsed4_bool(&r_next, 2, 3));

    // A target outside the carrier, and a form of arity 0, are refused.
    assert_eq!(apply_delta4(&r_bin, &fresh_unary_delta4(&r_bin, 4)), None);
    assert_eq!(apply_delta4(&r_bin, &[Item4::NewForm(0)]), None);
}
