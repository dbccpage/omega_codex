//! Fifth discharge check.
//!
//! Sources: `paper/fifth/claim_ledger.md`, `lean4/Fifth/Cost.lean`,
//! `lean4/Fifth/Step.lean`, `code/fifth/cost.py`.

#[test]
fn fifth_discharge_public_fns() {
    assert!(checks_g10::h3_discharge_fifth::fifth_cleared_cost_gap());
    let expect = [1u32, 3, 5, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24];
    for r in 0..=12u32 {
        assert_eq!(
            checks_g10::h3_discharge_fifth::fifth_two_term_round(r),
            expect[r as usize]
        );
    }
}

#[test]
fn fifth_readings_on_one_bra() {
    assert_eq!(checks_g10::h3_discharge_fifth::sum_loop(), 1 + 1);
    assert_eq!(checks_g10::h3_discharge_fifth::larger_loop(), u32::max(1, 1));
    assert!(checks_g10::h3_discharge_fifth::readings_differ_on_one_bra());
    assert_eq!(
        checks_g10::h3_discharge_fifth::cost_of(checks_g10::h3_discharge_fifth::sum_loop()),
        3
    );
    assert_eq!(
        checks_g10::h3_discharge_fifth::cost_of(checks_g10::h3_discharge_fifth::larger_loop()),
        2
    );
    assert!(checks_g10::h3_discharge_fifth::same_cost_fails_on_one_bra());
    assert_eq!(checks_g10::h3_discharge_fifth::sum_bare(), 1 + 0);
    assert_eq!(checks_g10::h3_discharge_fifth::larger_bare(), u32::max(1, 0));
    assert!(checks_g10::h3_discharge_fifth::bare_readings_agree());
}
