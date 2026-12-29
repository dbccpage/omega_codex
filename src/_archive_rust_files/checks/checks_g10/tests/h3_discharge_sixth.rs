//! Sixth discharge check.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/sixth/claim_ledger.md`, `lean4/Sixth/Cost.lean`, `code/sixth/cost.py`.

#[test]
fn h3_discharge_sixth_gap() {
    let (steps, fifth, differ) = checks_g10::h3_discharge_sixth::sixth_merged_loop_gap();
    assert_eq!(steps, 1);
    assert!(differ);
    assert_ne!(fifth, steps);

    let sum_with_bra = checks_g10::h3_discharge_sixth::sum_with_bra();
    let larger_with_bra = checks_g10::h3_discharge_sixth::larger_with_bra();
    assert_eq!(sum_with_bra, 1 + 1);
    assert_eq!(larger_with_bra, u32::max(1, 1));
    assert!(checks_g10::h3_discharge_sixth::with_bra_costs_differ());
    assert_ne!(sum_with_bra, larger_with_bra);

    let sum_bare = checks_g10::h3_discharge_sixth::sum_bare();
    let larger_bare = checks_g10::h3_discharge_sixth::larger_bare();
    assert_eq!(sum_bare, 1 + 0);
    assert_eq!(larger_bare, u32::max(1, 0));
    assert!(checks_g10::h3_discharge_sixth::without_bra_costs_agree());
    assert_eq!(sum_bare, larger_bare);

    let (sum_cost, larger_cost) = checks_g10::h3_discharge_sixth::with_bra_cost_numbers();
    assert_eq!(
        checks_g10::h3_discharge_sixth::cost_of(sum_with_bra),
        3
    );
    assert_eq!(
        checks_g10::h3_discharge_sixth::cost_of(larger_with_bra),
        2
    );
    assert_eq!(sum_cost, 3);
    assert_eq!(larger_cost, 2);

    let sum_result = checks_g10::h3_discharge_sixth::sum_result();
    let larger_result = checks_g10::h3_discharge_sixth::larger_result();
    assert!(checks_g10::h3_discharge_sixth::same_name_count());
    assert_eq!(sum_result.names, larger_result.names);
    assert_eq!(sum_result.names, 1);
    assert!(checks_g10::h3_discharge_sixth::loops_differ());
    assert_ne!(sum_result.loop_mult, larger_result.loop_mult);
}
