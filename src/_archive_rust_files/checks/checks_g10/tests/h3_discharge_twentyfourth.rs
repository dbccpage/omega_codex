//! Performed witnessing for the twenty-fourth file remainder.
//! Name swap and record counts are `checks_g10::h3_accounts`.
//! Reading C-I3 is not rechecked. Pin github.com/dbccpage/H3V7N5QF
//! commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

use checks_g10::h3_accounts::{excess_at, record_of, swap01};

#[test]
fn map_rename_swap_and_record_call_checks_g10() {
    let one = [true, false];
    let renamed = [one[swap01(0) as usize], one[swap01(1) as usize]];
    assert_eq!(swap01(0), 1);
    assert_eq!(swap01(swap01(0)), 0);
    assert_eq!(swap01(swap01(1)), 1);
    assert!(one[0]);
    assert_eq!(renamed[swap01(0) as usize], one[0]);
    assert_eq!(renamed, [false, true]);
    let twice = [renamed[swap01(0) as usize], renamed[swap01(1) as usize]];
    assert_eq!(twice, one);
    let filled = |marks: &[bool]| marks.iter().filter(|b| **b).count();
    assert_eq!(filled(&renamed), filled(&one));
    assert_eq!(filled(&one), 1);

    let balance = |marks: &[bool], atoms: &[(bool, u32, u32)], x: usize| {
        marks[x] && excess_at(atoms, x as u32, x as u32) == 0
    };
    assert_eq!(balance(&renamed, &[], swap01(0) as usize), balance(&one, &[], 0));
    assert!(balance(&one, &[], 0));
    assert!(!balance(&one, &[], 1));

    let r = true;
    let loop_a = [(r, 0, 0)];
    let pair_a = [(r, 0, 1)];
    assert_eq!(record_of(2, &loop_a), (2, 1, 0));
    assert_eq!(record_of(2, &pair_a), record_of(2, &loop_a));
    assert_eq!(excess_at(&loop_a, 0, 0), 1);
    assert_eq!(excess_at(&pair_a, 0, 0), 0);
    assert_eq!(excess_at(&pair_a, 1, 1), 0);
    let marks_loop = [true, false];
    let marks_pair = [true, true];
    assert!(!balance(&marks_loop, &loop_a, 0));
    assert!(!balance(&marks_loop, &loop_a, 1));
    assert!(balance(&marks_pair, &pair_a, 0));
    assert!(balance(&marks_pair, &pair_a, 1));
}
