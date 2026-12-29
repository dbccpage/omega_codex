//! Calls `checks_g10::h3_discharge_fifteenth` on the two-act tag and the concrete rename.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Task: reach the admitted one-term tag from the empty unadmitted tag.
//! Comparison class: the four changes, each landing unadmitted, and the separate record act.
//! Cost measure: the number of acts.

use checks_g10::h3_discharge_fifteenth as d;

#[test]
fn two_acts_one_act_and_rename_flag() {
    assert!(d::two_acts_reach_admitted());
    assert!(d::one_act_does_not_reach());
    assert!(d::unadmitted_one_act());
    assert_eq!(d::shortest_act_count(), Some(2));
    assert_eq!(d::shortest_unadmitted_count(), Some(1));
    assert!(d::swap_leaves_admitted_flag());
    assert!(d::swap_commutes_with_steps());
    assert!(d::rename_on_concrete());
}
