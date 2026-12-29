//! Twentieth order-invariance census.
//! Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

#[test]
fn twentieth_orders_and_divergence() {
    assert!(checks_g10::h3_discharge_twentieth::double_path_agrees());
    let census = checks_g10::h3_discharge_twentieth::bfs_order_census();
    assert_eq!(census.end_states, 1);
    assert_eq!(census.added, 3);
    assert!(census.same_added);
    assert!(checks_g10::h3_discharge_twentieth::additions_diverge());
}
