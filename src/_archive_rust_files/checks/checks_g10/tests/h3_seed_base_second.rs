//! Performed witnessing for the base and second seeds.
//!
//! Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! The walks live in `checks_g10::h3_close_base_second`. This file only calls them.
//! Orbit sums are computed through 6 terms. Base exploration is computed at bounds 4 and 5.
//! The second carrying search is computed at bound 3.

#[test]
fn base_orbit_census_matches_pin() {
    checks_g10::h3_close_base_second::base_orbit_census_matches_pin();
}

#[test]
fn base_exploration_cost_answers_and_frontier() {
    checks_g10::h3_close_base_second::base_exploration_cost_answers_and_frontier();
}

#[test]
fn second_carrying_pair_search_matches_pin() {
    checks_g10::h3_close_base_second::second_carrying_pair_search_matches_pin();
}
