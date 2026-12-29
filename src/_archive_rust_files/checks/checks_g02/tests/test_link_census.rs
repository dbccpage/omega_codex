use checks_g02::link_census::link_census;

#[test]
fn link_census_on_one_two_and_three_incidences() {
    assert_eq!(link_census(1), (2, 1, 1));
    assert_eq!(link_census(2), (64, 7, 2));
    assert_eq!(link_census(3), (32768, 243, 64));
}
