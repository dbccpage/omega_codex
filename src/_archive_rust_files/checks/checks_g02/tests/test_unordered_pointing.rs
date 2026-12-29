use checks_g02::unordered_pointing::unordered_endo_census;

#[test]
fn two_point_objects_have_the_enumerated_unordered_endomorphisms() {
    let (s2, d2) = unordered_endo_census();
    assert_eq!(s2, vec![0b01, 0b10]);
    assert_eq!(d2, vec![0b10]);
}
