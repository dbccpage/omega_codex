use checks_g02::tagged_carrier::tagged_carrier_census;

#[test]
fn two_tags_share_the_frame_and_the_readout_map() {
    assert_eq!(tagged_carrier_census(), (7, 7, true, true));
}
