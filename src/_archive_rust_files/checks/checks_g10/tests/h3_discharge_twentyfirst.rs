//! Twenty-first refusal closure at term count 2.
//! Pin: github.com/dbccpage/H3V7N5QF commit e38945d146faaa2c60dcae96cb6b6c6c5123bf38.

#[test]
fn twentyfirst_refusal_stays_out_of_the_closure() {
    let report = checks_g10::h3_discharge_twentyfirst::explore_skipping_refusals(2);
    assert_eq!(report.reached, 2);
    assert!(report.refused_absent);
    assert!(report.add_changes);
    assert!(report.remove_changes);
    assert!(report.refusal_unchanged);
}

#[test]
fn twentyfirst_hist_image_stays_outside_its_closure() {
    let report = checks_g10::h3_discharge_twentyfirst::walk_hist(2);
    assert_eq!(report.reached, 1);
    assert!(report.image_absent);
    assert!(report.marks_false);
    assert!(checks_g10::h3_discharge_twentyfirst::carriers_differ());
    let image = checks_g10::h3_discharge_twentyfirst::identify_image(
        checks_g10::h3_discharge_twentyfirst::given(),
    );
    assert_eq!((image.n, image.asserted, image.legal), (1, false, false));
    let hist = checks_g10::h3_discharge_twentyfirst::hist_image();
    assert_eq!((hist.n, hist.mark), (1, true));
}
