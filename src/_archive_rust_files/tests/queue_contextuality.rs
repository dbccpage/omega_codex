//! The two named obstruction classes in OWE-3133 use the discrepancy
//! cochain of the supplied local parity sections.
use engine_quantum_physics::contextuality_obstruction::{
    compute_obstruction_class, construct_cabello_scenario, construct_product_scenario,
    verify_global_section,
};

#[test]
fn named_sections_have_opposite_obstruction_classes() {
    let cabello = construct_cabello_scenario();
    let obstruction = compute_obstruction_class(&cabello).unwrap();
    assert!(obstruction.diff_squares_to_zero);
    assert!(!obstruction.obstruction_class_is_zero);
    assert!(obstruction.exhibited_global_section.is_none());

    let product = construct_product_scenario();
    let repair = compute_obstruction_class(&product).unwrap();
    assert!(repair.obstruction_class_is_zero);
    let section = repair.exhibited_global_section.unwrap();
    assert_eq!(section, [1, 1, 0, 0]);
    assert!(verify_global_section(&product, &section).0);
    assert!(!verify_global_section(&product, &[0, 1, 0, 0]).0);
}
