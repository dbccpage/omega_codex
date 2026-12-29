use std::collections::BTreeMap;
use omega_mub::native::exact::{
    mub6_haagerup::haagerup_h6_matrix,
    mub6_matrix6::Matrix6,
    mub6_tao_chart::{extract_cross_ratio_exponents, tao_s6_matrix},
};

fn histogram(matrix: &Matrix6) -> BTreeMap<i64, usize> {
    let exponents = extract_cross_ratio_exponents(matrix).expect("every entry is a 24th root");
    assert_eq!(exponents.len(), 225);
    let mut bins = BTreeMap::new();
    for exponent in exponents {
        *bins.entry(exponent).or_default() += 1;
    }
    bins
}

#[test]
fn oriented_spectra_for_the_two_matrices() {
    assert_eq!(
        histogram(&tao_s6_matrix()),
        [(0, 45), (8, 93), (16, 87)].into()
    );
    assert_eq!(
        histogram(&haagerup_h6_matrix()),
        [(0, 30), (6, 60), (12, 75), (18, 60)].into()
    );
}
