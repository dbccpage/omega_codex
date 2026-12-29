use checks_g03::cf_negative_mass::{
    fr, isotropic_chsh, nmin_lp, solve_certified, verify_dual, verify_primal,
};

#[test]
fn boundary_overlap_matches_exact_four_bit_lp_on_27_cases() {
    let mut cases = 0;
    for d in 1..=6 {
        for p in 0..=d {
            let (scenario, table) = isotropic_chsh(&fr(p, d));
            let lp = nmin_lp(&scenario, &table);
            let certificate = solve_certified(&lp).expect("exact signed-joint LP");
            assert!(verify_primal(&lp, &certificate.primal, &certificate.value));
            assert!(verify_dual(&lp, &certificate.dual, &certificate.value));
            let shared_boundary =
                (-d..=d).any(|t| 2 * p - d <= t && t <= d && -d <= t && t <= d - 2 * p);
            assert_eq!(
                shared_boundary,
                certificate.value == fr(0, 1),
                "p={p}, d={d}"
            );
            assert_eq!(certificate.value, fr(2 * p - d, 2 * d).max(fr(0, 1)));
            cases += 1;
        }
    }
    assert_eq!(cases, 27);
}
