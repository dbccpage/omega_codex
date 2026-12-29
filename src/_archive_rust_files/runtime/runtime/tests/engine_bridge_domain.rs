use ::linear_algebra::backend::basic_matrix::BasicMatrix;
use engine_number_theory::rational::Rational;
use engine_quantum_physics::campaigns::born_gleason::GleasonAssumptions;
use engine_quantum_physics::engine_bridge::domain_diagonal_to_prod_density;
use engine_runtime::qm_engine_bridge::{
    evaluate_state_observables, verify_born_gleason_domain_bridge,
    verify_composition_tomography_domain_bridge, verify_exact_state_with_engine,
};

#[test]
fn test_d3_ground_state_engine_observables() {
    let rep = verify_exact_state_with_engine("ground", 3).unwrap();
    assert!(rep.diagnostic_trace_matches);
    assert!(rep.expected_pure);
    assert!(rep.purity_matches_expectation);
    assert!((rep.observables.purity - 1.0).abs() < 1e-5);
    assert!(rep.observables.von_neumann_entropy < 1e-5);
}

#[test]
fn test_d3_mixed_state_engine_observables() {
    let rep = verify_exact_state_with_engine("mixed", 3).unwrap();
    assert!(rep.diagnostic_trace_matches);
    assert!(!rep.expected_pure);
    assert!(rep.purity_matches_expectation);
    assert!(rep.observables.purity < 0.9);
    assert!(rep.observables.von_neumann_entropy > 0.1);
}

#[test]
fn test_d4_bell_state_engine_observables() {
    let rep = verify_exact_state_with_engine("bell", 4).unwrap();
    assert!(rep.diagnostic_trace_matches);
    assert!(rep.expected_pure);
    assert!(rep.purity_matches_expectation);
    assert!((rep.observables.purity - 1.0).abs() < 1e-4);
    assert!(rep.observables.von_neumann_entropy < 1e-4);
}

#[test]
fn test_domain_diagonal_density_conversion() {
    let h_space = engine_quantum_physics::hilbert_space::HilbertSpace::new(3, "H3");
    let r_third = num_rational::Ratio::new(1, 3);
    let domain_dm =
        engine_quantum_physics::density_matrix::DensityMatrix::try_from_rational_probs(
            &h_space,
            vec![r_third, r_third, r_third],
            "maximally_mixed_d3",
        )
        .unwrap();

    let prod_dm = domain_diagonal_to_prod_density(&domain_dm, None).unwrap();
    let obs = evaluate_state_observables(&prod_dm);
    assert!((obs.trace - 1.0).abs() < 1e-6);
    assert!((obs.purity - 1.0 / 3.0).abs() < 1e-5);
    assert!(!obs.is_pure);
}

#[test]
fn test_born_gleason_and_composition_bridges() {
    let assumptions = GleasonAssumptions {
        dimension: 3,
        noncontextual: true,
        finite_additivity: true,
        complex_scalars: true,
        no_silent_continuum: true,
    };
    let r = |n: i64, d: i64| Rational::new(n.into(), d.into());
    let zero = r(0, 1);
    let rho = BasicMatrix::from_row_major(
        3,
        3,
        vec![
            r(1, 2),
            r(1, 4),
            zero.clone(),
            r(1, 4),
            r(1, 3),
            zero.clone(),
            zero.clone(),
            zero.clone(),
            r(1, 6),
        ],
    )
    .unwrap();
    assert!(verify_born_gleason_domain_bridge(&rho, &assumptions).unwrap());
    let complex = engine_quantum_physics::composition_tomography::PhaseCarrier::ComplexU1;
    assert!(verify_composition_tomography_domain_bridge(2, 2, complex).unwrap());
}
