//! Ported exact Gaussian-rational quantum mechanics & state transfer tests.
//!
//! `AuthorityEffect: None`.

use aleph::quantum_state_transfer::{
    audit_anyon_f_matrix, audit_distillation_step, audit_tripartite_ghz_witness,
    distill_bbpssw, verify_quantum_state_transfer, AnyonModel, DensityMatrix8D,
    GaussianRational, PauliGate, Rational, StateVector,
};
use aleph::AlephError;

fn rat(n: i64, d: i64) -> Rational {
    Rational::try_new(n, d).expect("valid rational")
}

#[test]
fn test_exact_gaussian_rational_arithmetic() {
    let z1 = GaussianRational::from_fractions(1, 2, 3, 4).unwrap();
    let z2 = GaussianRational::from_fractions(2, 3, -1, 5).unwrap();

    let sum = z1.add(&z2).unwrap();
    assert_eq!(sum.re, rat(7, 6));
    assert_eq!(sum.im, rat(11, 20));

    let norm_sq = z1.norm_squared().unwrap();
    assert_eq!(norm_sq, rat(13, 16));

    let a = GaussianRational::from_integers(1, 1);
    let b = GaussianRational::from_integers(1, -1);
    let prod = a.mul(&b).unwrap();
    assert_eq!(prod.re, rat(2, 1));
    assert_eq!(prod.im, Rational::ZERO);
}

#[test]
fn test_path_a_pythagorean_superposition_unit_norm() {
    let c0 = GaussianRational::from_fractions(3, 5, 0, 1).unwrap();
    let c1 = GaussianRational::from_fractions(0, 1, 4, 5).unwrap();
    let psi = StateVector::new(vec![c0, c1]);

    assert!(psi.is_exact_unit_norm().unwrap());
    assert_eq!(psi.norm_squared().unwrap(), Rational::ONE);
}

#[test]
fn test_path_b_projective_ray_expectation_value() {
    let c0 = GaussianRational::from_integers(1, 0);
    let c1 = GaussianRational::from_integers(1, 0);
    let psi = StateVector::new(vec![c0, c1]);

    assert_eq!(psi.norm_squared().unwrap(), rat(2, 1));

    let x_psi = PauliGate::X.apply(&psi).unwrap();
    let num = psi.inner_product(&x_psi).unwrap();
    let exp_val = num.re.checked_div(psi.norm_squared().unwrap()).unwrap();
    assert_eq!(exp_val, Rational::ONE);
}

#[test]
fn test_teleportation_exact_fidelity_all_branches() {
    let c0 = GaussianRational::from_fractions(3, 5, 0, 1).unwrap();
    let c1 = GaussianRational::from_fractions(0, 1, 4, 5).unwrap();
    let psi_in = StateVector::new(vec![c0, c1]);

    let receipt = verify_quantum_state_transfer(&psi_in, None)
        .expect("Teleportation verification must succeed across all 4 channels");

    assert_eq!(receipt.status, "TELEPORTATION_CERTIFIED");
    assert_eq!(receipt.total_branches, 4);
    assert_eq!(receipt.branches_passed, 4);

    for branch in &receipt.branches {
        assert!(branch.branch_certified);
        assert_eq!(branch.fidelity_rational, "1/1");
    }

    let json = serde_json::to_string_pretty(&receipt).expect("Receipt must serialize");
    assert!(json.contains("\"TELEPORTATION_CERTIFIED\""));
    assert!(json.contains("\"branches_passed\": 4"));
}

#[test]
fn test_feedforward_mismatch_fails_closed() {
    let psi_in = StateVector::new(vec![
        GaussianRational::from_integers(1, 0),
        GaussianRational::ZERO,
    ]);

    let corrupted_feedforward = [
        (0, 0, PauliGate::I),
        (1, 0, PauliGate::X),
        (0, 1, PauliGate::X),
        (1, 1, PauliGate::XZ),
    ];

    let err = verify_quantum_state_transfer(&psi_in, Some(corrupted_feedforward))
        .expect_err("Corrupted feedforward must fail closed");

    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "FEEDFORWARD_FIDELITY_DEFECT"
            && detail.contains("yielded fidelity")
            && detail.contains("!= 1")
    ));
}

#[test]
fn test_bbpssw_distillation_exact_rational_purification() {
    let f0 = rat(3, 5);
    let f1 = distill_bbpssw(f0).unwrap();
    assert_eq!(f1, rat(85, 137));
    assert!(f1 > f0);

    let receipt0 = audit_distillation_step(f0).expect("Valid distillation input");
    assert_eq!(receipt0.status, "DISTILLATION_PURIFIED");
    assert_eq!(receipt0.terminal_route, "RouteRepair");
    assert!(receipt0.is_purified);
    assert_eq!(receipt0.output_fidelity, "85/137");

    let f2 = distill_bbpssw(f1).unwrap();
    assert_eq!(f2, rat(67729, 105065));
    assert!(f2 > f1);

    let f_half = rat(1, 2);
    let receipt_half = audit_distillation_step(f_half).expect("F=1/2 is in [0, 1]");
    assert_eq!(receipt_half.status, "DISTILLATION_EFFICIENCY_DEFECT");
    assert_eq!(receipt_half.terminal_route, "SplitBrainRefusal");
    assert!(!receipt_half.is_purified);
    assert_eq!(receipt_half.output_fidelity, "1/2");

    let f_third = rat(1, 3);
    let receipt_third = audit_distillation_step(f_third).expect("F=1/3 is in [0, 1]");
    assert_eq!(receipt_third.status, "DISTILLATION_EFFICIENCY_DEFECT");
    assert_eq!(receipt_third.terminal_route, "SplitBrainRefusal");
    assert!(!receipt_third.is_purified);
}

#[test]
fn test_tripartite_ghz_witness_operator_trace() {
    let ghz = DensityMatrix8D::ghz_state().unwrap();
    assert_eq!(ghz.trace().unwrap(), GaussianRational::ONE);

    let receipt_ghz = audit_tripartite_ghz_witness("state_ghz_tripartite", &ghz).unwrap();
    assert_eq!(receipt_ghz.status, "ENTANGLED_CERTIFIED");
    assert_eq!(receipt_ghz.terminal_route, "RouteRepair");
    assert!(receipt_ghz.is_entangled);
    assert_eq!(receipt_ghz.computed_trace, "-1/2");

    let sep = DensityMatrix8D::separable_zero_state();
    let receipt_sep = audit_tripartite_ghz_witness("state_separable_zero", &sep).unwrap();
    assert_eq!(receipt_sep.status, "SEPARABLE_DEFECT");
    assert_eq!(receipt_sep.terminal_route, "SplitBrainRefusal");
    assert!(!receipt_sep.is_entangled);
    assert_eq!(receipt_sep.computed_trace, "0/1");
}

#[test]
fn test_nonabelian_anyon_f_matrix_involution_consistency() {
    let receipt_fib = audit_anyon_f_matrix(AnyonModel::Fibonacci);
    assert_eq!(receipt_fib.model, "FIBONACCI");
    assert_eq!(receipt_fib.status, "PENTAGON_CONSISTENT");
    assert!(receipt_fib.f_squared_is_identity);
    assert!(receipt_fib.involution_residual_exact_zero);

    let receipt_ising = audit_anyon_f_matrix(AnyonModel::Ising);
    assert_eq!(receipt_ising.model, "ISING");
    assert_eq!(receipt_ising.status, "PENTAGON_CONSISTENT");
    assert!(receipt_ising.f_squared_is_identity);
    assert!(receipt_ising.involution_residual_exact_zero);
}
