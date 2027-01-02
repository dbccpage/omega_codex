//! # Quantum Physics Cross-Lambda Integration Tests
//!
//! Verifies that the SM derivation pipeline composes correctly across lambdas:
//!
//! Tower composition chain (Python master_l1_derivation.py → Rust Tower):
//!   L028::fourier_born   (Born rule from ℓ¹, non-normal operator analysis)
//!   L028::gut_derivation_chain (sinc(π/6) → D → α_GUT → SM couplings)
//!   L058::bell_chsh_l1   (CHSH inequality from ℓ¹ coboundary)
//!   L058::double_slit_l1 (interference from coherent path summation)
//!   L059::qft             (discrete graph path integral)
//!
//! These tests verify CROSS-LAMBDA mathematical properties:
//!   - Born rule (L028) feeds into quantum walk (L059)
//!   - Interference (L058) arises from the same phase structure as path integral (L059)
//!   - Transport amplitude (L028::gut) derived from Haar uniqueness (L028::gut)
//!   - Classical limit (α=0) is consistent across all three lambdas

use anomalon_core::ascent::lambdas::l028::fourier_born::analyze_causal_shift;
use anomalon_core::ascent::lambdas::l028::gut_derivation_chain::{
    casimir_bridge, falsify_transport_alternatives, prove_haar_uniqueness, sinc_pi_6,
    transport_amplitude, unitarity_deficit,
};
use anomalon_core::ascent::lambdas::l058::bell_chsh_l1::run_chsh_test_suite;
use anomalon_core::ascent::lambdas::l058::double_slit_l1::{
    baseline_experiment, classical_limit_experiment,
};
use anomalon_core::ascent::lambdas::l059::qft::run_discrete_path_integral;

// ═══════════════════════════════════════════════════════════════════
// Test 1: Born Rule Consistency (L028 × L059)
// ═══════════════════════════════════════════════════════════════════
// The Born rule P=|ψ|² derived in L028::fourier_born must be consistent
// with the probability computation in L059's discrete path integral.

#[test]
fn cross_lambda_born_rule_consistency() {
    // L028: Born rule holds for normal DFT basis on C_4
    let shift_analysis = analyze_causal_shift(4);
    assert!(
        shift_analysis.born_holds_normal,
        "L028: Born rule must hold for normal basis"
    );

    // L059: Probabilities sum to 1 (Born rule normalization) in path integral
    let pi_result = run_discrete_path_integral(10, std::f64::consts::PI / 2.0);
    let total: f64 = pi_result.probabilities.iter().map(|&(_, p)| p).sum();
    assert!(
        (total - 1.0).abs() < 1e-6,
        "L059: Path integral probabilities must be Born-normalized: sum = {:.6}",
        total
    );

    // Cross-check: Both agree that non-trivial phase produces non-classical distribution
    assert!(
        pi_result.has_interference,
        "L059: Phase π/2 must produce interference (Born rule with complex amplitudes)"
    );
    assert!(
        shift_analysis.is_non_normal,
        "L028: Causal shift must be non-normal (source of complex amplitudes)"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Test 2: Classical Limit Consistency (L058 × L059)
// ═══════════════════════════════════════════════════════════════════
// α=0 must give classical behavior in BOTH L058 and L059.

#[test]
fn cross_lambda_classical_limit_consistent() {
    // L058: α=0 double-slit → no interference
    let ds_classical = classical_limit_experiment();
    assert!(
        !ds_classical.has_interference,
        "L058: Double-slit with α=0 must show no interference"
    );

    // L059: α=0 path integral → classical binomial walk
    let pi_classical = run_discrete_path_integral(10, 0.0);
    assert!(
        !pi_classical.has_interference,
        "L059: Path integral with α=0 must match classical walk"
    );
    assert!(
        pi_classical.amplitudes_real,
        "L059: α=0 must produce purely real amplitudes"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Test 3: Quantum Interference Consistency (L058 × L059)
// ═══════════════════════════════════════════════════════════════════
// Non-zero phase must produce interference in both lambdas.

#[test]
fn cross_lambda_interference_consistent() {
    // L058: Baseline double-slit shows interference
    let ds_quantum = baseline_experiment();
    assert!(
        ds_quantum.has_interference,
        "L058: Baseline double-slit must show interference"
    );

    // L059: Non-zero alpha shows interference
    let pi_quantum = run_discrete_path_integral(12, std::f64::consts::PI / 2.0);
    assert!(
        pi_quantum.has_interference,
        "L059: Path integral with α=π/2 must show interference"
    );

    // Both must have constructive AND destructive components
    assert!(
        ds_quantum.max_constructive > 0.0 && ds_quantum.max_destructive < 0.0,
        "L058: Interference must have both constructive and destructive"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Test 4: Transport Amplitude Chain (L028 internal consistency)
// ═══════════════════════════════════════════════════════════════════
// sinc(π/6) = 3/π derived analytically must match Haar averaging numerically.

#[test]
fn cross_lambda_transport_amplitude_chain() {
    // Step 1: Analytical sinc(π/6) = 3/π
    let sinc = sinc_pi_6();
    assert!(sinc.agrees, "Analytical sinc(π/6) must match numerical");

    // Step 2: N=3 maximizes transport amplitude
    let (a_3, _) = transport_amplitude(3);
    let (a_4, _) = transport_amplitude(4);
    let (a_5, _) = transport_amplitude(5);
    assert!(
        a_3 > a_4 && a_4 > a_5,
        "Transport amplitude must be maximized at N=3"
    );

    // Step 3: Haar average gives sinc(π/6) = 3/π
    let haar = prove_haar_uniqueness(10000, 2.0);
    assert!(
        haar.haar_matches_sinc,
        "Haar average must give sinc(π/6): got {:.6}",
        haar.haar_amplitude
    );

    // Step 4: All alternatives falsified
    let falsification = falsify_transport_alternatives(10000);
    assert!(
        falsification.all_alternatives_falsified,
        "Midpoint/RMS/geometric must all be falsified"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Test 5: Bell Inequality (L058 standalone verification)
// ═══════════════════════════════════════════════════════════════════
// CHSH suite must detect quantum advantage and Tsirelson bound.

#[test]
fn cross_lambda_bell_chsh_suite() {
    let suite = run_chsh_test_suite();

    // All ring sizes violate classical bound S > 2
    assert!(
        suite.all_violate_classical,
        "CHSH: all ring sizes must violate classical bound"
    );

    // No result exceeds Tsirelson bound S ≤ 2√2
    assert!(
        suite.none_exceed_tsirelson,
        "CHSH: Tsirelson bound must be respected"
    );

    // Large-N convergence to Tsirelson bound
    assert!(
        suite.large_n_converges,
        "CHSH: large-N results must converge to Tsirelson bound"
    );
}

// ═══════════════════════════════════════════════════════════════════
// Test 6: Full SM Derivation Sanity (L028 gut_derivation_chain)
// ═══════════════════════════════════════════════════════════════════
// The complete sinc → D → α_edge → α_GUT chain must be internally consistent.

#[test]
fn cross_lambda_sm_derivation_sanity() {
    // D eigenvalue must be 1 - 9/π² ≈ 0.0881
    let d = unitarity_deficit();
    let expected_d = 1.0 - 9.0 / (std::f64::consts::PI * std::f64::consts::PI);
    assert!(
        (d.d_eigenvalue - expected_d).abs() < 1e-10,
        "D eigenvalue must be 1 - 9/π²: got {:.10}",
        d.d_eigenvalue
    );

    // 1/α_edge = π²/(π²-9) ≈ 11.35 (from unitarity_deficit result)
    assert!(
        (d.alpha_edge_inv - 11.35).abs() < 0.1,
        "1/α_edge must be ≈ 11.35: got {:.4}",
        d.alpha_edge_inv
    );

    // Casimir ratio = 9/4 exactly (SU(3) uniqueness)
    let cb = casimir_bridge();
    assert!(
        (cb.casimir_ratio - 2.25).abs() < 1e-12,
        "Casimir ratio must be exactly 9/4"
    );

    // 1/α_GUT ≈ 25.54
    assert!(
        (cb.alpha_gut_inv - 25.54).abs() < 0.1,
        "1/α_GUT must be ≈ 25.54: got {:.4}",
        cb.alpha_gut_inv
    );
}
