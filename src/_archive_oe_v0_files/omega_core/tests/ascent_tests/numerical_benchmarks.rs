//! # Professor's Numerical Methods Benchmark
//!
//! Cross-Lambda composition tests verifying tower coherence across:
//! deterministic ODEs, stochastic SDEs, PDE discretization, Monte Carlo, spectral analysis.

use anomalon_core::ascent::lambdas::l019_3::brownian::langevin_double_well;
use anomalon_core::ascent::lambdas::l019_4::numerical::*;

// ─── #1: Forward Euler decay ───

#[test]
fn benchmark_forward_euler_decay() {
    let path = forward_euler(1.0, |x, _t| -x, 0.1, 10);
    assert!((path[10] - 0.3487).abs() < 0.001);
    assert!((path[10] - (-1.0_f64).exp()).abs() < 0.02);
}

// ─── #2: RK4 accuracy ───

#[test]
fn benchmark_rk4_accuracy() {
    let path = rk4(1.0, |x, _t| -x, 0.1, 10);
    let exact = (-1.0_f64).exp();
    let error = (path[10] - exact).abs();
    assert!(error < 1e-4, "RK4 error={{:.2e}}", error);

    let euler = forward_euler(1.0, |x, _t| -x, 0.1, 10);
    assert!(error < (euler[10] - exact).abs() * 0.01);
}

// ─── #3: Heat equation PDE decay ───

#[test]
fn benchmark_heat_equation() {
    use std::f64::consts::PI;
    let n_x = 50;
    let dx = 2.0 / (n_x + 1) as f64;
    let dt = 0.4 * dx * dx;
    let initial: Vec<f64> = (1..=n_x)
        .map(|i| (PI * (-1.0 + i as f64 * dx)).sin())
        .collect();

    let t_final = 0.01;
    let n_time = (t_final / dt).ceil() as usize;
    let u = heat_equation_1d(&initial, dx, dt, n_time);

    let decay = (-PI * PI * t_final).exp();
    let peak_i = initial.iter().cloned().fold(0.0_f64, f64::max);
    let peak_f = u.iter().cloned().fold(0.0_f64, f64::max);
    assert!((peak_f / peak_i - decay).abs() < 0.05);
}

// ─── #4: Spectral gap from Langevin trajectories ───

#[test]
fn benchmark_spectral_gap() {
    let path = langevin_double_well(1.0, 3.0, 0.001, 200_000, 42);
    let (transition, _v) = trajectory_to_markov(&path, 20, -3.0, 3.0);
    let eigs = transition_laplacian_eigenvalues(&transition, 4);

    assert!(eigs[0].abs() < 0.05, "λ₀={{}}", eigs[0]);
    if eigs.len() >= 3 {
        assert!(eigs[1] < eigs[2], "λ₁={{}} should < λ₂={{}}", eigs[1], eigs[2]);
    }
}

// ─── #5: Monte Carlo ∫x²dx = 1/3 ───

#[test]
fn benchmark_monte_carlo_integral() {
    let (mean, stderr) = monte_carlo_integrate(|x| x * x, 10000, 42);
    assert!((mean - 1.0 / 3.0).abs() < 0.02, "MC={{}}", mean);
    assert!(stderr < 0.01);
}

// ─── #6: OU stationary Var = σ²/2θ ───

#[test]
fn benchmark_ou_stationary() {
    let (mean, var, theo) = ou_stationary_check(1.0, 1.0, 0.005, 2000, 2000);
    assert!(mean.abs() < 0.15, "mean={{}}", mean);
    assert!((var - theo).abs() < 0.15, "var={{:.3}} theo={{:.3}}", var, theo);
}
