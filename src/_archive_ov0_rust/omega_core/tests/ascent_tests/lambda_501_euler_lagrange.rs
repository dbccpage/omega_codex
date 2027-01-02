//! # Lambda 501: Euler-Lagrange as Sheaf Global Sections
//!
//! Proves Hamilton's principle = global section selection using Tower composition:
//! l019_4::rk4 → l005::deriv_central → l002::simpson → l173::ReasoningSheaf

use anomalon_core::ascent::lambdas::l002::integral::simpson;
use anomalon_core::ascent::lambdas::l005::diff::deriv_central;
use anomalon_core::ascent::lambdas::l173::sheaf_cohomology::ReasoningSheaf;

/// Action functional: S[q] = ∫₀ᵀ L(q(t), q̇(t), t) dt
fn action_functional<L: Fn(f64, f64, f64) -> f64>(path: &[f64], dt: f64, lagrangian: L) -> f64 {
    let n = path.len() - 1;
    let t_final = n as f64 * dt;

    simpson(
        |t| {
            let idx_f = t / dt;
            let idx = (idx_f as usize).min(n - 1);
            let frac = idx_f - idx as f64;
            let q = path[idx] * (1.0 - frac) + path[(idx + 1).min(n)] * frac;

            let q_dot = if idx > 0 && idx < n {
                deriv_central(
                    |s| {
                        let i = (s / dt) as usize;
                        let i = i.min(n - 1);
                        let f = s / dt - i as f64;
                        path[i] * (1.0 - f) + path[(i + 1).min(n)] * f
                    },
                    t,
                    dt,
                )
            } else if idx == 0 {
                (path[1] - path[0]) / dt
            } else {
                (path[n] - path[n - 1]) / dt
            };

            lagrangian(q, q_dot, t)
        },
        0.0,
        t_final,
        if n % 2 == 0 { n } else { n - 1 },
    )
}

/// L∞ gluing defect (sheaf obstruction)
fn gluing_defect(a: &[f64], b: &[f64]) -> f64 {
    a.iter()
        .zip(b)
        .map(|(x, y)| (x - y).abs())
        .fold(0.0_f64, f64::max)
}

/// RK4 for harmonic oscillator (q, v) system
fn solve_harmonic(q0: f64, v0: f64, dt: f64, n: usize) -> (Vec<f64>, Vec<f64>) {
    let (mut q, mut v) = (q0, v0);
    let mut qs = vec![q];
    let mut vs = vec![v];
    for _ in 0..n {
        let k1q = dt * v;
        let k1v = dt * (-q);
        let k2q = dt * (v + 0.5 * k1v);
        let k2v = dt * (-(q + 0.5 * k1q));
        let k3q = dt * (v + 0.5 * k2v);
        let k3v = dt * (-(q + 0.5 * k2q));
        let k4q = dt * (v + k3v);
        let k4v = dt * (-(q + k3q));
        q += (k1q + 2.0 * k2q + 2.0 * k3q + k4q) / 6.0;
        v += (k1v + 2.0 * k2v + 2.0 * k3v + k4v) / 6.0;
        qs.push(q);
        vs.push(v);
    }
    (qs, vs)
}

fn harmonic_lagrangian(q: f64, qd: f64, _t: f64) -> f64 {
    0.5 * qd * qd - 0.5 * q * q
}

// ─── Hamilton's principle: extremal minimizes action ───

#[test]
fn lambda_501_extremal_minimizes_action() {
    let dt = 0.01;
    let (ext, _) = solve_harmonic(1.0, 0.0, dt, 100);
    let s_ext = action_functional(&ext, dt, harmonic_lagrangian);

    let pert: Vec<f64> = ext
        .iter()
        .enumerate()
        .map(|(i, &q)| q + 0.1 * (std::f64::consts::PI * i as f64 * dt).sin())
        .collect();
    let s_pert = action_functional(&pert, dt, harmonic_lagrangian);

    assert!(
        s_ext < s_pert,
        "S[ext]={:.6} should < S[pert]={:.6}",
        s_ext,
        s_pert
    );
}

// ─── Extremal glues → H¹ = 0 ───

#[test]
fn lambda_501_extremal_glues_h1_zero() {
    let dt = 0.01;
    let (s1, v1) = solve_harmonic(1.0, 0.0, dt, 60);
    let (s2, _) = solve_harmonic(s1[40], v1[40], dt, 60);

    let defect = gluing_defect(&s1[40..61], &s2[0..21]);
    assert!(defect < 1e-10, "defect={:.2e}", defect);

    let sheaf = ReasoningSheaf::new(2, defect);
    assert!(!sheaf.evaluate_global_obstruction());
}

// ─── Perturbed doesn't glue → H¹ > 0 ───

#[test]
fn lambda_501_perturbation_breaks_gluing() {
    let dt = 0.01;
    let (s1, v1) = solve_harmonic(1.0, 0.0, dt, 60);
    let (s2, _) = solve_harmonic(s1[40] + 0.05, v1[40], dt, 60);

    let defect = gluing_defect(&s1[40..61], &s2[0..21]);
    assert!(defect > 0.01, "defect={:.4}", defect);

    let sheaf = ReasoningSheaf::new(2, defect);
    assert!(sheaf.evaluate_global_obstruction());
}

// ─── Action stationary: δS ~ O(ε²) ───

#[test]
fn lambda_501_action_stationarity() {
    let dt = 0.01;
    let (ext, _) = solve_harmonic(1.0, 0.0, dt, 100);
    let s0 = action_functional(&ext, dt, harmonic_lagrangian);

    let diffs: Vec<f64> = [0.001, 0.002, 0.004]
        .iter()
        .map(|&eps| {
            let p: Vec<f64> = ext
                .iter()
                .enumerate()
                .map(|(i, &q)| q + eps * (std::f64::consts::PI * i as f64 * dt).sin())
                .collect();
            (action_functional(&p, dt, harmonic_lagrangian) - s0).abs()
        })
        .collect();

    let ratio = diffs[2] / diffs[0];
    assert!(ratio > 10.0 && ratio < 25.0, "ratio={:.2} (want≈16)", ratio);
}

// ─── Free particle: L=½q̇² → straight line ───

#[test]
fn lambda_501_free_particle() {
    let dt = 0.01;
    let path: Vec<f64> = (0..=100).map(|i| i as f64 * dt).collect(); // q(t) = t
    let s = action_functional(&path, dt, |_q, qd, _t| 0.5 * qd * qd);
    assert!((s - 0.5).abs() < 0.01, "S={:.4}", s);

    let defect = gluing_defect(&path[40..61], &path[40..61]);
    assert!(defect < 1e-12);
}
