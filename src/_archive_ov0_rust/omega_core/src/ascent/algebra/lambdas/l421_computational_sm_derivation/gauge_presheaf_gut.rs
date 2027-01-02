//! --- yaml
//! title: gauge_presheaf_gut
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + Gauge Theory + Spectral Selection
//! substrate: Rust
//! ---
//! L028_v2 — Presheaf RG + Spectral Selector Engine

use std::f64::consts::PI;

#[derive(Debug, Clone, Copy)]
pub enum ScaleNode {
    EM,
    EW,
    SM,
    GUT,
}

#[derive(Debug, Clone)]
pub struct Edge {
    pub from: ScaleNode,
    pub to: ScaleNode,
    pub defect: f64,
}

#[derive(Debug)]
pub struct ModelScore {
    pub total_l1: f64,
    pub spectral_penalty: f64,
    pub combined_score: f64,
    pub convergence_energy: f64,
    pub spectrum: Vec<f64>,
}

// -----------------------------
// RG FLOW
// -----------------------------

pub struct Beta {
    pub b1: f64,
    pub b2: f64,
    pub b3: f64,
}

impl Beta {
    pub fn sm() -> Self {
        Self {
            b1: 41.0 / 10.0,
            b2: -19.0 / 6.0,
            b3: -7.0,
        }
    }

    pub fn mssm() -> Self {
        Self {
            b1: 33.0 / 5.0,
            b2: 1.0,
            b3: -3.0,
        }
    }
}

pub struct Alpha {
    pub a1: f64,
    pub a2: f64,
    pub a3: f64,
}

impl Alpha {
    pub fn at_mz() -> Self {
        Self {
            a1: 59.0,
            a2: 29.6,
            a3: 8.5,
        }
    }
}

fn rg_step(b: &Beta, a: &Alpha, t: f64) -> Alpha {
    let k = 1.0 / (2.0 * PI);
    Alpha {
        a1: a.a1 - b.b1 * k * t,
        a2: a.a2 - b.b2 * k * t,
        a3: a.a3 - b.b3 * k * t,
    }
}

// -----------------------------
// DEFECT (ℓ¹)
// -----------------------------

fn coupling_defect(a: &Alpha) -> f64 {
    (a.a1 - a.a2).abs() + (a.a2 - a.a3).abs() + (a.a3 - a.a1).abs()
}

fn scan_convergence(beta: &Beta) -> (f64, f64, f64) {
    let a0 = Alpha::at_mz();

    let (best_defect, best_t) = (0..1000)
        .map(|i| {
            let t = (i as f64 / 1000.0) * 33.0; // scale scan
            let a = rg_step(beta, &a0, t);
            let d = coupling_defect(&a);
            (d, t)
        })
        .min_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(std::cmp::Ordering::Equal))
        .unwrap_or((f64::MAX, 0.0));

    let energy = 91.2 * best_t.exp();
    (best_defect, energy, best_t)
}

// -----------------------------
// TRANSPORT OPERATOR (L1 MATRIX)
// -----------------------------

fn effective_coupling(a: &Alpha) -> f64 {
    let g1 = 1.0 / a.a1;
    let g2 = 1.0 / a.a2;
    let g3 = 1.0 / a.a3;
    (g1 + g2 + g3) / 3.0
}

fn normalize_coupling(g: f64) -> f64 {
    let c = g / (1.0 + g);
    0.5 * c
}

fn build_l1_operator(n: usize, coupling: f64) -> Vec<Vec<f64>> {
    (0..n)
        .map(|i| {
            let left = (i + n - 1) % n;
            let right = (i + 1) % n;
            (0..n)
                .map(|j| {
                    if j == i {
                        1.0 - 2.0 * coupling
                    } else if j == left || j == right {
                        coupling
                    } else {
                        0.0
                    }
                })
                .collect()
        })
        .collect()
}

fn power_iteration(mat: &[Vec<f64>], steps: usize) -> f64 {
    let n = mat.len();
    let mut v = vec![1.0; n];

    // Power iteration: v <- M*v / ||M*v||_1
    (0..steps).for_each(|_| {
        // Matrix-vector multiply: new_v[i] = sum_j mat[i][j] * v[j]
        let new_v: Vec<f64> = mat
            .iter()
            .map(|row| row.iter().zip(v.iter()).map(|(mij, vj)| mij * vj).sum())
            .collect();

        // L1 normalization
        let norm: f64 = new_v.iter().map(|x| x.abs()).sum();
        if norm > 0.0 {
            v.iter_mut()
                .zip(new_v.iter())
                .for_each(|(vi, &new_vi)| *vi = new_vi / norm);
        }
    });

    // Rayleigh quotient: (v^T M v) / (v^T v)
    let (num, den) = mat
        .iter()
        .zip(v.iter())
        .fold((0.0, 0.0), |(num, den), (row, &vi)| {
            let mv_i: f64 = row.iter().zip(v.iter()).map(|(mij, vj)| mij * vj).sum();
            (num + vi * mv_i, den + vi * vi)
        });

    if den.abs() > 1e-15 {
        num / den
    } else {
        0.0
    }
}

fn l1_spectrum_from_rg(beta: &Beta, t: f64) -> Vec<f64> {
    let a = rg_step(beta, &Alpha::at_mz(), t);
    let g_eff = effective_coupling(&a);
    let coupling = normalize_coupling(g_eff);

    let mat = build_l1_operator(64, coupling);
    let l1 = power_iteration(&mat, 50);

    let l2 = 1.0 - coupling;
    let l3 = coupling;

    vec![l1, l2, l3]
}

// -----------------------------
// SPECTRAL STABILITY
// -----------------------------

fn spectral_penalty(eigs: &[f64]) -> f64 {
    eigs.iter().map(|λ| (λ.abs() - 1.0).abs()).sum()
}

// -----------------------------
// MASTER EVALUATION
// -----------------------------

pub fn evaluate_model(beta: &Beta) -> ModelScore {
    let (defect, energy, best_t) = scan_convergence(beta);

    let total_l1 = defect;
    let spectrum = l1_spectrum_from_rg(beta, best_t);
    let spec_penalty = spectral_penalty(&spectrum);

    ModelScore {
        total_l1,
        spectral_penalty: spec_penalty,
        combined_score: total_l1 + spec_penalty,
        convergence_energy: energy,
        spectrum,
    }
}

pub fn proton_lifetime(m_gut: f64, alpha_gut_inv: f64) -> f64 {
    let alpha = 1.0 / alpha_gut_inv;
    m_gut.powi(4) / alpha.powi(2)
}

// -----------------------------
// TESTS
// -----------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn evaluate_and_print_sm_vs_mssm() {
        let sm = evaluate_model(&Beta::sm());
        let mssm = evaluate_model(&Beta::mssm());

        println!("=== SM Selection Run ===");
        println!("{:#?}", sm);

        println!("=== MSSM Selection Run ===");
        println!("{:#?}", mssm);

        assert!(
            mssm.total_l1 < sm.total_l1,
            "MSSM must have better coupling convergence ℓ¹ defect"
        );
    }

    #[test]
    fn score_is_nonnegative() {
        let res = evaluate_model(&Beta::sm());
        assert!(res.combined_score >= 0.0);
    }
}
