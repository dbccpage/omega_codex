//! # L065 — Conformal Field Theory
//! status: Coal
//! A CFT is a QFT with scale + conformal invariance. The fixed point of RG.
//! Central charge c measures degrees of freedom (c-theorem: c decreases under RG).
//! Virasoro algebra = the symmetry algebra of 2D CFTs.
//! Tower: down → l064 (RG fixed points), up → l066 (TQFT), l166 (MERA boundary = CFT)

/// Virasoro algebra: [Lₙ, Lₘ] = (n-m)L_{n+m} + c/12·n(n²-1)δ_{n+m,0}.
pub fn virasoro_bracket(n: i64, m: i64, lnm_coeff: f64, central_charge: f64) -> f64 {
    let commutator = (n - m) as f64 * lnm_coeff;
    let central = if n + m == 0 {
        central_charge / 12.0 * n as f64 * (n * n - 1) as f64
    } else {
        0.0
    };
    commutator + central
}

/// Conformal weight h: an operator transforms as O(z) = z^{-2h} O(1) under z → z.
/// Spin s = h - h̄. Scaling dimension Δ = h + h̄.
pub struct ConformalOperator {
    pub h: f64,
    pub h_bar: f64,
}
impl ConformalOperator {
    pub fn scaling_dim(&self) -> f64 {
        self.h + self.h_bar
    }
    pub fn spin(&self) -> f64 {
        self.h - self.h_bar
    }
    pub fn is_primary(&self) -> bool {
        self.h >= 0.0 && self.h_bar >= 0.0
    }
}

/// Central charge from free boson: c = 1. Free fermion: c = 1/2.
pub fn central_charge_free_boson() -> f64 {
    1.0
}
pub fn central_charge_free_fermion() -> f64 {
    0.5
}

/// Cardy formula: entropy of a CFT on a circle = S ≈ π√(c·L₀/3).
pub fn cardy_entropy(c: f64, l0: f64) -> f64 {
    std::f64::consts::PI * (c * l0 / 3.0).sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_virasoro_vanishes_for_n_eq_m() {
        // [Lₙ, Lₙ] = 0
        let result = virasoro_bracket(2, 2, 0.0, 1.0);
        assert!(result.abs() < 1e-10);
    }
}
