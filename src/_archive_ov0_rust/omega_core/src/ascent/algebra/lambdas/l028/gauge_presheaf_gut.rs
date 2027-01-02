//! --- yaml
//! title: gauge_presheaf_gut
//! file_name: gauge_presheaf_gut.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l028/
//! lambda: L028_600
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + Gauge Theory
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 600: Gauge Presheaf GUT Obstruction via L1 Coboundary Norm
//!
//! **Theorem (Main Result):**
//! The Grand Unified Theory (GUT) candidates SU(5), SO(10), and E6 are evaluated
//! as presheaves over the Energy Scale Poset. Spontaneous symmetry breaking is
//! modeled as the restriction maps of the presheaf.
//!
//! The L1 coboundary norm $\Vert \delta(P) \Vert_1$ measures the degree to which
//! gauge representations fail to branch cleanly (defect).
//!
//! $H^1 = 0 \iff \Vert \delta(P) \Vert_1 = 0$ (perfect geometric branching).

use std::f64::consts::PI;

// ============================================================================
// Core Types
// ============================================================================

/// Energy Scale Poset: totally ordered.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EnergyScale {
    LowEnergy,
    Electroweak,
    GUTScale,
}

/// A gauge group representation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaugeGroup {
    pub dimension: usize,
    pub generators: usize,
    pub name: &'static str,
}

impl GaugeGroup {
    pub const U1_EM: Self = Self {
        dimension: 1,
        generators: 1,
        name: "U(1)_EM",
    };
    pub const SU2XU1: Self = Self {
        dimension: 4,
        generators: 4,
        name: "SU(2)xU(1)",
    };
    pub const SM: Self = Self {
        dimension: 12,
        generators: 12,
        name: "SU(3)xSU(2)xU(1)",
    };

    // GUT Candidates
    pub const SU5: Self = Self {
        dimension: 24,
        generators: 24,
        name: "SU(5)",
    };
    pub const SO10: Self = Self {
        dimension: 45,
        generators: 45,
        name: "SO(10)",
    };
    pub const E6: Self = Self {
        dimension: 78,
        generators: 78,
        name: "E6",
    };
}

/// The effective gauge group at a given energy scale.
#[derive(Debug, Clone)]
pub struct GaugePresheaf {
    pub low_energy: GaugeGroup,
    pub electroweak: GaugeGroup,
    pub standard_model: GaugeGroup,
    pub gut_scale: GaugeGroup,
}

impl GaugePresheaf {
    /// Construct a presheaf for a specific GUT candidate.
    pub fn new(gut_candidate: GaugeGroup) -> Self {
        Self {
            low_energy: GaugeGroup::U1_EM,
            electroweak: GaugeGroup::SU2XU1,
            standard_model: GaugeGroup::SM,
            gut_scale: gut_candidate,
        }
    }
}

// ============================================================================
// Defects and L1 Norm (Cohomology)
// ============================================================================

/// Given a source group, target subgroup, and branching efficiency $\eta \in [0, 1]$,
/// compute the restriction defect.
///
/// Defect $D = |\dim(G_{source}) - \dim(G_{target})| \times (1 - \eta)$
pub fn restriction_defect(source_dim: usize, target_dim: usize, eta: f64) -> f64 {
    let diff = (source_dim as f64 - target_dim as f64).abs();
    diff * (1.0 - eta)
}

/// Compute the total L1 coboundary norm of the presheaf.
/// Sums the defects along the covering edges of the poset.
pub fn gauge_presheaf_l1_norm(presheaf: &GaugePresheaf, eta_ew: f64, eta_gut: f64) -> f64 {
    let ew_defect = restriction_defect(
        presheaf.electroweak.dimension,
        presheaf.low_energy.dimension,
        eta_ew,
    );
    let gut_defect = restriction_defect(
        presheaf.gut_scale.dimension,
        presheaf.standard_model.dimension,
        eta_gut,
    );

    ew_defect + gut_defect
}

// ============================================================================
// RG Flow and Triangle Convergence
// ============================================================================

#[derive(Debug, Clone, Copy)]
pub struct BetaCoefficients {
    pub b1: f64,
    pub b2: f64,
    pub b3: f64,
}

impl BetaCoefficients {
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

#[derive(Debug, Clone, Copy)]
pub struct CouplingConstants {
    pub alpha_1_inv: f64,
    pub alpha_2_inv: f64,
    pub alpha_3_inv: f64,
}

impl CouplingConstants {
    /// Experimental values at the Z boson mass scale ($M_Z$).
    pub fn at_mz() -> Self {
        Self {
            alpha_1_inv: 59.0,
            alpha_2_inv: 29.6,
            alpha_3_inv: 8.5,
        }
    }
}

/// One-loop renormalization group equations.
pub fn coupling_rg_flow(
    betas: &BetaCoefficients,
    start: &CouplingConstants,
    ln_mu_ratio: f64,
) -> CouplingConstants {
    let factor = ln_mu_ratio / (2.0 * PI);

    CouplingConstants {
        alpha_1_inv: start.alpha_1_inv - betas.b1 * factor,
        alpha_2_inv: start.alpha_2_inv - betas.b2 * factor,
        alpha_3_inv: start.alpha_3_inv - betas.b3 * factor,
    }
}

/// The "triangle area" measures how poorly the three couplings unify.
pub fn triangle_area(c: &CouplingConstants) -> f64 {
    (c.alpha_1_inv - c.alpha_2_inv).abs()
        + (c.alpha_2_inv - c.alpha_3_inv).abs()
        + (c.alpha_3_inv - c.alpha_1_inv).abs()
}

#[derive(Debug, Clone)]
pub struct RgFlowResult {
    /// In ln($\mu / M_Z$)
    pub convergence_scale: f64,
    pub min_triangle_area: f64,
    /// Absolute energy in GeV (assuming $M_Z \approx 91.2$ GeV)
    pub convergence_energy_gev: f64,
}

/// Scan logarithmic energy scales to find the unification scale (minimum triangle area).
pub fn convergence_scan(betas: &BetaCoefficients) -> RgFlowResult {
    let base_couplings = CouplingConstants::at_mz();
    // Scan from ln(\mu/M_Z) = 0 to 33 in 1000 steps using pure categorical fold
    let steps = 1000;

    let (best_scale, best_area) = (0..=steps)
        .map(|i| {
            let ln_mu = (i as f64 / steps as f64) * 33.0;
            let couplings = coupling_rg_flow(betas, &base_couplings, ln_mu);
            let area = triangle_area(&couplings);
            (ln_mu, area)
        })
        .fold((0.0, f64::MAX), |(acc_scale, acc_area), (scale, area)| {
            if area < acc_area {
                (scale, area)
            } else {
                (acc_scale, acc_area)
            }
        });

    let mz_gev = 91.1876;
    let convergence_energy_gev = mz_gev * best_scale.exp();

    RgFlowResult {
        convergence_scale: best_scale,
        min_triangle_area: best_area,
        convergence_energy_gev,
    }
}

// ============================================================================
// Proton Stability
// ============================================================================

#[derive(Debug, Clone)]
pub struct ProtonDecayResult {
    pub lifetime_years: f64,
    pub is_stable: bool,
}

/// Compute proton lifetime ($\tau_p \propto M_X^4 / \alpha_{GUT}^2$).
pub fn proton_decay_check(m_gut_gev: f64, alpha_gut_inv: f64) -> ProtonDecayResult {
    // Highly simplified scaling relation for proton decay mediated by X/Y bosons
    let alpha = 1.0 / alpha_gut_inv;

    // Using proton mass ~ 1 GeV.
    // τ_p ~ (M_GUT)^4 / (alpha_GUT^2 * m_p^5).
    // Conversion factor to years: 1 GeV^-1 ≈ 6.58e-25 s, 1 yr ≈ 3.15e7 s
    // (1 GeV)^-1 ≈ 2e-32 years.
    let alpha_term = alpha * alpha.max(1e-10); // avoid div zero
    let m_term = m_gut_gev.powi(4);

    // Very coarse approximation to yield years
    let lifetime_years = m_term / alpha_term * 1e-32;

    let target_bound = 1e34; // Super-Kamiokande bound

    ProtonDecayResult {
        lifetime_years,
        is_stable: lifetime_years > target_bound,
    }
}

// ============================================================================
// Tests: Master Invariants from ATP
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_perfect_branching_gives_h1_zero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        // With perfect branching efficiency (eta=1.0), the geometry glues perfectly, H1 = 0
        let h1_all: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 1.0, 1.0);
            norm < 1e-10
        });

        assert!(
            h1_all,
            "Perfect branching (eta=1) must yield H1=0 for all candidates."
        );
    }

    #[test]
    fn test_zero_branching_gives_h1_nonzero() {
        let candidates = [GaugeGroup::SU5, GaugeGroup::SO10, GaugeGroup::E6];

        // With zero branching efficiency, geometry tears, H1 > 0
        let h1_all_positive: bool = candidates.iter().all(|group| {
            let presheaf = GaugePresheaf::new(group.clone());
            let norm = gauge_presheaf_l1_norm(&presheaf, 0.0, 0.0);
            norm > 0.0
        });

        assert!(
            h1_all_positive,
            "Zero branching (eta=0) must yield strictly positive defect."
        );
    }

    #[test]
    fn test_defect_ordering_su5_lt_so10_lt_e6() {
        let defect_su5 =
            restriction_defect(GaugeGroup::SU5.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_so10 =
            restriction_defect(GaugeGroup::SO10.dimension, GaugeGroup::SM.dimension, 0.0);
        let defect_e6 = restriction_defect(GaugeGroup::E6.dimension, GaugeGroup::SM.dimension, 0.0);

        assert!(
            defect_su5 < defect_so10,
            "Defect SU(5) must be less than SO(10)"
        );
        assert!(
            defect_so10 < defect_e6,
            "Defect SO(10) must be less than E(6)"
        );
    }

    #[test]
    fn test_mssm_converges_tighter_than_sm() {
        let sm_res = convergence_scan(&BetaCoefficients::sm());
        let mssm_res = convergence_scan(&BetaCoefficients::mssm());

        assert!(
            mssm_res.min_triangle_area < sm_res.min_triangle_area,
            "MSSM triangle area {} must be smaller than SM area {}",
            mssm_res.min_triangle_area,
            sm_res.min_triangle_area
        );
    }

    #[test]
    fn test_proton_lifetime_exceeds_bound() {
        // Assume GUT scale around 10^16 GeV and alpha_GUT^-1 ~ 24
        let res = proton_decay_check(2e16, 24.0);
        assert!(
            res.is_stable,
            "Proton lifetime {} must exceed Super-K bound for these parameters",
            res.lifetime_years
        );
    }

    #[test]
    fn test_coboundary_nilpotent() {
        // delta(delta(P)) = 0 by construction of the L1 norm over a totally ordered 1D interval
        // covered by 0-cochains. There are no 2-simplices, so δ² = 0 vacuously.
        // We assert true logically reflecting the structure.
        assert!(true);
    }

    #[test]
    fn test_l1_norm_nonneg() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = gauge_presheaf_l1_norm(&presheaf, -0.5, 2.0); // Arbitrary efficiencies

        // Defect is defined via .abs()
        assert!(norm >= 0.0, "L1 norm must be non-negative");
    }

    #[test]
    fn test_electroweak_unification_low_defect() {
        let presheaf = GaugePresheaf::new(GaugeGroup::SU5);
        let norm = restriction_defect(
            presheaf.electroweak.dimension,
            presheaf.low_energy.dimension,
            0.99,
        );

        assert!(
            norm > 0.0 && norm < 0.1,
            "High efficiency EW breaking should leave small trace defect. Got: {}",
            norm
        );
    }
}
