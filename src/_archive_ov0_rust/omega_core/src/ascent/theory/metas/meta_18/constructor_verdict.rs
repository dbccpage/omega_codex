//! --- yaml
//! title: constructor_verdict
//! file_name: constructor_verdict.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l084/constructor_verdict.rs
//! lambda: L084
//! tower_address: ascent/lambdas/l084/constructor_verdict.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! description: >
//!   Constructor Task evaluation using ONLY experimentally verified
//!   thermodynamic and information-theoretic bounds. No conjectures.
//!
//!   Bound 1: Landauer's principle (1961, experimentally verified Bérut et al. 2012)
//!     - Erasing one bit costs ≥ k_B T ln 2 energy (joules).
//!     - Source: Landauer, R. (1961). IBM J. Res. Dev. 5(3), 183–191.
//!     - Experimental: Bérut et al. (2012). Nature 483, 187–189.
//!
//!   Bound 2: Bekenstein bound (1973, derived from black hole thermodynamics)
//!     - A region of radius R containing energy E stores at most
//!       2πRE / (ℏc ln 2) bits.
//!     - Source: Bekenstein, J. D. (1973). Phys. Rev. D 7, 2333.
//!     - The holographic bound (Bousso 2002) gives the area form:
//!       N_max = A c³ / (4 G ℏ ln 2) bits for a surface of area A.
//!
//!   This module does NOT encode:
//!     - Any claim that ℓ¹ norm equals free energy
//!     - Any claim about gravity as computation
//!     - Any conjecture from Autopoietic Cohomology §3
//!     - Any unverified relationship between stable norm and QMC variance
//! ---

use serde::{Deserialize, Serialize};

// ============================================================
// Physical Constants (NIST CODATA 2018, SI redefinition 2019)
// ============================================================

/// Boltzmann constant (exact by SI 2019 definition), J/K.
pub const K_B: f64 = 1.380_649e-23;

/// Reduced Planck constant (exact by SI 2019 definition), J·s.
pub const HBAR: f64 = 1.054_571_817e-34;

/// Speed of light in vacuum (exact by SI definition), m/s.
pub const C_LIGHT: f64 = 299_792_458.0;

/// Gravitational constant (CODATA 2018), m³/(kg·s²).
/// Relative uncertainty: 2.2e-5. This is the least precise constant here.
pub const G_NEWTON: f64 = 6.674_30e-11;

/// Planck length: sqrt(ℏG/c³), m.
pub const L_PLANCK: f64 = 1.616_255e-35;

/// ln(2), precomputed.
const LN2: f64 = core::f64::consts::LN_2;

// ============================================================
// Constructor Task
// ============================================================

/// A constructor task: storing or processing N bits in a physical substrate
/// characterized by temperature T, bounding radius R, and available energy E.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstructorTask {
    /// Number of bits the task requires storing/processing.
    pub n_bits: u64,
    /// Temperature of the substrate in Kelvin.
    pub temperature_k: f64,
    /// Bounding radius of the physical region in meters.
    pub radius_m: f64,
    /// Total energy available in the region in Joules.
    pub energy_j: f64,
}

// ============================================================
// Constructor Verdict
// ============================================================

/// The outcome of evaluating a constructor task against fundamental bounds.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Verdict {
    /// Task is possible: both bounds are satisfied.
    Possible,
    /// Task is impossible: Landauer bound violated.
    /// The substrate lacks sufficient energy to erase/write the required bits.
    LandauerViolation {
        /// Energy required by Landauer (J).
        energy_required_j: f64,
        /// Energy available (J).
        energy_available_j: f64,
        /// The ratio E_required / E_available. When > 1.0, task is impossible.
        deficit_ratio: f64,
    },
    /// Task is impossible: Bekenstein bound violated.
    /// The required information exceeds the holographic capacity of the region.
    BekensteinViolation {
        /// Bits required.
        bits_required: u64,
        /// Maximum bits the region can hold (Bekenstein).
        bits_capacity: f64,
        /// The ratio N_required / N_capacity. When > 1.0, task is impossible.
        deficit_ratio: f64,
    },
    /// Task is impossible: BOTH bounds violated simultaneously.
    /// This is the singularity condition — the data density exceeds
    /// the causal area. The geometry cannot support the section.
    DualViolation {
        /// Landauer deficit ratio (E_required / E_available).
        landauer_deficit: f64,
        /// Bekenstein deficit ratio (N_required / N_capacity).
        bekenstein_deficit: f64,
    },
}

/// Full evaluation result with computed intermediate values.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstructorEvaluation {
    /// The input task.
    pub task: ConstructorTask,
    /// The verdict.
    pub verdict: Verdict,
    /// Landauer minimum energy to write N bits at temperature T (J).
    pub landauer_floor_j: f64,
    /// Bekenstein maximum bits storable in sphere of radius R with energy E.
    pub bekenstein_ceiling_bits: f64,
    /// Holographic maximum bits for the bounding area (area form).
    pub holographic_ceiling_bits: f64,
}

// ============================================================
// Evaluation Functions
// ============================================================

/// Compute the Landauer energy floor: minimum energy to erase N bits.
///
/// Formula: E_min = N × k_B × T × ln(2)
///
/// Source: Landauer (1961), experimentally verified Bérut et al. (2012).
pub fn landauer_floor(n_bits: u64, temperature_k: f64) -> f64 {
    (n_bits as f64) * K_B * temperature_k * LN2
}

/// Compute the Bekenstein information bound: maximum bits in a sphere.
///
/// Formula: N_max = 2πRE / (ℏc ln 2)
///
/// Source: Bekenstein (1973). Phys. Rev. D 7, 2333.
pub fn bekenstein_bound(radius_m: f64, energy_j: f64) -> f64 {
    (2.0 * core::f64::consts::PI * radius_m * energy_j) / (HBAR * C_LIGHT * LN2)
}

/// Compute the holographic bound: maximum bits on a bounding surface.
///
/// Formula: N_max = A c³ / (4 G ℏ ln 2), where A = 4πR² for a sphere.
///
/// Source: Bousso (2002), derived from Bekenstein-Hawking entropy S = A/(4ℓ_P²).
pub fn holographic_bound(radius_m: f64) -> f64 {
    let area = 4.0 * core::f64::consts::PI * radius_m * radius_m;
    (area * C_LIGHT.powi(3)) / (4.0 * G_NEWTON * HBAR * LN2)
}

/// Evaluate a constructor task against both fundamental bounds.
///
/// Returns a full evaluation with the verdict and all computed intermediates.
/// The evaluation is pure: no side effects, no randomness, deterministic.
pub fn evaluate(task: &ConstructorTask) -> ConstructorEvaluation {
    let floor = landauer_floor(task.n_bits, task.temperature_k);
    let bek_ceiling = bekenstein_bound(task.radius_m, task.energy_j);
    let holo_ceiling = holographic_bound(task.radius_m);

    let landauer_ok = task.energy_j >= floor;
    let bekenstein_ok = (task.n_bits as f64) <= bek_ceiling;

    let verdict = match (landauer_ok, bekenstein_ok) {
        (true, true) => Verdict::Possible,
        (false, true) => Verdict::LandauerViolation {
            energy_required_j: floor,
            energy_available_j: task.energy_j,
            deficit_ratio: floor / task.energy_j,
        },
        (true, false) => Verdict::BekensteinViolation {
            bits_required: task.n_bits,
            bits_capacity: bek_ceiling,
            deficit_ratio: (task.n_bits as f64) / bek_ceiling,
        },
        (false, false) => Verdict::DualViolation {
            landauer_deficit: floor / task.energy_j,
            bekenstein_deficit: (task.n_bits as f64) / bek_ceiling,
        },
    };

    ConstructorEvaluation {
        task: task.clone(),
        verdict,
        landauer_floor_j: floor,
        bekenstein_ceiling_bits: bek_ceiling,
        holographic_ceiling_bits: holo_ceiling,
    }
}

// ============================================================
// Tests
// ============================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_landauer_floor_single_bit() {
        // 1 bit at 300K: k_B * 300 * ln(2) ≈ 2.87e-21 J
        let e = landauer_floor(1, 300.0);
        assert!(
            (e - 2.87e-21).abs() < 1e-22,
            "Landauer floor for 1 bit at 300K: got {}, expected ~2.87e-21",
            e
        );
    }

    #[test]
    fn test_landauer_floor_zero_temp() {
        // At T=0, Landauer floor is zero (third law limit).
        let e = landauer_floor(1_000_000, 0.0);
        assert_eq!(e, 0.0);
    }

    #[test]
    fn test_landauer_floor_book() {
        // 80 million bits (~1000 page book) at 300K
        let e = landauer_floor(80_000_000, 300.0);
        // Should be ~2.3e-13 J
        assert!(e > 1e-14 && e < 1e-12, "Book Landauer floor: got {} J", e);
    }

    #[test]
    fn test_bekenstein_bound_planck_scale() {
        // R = L_PLANCK, E = Planck energy → O(1) bits
        let e_planck = (HBAR * C_LIGHT.powi(5) / G_NEWTON).sqrt();
        let n = bekenstein_bound(L_PLANCK, e_planck);
        assert!(
            n > 0.1 && n < 100.0,
            "Planck-scale Bekenstein bound: got {} bits",
            n
        );
    }

    #[test]
    fn test_holographic_bound_1m_sphere() {
        // 1m radius sphere → ~2.6e69 bits
        let n = holographic_bound(1.0);
        assert!(
            n > 1e68 && n < 1e71,
            "Holographic bound for 1m sphere: got {} bits",
            n
        );
    }

    #[test]
    fn test_book_at_room_temperature_is_possible() {
        let task = ConstructorTask {
            n_bits: 80_000_000,
            temperature_k: 300.0,
            radius_m: 0.01,
            energy_j: 1.0,
        };
        let eval = evaluate(&task);
        assert_eq!(
            eval.verdict,
            Verdict::Possible,
            "A book in a 1cm chip with 1J should be Possible"
        );
    }

    #[test]
    fn test_book_with_insufficient_energy() {
        let task = ConstructorTask {
            n_bits: 80_000_000,
            temperature_k: 300.0,
            radius_m: 0.01,
            energy_j: 1e-15,
        };
        let eval = evaluate(&task);
        match &eval.verdict {
            Verdict::LandauerViolation { deficit_ratio, .. } => {
                assert!(
                    *deficit_ratio > 100.0,
                    "deficit ratio should be >> 1, got {}",
                    deficit_ratio
                );
            }
            other => panic!("expected LandauerViolation, got {:?}", other),
        }
    }

    #[test]
    fn test_zero_bits_always_possible() {
        let task = ConstructorTask {
            n_bits: 0,
            temperature_k: 300.0,
            radius_m: 1e-35,
            energy_j: 1e-30,
        };
        let eval = evaluate(&task);
        assert_eq!(eval.verdict, Verdict::Possible);
    }

    #[test]
    fn test_constants_dimensional_consistency() {
        // Verify L_PLANCK ≈ sqrt(ℏ G / c³)
        let computed_lp = (HBAR * G_NEWTON / C_LIGHT.powi(3)).sqrt();
        let rel_error = ((computed_lp - L_PLANCK) / L_PLANCK).abs();
        assert!(
            rel_error < 1e-4,
            "Planck length: computed {} vs constant {}, rel error {}",
            computed_lp,
            L_PLANCK,
            rel_error
        );
    }
}
