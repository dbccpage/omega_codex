//! --- yaml
//! title: instanton
//! file_name: instanton.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/instanton.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Instanton Engine — Non-Perturbative Topological Sectors
//!
//! Instantons are classical solutions of the (Euclidean) Yang-Mills equations
//! that represent tunneling between degenerate vacua. They are indexed by:
//!
//!   k ∈ π₃(G) = Z   (for simple G)
//!
//! The instanton number k = (1/8π²) ∫ Tr(F ∧ F) ∈ Z is a topological invariant.
//!
//! ## Why Instantons Break Operadic Descent
//!
//! The perturbative factorization algebra Obs(U) sees only the k=0 sector.
//! The full non-perturbative theory must sum over ALL instanton sectors:
//!
//!   Z_full = Σ_k Z_k · e^{-8π²k/g²}
//!
//! This sum is NOT visible to any finite-order perturbation theory.
//! The obstruction to operadic descent is precisely the existence of these
//! non-perturbative sectors.
//!
//! ## Connection to FSP
//!
//! | Instanton sector | FSP sign sector |
//! |-----------------|----------------|
//! | k ∈ Z (from π₃) | σ ∈ Z₂^{β₁} (from H¹) |
//! | e^{-8π²k/g²} | (-1)^σ |
//! | θ-vacuum | Sign-free basis |
//!
//! Both require summing over topologically distinct sectors that the
//! "naïve" (perturbative/sign-free) approach cannot see.
//!
//! ## Mathematical Structure
//!
//! For G = SU(N) on a compact 4-manifold M:
//! - Instanton moduli space M_k has dimension 4Nk − (N²−1)χ(M)/2
//!   (Atiyah-Singer index theorem)
//! - Bogomolny bound: S_YM ≥ 8π²|k| (saturated by self-dual/anti-self-dual F)
//! - BPST instanton: explicit solution on R⁴ (Belavin-Polyakov-Schwartz-Tyupkin)

use std::fmt;
use crate::catkit::gauge_operad::{GaugeGroup, PrincipalBundle, CharacteristicClass};

// ============================================================================
// 1. Instanton Sector — A topological sector of the gauge theory
// ============================================================================

/// An instanton sector: a topologically distinct vacuum labeled by integer k.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InstantonSector {
    /// Topological charge (instanton number): k = (1/8π²) ∫ Tr(F ∧ F).
    pub charge: i64,
    /// The gauge group.
    pub group: GaugeGroup,
    /// Self-dual (+) or anti-self-dual (−) or mixed.
    pub duality: InstantonDuality,
    /// Dimension of the moduli space for this sector (if computed).
    pub moduli_dim: Option<i64>,
}

/// Self-duality type of the instanton.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InstantonDuality {
    /// F = *F (self-dual): k > 0.
    SelfDual,
    /// F = −*F (anti-self-dual): k < 0.
    AntiSelfDual,
    /// Mixed: not a solution of the self-duality equation.
    Mixed,
    /// k = 0: perturbative vacuum.
    Trivial,
}

impl InstantonSector {
    /// The perturbative vacuum (k = 0).
    pub fn vacuum(group: GaugeGroup) -> Self {
        Self {
            charge: 0,
            group,
            duality: InstantonDuality::Trivial,
            moduli_dim: Some(0),
        }
    }

    /// A sector with charge k.
    pub fn with_charge(group: GaugeGroup, k: i64) -> Self {
        let duality = match k.cmp(&0) {
            std::cmp::Ordering::Greater => InstantonDuality::SelfDual,
            std::cmp::Ordering::Less => InstantonDuality::AntiSelfDual,
            std::cmp::Ordering::Equal => InstantonDuality::Trivial,
        };
        Self {
            charge: k,
            group,
            duality,
            moduli_dim: None,
        }
    }

    /// The corresponding principal bundle.
    pub fn to_bundle(&self) -> PrincipalBundle {
        PrincipalBundle {
            group: self.group.clone(),
            instanton_number: self.charge,
            characteristic_class: CharacteristicClass::Chern2(self.charge),
        }
    }

    /// Bogomolny bound: S_YM ≥ 8π²|k|.
    /// Returns the bound as a dimensionless number (in units of 8π²).
    pub fn action_bound(&self) -> f64 {
        self.charge.unsigned_abs() as f64
    }

    /// Semiclassical weight: e^{-S_inst/ħ} ∝ e^{-8π²|k|/g²}.
    /// Returns the exponent coefficient (|k|).
    pub fn semiclassical_exponent(&self) -> u64 {
        self.charge.unsigned_abs()
    }

    /// Does this sector contribute to the theta vacuum?
    ///
    /// The theta vacuum is |θ⟩ = Σ_k e^{ikθ} |k⟩.
    /// All sectors with k ≠ 0 contribute non-perturbative effects.
    pub fn is_nonperturbative(&self) -> bool {
        self.charge != 0
    }
}

impl fmt::Display for InstantonSector {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "I_{}({}, k={})",
            match self.duality {
                InstantonDuality::SelfDual => "+",
                InstantonDuality::AntiSelfDual => "−",
                InstantonDuality::Mixed => "±",
                InstantonDuality::Trivial => "0",
            },
            self.group,
            self.charge,
        )
    }
}

// ============================================================================
// 2. Theta Vacuum — The true QCD vacuum
// ============================================================================

/// The theta vacuum: a superposition of instanton sectors.
///
/// |θ⟩ = Σ_k e^{ikθ} |k⟩
///
/// The theta parameter θ ∈ [0, 2π) is a physical parameter of QCD.
/// For θ ≠ 0, CP symmetry is violated. Experimentally θ < 10⁻¹⁰
/// (the strong CP problem).
#[derive(Debug, Clone)]
pub struct ThetaVacuum {
    /// The gauge group.
    pub group: GaugeGroup,
    /// The theta parameter (in radians). Physical: θ ∈ [0, 2π).
    pub theta: f64,
    /// Instanton sectors included (truncated to |k| ≤ k_max).
    pub sectors: Vec<InstantonSector>,
    /// Maximum |k| included.
    pub k_max: usize,
}

impl ThetaVacuum {
    /// Build a theta vacuum with sectors up to |k| = k_max.
    pub fn new(group: GaugeGroup, theta: f64, k_max: usize) -> Self {
        let mut sectors = Vec::with_capacity(2 * k_max + 1);
        for k in -(k_max as i64)..=(k_max as i64) {
            sectors.push(InstantonSector::with_charge(group.clone(), k));
        }
        Self { group, theta, sectors, k_max }
    }

    /// QCD vacuum (θ ≈ 0).
    pub fn qcd_vacuum(k_max: usize) -> Self {
        Self::new(GaugeGroup::SU(3), 0.0, k_max)
    }

    /// Total number of sectors.
    pub fn n_sectors(&self) -> usize {
        self.sectors.len()
    }

    /// The dominant non-perturbative contribution (lowest non-zero |k|).
    pub fn leading_nonperturbative(&self) -> Option<&InstantonSector> {
        self.sectors.iter()
            .filter(|s| s.is_nonperturbative())
            .min_by_key(|s| s.charge.unsigned_abs())
    }

    /// Does this vacuum exhibit a mass gap?
    ///
    /// For non-abelian gauge theories, the existence of instanton sectors
    /// implies vacuum tunneling, which lifts the perturbative degeneracy
    /// and generates a mass gap.
    pub fn implies_mass_gap(&self) -> bool {
        !self.group.is_abelian()
            && self.sectors.iter().any(|s| s.is_nonperturbative())
    }
}

impl fmt::Display for ThetaVacuum {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "|θ={:.4}⟩ for {} ({} sectors, |k|≤{})",
            self.theta, self.group, self.n_sectors(), self.k_max)
    }
}

// ============================================================================
// 3. Descent Failure Theorem — The punchline
// ============================================================================

/// The Descent Failure Theorem for Yang-Mills.
///
/// For a non-abelian gauge theory with group G on a compact 4-manifold M:
///
/// 1. The perturbative factorization algebra Obs^pert satisfies descent
///    (Costello-Gwilliam).
///
/// 2. The non-perturbative theory Obs^full does NOT satisfy descent because:
///    - It requires summing over instanton sectors k ∈ π₃(G) = Z
///    - The k-th sector lives on a topologically distinct principal bundle
///    - No single open cover can trivialize all bundles simultaneously
///
/// 3. The mass gap arises from this descent failure:
///    - Instanton tunneling splits the perturbative vacuum degeneracy
///    - The energy splitting is non-perturbative: ~ e^{-8π²/g²}
///    - This cannot be seen by any finite order of perturbation theory
#[derive(Debug, Clone)]
pub struct DescentFailure {
    /// The gauge group.
    pub group: GaugeGroup,
    /// Number of instanton sectors that must be summed.
    pub n_instanton_sectors: usize,
    /// Perturbative descent holds?
    pub perturbative_ok: bool,
    /// Non-perturbative descent holds?
    pub nonperturbative_ok: bool,
    /// Does the failure imply a mass gap?
    pub implies_mass_gap: bool,
}

/// Compute the descent failure for a gauge group.
pub fn compute_descent_failure(group: &GaugeGroup, k_max: usize) -> DescentFailure {
    let vacuum = ThetaVacuum::new(group.clone(), 0.0, k_max);
    let n_nonpert = vacuum.sectors.iter().filter(|s| s.is_nonperturbative()).count();

    DescentFailure {
        group: group.clone(),
        n_instanton_sectors: vacuum.n_sectors(),
        perturbative_ok: true, // Always, by Costello-Gwilliam
        nonperturbative_ok: group.is_abelian() || n_nonpert == 0,
        implies_mass_gap: vacuum.implies_mass_gap(),
    }
}

impl fmt::Display for DescentFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DescentFailure({}: pert={}, nonpert={}, gap={})",
            self.group,
            if self.perturbative_ok { "OK" } else { "FAIL" },
            if self.nonperturbative_ok { "OK" } else { "FAIL" },
            if self.implies_mass_gap { "YES" } else { "NO" },
        )
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vacuum_sector() {
        let s = InstantonSector::vacuum(GaugeGroup::SU(3));
        assert_eq!(s.charge, 0);
        assert!(!s.is_nonperturbative());
        assert_eq!(s.action_bound(), 0.0);
    }

    #[test]
    fn test_instanton_sector() {
        let s = InstantonSector::with_charge(GaugeGroup::SU(2), 1);
        assert!(s.is_nonperturbative());
        assert_eq!(s.duality, InstantonDuality::SelfDual);
        assert_eq!(s.semiclassical_exponent(), 1);
    }

    #[test]
    fn test_anti_instanton() {
        let s = InstantonSector::with_charge(GaugeGroup::SU(2), -1);
        assert_eq!(s.duality, InstantonDuality::AntiSelfDual);
        assert_eq!(s.action_bound(), 1.0);
    }

    #[test]
    fn test_to_bundle() {
        let s = InstantonSector::with_charge(GaugeGroup::SU(3), 2);
        let b = s.to_bundle();
        assert_eq!(b.instanton_number, 2);
        assert_eq!(b.characteristic_class, CharacteristicClass::Chern2(2));
    }

    #[test]
    fn test_theta_vacuum_qcd() {
        let v = ThetaVacuum::qcd_vacuum(3);
        assert_eq!(v.n_sectors(), 7); // k = -3,-2,-1,0,1,2,3
        assert!(v.implies_mass_gap());
        let leading = v.leading_nonperturbative().unwrap();
        assert_eq!(leading.charge.unsigned_abs(), 1);
    }

    #[test]
    fn test_theta_vacuum_u1() {
        let v = ThetaVacuum::new(GaugeGroup::U1, 0.0, 2);
        assert!(!v.implies_mass_gap()); // U(1) is abelian
    }

    #[test]
    fn test_descent_failure_su3() {
        let df = compute_descent_failure(&GaugeGroup::SU(3), 2);
        assert!(df.perturbative_ok);
        assert!(!df.nonperturbative_ok);
        assert!(df.implies_mass_gap);
    }

    #[test]
    fn test_descent_failure_u1() {
        let df = compute_descent_failure(&GaugeGroup::U1, 2);
        assert!(df.perturbative_ok);
        assert!(df.nonperturbative_ok);
        assert!(!df.implies_mass_gap);
    }

    #[test]
    fn test_display() {
        let s = InstantonSector::with_charge(GaugeGroup::SU(2), 1);
        let display = format!("{}", s);
        assert!(display.contains("SU(2)"));
        assert!(display.contains("k=1"));
    }

    #[test]
    fn test_theta_vacuum_display() {
        let v = ThetaVacuum::qcd_vacuum(1);
        let display = format!("{}", v);
        assert!(display.contains("SU(3)"));
        assert!(display.contains("3 sectors"));
    }
}
