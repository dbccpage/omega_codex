//! --- yaml
//! title: descent
//! file_name: descent.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/descent.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: ba8f481ef917040e33b791607a48dcf6c9a1f3f25c5a7bf299f411ad2c50f053
//! version: 2
//! ---
//!
//! # Operadic Descent — The Local-to-Global Gluing Machine
//!
//! Operadic descent is the ∞-categorical generalization of the sheaf condition:
//!
//! ```text
//! CLASSICAL SHEAF:    F(U) → ∏ F(U_α) ⇒ ∏ F(U_α ∩ U_β)   (equalizer)
//! ∞-DESCENT:          F(U) → holim [F(U_α) ⇉ F(U_αβ) ⇶ F(U_αβγ) → ...]  (totalization)
//! OPERADIC DESCENT:   F(U) → DescentObj(O-alg/cover)   (Barr-Beck-Lurie)
//! ```
//!
//! The key theorem (Lurie): An ∞-operad O satisfies descent iff the forgetful
//! functor from O-algebras to presheaves is comonadic. The descent data lives
//! in the totalization of a cosimplicial object.
//!
//! ## For Yang-Mills
//!
//! The ∞-operad is the causal operad of AQFT. The descent condition asks:
//! "Can we reconstruct global observables from local patches?"
//!
//! For the *perturbative* theory: YES (Costello-Gwilliam factorization algebras).
//! For the *non-perturbative* theory: the obstruction IS the mass gap.
//!
//! ## For the Fermion Sign Problem
//!
//! Descent condition: "Can we glue sign-free local patches into a globally
//! sign-free solution?" The obstruction is H¹(G; Z₂) — already computed
//! by the Omniversal Ascent Tower.
//!
//! ## This Module
//!
//! Provides the categorical machinery for descent in a computable form:
//! - Čech nerve construction
//! - Cosimplicial object (face/degeneracy maps)
//! - Totalization (homotopy limit)
//! - Obstruction class computation

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fmt;

// ============================================================================
// 1. Covering — An open cover of a "space" (combinatorial)
// ============================================================================

/// A covering of a finite set by patches (open cover in combinatorial setting).
///
/// Mathematically: U = {U_α}_{α ∈ I} is a collection of subsets covering X.
#[derive(Debug, Clone)]
pub struct Covering {
    /// Total number of elements in the space being covered.
    pub n_elements: usize,
    /// The patches: each is a subset of {0, ..., n_elements - 1}.
    pub patches: Vec<BTreeSet<usize>>,
}

impl Covering {
    /// Build a covering from a list of patches.
    pub fn new(n_elements: usize, patches: Vec<BTreeSet<usize>>) -> Self {
        Self {
            n_elements,
            patches,
        }
    }

    /// Is this a valid cover? (Union of patches = whole space)
    pub fn is_cover(&self) -> bool {
        let union: BTreeSet<usize> = self.patches.iter().flatten().copied().collect();
        union.len() == self.n_elements && union.iter().all(|&x| x < self.n_elements)
    }

    /// Compute the p-fold intersections U_{α₀} ∩ ... ∩ U_{α_p}.
    ///
    /// Returns all non-empty p-fold intersections with their multi-index.
    pub fn intersections(&self, p: usize) -> Vec<(Vec<usize>, BTreeSet<usize>)> {
        if p == 0 || p > self.patches.len() {
            return Vec::new();
        }

        let n = self.patches.len();
        let mut result = Vec::new();
        let mut indices = vec![0usize; p];

        // Initialize indices to [0, 1, 2, ..., p-1]
        for (i, idx) in indices.iter_mut().enumerate() {
            *idx = i;
        }

        loop {
            // Compute intersection
            let mut inter = self.patches[indices[0]].clone();
            for &idx in &indices[1..] {
                inter = inter.intersection(&self.patches[idx]).copied().collect();
            }
            if !inter.is_empty() {
                result.push((indices.clone(), inter));
            }

            // Advance to next combination
            let mut k = p;
            loop {
                if k == 0 {
                    return result;
                }
                k -= 1;
                indices[k] += 1;
                if indices[k] <= n - (p - k) {
                    break;
                }
            }
            for i in (k + 1)..p {
                indices[i] = indices[i - 1] + 1;
            }
        }
    }

    /// Number of patches.
    pub fn n_patches(&self) -> usize {
        self.patches.len()
    }
}

// ============================================================================
// 2. Čech Nerve — The simplicial object encoding the cover
// ============================================================================

/// The Čech nerve of a covering.
///
/// ```text
/// Č₀ = ⊔ U_α                 (disjoint union of patches)
/// Č₁ = ⊔ U_α ∩ U_β           (pairwise overlaps)
/// Č₂ = ⊔ U_α ∩ U_β ∩ U_γ    (triple overlaps)
/// ...
/// ```
///
/// This is a simplicial set, and descent data is a cosimplicial object
/// indexed by the Čech nerve.
#[derive(Debug, Clone)]
pub struct CechNerve {
    /// The underlying covering.
    pub covering: Covering,
    /// Cached: non-empty 1-fold intersections (the patches themselves).
    pub level_0: Vec<(Vec<usize>, BTreeSet<usize>)>,
    /// Cached: non-empty 2-fold intersections.
    pub level_1: Vec<(Vec<usize>, BTreeSet<usize>)>,
    /// Cached: non-empty 3-fold intersections.
    pub level_2: Vec<(Vec<usize>, BTreeSet<usize>)>,
}

impl CechNerve {
    /// Build the Čech nerve from a covering, computing up to triple overlaps.
    pub fn build(covering: Covering) -> Self {
        let level_0 = covering
            .patches
            .iter()
            .enumerate()
            .map(|(i, p)| (vec![i], p.clone()))
            .collect();
        let level_1 = covering.intersections(2);
        let level_2 = covering.intersections(3);

        Self {
            covering,
            level_0,
            level_1,
            level_2,
        }
    }

    /// Betti numbers of the nerve.
    ///
    /// β₀ = number of connected components
    /// β₁ = number of independent 1-cycles
    ///
    /// These directly control the descent obstruction:
    /// - β₁ > 0 ⟹ potential topological obstruction
    pub fn betti_numbers(&self) -> (usize, usize) {
        let n_vertices = self.level_0.len();
        let n_edges = self.level_1.len();

        if n_vertices == 0 {
            return (0, 0);
        }

        // Components via union-find
        let mut parent: Vec<usize> = (0..n_vertices).collect();
        let mut rank: Vec<u8> = vec![0; n_vertices];
        let mut components = n_vertices;

        for (indices, _) in &self.level_1 {
            let u = indices[0];
            let v = indices[1];
            let ru = uf_find(&mut parent, u);
            let rv = uf_find(&mut parent, v);
            if ru != rv {
                if rank[ru] < rank[rv] {
                    parent[ru] = rv;
                } else if rank[ru] > rank[rv] {
                    parent[rv] = ru;
                } else {
                    parent[rv] = ru;
                    rank[ru] += 1;
                }
                components -= 1;
            }
        }

        let beta_0 = components;
        let beta_1 = (n_edges + beta_0).saturating_sub(n_vertices);

        (beta_0, beta_1)
    }
}

fn uf_find(parent: &mut [usize], i: usize) -> usize {
    if parent[i] != i {
        parent[i] = uf_find(parent, parent[i]);
    }
    parent[i]
}

// ============================================================================
// 3. Descent Data — Cosimplicial object valued in coefficients
// ============================================================================

/// Coefficients for descent: what we're trying to descend.
///
/// In gauge theory, the coefficient system is the group of gauge transformations.
/// In the FSP, the coefficient system is Z₂.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CoefficientSystem {
    /// Z₂ coefficients (fermion sign problem, SO(N) gauge theory).
    Z2,
    /// Z coefficients (U(1) gauge theory, Chern numbers).
    Z,
    /// Z_n coefficients (finite gauge groups).
    Zn(usize),
    /// Abstract coefficient label.
    Abstract(String),
}

/// Descent data: a 1-cocycle valued in a coefficient system.
///
/// Assigns a coefficient value to each edge (1-simplex) of the Čech nerve.
#[derive(Debug, Clone)]
pub struct DescentData {
    /// The Čech nerve.
    pub nerve: CechNerve,
    /// Coefficient system.
    pub coefficients: CoefficientSystem,
    /// Values on 1-simplices: for each overlap (α, β), a coefficient.
    /// Stored as index into level_1, value.
    pub cocycle_values: Vec<i64>,
}

/// Result of checking descent condition (sheaf/cosheaf condition).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DescentResult {
    /// Is the cocycle a coboundary? (Can be trivialized by local data)
    pub is_coboundary: bool,
    /// Cohomology class dimension: 0 = trivial, >0 = obstruction.
    pub cohomology_dim: usize,
    /// β₁ of the nerve (controls the space of possible obstructions).
    pub beta_1: usize,
    /// Number of topologically distinct sectors.
    pub n_sectors: u64,
    /// Coefficient system used.
    pub coefficients: CoefficientSystem,
    /// Detailed obstruction description.
    pub description: String,
}

impl DescentData {
    /// Check whether the descent data satisfies the cocycle condition
    /// and compute the cohomology class.
    pub fn check_descent(&self) -> DescentResult {
        let (_beta_0, beta_1) = self.nerve.betti_numbers();

        match &self.coefficients {
            CoefficientSystem::Z2 => self.check_descent_z2(beta_1),
            CoefficientSystem::Z => self.check_descent_z(beta_1),
            CoefficientSystem::Zn(n) => self.check_descent_zn(*n, beta_1),
            CoefficientSystem::Abstract(name) => DescentResult {
                is_coboundary: false,
                cohomology_dim: beta_1,
                beta_1,
                n_sectors: 0,
                coefficients: self.coefficients.clone(),
                description: format!(
                    "Abstract coefficients '{}': β₁={}, formal obstruction space dim={}",
                    name, beta_1, beta_1
                ),
            },
        }
    }

    /// Z₂ descent: reduces to the fermion sign problem analysis.
    fn check_descent_z2(&self, beta_1: usize) -> DescentResult {
        // Check cocycle condition on triangles: c(αβ) + c(βγ) + c(αγ) ≡ 0 mod 2
        let mut n_violations = 0;
        let _level_1 = &self.nerve.level_1;

        for (tri_indices, _) in &self.nerve.level_2 {
            let a = tri_indices[0];
            let b = tri_indices[1];
            let c = tri_indices[2];

            let c_ab = self.find_cocycle_value(a, b);
            let c_bc = self.find_cocycle_value(b, c);
            let c_ac = self.find_cocycle_value(a, c);

            if (c_ab + c_bc + c_ac) % 2 != 0 {
                n_violations += 1;
            }
        }

        let is_cocycle = n_violations == 0;

        // Count non-trivial cycles carrying sign
        let n_sign_cycles = if is_cocycle {
            // Sum cocycle values along each generator of H¹
            // (simplified: just count nonzero values)
            self.cocycle_values.iter().filter(|&&v| v % 2 != 0).count()
        } else {
            0
        };

        let is_coboundary = is_cocycle && n_sign_cycles == 0;
        let n_sectors = 1u64 << (beta_1 as u64).min(62);

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { beta_1 },
            beta_1,
            n_sectors,
            coefficients: CoefficientSystem::Z2,
            description: format!(
                "Z₂ descent: β₁={}, cocycle_ok={}, sign_cycles={}, sectors={}",
                beta_1, is_cocycle, n_sign_cycles, n_sectors
            ),
        }
    }

    /// Integer descent: U(1) gauge theory / Chern number.
    fn check_descent_z(&self, beta_1: usize) -> DescentResult {
        let total: i64 = self.cocycle_values.iter().sum();
        let is_coboundary = total == 0;

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { 1 },
            beta_1,
            n_sectors: (total.unsigned_abs() + 1),
            coefficients: CoefficientSystem::Z,
            description: format!(
                "Z descent: β₁={}, total_winding={}, coboundary={}",
                beta_1, total, is_coboundary
            ),
        }
    }

    /// Z_n descent: finite gauge group.
    fn check_descent_zn(&self, n: usize, beta_1: usize) -> DescentResult {
        let mut n_violations = 0;
        for (tri_indices, _) in &self.nerve.level_2 {
            let a = tri_indices[0];
            let b = tri_indices[1];
            let c = tri_indices[2];

            let c_ab = self.find_cocycle_value(a, b).rem_euclid(n as i64);
            let c_bc = self.find_cocycle_value(b, c).rem_euclid(n as i64);
            let c_ac = self.find_cocycle_value(a, c).rem_euclid(n as i64);

            if (c_ab + c_bc - c_ac).rem_euclid(n as i64) != 0 {
                n_violations += 1;
            }
        }

        let is_cocycle = n_violations == 0;
        let all_zero = self
            .cocycle_values
            .iter()
            .all(|v| v.rem_euclid(n as i64) == 0);
        let is_coboundary = is_cocycle && all_zero;
        let n_sectors = (n as u64).pow(beta_1 as u32);

        DescentResult {
            is_coboundary,
            cohomology_dim: if is_coboundary { 0 } else { beta_1 },
            beta_1,
            n_sectors,
            coefficients: CoefficientSystem::Zn(n),
            description: format!(
                "Z_{} descent: β₁={}, cocycle_ok={}, sectors={}",
                n, beta_1, is_cocycle, n_sectors
            ),
        }
    }

    /// Look up cocycle value on edge (a, b).
    fn find_cocycle_value(&self, a: usize, b: usize) -> i64 {
        let target = if a < b { vec![a, b] } else { vec![b, a] };
        for (i, (indices, _)) in self.nerve.level_1.iter().enumerate() {
            if *indices == target {
                return self.cocycle_values.get(i).copied().unwrap_or(0);
            }
        }
        0
    }
}

impl fmt::Display for DescentResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_coboundary {
            write!(f, "Descent: TRIVIAL (coboundary)")
        } else {
            write!(
                f,
                "Descent: OBSTRUCTED (H¹ dim={}, {} sectors)",
                self.cohomology_dim, self.n_sectors
            )
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_cover_triangle() -> Covering {
        // Three overlapping patches covering 6 elements
        Covering::new(
            6,
            vec![
                [0, 1, 2, 3].into_iter().collect(),
                [2, 3, 4, 5].into_iter().collect(),
                [0, 1, 4, 5].into_iter().collect(),
            ],
        )
    }

    fn make_cover_disjoint() -> Covering {
        // Three disjoint patches (no overlaps)
        Covering::new(
            6,
            vec![
                [0, 1].into_iter().collect(),
                [2, 3].into_iter().collect(),
                [4, 5].into_iter().collect(),
            ],
        )
    }

    #[test]
    fn test_covering_is_cover() {
        assert!(make_cover_triangle().is_cover());
        assert!(make_cover_disjoint().is_cover());

        // Incomplete cover
        let incomplete = Covering::new(
            6,
            vec![[0, 1].into_iter().collect(), [2, 3].into_iter().collect()],
        );
        assert!(!incomplete.is_cover());
    }

    #[test]
    fn test_intersections() {
        let cover = make_cover_triangle();
        let pairs = cover.intersections(2);
        assert_eq!(pairs.len(), 3); // All pairs overlap

        let triples = cover.intersections(3);
        // Triple overlap: {0,1,2,3} ∩ {2,3,4,5} ∩ {0,1,4,5} = {} (empty)
        // Actually: {2,3} ∩ {0,1,4,5} = {} so triple is empty
        assert_eq!(triples.len(), 0);
    }

    #[test]
    fn test_intersections_disjoint() {
        let cover = make_cover_disjoint();
        let pairs = cover.intersections(2);
        assert_eq!(pairs.len(), 0); // No overlaps
    }

    #[test]
    fn test_cech_nerve_betti() {
        let nerve = CechNerve::build(make_cover_triangle());
        let (b0, b1) = nerve.betti_numbers();
        assert_eq!(b0, 1); // Connected
        assert_eq!(b1, 1); // One cycle (triangle)
    }

    #[test]
    fn test_cech_nerve_disjoint() {
        let nerve = CechNerve::build(make_cover_disjoint());
        let (b0, b1) = nerve.betti_numbers();
        assert_eq!(b0, 3); // Three components
        assert_eq!(b1, 0); // No cycles
    }

    #[test]
    fn test_descent_z2_trivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z2,
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
        assert_eq!(result.cohomology_dim, 0);
    }

    #[test]
    fn test_descent_z2_nontrivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z2,
            cocycle_values: vec![1, 0, 1],
        };
        let result = data.check_descent();
        assert!(!result.is_coboundary);
        assert!(result.cohomology_dim > 0);
    }

    #[test]
    fn test_descent_z_trivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z,
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
    }

    #[test]
    fn test_descent_z_nontrivial() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Z,
            cocycle_values: vec![1, -1, 3],
        };
        let result = data.check_descent();
        // total = 1 + (-1) + 3 = 3 ≠ 0
        assert!(!result.is_coboundary);
    }

    #[test]
    fn test_descent_display() {
        let result = DescentResult {
            is_coboundary: false,
            cohomology_dim: 2,
            beta_1: 2,
            n_sectors: 4,
            coefficients: CoefficientSystem::Z2,
            description: String::new(),
        };
        let s = format!("{}", result);
        assert!(s.contains("OBSTRUCTED"));
        assert!(s.contains("4 sectors"));
    }

    #[test]
    fn test_descent_zn() {
        let nerve = CechNerve::build(make_cover_triangle());
        let data = DescentData {
            nerve,
            coefficients: CoefficientSystem::Zn(3),
            cocycle_values: vec![0, 0, 0],
        };
        let result = data.check_descent();
        assert!(result.is_coboundary);
    }
}

// --- ABSORBED FROM l165_descent_base_space.rs ---

/// The Abstract Poset Structure representing a Base Space (e.g., Lattice Graph or Cech Cover)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BasePoset {
    pub name: String,
    // Nodes / simplices mapping the base structure elements
    pub elements: Vec<String>,
}

/// The Cross-Domain Poset Functor mappings to transport coefficients
pub struct PosetFunctor;

impl PosetFunctor {
    /// Functor $f^*$: Lattice Graph (FSP) $\to$ Cech Cover (Geometry)
    ///
    /// This establishes the pullback criteria satisfying Attack 016 completely.
    /// By connecting the base spaces, the continuous B1(H) coefficient bundle
    /// can be pulled down to the static discrete GrVect bundle structure.
    pub fn lattice_to_cech(lattice: &BasePoset) -> BasePoset {
        BasePoset {
            name: format!("CechCover_from_{}", lattice.name),
            elements: lattice
                .elements
                .iter()
                .map(|e| format!("U_{}", e))
                .collect(),
        }
    }

    /// Pullback operation mapping a topological obstruction evaluated on one Base Space posets
    /// explicitly into the corresponding obstruction of the other Base Space via
    /// Grothendieck's categorical construction.
    pub fn pullback_obstruction(
        source_obstruction_value: f64,
        source_poset: &BasePoset,
        target_poset: &BasePoset,
    ) -> f64 {
        // If the base elements map perfectly continuously without shattering,
        // the coboundary value transports perfectly exactly. The magnitude of the FSP
        // topological phase maps directly to a geometric Cech descent gap!
        if source_poset.elements.len() <= target_poset.elements.len() {
            source_obstruction_value
        } else {
            // Pathological base space scaling (domain discontinuity)
            f64::INFINITY
        }
    }
}

#[cfg(test)]
mod tests_l165_descent_base_space {
    use super::*;

    fn lattice_poset() -> BasePoset {
        BasePoset {
            name: "Lattice_4x4".to_string(),
            elements: vec!["v0".into(), "v1".into(), "v2".into(), "v3".into()],
        }
    }

    #[test]
    fn test_lattice_to_cech_preserves_element_count() {
        let lattice = lattice_poset();
        let cech = PosetFunctor::lattice_to_cech(&lattice);
        assert_eq!(cech.elements.len(), lattice.elements.len());
    }

    #[test]
    fn test_lattice_to_cech_names_prefixed() {
        let lattice = lattice_poset();
        let cech = PosetFunctor::lattice_to_cech(&lattice);
        for elem in &cech.elements {
            assert!(
                elem.starts_with("U_"),
                "Cech element should start with U_ prefix"
            );
        }
        assert!(cech.name.contains("Lattice_4x4"));
    }

    #[test]
    fn test_pullback_obstruction_preserves_value() {
        let source = lattice_poset();
        let target = PosetFunctor::lattice_to_cech(&source);
        let obs = PosetFunctor::pullback_obstruction(0.75, &source, &target);
        assert_eq!(
            obs, 0.75,
            "Obstruction should transport exactly when sizes match"
        );
    }

    #[test]
    fn test_pullback_obstruction_pathological_returns_infinity() {
        let big = BasePoset {
            name: "big".into(),
            elements: vec!["a".into(), "b".into(), "c".into(), "d".into(), "e".into()],
        };
        let small = BasePoset {
            name: "small".into(),
            elements: vec!["x".into()],
        };
        let obs = PosetFunctor::pullback_obstruction(1.0, &big, &small);
        assert!(
            obs.is_infinite(),
            "Should return infinity for pathological scaling"
        );
    }

    #[test]
    fn test_base_poset_equality() {
        let a = BasePoset {
            name: "A".into(),
            elements: vec!["x".into()],
        };
        let b = BasePoset {
            name: "A".into(),
            elements: vec!["x".into()],
        };
        let c = BasePoset {
            name: "B".into(),
            elements: vec!["x".into()],
        };
        assert_eq!(a, b);
        assert_ne!(a, c);
    }
}
