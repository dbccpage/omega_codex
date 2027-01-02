//! --- yaml
//! title: sign_problem_latch
//! file_name: sign_problem_latch.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/sign_problem_latch.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Sign Problem Latch — Classification oracle for tractable-case detection.
//!
//! A growing catalog of crystallized rules (λ-Ω-070..076) that sort specific
//! Hamiltonians into "we know how to compute this" and "nobody does."
//! β₁ is used for CLASSIFICATION routing, never for thimble counting.
//!
//! Rule priority (highest first):
//!   1. attractive_hubbard (U<0) → stoquastic (Hirsch 1983)
//!   2. half_filled_bipartite_nn → stoquastic (Wu-Zhang 2005)
//!   3. frustrated (non-bipartite + two-body) → irreducible
//!   4. bipartite ∧ β₁=0 → Marshall stoquastic
//!   5. bipartite ∧ β₁≥1 → sector_stoquastic (odd sector)
//!   6. two_body (catch-all) → irreducible
//!   7. fallback → unknown

use std::fmt;
use crate::reactor::FermionHamiltonian;
use pyo3::prelude::*;

// =============================================================================
// Crystallized rule record (the "finding" committed from the Crystallizer)
// =============================================================================

/// One crystallized sign-problem rule (λ-Ω-070 style).
#[derive(Clone, Debug)]
pub struct SignProblemRule {
    pub id: String,
    pub name: String,
    pub domain: String,
    pub kolmogorov_program: String,
    pub semantic_anchor: String,
    pub tier: u8,
    pub tags: Vec<String>,
}

/// Verdict kind returned by the latch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignProblemVerdictKind {
    /// Sign-free QMC guaranteed (Marshall on chain/tree).
    Stoquastic,
    /// Sign-free in one parity sector (Marshall on ring, odd sector).
    SectorStoquastic,
    /// Sign problem is topologically or interaction-induced; no one-body fix.
    Irreducible,
    /// Topology not covered; reactor exploration needed.
    Unknown,
}

impl fmt::Display for SignProblemVerdictKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SignProblemVerdictKind::Stoquastic => write!(f, "stoquastic"),
            SignProblemVerdictKind::SectorStoquastic => write!(f, "sector_stoq"),
            SignProblemVerdictKind::Irreducible => write!(f, "irreducible"),
            SignProblemVerdictKind::Unknown => write!(f, "unknown"),
        }
    }
}

/// Output of the latch: verdict + minimal program + optional sector.
#[derive(Clone, Debug)]
pub struct SignProblemVerdict {
    pub kind: SignProblemVerdictKind,
    pub program: String,
    pub sector: Option<String>,
    pub confidence: f64,
    pub explanation: String,
}

impl SignProblemVerdict {
    pub fn stoquastic(&self) -> bool {
        matches!(
            self.kind,
            SignProblemVerdictKind::Stoquastic | SignProblemVerdictKind::SectorStoquastic
        )
    }
}

/// Physical-state hints not derivable from the Hamiltonian operator alone.
/// Filling and hopping range are properties of the quantum state / lattice,
/// not the operator. Pass these alongside the Hamiltonian for rule dispatch.
#[derive(Clone, Debug, Default)]
pub struct LatticeHint {
    /// True if the system is at half-filling (one electron per site on average).
    pub half_filling: bool,
    /// True if hopping connects only nearest-neighbor sites (no NNN terms).
    pub nearest_neighbor_only: bool,
}

impl LatticeHint {
    pub fn default_hint() -> Self {
        LatticeHint { half_filling: false, nearest_neighbor_only: true }
    }

    pub fn half_filled_nn() -> Self {
        LatticeHint { half_filling: true, nearest_neighbor_only: true }
    }
}

// =============================================================================
// PyO3: expose to Python (anomalon_core) so Categorical Router can call the latch
// =============================================================================

#[pyclass]
#[derive(Clone, Debug)]
pub struct SignProblemVerdictPy {
    #[pyo3(get)]
    pub kind: String,
    #[pyo3(get)]
    pub program: String,
    #[pyo3(get)]
    pub sector: Option<String>,
    #[pyo3(get)]
    pub confidence: f64,
    #[pyo3(get)]
    pub explanation: String,
}

impl From<SignProblemVerdict> for SignProblemVerdictPy {
    fn from(v: SignProblemVerdict) -> Self {
        SignProblemVerdictPy {
            kind: v.kind.to_string(),
            program: v.program,
            sector: v.sector,
            confidence: v.confidence,
            explanation: v.explanation,
        }
    }
}

#[pymethods]
impl SignProblemVerdictPy {
    #[getter]
    fn stoquastic(&self) -> bool {
        self.kind == "stoquastic" || self.kind == "sector_stoq"
    }
}

#[pyfunction]
#[pyo3(signature = (ham))]
pub fn sign_problem_solve_from_ham_py(
    ham: pyo3::PyRef<'_, FermionHamiltonian>,
) -> SignProblemVerdictPy {
    sign_problem_solve_from_ham(&ham).into()
}

// =============================================================================
// The 7 crystallized rules (λ-Ω-070 through λ-Ω-076)
// =============================================================================

/// Returns the seven crystallized sign-problem rules (λ-Ω-070..076). Allocated at call site;
/// use for registry/API; the solver logic is hardcoded in `sign_problem_solve`.
pub fn sign_problem_rules() -> Vec<SignProblemRule> {
    vec![
        SignProblemRule {
            id: "λ-Ω-070".into(),
            name: "lambda_sign_attractive_hubbard".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if U < 0 (all two-body couplings negative): return hs_decoupling → stoquastic".into(),
            semantic_anchor: "Attractive Hubbard (U<0): HS decoupling in density channel yields real, positive-definite weight. det M(phi) > 0 for all auxiliary field configurations. Hirsch 1983.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "attractive".into(), "stoquastic".into(), "hirsch".into()],
        },
        SignProblemRule {
            id: "λ-Ω-071".into(),
            name: "lambda_sign_half_filled_bipartite".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if half_filling and bipartite and nearest_neighbor_only: return particle_hole_symmetry → stoquastic".into(),
            semantic_anchor: "Half-filled bipartite lattice with nearest-neighbor hopping only: particle-hole symmetry ensures det M_up = (det M_down)*, so |det M|^2 is real and positive. Wu-Zhang 2005, Hirsch 1985.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "half_filling".into(), "bipartite".into(), "stoquastic".into()],
        },
        SignProblemRule {
            id: "λ-Ω-072".into(),
            name: "lambda_sign_frustrated_irreducible".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if not bipartite and has_two_body: return irreducible".into(),
            semantic_anchor: "Non-bipartite (frustrated) lattices with two-body interactions: topological frustration + interaction = irreducible sign problem. No known polynomial method. Troyer-Wiese 2005.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "frustrated".into(), "irreducible".into()],
        },
        SignProblemRule {
            id: "λ-Ω-073".into(),
            name: "lambda_sign_chain_stoquastic".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if bipartite and beta_1 == 0: return marshall_sign(B) → stoquastic".into(),
            semantic_anchor: "Bipartite lattices with β₁=0 (chains, trees) are fully stoquastic after Marshall sign transform. Both parity sectors sign-free. Verified: chain-{2,4,6}. Marshall 1955.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "marshall".into(), "stoquastic".into()],
        },
        SignProblemRule {
            id: "λ-Ω-074".into(),
            name: "lambda_sign_ring_odd_sector".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if bipartite and beta_1 >= 1: return marshall_sign(B)|odd_sector → sector_stoquastic".into(),
            semantic_anchor: "Bipartite rings (β₁≥1): JW boundary Z-string creates residual sign. Odd-parity sector is fully stoquastic after Marshall. Even sector retains sign. Verstraete & Cirac 2005, Klassen & Terhal 2019.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "marshall".into(), "sector_stoquastic".into(), "parity".into()],
        },
        SignProblemRule {
            id: "λ-Ω-075".into(),
            name: "lambda_sign_twobody_irreducible".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "if has_two_body and not (attractive or half_filled_bipartite_nn): return irreducible".into(),
            semantic_anchor: "Two-body interactions (repulsive Hubbard U>0, not half-filled bipartite) break all known one-body unitaries. Solution requires auxiliary field or constrained path methods. Returns None (NP-hard certificate).".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "hubbard".into(), "two_body".into(), "irreducible".into()],
        },
        SignProblemRule {
            id: "λ-Ω-076".into(),
            name: "lambda_sign_fallback_unknown".into(),
            domain: "fermion_sign_problem".into(),
            kolmogorov_program: "fallback: return unknown (reactor exploration needed)".into(),
            semantic_anchor: "Topology not covered by implemented rules. Reactor exploration may find a new tractable case.".into(),
            tier: 0,
            tags: vec!["omega_core".into(), "sign_problem".into(), "fallback".into()],
        },
    ]
}

// =============================================================================
// The Latch: apply crystallized rules to a Hamiltonian (no reactor call)
// =============================================================================

/// Check if the Z₂ cocycle (hopping signs) has a frustrated cycle.
/// Uses the coend_sign module to compute H¹ and cycle basis, then checks
/// whether any independent cycle has odd total sign parity.
fn is_cocycle_frustrated(ham: &FermionHamiltonian) -> bool {
    let edges = ham.adjacency();
    if edges.is_empty() {
        return false;
    }
    let (h1_dim, cycle_basis) = crate::coend_sign::compute_h1_kernel_basis(ham.n_modes, &edges);
    if h1_dim == 0 {
        return false;
    }
    // For each cycle in the kernel basis, compute the Z₂ flux (product of edge signs).
    // Only count one direction per edge (i < j) to avoid double-counting from
    // bidirectional hopping entries (both (i,j,h) and (j,i,h) exist).
    for cycle in &cycle_basis {
        let mut parity = 0u32;
        for &ei in cycle {
            if ei < edges.len() {
                let (u, v) = edges[ei];
                let is_negative = ham.hopping.iter()
                    .find(|&&(i, j, _)| {
                        let (a, b) = if i < j { (i, j) } else { (j, i) };
                        (a, b) == (u, v)
                    })
                    .map_or(false, |&(_, _, h)| h < 0.0);
                if is_negative {
                    parity += 1;
                }
            }
        }
        if parity % 2 == 1 {
            return true; // Odd parity around this cycle → frustrated
        }
    }
    false
}

/// Check if all two-body couplings are attractive (negative).
fn is_attractive(ham: &FermionHamiltonian) -> bool {
    if ham.two_body.is_empty() { return false; }
    ham.two_body.iter().all(|&(_, _, _, _, v)| v < 0.0)
}

/// Sign-problem classification oracle using 7 crystallized rules. O(V+E).
/// β₁ is used for classification routing, never for thimble counting.
///
/// Legacy entry point without lattice hints — delegates with default hints.
pub fn sign_problem_solve_from_ham(ham: &FermionHamiltonian) -> SignProblemVerdict {
    sign_problem_solve(ham, &LatticeHint::default_hint())
}

/// Sign-problem classification oracle with lattice hints (filling, hopping range).
///
/// Rule priority:
///   1. Attractive Hubbard (U<0) → stoquastic (Hirsch 1983)
///   2. Half-filled bipartite NN → stoquastic (Wu-Zhang 2005)
///   3. Frustrated + interacting → irreducible (NP-hard cert)
///   4. Bipartite β₁=0 → Marshall stoquastic
///   5. Bipartite β₁≥1 → sector stoquastic (odd sector)
///   6. Two-body catch-all → irreducible
///   7. Fallback → unknown
pub fn sign_problem_solve(ham: &FermionHamiltonian, hint: &LatticeHint) -> SignProblemVerdict {
    let two_body = ham.has_interactions();
    let bipartite = ham.try_bipartite_coloring();
    let beta_1 = ham.betti_1();
    let bip = bipartite.is_some();

    // Cocycle check deferred until after bipartite test (expensive for large graphs).

    // Rule 1 (λ-Ω-070): Attractive Hubbard (U<0) → stoquastic
    // HS decoupling in density channel yields real, positive-definite weight.
    // Hirsch 1983.
    if two_body && is_attractive(ham) {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Stoquastic,
            program: "hs_decoupling_density".into(),
            sector: None,
            confidence: 1.0,
            explanation: "attractive interaction (U<0): HS decoupling yields positive weight (Hirsch 1983)".into(),
        };
    }

    // Rule 2 (λ-Ω-071): Half-filled bipartite with nearest-neighbor only → stoquastic
    // Particle-hole symmetry ensures det M_up = (det M_down)*.
    // Wu-Zhang 2005, Hirsch 1985.
    if two_body && bip && hint.half_filling && hint.nearest_neighbor_only {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Stoquastic,
            program: "particle_hole_symmetry".into(),
            sector: None,
            confidence: 1.0,
            explanation: "half-filled bipartite NN: particle-hole symmetry (Wu-Zhang 2005)".into(),
        };
    }

    // Rule 3 (λ-Ω-072): Non-bipartite + two-body → irreducible
    if !bip && two_body {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Irreducible,
            program: "none".into(),
            sector: None,
            confidence: 1.0,
            explanation: format!("frustrated + interacting (β₁={}): NP-hard certificate", beta_1),
        };
    }

    // Rule 3b: Bipartite but cocycle-frustrated free fermions → irreducible
    // Pi-flux or non-trivial Z₂ cocycle on bipartite graph defeats Marshall sign.
    // Only compute cocycle for bipartite free-fermion graphs (the only case where it matters).
    let cocycle_frustrated = if bip && !two_body { is_cocycle_frustrated(ham) } else { false };
    if bip && !two_body && cocycle_frustrated {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Irreducible,
            program: "none".into(),
            sector: None,
            confidence: 1.0,
            explanation: format!(
                "bipartite but cocycle-frustrated (β₁={}): pi-flux defeats Marshall sign",
                beta_1
            ),
        };
    }

    // Rule 4 (λ-Ω-073): Bipartite + β₁=0 + free fermions + trivial cocycle → Marshall stoquastic
    // Note: Marshall sign alone does not solve interacting (two-body) Hamiltonians.
    // With interactions, bipartiteness is necessary but not sufficient.
    if bip && beta_1 == 0 && !two_body {
        let sublattice_b = bipartite.unwrap();
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Stoquastic,
            program: format!("marshall_sign(B={})", sublattice_b.len()),
            sector: None,
            confidence: 1.0,
            explanation: "bipartite chain (β₁=0): Marshall sign rule, both sectors".into(),
        };
    }

    // Rule 5 (λ-Ω-074): Bipartite ring (β₁≥1) + free fermions → Marshall | odd sector
    if bip && beta_1 >= 1 && !two_body {
        let sublattice_b = bipartite.unwrap();
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::SectorStoquastic,
            program: format!("marshall_sign(B={})|odd_sector", sublattice_b.len()),
            sector: Some("odd".into()),
            confidence: 1.0,
            explanation: format!(
                "bipartite ring (β₁={}): odd sector is sign-free after Marshall",
                beta_1
            ),
        };
    }

    // Rule 6 (λ-Ω-075): Two-body catch-all → irreducible
    // Reached only if none of the tractable rules above fired.
    if two_body {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Irreducible,
            program: "none".into(),
            sector: None,
            confidence: 1.0,
            explanation: "repulsive interaction, not half-filled bipartite NN: no known polynomial method".into(),
        };
    }

    // Non-bipartite free fermions → irreducible (frustrated topology)
    if !bip {
        return SignProblemVerdict {
            kind: SignProblemVerdictKind::Irreducible,
            program: "none".into(),
            sector: None,
            confidence: 1.0,
            explanation: format!("frustrated lattice (not bipartite), β₁={}", beta_1),
        };
    }

    // Rule 7 (λ-Ω-076): Fallback — unknown
    SignProblemVerdict {
        kind: SignProblemVerdictKind::Unknown,
        program: "reactor_required".into(),
        sector: None,
        confidence: 0.0,
        explanation: "topology not covered by known rules, run reactor".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // --- Rule 1: Attractive Hubbard (U<0) → stoquastic ---
    #[test]
    fn test_attractive_hubbard_stoquastic() {
        // Hubbard chain with U = -4.0 (attractive)
        let ham = FermionHamiltonian::hubbard_1d(4, 1.0, -4.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::Stoquastic);
        assert!(v.program.contains("hs_decoupling"));
    }

    #[test]
    fn test_attractive_hubbard_ring_stoquastic() {
        // Even frustrated ring is tractable when U < 0
        let ham = FermionHamiltonian::hubbard_ring(4, 1.0, -2.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::Stoquastic);
    }

    // --- Rule 2: Half-filled bipartite NN → stoquastic ---
    #[test]
    fn test_half_filled_bipartite_stoquastic() {
        let ham = FermionHamiltonian::hubbard_1d(4, 1.0, 4.0); // Repulsive U>0
        let hint = LatticeHint::half_filled_nn();
        let v = sign_problem_solve(&ham, &hint);
        assert_eq!(v.kind, SignProblemVerdictKind::Stoquastic);
        assert!(v.program.contains("particle_hole"));
    }

    #[test]
    fn test_half_filled_non_bipartite_irreducible() {
        // Triangle is not bipartite — half-filling doesn't help
        let ham = FermionHamiltonian::hubbard_triangle(1.0, 4.0);
        let hint = LatticeHint::half_filled_nn();
        let v = sign_problem_solve(&ham, &hint);
        assert_eq!(v.kind, SignProblemVerdictKind::Irreducible);
    }

    // --- Rule 3: Frustrated + interacting → irreducible ---
    #[test]
    fn test_frustrated_interacting_irreducible() {
        let ham = FermionHamiltonian::hubbard_triangle(1.0, 4.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::Irreducible);
    }

    // --- Rule 4: Bipartite β₁=0 → Marshall stoquastic ---
    #[test]
    fn test_chain_stoquastic() {
        let ham = FermionHamiltonian::chain(6, 1.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::Stoquastic);
        assert!(v.stoquastic());
        assert!(v.sector.is_none());
    }

    // --- Rule 5: Bipartite β₁≥1 → sector stoquastic ---
    #[test]
    fn test_ring_sector_stoq() {
        let ham = FermionHamiltonian::ring(6, 1.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::SectorStoquastic);
        assert!(v.stoquastic());
        assert_eq!(v.sector.as_deref(), Some("odd"));
    }

    // --- Rule 6: Two-body catch-all → irreducible ---
    #[test]
    fn test_repulsive_hubbard_chain_irreducible() {
        // Repulsive U>0 on bipartite chain, NOT half-filled → irreducible
        let ham = FermionHamiltonian::hubbard_1d(4, 1.0, 4.0);
        let v = sign_problem_solve_from_ham(&ham); // default hint: not half-filled
        assert_eq!(v.kind, SignProblemVerdictKind::Irreducible);
    }

    // --- Rule 7: Non-bipartite free fermions → irreducible ---
    #[test]
    fn test_triangle_free_irreducible() {
        let ham = FermionHamiltonian::triangle(1.0);
        let v = sign_problem_solve_from_ham(&ham);
        assert_eq!(v.kind, SignProblemVerdictKind::Irreducible);
        assert!(!v.stoquastic());
    }

    // --- Registry ---
    #[test]
    fn test_rule_count() {
        assert_eq!(sign_problem_rules().len(), 7);
    }
}
