//! # L349 — Atlas Coherence
//!
//! **Operator:** `atlas → H¹_verdict`
//!
//! The coherence checker for an atlas: verifies that the gluing conditions
//! are satisfied, detecting **H¹ obstructions** (Čech cohomology classes
//! that prevent local sections from gluing globally).
//!
//! ```text
//! H¹(U, F) = ker(δ₁) / im(δ₀)
//!
//! δ₀: C⁰(U, F) → C¹(U, F)    (difference on overlaps)
//! δ₁: C¹(U, F) → C²(U, F)    (cocycle condition on triple overlaps)
//!
//! H¹ = 0     → atlas is coherent (sections glue)
//! H¹ ≠ 0     → H¹ obstruction (non-trivial cocycles prevent gluing)
//! ```
//!
//! This is the "auditor" lambda of the Atlas engine: it determines whether
//! the map-of-maps is self-consistent.
//!
//! ## Tower bridges
//! ```text
//! down → L343 (Sheaf Fusion — consistency of local models)
//!        L301 (Purity Judge — governance obstruction detection)
//!        L336 (Persistent Homology — persistent H¹ features)
//! up   → L350 (Atlas Nerve — nerve coherence)
//! ```

use serde::{Deserialize, Serialize};

// ============================================================================
// Types
// ============================================================================

/// A transition function on an overlap between two patches.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TransitionFunction {
    pub patch_i: usize,
    pub patch_j: usize,
    /// The transition map data (could be a matrix, coefficients, etc.).
    pub transition_data: Vec<f64>,
}

/// Input for atlas coherence checking.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceInput {
    /// Number of patches in the atlas.
    pub num_patches: usize,
    /// Transition functions on overlaps.
    pub transitions: Vec<TransitionFunction>,
    /// Triple overlap data (for the cocycle condition).
    pub triple_overlaps: Vec<(usize, usize, usize)>,
}

/// The coherence verdict.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceVerdict {
    /// Whether the atlas is coherent (H¹ = 0).
    pub is_coherent: bool,
    /// The H¹ obstruction classes found.
    pub obstructions: Vec<Obstruction>,
    /// Total obstruction norm: ||H¹||.
    pub obstruction_norm: f64,
    /// Number of triple overlaps checked.
    pub triples_checked: usize,
    /// Number of cocycle violations found.
    pub violations: usize,
}

/// A specific H¹ obstruction (cocycle that doesn't cobound).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Obstruction {
    /// The triple overlap where the violation occurs.
    pub patches: (usize, usize, usize),
    /// The cocycle value: g_{ij} ∘ g_{jk} ∘ g_{ki} - id.
    pub cocycle_residual: f64,
    /// Severity classification.
    pub severity: ObstructionSeverity,
}

/// Severity of an obstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionSeverity {
    /// Minor numerical error (< 1e-6).
    Negligible,
    /// Significant but possibly fixable (< 0.1).
    Repairable,
    /// Fundamental obstruction (≥ 0.1).
    Fundamental,
}

// ============================================================================
// Operator
// ============================================================================

/// Check atlas coherence by computing the Čech H¹ obstruction.
///
/// This is the core SEARCH operator:
/// ```text
/// check_coherence: CoherenceInput → CoherenceVerdict
/// ```
///
/// For each triple overlap (i, j, k), verify the cocycle condition:
/// ```text
/// g_{ij} ∘ g_{jk} ∘ g_{ki} = id
/// ```
///
/// In our representation, this means the composed transition data
/// should be close to the identity.
pub fn check_coherence(input: &CoherenceInput, tolerance: f64) -> CoherenceVerdict {
    let mut obstructions: Vec<Obstruction> = Vec::new();
    let mut max_residual = 0.0_f64;
    let mut violations = 0usize;

    // Build transition lookup: (i, j) → transition data
    let mut transition_map: std::collections::HashMap<(usize, usize), &Vec<f64>> =
        std::collections::HashMap::new();
    for t in &input.transitions {
        transition_map.insert((t.patch_i, t.patch_j), &t.transition_data);
    }

    for &(i, j, k) in &input.triple_overlaps {
        // Compose g_{ij}, g_{jk}, g_{ki}
        let g_ij = transition_map.get(&(i, j));
        let g_jk = transition_map.get(&(j, k));
        let g_ki = transition_map.get(&(k, i));

        let residual = match (g_ij, g_jk, g_ki) {
            (Some(a), Some(b), Some(c)) => cocycle_residual(a, b, c),
            _ => 0.0, // Missing transition → skip (assume identity)
        };

        max_residual = max_residual.max(residual);

        if residual > tolerance {
            violations += 1;
            let severity = if residual < 1e-6 {
                ObstructionSeverity::Negligible
            } else if residual < 0.1 {
                ObstructionSeverity::Repairable
            } else {
                ObstructionSeverity::Fundamental
            };

            obstructions.push(Obstruction {
                patches: (i, j, k),
                cocycle_residual: residual,
                severity,
            });
        }
    }

    CoherenceVerdict {
        is_coherent: violations == 0,
        obstructions,
        obstruction_norm: max_residual,
        triples_checked: input.triple_overlaps.len(),
        violations,
    }
}

/// Compute the cocycle residual: ||g_ij ∘ g_jk ∘ g_ki - id||.
///
/// For simplicity, the composition is component-wise additive (viewing
/// transitions as log-linear maps), so the cocycle condition is
/// g_ij + g_jk + g_ki ≈ 0.
fn cocycle_residual(g_ij: &[f64], g_jk: &[f64], g_ki: &[f64]) -> f64 {
    let n = g_ij.len().min(g_jk.len()).min(g_ki.len());
    let mut sum_sq = 0.0_f64;
    for idx in 0..n {
        let composed = g_ij[idx] + g_jk[idx] + g_ki[idx];
        sum_sq += composed.powi(2);
    }
    sum_sq.sqrt()
}

/// Compute the Čech H⁰ dimension (number of connected components in the nerve).
pub fn h0_dimension(input: &CoherenceInput) -> usize {
    // Union-Find on patches connected by transitions
    let n = input.num_patches;
    if n == 0 {
        return 0;
    }

    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    for t in &input.transitions {
        if t.patch_i < n && t.patch_j < n {
            let ri = find(&mut parent, t.patch_i);
            let rj = find(&mut parent, t.patch_j);
            if ri != rj {
                parent[ri] = rj;
            }
        }
    }

    let mut roots: Vec<usize> = (0..n).map(|i| find(&mut parent, i)).collect();
    roots.sort_unstable();
    roots.dedup();
    roots.len()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_coherent_atlas() {
        // Triangle atlas with consistent transitions: g_01 + g_12 + g_20 = 0
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0, 0.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![0.0, 1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![-1.0, -1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
        assert_eq!(verdict.violations, 0);
    }

    #[test]
    fn test_incoherent_atlas() {
        // Transitions don't satisfy cocycle condition
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![1.0],
                },
                TransitionFunction {
                    patch_i: 2,
                    patch_j: 0,
                    transition_data: vec![1.0],
                },
            ],
            triple_overlaps: vec![(0, 1, 2)],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(!verdict.is_coherent);
        assert!(!verdict.obstructions.is_empty());
        // Residual = |1 + 1 + 1| = 3
        assert!((verdict.obstruction_norm - 3.0).abs() < 1e-10);
    }

    #[test]
    fn test_empty_atlas() {
        let input = CoherenceInput {
            num_patches: 0,
            transitions: vec![],
            triple_overlaps: vec![],
        };
        let verdict = check_coherence(&input, 1e-10);
        assert!(verdict.is_coherent);
    }

    #[test]
    fn test_h0_connected() {
        let input = CoherenceInput {
            num_patches: 3,
            transitions: vec![
                TransitionFunction {
                    patch_i: 0,
                    patch_j: 1,
                    transition_data: vec![],
                },
                TransitionFunction {
                    patch_i: 1,
                    patch_j: 2,
                    transition_data: vec![],
                },
            ],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 1);
    }

    #[test]
    fn test_h0_disconnected() {
        let input = CoherenceInput {
            num_patches: 4,
            transitions: vec![TransitionFunction {
                patch_i: 0,
                patch_j: 1,
                transition_data: vec![],
            }],
            triple_overlaps: vec![],
        };
        assert_eq!(h0_dimension(&input), 3); // {0,1}, {2}, {3}
    }
}
