//! # L350 — Atlas Coherence
//!
//! **Operator:** `atlas → H¹ gluing obstruction metric`
//!
//! The capstone operator of the Atlas Engine. Given an atlas of charts
//! and their transition maps, this operator evaluates the total coherence
//! of the map-space. It computes the **H¹ obstruction** — the degree to
//! which local structures fail to glue into a globally consistent whole.
//!
//! ```text
//! H¹(U, F) = ker(d₁) / im(d₀)
//! ```
//! In practice, it measures the maximum cocycle failure and the spectral
//! gap of the transition graph to determine if the atlas is trivializable,
//! meaning a single global map (ASI optimal policy) can be synthesized.
//!
//! ## Tower bridges
//! ```text
//! down → L348 (Chart Transition — provides the local gluing data)
//!        L342 (Spectral Search — provides expansion properties of the atlas)
//!        L301 (Purity Judge — checks if the atlas mixing breaks purity)
//! ```

use serde::{Deserialize, Serialize};

use crate::ascent::algebra::lambdas::l342::spectral_search::{compute_spectrum, SpectralGraph};
use crate::ascent::algebra::lambdas::l348::chart_transition::{verify_cocycle, TransitionMap};

// ============================================================================
// Types
// ============================================================================

/// An atlas represented by its transition maps.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Atlas {
    /// Number of charts in the atlas.
    pub num_charts: usize,
    /// Transition maps between overlapping charts.
    pub transitions: Vec<TransitionMap>,
}

/// The result of an atlas coherence analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoherenceReport {
    /// Maximum failure of the cocycle condition (H¹ obstruction norm).
    pub max_cocycle_error: f64,
    /// Whether the atlas is topologically coherent (cocycle error ≈ 0).
    pub is_coherent: bool,
    /// Spectral gap of the nerve graph: measures how well-mixed the atlas is.
    pub spectral_gap: f64,
    /// Number of connected components in the atlas.
    pub connected_components: usize,
    /// Maximum nonlinearity among all transitions.
    pub max_nonlinearity: f64,
    /// Overall coherence score [0, 1] (1 = perfect global gluing).
    pub global_coherence_score: f64,
}

// ============================================================================
// Operator
// ============================================================================

/// Analyze the coherence of an atlas to detect H¹ gluing obstructions.
///
/// This is the core SEARCH operator:
/// ```text
/// check_atlas_coherence: Atlas → CoherenceReport
/// ```
///
/// Combines topological (cocycle) and spectral (Laplacian) analysis
/// to produce a unified coherence metric.
pub fn check_atlas_coherence(atlas: &Atlas, tolerance: f64) -> CoherenceReport {
    if atlas.num_charts == 0 {
        return CoherenceReport {
            max_cocycle_error: 0.0,
            is_coherent: true,
            spectral_gap: 0.0,
            connected_components: 0,
            max_nonlinearity: 0.0,
            global_coherence_score: 1.0,
        };
    }

    // 1. Topological coherence: verify cocycle condition
    let cocycle_verdict = verify_cocycle(&atlas.transitions, tolerance);

    // 2. Spectral coherence: build the nerve graph and compute spectrum
    let mut edges = Vec::new();
    let mut max_nonlin = 0.0_f64;

    for t in &atlas.transitions {
        // Edge weight: number of shared points
        let weight = t.point_maps.len() as f64;
        if weight > 0.0 {
            edges.push((t.source_chart, t.target_chart, weight));
            edges.push((t.target_chart, t.source_chart, weight)); // Undirected nerve
        }
        max_nonlin = max_nonlin.max(t.nonlinearity_measure);
    }

    let nerve_graph = SpectralGraph {
        n_vertices: atlas.num_charts,
        edges,
    };
    let spectrum = compute_spectrum(&nerve_graph);

    // 3. Synthesize global coherence score
    // - Coherent if cocycles glue perfectly
    // - Score drops exponentially with cocycle error
    // - Score drops if the atlas is disconnected
    // - High spectral gap = robust gluing

    let cocycle_penalty = (-cocycle_verdict.max_cocycle_error).exp();
    let connectivity_penalty = if spectrum.connected_components > 1 { 0.5 } else { 1.0 };
    
    // Normalize spectral gap roughly (empirical scaling based on max degree)
    // For a highly connected map-space, spectral_gap >> 0.
    let spectral_bonus = (1.0 + spectrum.spectral_gap).log10().min(1.0) * 0.1;

    let mut score = cocycle_penalty * connectivity_penalty + spectral_bonus;
    score = score.clamp(0.0, 1.0);

    CoherenceReport {
        max_cocycle_error: cocycle_verdict.max_cocycle_error,
        is_coherent: cocycle_verdict.cocycle_holds,
        spectral_gap: spectrum.spectral_gap,
        connected_components: spectrum.connected_components,
        max_nonlinearity: max_nonlin,
        global_coherence_score: score,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::l348::chart_transition::TransitionPoint;

    #[test]
    fn test_perfect_coherence() {
        // Two identical charts
        let atlas = Atlas {
            num_charts: 2,
            transitions: vec![
                TransitionMap {
                    source_chart: 0,
                    target_chart: 1,
                    point_maps: vec![
                        TransitionPoint { point_id: 0, source_coords: vec![1.0], target_coords: vec![1.0] }
                    ],
                    is_consistent: true,
                    nonlinearity_measure: 0.0,
                }
            ],
        };
        let report = check_atlas_coherence(&atlas, 1e-10);
        assert!(report.is_coherent);
        assert_eq!(report.max_cocycle_error, 0.0);
        assert_eq!(report.connected_components, 1);
        assert!(report.spectral_gap > 0.0);
        assert!(report.global_coherence_score > 0.9);
    }

    #[test]
    fn test_disconnected_atlas() {
        // Two charts, no transitions
        let atlas = Atlas { num_charts: 2, transitions: vec![] };
        let report = check_atlas_coherence(&atlas, 1e-10);
        assert!(report.is_coherent); // vacuously true
        assert_eq!(report.connected_components, 2);
        assert_eq!(report.spectral_gap, 0.0);
        // Penalty for disconnection
        assert!(report.global_coherence_score <= 0.5);
    }
}
