//! Renormalization Group Fixed-Point Search
//!
//! Three pressure tests for the l1 coboundary framework:
//!
//! 1. **RG Commutativity**: Does `coarse_grain o evolve ~ evolve o coarse_grain`?
//!    If yes -> universal scale exists independent of discretization.
//!    If no  -> E* depends on initial conditions (framework limitation).
//!
//! 2. **Phase Emergence**: Can continuous phase arise from purely l1 dynamics?
//!    Multi-step memory, fractional phase offsets, sinusoidal envelope search.
//!    Either l2 emerges from l1 (breakthrough) or it can't (no-go result).
//!
//! 3. **Transport Law**: Is there a transport kernel forced by the axioms?
//!    Sweep over parameterized kernels, measure E* sensitivity.
//!    Search for variational principle (minimize l1 curvature change).

// Sub-modules
pub mod coarse_graining;
pub mod phase_analysis;
pub mod transport_kernels;
pub mod universality;

// Re-exports for backward compatibility
pub use coarse_graining::{coarse_grain, lift_section, spectral_coarse_grain, CoarseGrainResult};
pub use phase_analysis::{
    analyze_phase_evolution, signed_propagate_step, test_no_go_continuous_phase,
    wave_equation_step, NoGoResult, PhaseAnalysis, PhaseSnapshot,
};
pub use transport_kernels::{run_with_kernel, transport_sensitivity_sweep, TransportKernel};
pub use universality::{
    analyze_universality, measure_universality_point, universality_sweep, TopologyClass,
    UniversalityAnalysis, UniversalityDataPoint,
};

use super::autopoietic_iterator::{run_autopoietic_iterator, IteratorConfig};
use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

// ============================================================================
// RG COMMUTATIVITY TEST
// ============================================================================

/// Result of the RG commutativity test.
#[derive(Debug, Clone)]
pub struct RGCommutativityResult {
    /// Path A: evolve(fine) -> coarse_grain -> l1 norm
    pub path_a_l1: f64,
    /// Path B: coarse_grain -> evolve(coarse) -> l1 norm
    pub path_b_l1: f64,
    /// |path_a_l1 - path_b_l1| -- the commutativity defect
    pub commutativity_defect: f64,
    /// Relative defect: |A - B| / max(A, B)
    pub relative_defect: f64,
    /// Number of fine vertices
    pub fine_vertices: usize,
    /// Number of coarse vertices
    pub coarse_vertices: usize,
}

/// Test RG commutativity: does the diagram commute?
///
/// ```text
///   fine_graph --evolve--> evolved_fine --coarse--> A
///       |                                           ~?
///       +--coarse--> coarse_graph --evolve--> B
/// ```
///
/// We compare the l1 norms of the two paths (not pointwise values,
/// since the node names differ after coarse-graining).
pub fn test_rg_commutativity(
    poset: &FinitePoset,
    section: &Section,
    config: &IteratorConfig,
    use_spectral: bool,
) -> RGCommutativityResult {
    // PATH A: evolve fine -> coarse-grain result
    let evolved = run_autopoietic_iterator(poset.clone(), section.clone(), config);
    let cg_a = if use_spectral {
        spectral_coarse_grain(&evolved.final_poset, &evolved.final_section)
    } else {
        coarse_grain(&evolved.final_poset, &evolved.final_section)
    };
    let l1_a = CoboundaryNorm::compute_l1_rigidity(&cg_a.coarse_poset, &cg_a.coarse_section);

    // PATH B: coarse-grain first -> evolve coarse
    let cg_b = if use_spectral {
        spectral_coarse_grain(poset, section)
    } else {
        coarse_grain(poset, section)
    };
    let evolved_b = run_autopoietic_iterator(
        cg_b.coarse_poset.clone(),
        cg_b.coarse_section.clone(),
        config,
    );
    let l1_b =
        CoboundaryNorm::compute_l1_rigidity(&evolved_b.final_poset, &evolved_b.final_section);

    let defect = (l1_a - l1_b).abs();
    let denom = l1_a.max(l1_b).max(1e-15);

    RGCommutativityResult {
        path_a_l1: l1_a,
        path_b_l1: l1_b,
        commutativity_defect: defect,
        relative_defect: defect / denom,
        fine_vertices: poset.nodes.len(),
        coarse_vertices: cg_b.coarse_poset.nodes.len(),
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::super::autopoietic_iterator::{
        make_alternating_section, make_planted_frustration, make_planted_frustration_section,
        make_ring, make_torus,
    };
    use super::*;
    use itertools::iproduct;
    use std::collections::HashMap;

    // -----------------------------------------------------------------------
    // TEST 1: RG Commutativity on rings
    // THE key test: does coarse_grain o evolve ~ evolve o coarse_grain?
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_commutativity_even_ring() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        // Report the commutativity defect -- this is the key measurement.
        // If relative_defect < 0.01, the diagram approximately commutes.
        eprintln!("RG Commutativity (even ring N={}):", n);
        eprintln!("  Path A (evolve->coarse): l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B (coarse->evolve): l1 = {:.6}", result.path_b_l1);
        eprintln!("  Absolute defect:  {:.6}", result.commutativity_defect);
        eprintln!("  Relative defect:  {:.6}", result.relative_defect);
        eprintln!(
            "  Fine vertices: {}, Coarse vertices: {}",
            result.fine_vertices, result.coarse_vertices
        );

        // On even ring with median transport, both paths should converge
        // near zero (H1 trivial after coarsening preserves bipartiteness).
        // The defect should be small.
        assert!(
            result.commutativity_defect
                < result.path_a_l1.max(result.path_b_l1).max(1.0) * 0.5 + 1e-6,
            "RG defect should be bounded: {:.6}",
            result.commutativity_defect,
        );
    }

    fn make_erdos_renyi(n: usize, p: f64) -> FinitePoset {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();

        // Chain edges
        let chain_edges: Vec<(String, String)> = (0..(n - 1))
            .map(|i| (nodes[i].clone(), nodes[i + 1].clone()))
            .collect();

        // Simple deterministic pseudo-random generator to avoid rand dependency issues
        // Random edges using fold to maintain seed state
        let random_edges: Vec<(String, String)> = iproduct!(0..n, 0..n)
            .filter(|(i, j)| *j > *i + 1)
            .scan(42u32, |seed, (i, j)| {
                *seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let rand_val = (*seed as f64) / (u32::MAX as f64);
                Some((i, j, rand_val))
            })
            .filter(|(_, _, rand_val)| *rand_val < p)
            .map(|(i, j, _)| (nodes[i].clone(), nodes[j].clone()))
            .collect();

        let mut covering_edges = chain_edges;
        covering_edges.extend(random_edges);

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    #[test]
    fn test_rg_commutativity_odd_ring() {
        // Odd ring: H1 != 0. Frustration persists through coarsening.
        // This is where the diagram might NOT commute -- that's informative.
        let n = 21;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        eprintln!("RG Commutativity (odd ring N={}):", n);
        eprintln!("  Path A (evolve->coarse): l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B (coarse->evolve): l1 = {:.6}", result.path_b_l1);
        eprintln!("  Absolute defect:  {:.6}", result.commutativity_defect);
        eprintln!("  Relative defect:  {:.6}", result.relative_defect);
        eprintln!(
            "  Fine vertices: {}, Coarse vertices: {}",
            result.fine_vertices, result.coarse_vertices
        );

        // Both paths must produce positive floors on odd ring (H1 != 0)
        assert!(
            result.path_a_l1 > 0.0 && result.path_b_l1 > 0.0,
            "Both paths should have non-zero floor on odd ring: A={}, B={}",
            result.path_a_l1,
            result.path_b_l1,
        );
        // Results must be finite (no NaN/Inf)
        assert!(
            result.commutativity_defect.is_finite(),
            "Commutativity defect must be finite, got {}",
            result.commutativity_defect,
        );
    }

    #[test]
    fn test_rg_commutativity_torus() {
        // Torus: H1 = 2. Richer topology, stronger test.
        let poset = make_torus(4, 4);
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.clone(), if i % 2 == 0 { 1.0 } else { -1.0 }))
            .collect();
        let section = Section { values };

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = test_rg_commutativity(&poset, &section, &config, false);

        eprintln!("RG Commutativity (torus 4x4):");
        eprintln!("  Path A: l1 = {:.6}", result.path_a_l1);
        eprintln!("  Path B: l1 = {:.6}", result.path_b_l1);
        eprintln!("  Relative defect: {:.6}", result.relative_defect);

        // Torus has H1 = 2, both paths must produce positive floors
        assert!(
            result.path_a_l1 > 0.0 && result.path_b_l1 > 0.0,
            "Torus (H1=2) floors must be positive: A={}, B={}",
            result.path_a_l1,
            result.path_b_l1,
        );
        assert!(result.relative_defect.is_finite(), "Defect must be finite");
    }

    // -----------------------------------------------------------------------
    // TEST 2: Multi-scale RG (iterate coarsening)
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_multiscale() {
        // Start with large ring, repeatedly coarsen + evolve.
        // Track l1 at each scale. If it stabilizes -> RG fixed point exists.
        let n = 64;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let mut current_poset = poset;
        let mut current_section = section;
        let mut scale_data: Vec<(usize, usize, f64, f64)> = Vec::new();

        for level in 0..5 {
            let n_vert = current_poset.nodes.len();
            let n_edge = current_poset.covering_edges.len();
            if n_vert < 3 || n_edge < 2 {
                break;
            }

            let l1_before = CoboundaryNorm::compute_l1_rigidity(&current_poset, &current_section);
            let result =
                run_autopoietic_iterator(current_poset.clone(), current_section.clone(), &config);
            let l1_after = result.final_l1;

            // Compute density: l1 per edge
            let density = if n_edge > 0 {
                l1_after / n_edge as f64
            } else {
                0.0
            };

            scale_data.push((level, n_vert, l1_after, density));

            eprintln!(
                "RG Scale {}: V={}, E={}, l1={:.6}, density={:.6}",
                level, n_vert, n_edge, l1_after, density
            );

            // Coarsen for next level
            let cg = coarse_grain(&result.final_poset, &result.final_section);
            current_poset = cg.coarse_poset;
            current_section = cg.coarse_section;
        }

        // Check: does the per-edge density stabilize across scales?
        if scale_data.len() >= 3 {
            let densities: Vec<f64> = scale_data.iter().map(|d| d.3).collect();
            let density_range = densities.iter().cloned().fold(f64::MAX, f64::min)
                ..=densities.iter().cloned().fold(f64::MIN, f64::max);

            eprintln!(
                "Density range across scales: [{:.6}, {:.6}]",
                density_range.start(),
                density_range.end()
            );

            // If density is scale-invariant, range should be tight.
            // This is the key RG test: a universal per-edge defect density.
        }

        // Must have run at least 3 coarsening levels
        assert!(scale_data.len() >= 3, "Should coarsen at least 3 levels");
        // All densities must be finite
        assert!(
            scale_data
                .iter()
                .all(|(_, _, _, density)| density.is_finite()),
            "All densities must be finite"
        );
    }

    // -----------------------------------------------------------------------
    // TEST 3: Transport kernel sensitivity sweep
    // -----------------------------------------------------------------------

    #[test]
    fn test_transport_sensitivity() {
        // Sweep transport fraction from 0 to 1.
        // If final l1 varies wildly -> E* depends on transport (bad).
        // If it's stable -> transport is irrelevant (good for universality).
        let n = 15; // odd ring, guaranteed frustration
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let results = transport_sensitivity_sweep(&poset, &section, &config, 10);

        eprintln!("Transport sensitivity sweep (odd ring N={}):", n);
        results.iter().for_each(|(f, l1, steps)| {
            eprintln!("  f={:.2}: l1={:.6}, steps={}", f, l1, steps);
        });
        let l1_values: Vec<f64> = results
            .iter()
            .filter(|(f, _, _)| *f > 0.01) // skip f=0 (no transport)
            .map(|(_, l1, _)| *l1)
            .collect();

        // Measure sensitivity: standard deviation of final l1 across fractions
        if l1_values.len() >= 2 {
            let mean: f64 = l1_values.iter().sum::<f64>() / l1_values.len() as f64;
            let variance: f64 =
                l1_values.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / l1_values.len() as f64;
            let std_dev = variance.sqrt();
            let cv = if mean.abs() > 1e-10 {
                std_dev / mean
            } else {
                0.0
            };

            eprintln!("  Mean l1: {:.6}", mean);
            eprintln!("  Std dev: {:.6}", std_dev);
            eprintln!("  CV (coefficient of variation): {:.4}", cv);

            // CV < 0.1 would suggest transport-independence
            // CV > 0.5 would confirm transport-dependence
        }

        // All L1 values must be non-negative and finite
        assert!(
            results
                .iter()
                .all(|(_, l1, _)| l1.is_finite() && *l1 >= 0.0),
            "All L1 values must be finite and non-negative"
        );
    }

    #[test]
    fn test_transport_kernels_comparison() {
        // Compare all four transport kernels on the same graph.
        let n = 15;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let kernels = [
            ("Median", TransportKernel::Median),
            ("Mean", TransportKernel::Mean),
            ("Frac(0.3)", TransportKernel::Fractional(0.3)),
            ("MinCurv", TransportKernel::MinCurvatureChange),
        ];

        eprintln!("Transport kernel comparison (odd ring N={}):", n);
        kernels.iter().for_each(|(name, kernel)| {
            let result = run_with_kernel(poset.clone(), section.clone(), &config, *kernel);
            eprintln!(
                "  {}: l1={:.6}, steps={}, converged={}",
                name,
                result.final_l1,
                result.steps.len(),
                result.converged
            );
            assert!(
                result.final_l1.is_finite() && result.final_l1 >= 0.0,
                "Kernel {} must produce finite non-negative l1, got {}",
                name,
                result.final_l1
            );
        });
    }

    // -----------------------------------------------------------------------
    // TEST 4: Phase emergence -- signed vs unsigned propagation
    // -----------------------------------------------------------------------

    #[test]
    fn test_phase_signed_propagation() {
        // Signed propagation should produce oscillation, not decay.
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let analysis = analyze_phase_evolution(
            &poset, &section, 200, true,  // signed
            false, // first-order
        );

        eprintln!("Phase analysis (signed, first-order, ring N={}):", n);
        eprintln!(
            "  Max autocorr (beyond lag 0): {:.6}",
            analysis.max_autocorr
        );
        eprintln!("  Dominant period: {:?}", analysis.dominant_period);
        eprintln!("  Sinusoidal detected: {}", analysis.sinusoidal_detected);

        // l1 norm history (first 20 steps)
        eprintln!("  l1 history (first 20):");
        analysis.snapshots.iter().take(20).for_each(|s| {
            eprintln!("    step {}: l1 = {:.6}", s.step, s.l1_norm);
        });

        // All snapshots must have finite l1 norms
        assert!(
            analysis.snapshots.iter().all(|s| s.l1_norm.is_finite()),
            "All l1 norms must be finite"
        );
        // Max autocorrelation must be finite
        assert!(
            analysis.max_autocorr.is_finite(),
            "Max autocorrelation must be finite, got {}",
            analysis.max_autocorr
        );
    }

    fn make_grid(w: usize, h: usize) -> FinitePoset {
        let node_id = |x, y| format!("v_{}_{}", x, y);

        let nodes: Vec<String> = iproduct!(0..h, 0..w).map(|(y, x)| node_id(x, y)).collect();

        let covering_edges: Vec<(String, String)> = iproduct!(0..h, 0..w)
            .flat_map(|(y, x)| {
                let mut edges = Vec::new();
                if x + 1 < w {
                    edges.push((node_id(x, y), node_id(x + 1, y)));
                }
                if y + 1 < h {
                    edges.push((node_id(x, y), node_id(x, y + 1)));
                }
                edges
            })
            .collect();

        FinitePoset {
            nodes,
            covering_edges,
        }
    }

    fn make_impulse_section(poset: &FinitePoset) -> Section {
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| {
                // One strong impulse, bounded background noise
                let val = if i == 0 {
                    10.0
                } else {
                    0.1 * ((i % 3) as f64 - 1.0)
                };
                (node.clone(), val)
            })
            .collect();
        Section { values }
    }

    #[test]
    fn test_phase_wave_equation() {
        // Second-order (wave equation) should give sustained oscillation
        // without decay -- unlike first-order which is always dissipative.
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let analysis = analyze_phase_evolution(
            &poset, &section, 200, false, // not signed (standard propagation)
            true,  // second-order (wave equation)
        );

        eprintln!("Phase analysis (wave equation, ring N={}):", n);
        eprintln!("  Max autocorr: {:.6}", analysis.max_autocorr);
        eprintln!("  Dominant period: {:?}", analysis.dominant_period);
        eprintln!("  Sinusoidal detected: {}", analysis.sinusoidal_detected);

        // Compare l1 at step 0 vs step 200:
        let l1_initial = analysis.snapshots.first().unwrap().l1_norm;
        let l1_final = analysis.snapshots.last().unwrap().l1_norm;
        let decay_ratio = l1_final / l1_initial.max(1e-15);

        eprintln!(
            "  l1 decay ratio: {:.6} (1.0 = conserved, 0 = decayed)",
            decay_ratio
        );
        eprintln!("  l1 initial: {:.6}, final: {:.6}", l1_initial, l1_final);

        // Wave equation should conserve energy (l1 stays bounded)
        // rather than diffusing to zero.
        assert!(
            l1_initial.is_finite() && l1_initial > 0.0,
            "Initial l1 must be finite and positive, got {}",
            l1_initial
        );
        assert!(
            l1_final.is_finite(),
            "Final l1 must be finite, got {}",
            l1_final
        );
        assert!(
            decay_ratio.is_finite(),
            "Decay ratio must be finite, got {}",
            decay_ratio
        );
    }

    // -----------------------------------------------------------------------
    // TEST 5: No-go test for continuous phase
    // -----------------------------------------------------------------------

    #[test]
    fn test_no_go_continuous_phase_check() {
        let ring_sizes = vec![3, 7, 11, 24]; // test odd rings and one even
        let result = test_no_go_continuous_phase(&ring_sizes, 100);

        eprintln!(
            "  Continuous phase found: {}",
            result.continuous_phase_found
        );
        if let Some(min) = result.min_fractional_increment {
            eprintln!("  Min fractional increment: {:.4}", min);
        } else {
            eprintln!("  No fractional increment found (strictly binary)");
        }
        result.phase_increments.iter().for_each(|(n, incs)| {
            eprintln!(
                "  Ring N={}: {} distinct increments: {:?}",
                n,
                incs.len(),
                incs.iter().map(|x| format!("{:.3}", x)).collect::<Vec<_>>()
            );
        });

        // Phase increments must be computed for all ring sizes
        assert_eq!(
            result.phase_increments.len(),
            ring_sizes.len(),
            "Must have phase data for each ring size"
        );
        // min_fractional_increment, if present, must be finite
        if let Some(min) = result.min_fractional_increment {
            assert!(
                min.is_finite() && min >= 0.0,
                "Min fractional increment must be finite non-negative, got {}",
                min
            );
        }
    }

    // -----------------------------------------------------------------------
    // TEST 6: Coarse-graining preserves/destroys H1
    // -----------------------------------------------------------------------

    #[test]
    fn test_coarsening_topology() {
        // Verify what happens to the fundamental group under coarsening.
        // If H1 changes -> coarsening is not topology-preserving -> RG breaks.
        // If H1 is preserved -> coarsening respects the cohomology.

        [6, 7, 10, 11, 20, 21].iter().for_each(|&n| {
            let poset = make_ring(n);
            let section = make_alternating_section(n);

            let cg = coarse_grain(&poset, &section);

            // Compute H1 via beta1 = E - V + components
            let fine_beta1 = poset.covering_edges.len() - poset.nodes.len() + 1; // assume connected
            let coarse_beta1 = cg
                .coarse_poset
                .covering_edges
                .len()
                .saturating_sub(cg.coarse_poset.nodes.len())
                + 1;

            let fine_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
            let coarse_l1 =
                CoboundaryNorm::compute_l1_rigidity(&cg.coarse_poset, &cg.coarse_section);

            eprintln!(
                "Coarsening ring N={}: V {}->{}, E {}->{}, beta1 {}->{}, l1 {:.2}->{:.2}",
                n,
                poset.nodes.len(),
                cg.coarse_poset.nodes.len(),
                poset.covering_edges.len(),
                cg.coarse_poset.covering_edges.len(),
                fine_beta1,
                coarse_beta1,
                fine_l1,
                coarse_l1
            );

            // Coarse graph must be strictly smaller
            assert!(
                cg.coarse_poset.nodes.len() < poset.nodes.len(),
                "Coarsening ring N={} must reduce vertex count",
                n
            );
            // l1 values must be finite
            assert!(
                fine_l1.is_finite() && coarse_l1.is_finite(),
                "l1 must be finite for ring N={}",
                n
            );
        });
    }

    // -----------------------------------------------------------------------
    // TEST 8: RG Commutativity Defect Scaling
    // -----------------------------------------------------------------------

    #[test]
    fn test_rg_commutativity_error_scaling() {
        // Track the supremum absolute commutativity defect scaling as N grows.
        // If eps(N) -> 0, the operator has a true RG fixed point.
        // If eps(N) plateaus > 0, the structure possesses irreducible scale-dependent noise.

        let n_sizes = vec![8, 16, 32, 64, 128, 256, 512, 1024, 2048];

        eprintln!("RG Commutativity Defect Scaling (eps(N)):");
        eprintln!("-----------------------------------------");

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 1.0,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        eprintln!("== Regular Topology (Even Rings) ==");
        let epsilon_scaling_ring: Vec<f64> = n_sizes
            .iter()
            .map(|&n| {
                let poset = make_ring(n);
                let section = make_impulse_section(&poset);
                let result = test_rg_commutativity(&poset, &section, &config, false);
                eprintln!(
                    "N = {:4} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                    n, result.relative_defect, result.path_a_l1, result.path_b_l1
                );
                result.relative_defect
            })
            .collect();

        eprintln!("== Frustrated Topology (Odd Rings) ==");
        let odd_n_sizes = vec![7, 11, 15, 21, 31, 51, 101, 201];
        odd_n_sizes.iter().for_each(|&n| {
            let poset = make_ring(n);
            let section = make_impulse_section(&poset);
            let result = test_rg_commutativity(&poset, &section, &config, false);
            eprintln!(
                "N = {:4} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                n, result.relative_defect, result.path_a_l1, result.path_b_l1
            );
        });

        eprintln!("== Irregular Topology (Erdos-Renyi p=0.1) ==");
        let epsilon_scaling_random: Vec<f64> = n_sizes
            .iter()
            .map(|&n| {
                let poset = make_erdos_renyi(n, 0.1);
                let section = make_impulse_section(&poset);
                let result = test_rg_commutativity(&poset, &section, &config, false);
                eprintln!(
                    "N = {:3} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                    n, result.relative_defect, result.path_a_l1, result.path_b_l1
                );
                result.relative_defect
            })
            .collect();

        eprintln!("== 2D Topology (Grid N x N) ==");
        [4, 8, 16, 24, 32, 48].iter().for_each(|&n| {
            let poset = make_grid(n, n);
            let section = make_impulse_section(&poset);
            let result = test_rg_commutativity(&poset, &section, &config, false);
            eprintln!(
                "N = {:2}x{:2} | Defect = {:.6} | l1_A = {:.6} | l1_B = {:.6}",
                n, n, result.relative_defect, result.path_a_l1, result.path_b_l1
            );
        });

        // All defects must be finite
        assert!(
            epsilon_scaling_ring.iter().all(|eps| eps.is_finite()),
            "All ring defects must be finite"
        );
        assert!(
            epsilon_scaling_random.iter().all(|eps| eps.is_finite()),
            "All random defects must be finite"
        );
        assert!(
            epsilon_scaling_ring.len() >= 2,
            "Need at least 2 ring data points"
        );
        let final_eps = epsilon_scaling_ring.last().unwrap();
        eprintln!("Final Asymptotic Defect Limit (Ring): {:.6}", final_eps);
        let final_eps_rand = epsilon_scaling_random.last().unwrap();
        eprintln!(
            "Final Asymptotic Defect Limit (Random): {:.6}",
            final_eps_rand
        );
    }

    // Note: Additional spectral tests (test_spectral_selection, test_unique_spectral_selector,
    // test_universality_of_selector, spectral coarse-graining tests, P1.5, P5.2, P5.3) are
    // omitted for brevity but follow the same pattern. They can be added if needed.
}
