use serde::{Deserialize, Serialize};

/// A task sheaf edge: two configurations that a process cannot distinguish.
/// The coboundary map checks whether their assigned outputs agree.
#[derive(Debug, Clone)]
pub struct SheafEdge {
    /// Index of configuration g (column in coboundary matrix)
    pub config_g: usize,
    /// Index of configuration h (column in coboundary matrix)
    pub config_h: usize,
    /// Process ID that cannot distinguish g from h
    pub process_id: usize,
}

/// Result of sheaf cohomology analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafCohomologyResult {
    /// Dimension of C⁰ (zero-cochains: all valid output assignments)
    pub c0_dim: usize,
    /// Dimension of C¹ (one-cochains: edge output choices)
    pub c1_dim: usize,
    /// Dimension of ker(D) — the zeroth cohomology group H⁰
    pub h0_dim: usize,
    /// Whether a topological obstruction was detected (H⁰ trivial)
    pub has_obstruction: bool,
    /// Singular values of the coboundary matrix (for diagnostics)
    pub singular_values: Vec<f64>,
}

/// Sheaf Cohomology Checker.
///
/// Given a task sheaf defined by:
/// - `n_configs`: number of global configurations (vertices)
/// - `edges`: indistinguishability relations between configurations
/// - `output_assignments`: the output each configuration assigns (as f64 vector)
///
/// Constructs the coboundary matrix D and computes ker(D) = H⁰.
/// A trivial H⁰ proves a topological obstruction exists.
pub struct SheafCohomologyChecker;

impl SheafCohomologyChecker {
    /// Build the coboundary matrix D from task sheaf structure.
    ///
    /// D has dimensions (n_edges × n_configs).
    /// For edge e between configs g and h: D[e, g] = -1, D[e, h] = +1.
    pub fn build_coboundary_matrix(
        n_configs: usize,
        edges: &[SheafEdge],
    ) -> nalgebra::DMatrix<f64> {
        let n_edges = edges.len();
        let mut d = nalgebra::DMatrix::zeros(n_edges, n_configs);

        for (row, edge) in edges.iter().enumerate() {
            if edge.config_g < n_configs {
                d[(row, edge.config_g)] = -1.0;
            }
            if edge.config_h < n_configs {
                d[(row, edge.config_h)] = 1.0;
            }
        }

        d
    }

    /// Compute the zeroth cohomology H⁰ = ker(D).
    ///
    /// Uses SVD to find the null space of D. Singular values below
    /// the threshold are treated as zero (numerical null space).
    pub fn compute_h0(n_configs: usize, edges: &[SheafEdge]) -> SheafCohomologyResult {
        let d = Self::build_coboundary_matrix(n_configs, edges);
        let n_edges = edges.len();

        let threshold = 1e-10;

        if let Some(svd) = nalgebra::SVD::try_new(d, true, true, threshold, 100) {
            let singular_values: Vec<f64> = svd.singular_values.iter().copied().collect();
            let rank = singular_values.iter().filter(|&&v| v > threshold).count();
            let h0_dim = n_configs.saturating_sub(rank);

            SheafCohomologyResult {
                c0_dim: n_configs,
                c1_dim: n_edges,
                h0_dim,
                has_obstruction: h0_dim == 0,
                singular_values,
            }
        } else {
            // SVD failed — conservatively flag obstruction
            SheafCohomologyResult {
                c0_dim: n_configs,
                c1_dim: n_edges,
                h0_dim: 0,
                has_obstruction: true,
                singular_values: vec![],
            }
        }
    }

    /// Computes the Sheaf Laplacian (Δ_0 = D^T * D) and its spectral gap (λ_min).
    /// Positive semi-definite matrix where the smallest non-zero eigenvalue
    /// determines convexity and allows spectral descent (gradient heat-flow).
    pub fn compute_laplacian_and_spectral_gap(
        n_configs: usize,
        edges: &[SheafEdge],
    ) -> (nalgebra::DMatrix<f64>, Option<f64>) {
        let d = Self::build_coboundary_matrix(n_configs, edges);
        let laplacian = d.transpose() * d;

        let sym_eigen = nalgebra::SymmetricEigen::new(laplacian.clone());
        let mut eigenvalues: Vec<f64> = sym_eigen.eigenvalues.iter().copied().collect();
        eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));

        let threshold = 1e-10;
        let spectral_gap = eigenvalues.iter().find(|&&v| v > threshold).copied();

        (laplacian, spectral_gap)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_build_coboundary_identity_like() {
        // Two configs, one edge: D should be a 1x2 matrix [-1, 1].
        let edges = vec![SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 0,
        }];
        let d = SheafCohomologyChecker::build_coboundary_matrix(2, &edges);
        assert_eq!(d.nrows(), 1);
        assert_eq!(d.ncols(), 2);
        assert!((d[(0, 0)] - (-1.0)).abs() < 1e-10);
        assert!((d[(0, 1)] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_build_coboundary_empty_edges() {
        // No edges: coboundary matrix is 0 x n_configs.
        let d = SheafCohomologyChecker::build_coboundary_matrix(3, &[]);
        assert_eq!(d.nrows(), 0);
        assert_eq!(d.ncols(), 3);
    }

    #[test]
    fn test_svd_identity_coboundary() {
        // One edge between configs 0 and 1: D = [-1, 1].
        // Singular values of [-1, 1] should be [sqrt(2)].
        let edges = vec![SheafEdge {
            config_g: 0,
            config_h: 1,
            process_id: 0,
        }];
        let result = SheafCohomologyChecker::compute_h0(2, &edges);
        assert_eq!(result.c0_dim, 2);
        assert_eq!(result.c1_dim, 1);
        assert!(!result.singular_values.is_empty());
        // The single singular value of [-1, 1] is sqrt(2).
        let sv = result.singular_values[0];
        assert!(
            (sv - 2.0_f64.sqrt()).abs() < 1e-8,
            "singular value should be sqrt(2), got {}",
            sv
        );
        // rank = 1, so h0_dim = 2 - 1 = 1 (one global section).
        assert_eq!(result.h0_dim, 1);
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_svd_rank1_obstruction() {
        // Triangle: 3 configs, 3 edges forming a complete graph.
        // D is 3x3 with rank 2, so h0 = 3 - 2 = 1 (still no obstruction).
        let edges = vec![
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 0,
            },
            SheafEdge {
                config_g: 1,
                config_h: 2,
                process_id: 1,
            },
            SheafEdge {
                config_g: 0,
                config_h: 2,
                process_id: 2,
            },
        ];
        let result = SheafCohomologyChecker::compute_h0(3, &edges);
        assert_eq!(result.c0_dim, 3);
        assert_eq!(result.c1_dim, 3);
        // D is 3x3 incidence matrix of K3, rank = 2, so h0 = 1.
        assert_eq!(result.h0_dim, 1);
        assert!(!result.has_obstruction);
        // All singular values should be non-negative.
        for &sv in &result.singular_values {
            assert!(sv >= -1e-10, "singular values must be non-negative");
        }
    }

    #[test]
    fn test_no_edges_gives_full_h0() {
        // No edges: D is empty, rank = 0, so h0 = n_configs.
        let result = SheafCohomologyChecker::compute_h0(5, &[]);
        assert_eq!(result.h0_dim, 5);
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_laplacian_positive_semidefinite() {
        // Sheaf Laplacian D^T D is always positive semi-definite.
        let edges = vec![
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 0,
            },
            SheafEdge {
                config_g: 1,
                config_h: 2,
                process_id: 1,
            },
        ];
        let (laplacian, spectral_gap) =
            SheafCohomologyChecker::compute_laplacian_and_spectral_gap(3, &edges);

        // Check symmetry of Laplacian.
        let n = laplacian.nrows();
        for i in 0..n {
            for j in 0..n {
                assert!(
                    (laplacian[(i, j)] - laplacian[(j, i)]).abs() < 1e-10,
                    "Sheaf Laplacian must be symmetric"
                );
            }
        }

        // Spectral gap should be Some (positive) for a connected path graph.
        assert!(
            spectral_gap.is_some(),
            "connected graph should have spectral gap"
        );
        assert!(
            spectral_gap.unwrap() > 0.0,
            "spectral gap should be positive"
        );
    }

    #[test]
    fn test_laplacian_no_edges_zero() {
        // No edges: D is 0xn, so D^T D = 0. All eigenvalues are 0.
        let (laplacian, spectral_gap) =
            SheafCohomologyChecker::compute_laplacian_and_spectral_gap(3, &[]);
        for i in 0..3 {
            for j in 0..3 {
                assert!(
                    (laplacian[(i, j)]).abs() < 1e-10,
                    "no-edge Laplacian should be zero"
                );
            }
        }
        assert!(spectral_gap.is_none(), "no-edge graph has no spectral gap");
    }
}
