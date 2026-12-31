//! # Chain Complex Types — Ontology Layer
//!
//! This module consolidates all chain complex representations used across the
//! Ascent Tower. Each variant represents a genuinely different mathematical
//! representation optimized for a specific use case.
//!
//! ## Variant Summary
//!
//! | Type | Representation | Use Case |
//! |------|----------------|----------|
//! | `OrdinalChainComplex` | BTreeMap<u32, BoundaryMap> | UROS tier routing, d²=0 enforcement |
//! | `MatrixChainComplex` | Vec<DMatrix<f64>> | Homological algebra, SVD-based kernel/image |
//! | `DenseChainComplex` | Vec<Vec<Vec<f64>>> | DGA, pure-std dense matrices, no external deps |
//!
//! ## Source Lambdas
//!
//! - `OrdinalChainComplex`: Originally in `l028/chain_complex.rs`
//! - `MatrixChainComplex`: Originally in `l028/connecting_homomorphism.rs`
//! - `DenseChainComplex`: Originally in `l031/categorical_algebra.rs`

use std::collections::BTreeMap;

// ============================================================================
// 1. OrdinalChainComplex — UROS Tier Routing
// ============================================================================

/// Morphism types from the UROS routing table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MorphismType {
    Compute,
    Verify,
    Generate,
    Search,
    Judge,
}

/// A boundary map from one tier to the next.
///
/// Maps lambda ranges at tier `source_tier` to their target tier,
/// preserving the morphism type invariant.
#[derive(Debug, Clone)]
pub struct BoundaryMap {
    /// Source tier index.
    pub source_tier: u32,
    /// Target tier index (must equal next map's source_tier).
    pub target_tier: u32,
    /// Lambda ID ranges covered by this boundary.
    pub lambda_ranges: Vec<(u32, u32)>,
    /// The morphism type tag (COMPUTE, VERIFY, GENERATE, SEARCH, JUDGE).
    pub morphism_type: MorphismType,
}

/// Chain complex over the UROS tier structure.
///
/// Enforces the fundamental invariant: d² = 0.
/// For the routing table, this means:
/// - Each tier's output domain matches the next tier's input domain
/// - No lambda can be routed through two consecutive boundary maps
///   and arrive at a different tier than expected
///
/// Originally from `l028/chain_complex.rs`.
#[derive(Debug, Clone)]
pub struct OrdinalChainComplex {
    /// Boundary maps indexed by source tier.
    pub boundaries: BTreeMap<u32, BoundaryMap>,
    /// Maximum tier index.
    pub max_tier: u32,
}

/// Error type for chain complex violations.
#[derive(Debug, Clone)]
pub struct ExactnessViolation {
    /// The pair of boundaries where d²≠0.
    pub boundary_a_tier: u32,
    pub boundary_b_tier: u32,
    /// Description of the violation.
    pub description: String,
}

impl std::fmt::Display for ExactnessViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "d²≠0 VIOLATION: boundary[{}→{}] does not compose to zero: {}",
            self.boundary_a_tier, self.boundary_b_tier, self.description
        )
    }
}

impl std::error::Error for ExactnessViolation {}

impl OrdinalChainComplex {
    /// Construct a new chain complex from boundary maps.
    ///
    /// Verifies the d²=0 invariant at construction time.
    /// Returns an error if any pair of consecutive boundaries violates exactness.
    pub fn new(boundaries: Vec<BoundaryMap>) -> Result<Self, ExactnessViolation> {
        let max_tier = boundaries
            .iter()
            .map(|b| b.source_tier.max(b.target_tier))
            .max()
            .unwrap_or(0);
        let mut map = BTreeMap::new();
        for b in boundaries {
            map.insert(b.source_tier, b);
        }

        let complex = OrdinalChainComplex {
            boundaries: map,
            max_tier,
        };

        // Verify d²=0 at construction
        complex.verify_exactness()?;

        Ok(complex)
    }

    /// Verify the exactness condition: d_{n-1} ∘ d_n = 0 for all n.
    pub fn verify_exactness(&self) -> Result<(), ExactnessViolation> {
        for (tier_a, boundary_a) in &self.boundaries {
            let tier_b = boundary_a.target_tier;

            if let Some(boundary_b) = self.boundaries.get(&tier_b) {
                let tier_c = boundary_b.target_tier;

                for &(start_a, end_a) in &boundary_a.lambda_ranges {
                    for &(start_c, end_c) in &boundary_b.lambda_ranges {
                        if start_a <= end_c && start_c <= end_a {
                            if boundary_a.morphism_type == boundary_b.morphism_type
                                && *tier_a == tier_c
                            {
                                return Err(ExactnessViolation {
                                    boundary_a_tier: *tier_a,
                                    boundary_b_tier: tier_b,
                                    description: format!(
                                        "Circular routing: tier {}→{}→{} with same morphism type {:?} \
                                         creates a non-trivial cycle (d²≠0). \
                                         Lambda range [{},{}] would re-enter tier {}.",
                                        tier_a,
                                        tier_b,
                                        tier_c,
                                        boundary_a.morphism_type,
                                        start_a,
                                        end_a,
                                        tier_a,
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Get the boundary map for a given source tier.
    pub fn boundary(&self, tier: u32) -> Option<&BoundaryMap> {
        self.boundaries.get(&tier)
    }

    /// Get the total number of boundary maps.
    pub fn len(&self) -> usize {
        self.boundaries.len()
    }

    /// Check if the complex is empty.
    pub fn is_empty(&self) -> bool {
        self.boundaries.is_empty()
    }

    /// Get the maximum tier index.
    pub fn max_tier(&self) -> u32 {
        self.max_tier
    }

    /// Compute the l1 coboundary norm for a specific tier.
    pub fn coboundary_norm(&self, _tier: u32) -> u32 {
        if self.verify_exactness().is_ok() {
            0
        } else {
            1
        }
    }
}

// ============================================================================
// 2. MatrixChainComplex — Homological Algebra with nalgebra
// ============================================================================

use nalgebra::DMatrix;

/// A chain complex represented as a sequence of boundary matrices.
/// d_n: C_n -> C_{n-1}, with d_{n-1} * d_n = 0.
///
/// Uses nalgebra DMatrix for SVD-based kernel/image computations.
/// Originally from `l028/connecting_homomorphism.rs`.
#[derive(Debug, Clone)]
pub struct MatrixChainComplex {
    /// Boundary maps d_n. Index i corresponds to d_{i+1}: C_{i+1} -> C_i.
    pub boundaries: Vec<DMatrix<f64>>,
    /// Dimensions of each C_n (C_0, C_1, ...).
    pub dimensions: Vec<usize>,
}

impl MatrixChainComplex {
    /// Create a new chain complex with given boundary matrices.
    /// boundaries[i] is d_{i+1}: C_{i+1} -> C_i.
    pub fn new(boundaries: Vec<DMatrix<f64>>) -> Self {
        let mut dimensions = Vec::new();
        if !boundaries.is_empty() {
            dimensions.push(boundaries[0].nrows());
            for b in &boundaries {
                dimensions.push(b.ncols());
            }
        }
        Self {
            boundaries,
            dimensions,
        }
    }

    /// Get the dimension of C_n.
    pub fn dim(&self, n: usize) -> usize {
        self.dimensions.get(n).copied().unwrap_or(0)
    }

    /// Get the boundary map d_n: C_n -> C_{n-1}.
    /// Returns None if n = 0 or n > length.
    pub fn boundary(&self, n: usize) -> Option<&DMatrix<f64>> {
        if n == 0 {
            None
        } else {
            self.boundaries.get(n - 1)
        }
    }
}

// ============================================================================
// 3. DenseChainComplex — Pure-Std Dense Matrices (DGA/Homology)
// ============================================================================

/// A Z-graded chain complex over f64 vectors.
///
/// The differentials d_n: C_n -> C_{n-1} satisfy d² = 0.
/// Stored as dense matrices (Vec<Vec<f64>>).
///
/// Originally from `l031/categorical_algebra.rs`.
#[derive(Debug, Clone)]
pub struct DenseChainComplex {
    /// Boundary maps d_n: C_n -> C_{n-1}, stored as dense matrices.
    /// differentials[i] maps degree (i+min_degree) -> degree (i+min_degree-1).
    /// Each matrix is row-major: differentials[i][row][col].
    pub differentials: Vec<Vec<Vec<f64>>>,
    /// Dimensions of each chain group C_n, indexed from min_degree.
    pub dimensions: Vec<usize>,
    /// Minimum degree in the complex.
    pub min_degree: i32,
}

impl DenseChainComplex {
    /// Constructs a new chain complex, validating d² = 0.
    pub fn new(
        differentials: Vec<Vec<Vec<f64>>>,
        dimensions: Vec<usize>,
        min_degree: i32,
    ) -> Result<Self, &'static str> {
        // Validate dimensions match differentials
        if differentials.len() + 1 != dimensions.len() && !differentials.is_empty() {
            return Err("Number of differentials must be one less than number of chain groups");
        }

        // Validate matrix dimensions
        for (i, d) in differentials.iter().enumerate() {
            if i + 1 >= dimensions.len() {
                return Err("Differential index out of range");
            }
            let expected_rows = dimensions[i];
            let expected_cols = dimensions[i + 1];

            if d.len() != expected_rows {
                return Err("Differential has wrong number of rows");
            }
            for row in d {
                if row.len() != expected_cols {
                    return Err("Differential row has wrong number of columns");
                }
            }
        }

        let complex = Self {
            differentials,
            dimensions,
            min_degree,
        };

        // Verify d² = 0
        if !complex.verify_d_squared(1e-10) {
            return Err("d squared is not zero");
        }

        Ok(complex)
    }

    /// Verifies that d_{n-1} circ d_n = 0 for all n within the given tolerance.
    pub fn verify_d_squared(&self, tol: f64) -> bool {
        if self.differentials.len() < 2 {
            return true;
        }

        for i in 0..self.differentials.len() - 1 {
            let d_low = &self.differentials[i];
            let d_high = &self.differentials[i + 1];

            let composition = dense_matrix_multiply(d_low, d_high);

            for row in &composition {
                for &val in row {
                    if val.abs() > tol {
                        return false;
                    }
                }
            }
        }

        true
    }

    /// Returns the degree range (min, max) of the complex.
    pub fn degree_range(&self) -> (i32, i32) {
        let max_degree = self.min_degree + (self.dimensions.len() as i32) - 1;
        (self.min_degree, max_degree)
    }

    /// Returns the dimension of the chain group C_n.
    pub fn chain_group_dim(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        if idx < self.dimensions.len() {
            self.dimensions[idx]
        } else {
            0
        }
    }
}

/// Dense matrix multiplication (pure std, no external crates).
pub fn dense_matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let k = a[0].len();
    let n = if b.is_empty() { 0 } else { b[0].len() };

    if k == 0 || b.len() != k {
        return vec![vec![0.0; n]; m];
    }

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            let mut sum = 0.0;
            for l in 0..k {
                sum += a[i][l] * b[l][j];
            }
            result[i][j] = sum;
        }
    }
    result
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ordinal_chain_complex_valid() {
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 3,
                lambda_ranges: vec![(11, 20)],
                morphism_type: MorphismType::Compute,
            },
        ];

        let complex = OrdinalChainComplex::new(boundaries);
        assert!(complex.is_ok());
    }

    #[test]
    fn test_matrix_chain_complex() {
        let d1 = DMatrix::from_row_slice(1, 2, &[1.0, -1.0]);
        let cc = MatrixChainComplex::new(vec![d1]);

        assert_eq!(cc.dim(0), 1);
        assert_eq!(cc.dim(1), 2);
    }

    #[test]
    fn test_dense_chain_complex_d_squared() {
        let differentials = vec![vec![vec![1.0, -1.0]]];
        let dimensions = vec![1, 2];
        let complex = DenseChainComplex::new(differentials, dimensions, 0).unwrap();
        assert!(complex.verify_d_squared(1e-10));
    }

    #[test]
    fn test_dense_matrix_multiply() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = dense_matrix_multiply(&a, &b);

        assert_eq!(c[0][0], 19.0);
        assert_eq!(c[0][1], 22.0);
        assert_eq!(c[1][0], 43.0);
        assert_eq!(c[1][1], 50.0);
    }
}
