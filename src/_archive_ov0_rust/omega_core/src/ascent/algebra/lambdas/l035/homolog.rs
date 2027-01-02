//! # L035 — Order Theory & Homological Algebra Primitives
//!
//! status: Liquid
//! invariance_level: Tier 3
//! logic_system: Order Theory / Homological Algebra
//! substrate: Rust
//!
//! The registry lists l035 as "Order Theory". The stub was computing
//! Euler characteristic from Betti numbers — move that to l023_3/bundle.rs
//! (algebraic topology). This module is properly Order Theory:
//! partial orders, lattices, chain complexes, and Betti number extraction.
//!
//! ## Operators implemented
//!
//! | Operator              | Definition                                           |
//! |-----------------------|------------------------------------------------------|
//! | `euler_characteristic`| χ = Σ (−1)ⁱ βᵢ (connects to l023_3/bundle.rs)      |
//! | `partial_order_check` | Verify reflexivity + anti-symmetry + transitivity    |
//! | `hasse_diagram`       | Compute cover relations from a partial order         |
//! | `chain_length`        | Longest chain in a finite poset                      |
//! | `boundary_operator`   | ∂: Cₙ → Cₙ₋₁ on a simplicial chain (mod 2)        |
//! | `betti_from_rank`     | βₙ = rank(Hₙ) = rank(ker ∂ₙ) − rank(im ∂ₙ₊₁)       |
//!
//! ## Tower bridges
//!
//! ```text
//! down → l020 (sets — simplices as sets)
//! down → l032 (rings — chain complexes over ℤ)
//! lateral → l023_3/bundle (Euler characteristic re-used there)
//! up → l035_1 (parity readout — connects via Riesz basis ordering)
//! ```

// ---------------------------------------------------------------------------
// 1. Euler Characteristic (shared with bundle.rs via algebraic topology)
// ---------------------------------------------------------------------------

/// Euler characteristic χ = Σᵢ (−1)ⁱ βᵢ from Betti numbers.
pub fn euler_characteristic(betti: &[i64]) -> i64 {
    betti
        .iter()
        .enumerate()
        .map(|(i, &b)| if i % 2 == 0 { b } else { -b })
        .sum()
}

// ---------------------------------------------------------------------------
// 2. Partial Order
// ---------------------------------------------------------------------------

/// Check that a relation on {0..n} is a partial order.
///
/// `rel[i * n + j] = true` means i ≤ j.
/// Checks: reflexivity, anti-symmetry, transitivity.
///
/// Returns `Ok(())` or `Err(description)`.
pub fn check_partial_order(rel: &[bool], n: usize) -> Result<(), String> {
    // Reflexivity: i ≤ i — find first violation via iterator
    if let Some(i) = (0..n).find(|&i| !rel[i * n + i]) {
        return Err(format!("Not reflexive at {}", i));
    }

    // Anti-symmetry: i ≤ j ∧ j ≤ i → i = j — find first violation via flat_map
    if let Some((i, j)) = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .find(|&(i, j)| i != j && rel[i * n + j] && rel[j * n + i])
    {
        return Err(format!(
            "Not anti-symmetric: {} ≤ {} and {} ≤ {}",
            i, j, j, i
        ));
    }

    // Transitivity: i ≤ j ∧ j ≤ k → i ≤ k — find first violation via triple flat_map
    if let Some((i, j, k)) = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| rel[i * n + j])
        .flat_map(|(i, j)| (0..n).map(move |k| (i, j, k)))
        .find(|&(i, j, k)| rel[j * n + k] && !rel[i * n + k])
    {
        return Err(format!(
            "Not transitive: {}<={}<={} but {} ≰ {}",
            i, j, k, i, k
        ));
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// 3. Hasse Diagram (cover relations)
// ---------------------------------------------------------------------------

/// Compute the cover relations of a partial order.
///
/// i ⋖ j (i is covered by j) iff i < j and there is no k with i < k < j.
///
/// Returns a list of (lower, upper) cover pairs sorted lexicographically.
pub fn hasse_covers(rel: &[bool], n: usize) -> Vec<(usize, usize)> {
    // Cartesian product (i, j) filtered by cover relation predicate
    (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| i != j && rel[i * n + j])
        .filter(|&(i, j)| {
            // No intermediate k: i < k < j
            !(0..n)
                .filter(|&k| k != i && k != j)
                .any(|k| rel[i * n + k] && rel[k * n + j])
        })
        .collect()
}

// ---------------------------------------------------------------------------
// 4. Chain Length in a Finite Poset
// ---------------------------------------------------------------------------

/// Length of the longest chain i₀ < i₁ < … < iₖ in a finite poset.
///
/// Uses dynamic programming via iterated fold. Returns the number of edges in the longest chain.
pub fn chain_length(rel: &[bool], n: usize) -> usize {
    // dp[i] = length of longest chain ending at i
    // Iterate n times (Bellman-Ford style relaxation via fold)
    let dp = (0..n).fold(vec![0usize; n], |dp, _| {
        // For each (i, j) edge, update dp[j] = max(dp[j], dp[i] + 1)
        (0..n)
            .flat_map(|j| (0..n).map(move |i| (i, j)))
            .filter(|&(i, j)| i != j && rel[i * n + j])
            .fold(dp, |mut acc, (i, j)| {
                if acc[i] + 1 > acc[j] {
                    acc[j] = acc[i] + 1;
                }
                acc
            })
    });
    dp.into_iter().max().unwrap_or(0)
}

// ---------------------------------------------------------------------------
// 5. Boundary Operator on a Simplicial Chain (mod 2)
// ---------------------------------------------------------------------------

/// Boundary operator ∂ₙ: Cₙ → Cₙ₋₁ over 𝔽₂ (ℤ/2ℤ).
///
/// `simplices_n` = list of n-simplices, each a sorted Vec<usize> of vertex IDs.
/// `simplices_n1` = list of (n−1)-simplices.
///
/// Returns the boundary matrix B[i][j] ∈ {0,1}:
/// B[j][i] = 1 iff the j-th (n−1)-simplex is a face of the i-th n-simplex.
pub fn boundary_matrix_mod2(
    simplices_n: &[Vec<usize>],
    simplices_n1: &[Vec<usize>],
) -> Vec<Vec<u8>> {
    let rows = simplices_n1.len();
    let cols = simplices_n.len();

    // Generate all (col, row) incidence pairs via iterator composition
    // For each n-simplex (col), enumerate its faces (remove vertex k), find matching (n-1)-simplex (row)
    let incidences = simplices_n.iter().enumerate().flat_map(|(col, sigma)| {
        (0..sigma.len()).filter_map(move |k| {
            let face: Vec<usize> = sigma
                .iter()
                .enumerate()
                .filter(|&(i, _)| i != k)
                .map(|(_, &v)| v)
                .collect();
            simplices_n1
                .iter()
                .position(|f| *f == face)
                .map(|row| (row, col))
        })
    });

    // Fold incidences into the boundary matrix via XOR accumulation
    incidences.fold(vec![vec![0u8; cols]; rows], |mut b, (row, col)| {
        b[row][col] ^= 1; // mod 2
        b
    })
}

/// Rank of a binary matrix (mod 2) via Gaussian elimination over 𝔽₂.
///
/// Uses fold over columns with (matrix, rank, pivot_row) state tuple.
pub fn rank_mod2(b: Vec<Vec<u8>>) -> usize {
    let rows = b.len();
    if rows == 0 {
        return 0;
    }
    let cols = b[0].len();

    // State: (matrix, rank, pivot_row)
    // Fold over columns, performing elimination morphism at each step
    let (_, rank, _) = (0..cols).fold((b, 0usize, 0usize), |(mut mat, rank, pivot_row), col| {
        // Find pivot row (first row >= pivot_row with mat[r][col] == 1)
        match (pivot_row..rows).find(|&r| mat[r][col] == 1) {
            Some(row) => {
                mat.swap(pivot_row, row);

                // Eliminate: XOR pivot row into all other rows with 1 in this column
                // Collect rows to eliminate first (to avoid borrowing issues)
                let pivot_row_data: Vec<u8> = mat[pivot_row].clone();
                let rows_to_eliminate: Vec<usize> = (0..rows)
                    .filter(|&r| r != pivot_row && mat[r][col] == 1)
                    .collect();

                // Apply XOR morphism to each target row
                rows_to_eliminate.into_iter().for_each(|r| {
                    mat[r]
                        .iter_mut()
                        .zip(pivot_row_data.iter())
                        .for_each(|(cell, &pivot_cell)| *cell ^= pivot_cell);
                });

                (mat, rank + 1, pivot_row + 1)
            }
            None => (mat, rank, pivot_row),
        }
    });
    rank
}

// ---------------------------------------------------------------------------
// 6. Betti Number from Boundary Ranks
// ---------------------------------------------------------------------------

/// Betti number βₙ = dim(ker ∂ₙ) − dim(im ∂ₙ₊₁).
///
/// `n_simplices` = number of n-simplices.
/// `rank_dn`     = rank(∂ₙ) (boundary of n-simplices into (n−1)-simplices).
/// `rank_dn1`    = rank(∂ₙ₊₁) (boundary of (n+1)-simplices into n-simplices).
///
/// ker ∂ₙ = n_simplices − rank_dn.
pub fn betti_number(n_simplices: usize, rank_dn: usize, rank_dn1: usize) -> usize {
    let dim_ker = n_simplices.saturating_sub(rank_dn);
    dim_ker.saturating_sub(rank_dn1)
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // --- Euler characteristic ---

    #[test]
    fn test_euler_sphere() {
        assert_eq!(euler_characteristic(&[1, 0, 1]), 2);
    }

    // --- Partial order ---

    fn total_order_3() -> Vec<bool> {
        // {0 ≤ 0, 1 ≤ 1, 2 ≤ 2, 0 ≤ 1, 0 ≤ 2, 1 ≤ 2}
        vec![
            true, true, true, // row 0
            false, true, true, // row 1
            false, false, true, // row 2
        ]
    }

    #[test]
    fn test_partial_order_valid_total_order() {
        assert!(check_partial_order(&total_order_3(), 3).is_ok());
    }

    #[test]
    fn test_partial_order_missing_reflexivity() {
        let mut rel = total_order_3();
        rel[0] = false; // remove 0 ≤ 0
        assert!(check_partial_order(&rel, 3).is_err());
    }

    #[test]
    fn test_partial_order_anti_symmetry_violation() {
        let mut rel = total_order_3();
        rel[3] = true; // add 1 ≤ 0 (but also 0 ≤ 1 → violation)
        assert!(check_partial_order(&rel, 3).is_err());
    }

    // --- Hasse diagram ---

    #[test]
    fn test_hasse_chain_0_1_2() {
        // Total order 0 < 1 < 2: covers are (0,1) and (1,2)
        let covers = hasse_covers(&total_order_3(), 3);
        assert!(covers.contains(&(0, 1)), "Cover (0,1) missing");
        assert!(covers.contains(&(1, 2)), "Cover (1,2) missing");
        // (0,2) should NOT be a cover because 0 < 1 < 2
        assert!(!covers.contains(&(0, 2)), "Cover (0,2) should not exist");
    }

    #[test]
    fn test_chain_length_3() {
        assert_eq!(chain_length(&total_order_3(), 3), 2);
    }

    // --- Boundary operator (mod 2) ---

    #[test]
    fn test_boundary_of_edge() {
        // Triangle [0,1,2]: 1-simplices (edges), 0-simplices (vertices)
        let edges = vec![vec![0usize, 1], vec![1, 2], vec![0, 2]];
        let verts = vec![vec![0usize], vec![1], vec![2]];
        let b = boundary_matrix_mod2(&edges, &verts);
        // ∂[0,1] = {0} + {1}, ∂[1,2] = {1} + {2}, ∂[0,2] = {0} + {2}
        // b[v][e] = 1 if v is a vertex of edge e
        assert_eq!(b[0][0], 1, "vertex 0 in edge [0,1]");
        assert_eq!(b[1][0], 1, "vertex 1 in edge [0,1]");
        assert_eq!(b[2][0], 0, "vertex 2 NOT in edge [0,1]");
    }

    #[test]
    fn test_rank_mod2_identity_2x2() {
        let b = vec![vec![1u8, 0], vec![0, 1]];
        assert_eq!(rank_mod2(b), 2);
    }

    #[test]
    fn test_rank_mod2_rank_one() {
        // Both rows are [1,1] → rank 1 after elimination
        let b = vec![vec![1u8, 1], vec![1, 1]];
        assert_eq!(rank_mod2(b), 1);
    }

    // --- Betti number ---

    #[test]
    fn test_betti_h0_of_connected_graph() {
        // Connected graph: 3 edges, 4 vertices
        // β₀ = 4 - rank(∂₁) = 4 - 3 = 1 (one connected component)
        // (if the graph is a spanning tree, rank(∂₁) = n-1 = 3)
        assert_eq!(betti_number(4, 3, 0), 1);
    }

    #[test]
    fn test_betti_h1_of_triangle() {
        // Triangle with 3 edges, 3 vertices
        // rank(∂₁) = 2 (spanning tree = 2 edges, 1 cycle)
        // β₁ = 3 - 2 - rank(∂₂=0) = 1
        assert_eq!(betti_number(3, 2, 0), 1);
    }
}
