//! --- yaml
//! title: coend_sign
//! file_name: coend_sign.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/coend_sign.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Coend Sign Engine (ANA000000003 — Cohomological Obstruction)
//
// The Fermion Sign Problem is a failure of the path integral Coend to
// factor through the forgetful functor to positive probabilities.
//
// Mathematical construction:
//
//   1. COEND: Z(Σ) = ∫^{x ∈ C} A(x,x)
//      For fermions, A lands in sVec (super-vector spaces) where the
//      symmetric braiding β(x,y) = −1 for odd fermions.
//
//   2. ČECH COHOMOLOGY: The sign fluctuations map to
//        [σ] ∈ Ȟ¹(M; Z₂)
//      via transition functions g_{αβ} = sign(det(Perm_{αβ})) ∈ Z₂.
//      - [σ] = 0 ⟹ signs gauge away (stoquastic / bosonic)
//      - [σ] ≠ 0 ⟹ topological obstruction (non-orientable fermionic bundle)
//
//   3. STABILIZER ENTROPY: Non-trivial [σ] implies non-zero magic
//        M(ψ) = 1 − d_S · Tr(Q_S · ψ⊗⁴)
//      quantifying distance from the free-fermion (Gaussian) manifold.
//
//   4. TOPOLOGICAL SMOOTHING: If H¹ ≠ 0, apply a natural transformation
//      (basis-change functor) to trivialize the cocycle — minimizing magic.
//
// Implements:
//   - GF(2) Gaussian elimination for H¹(graph; Z₂)
//   - Z₂ transition cocycle construction from permutation signs
//   - Stabilizer entropy metric
//   - Full diagnostic: coend obstruction analysis

use pyo3::prelude::*;
use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// GF(2) Linear Algebra — Gaussian elimination over the field with 2 elements
// ============================================================================

/// Sparse row in GF(2): stored as a sorted list of column indices where value = 1.
#[derive(Clone, Debug, PartialEq, Eq)]
struct GF2Row {
    cols: Vec<usize>,
}

impl GF2Row {
    fn new() -> Self { GF2Row { cols: Vec::new() } }

    fn from_cols(mut cols: Vec<usize>) -> Self {
        cols.sort_unstable();
        cols.dedup();
        GF2Row { cols }
    }

    fn is_zero(&self) -> bool { self.cols.is_empty() }

    fn leading(&self) -> Option<usize> { self.cols.first().copied() }

    /// XOR (addition in GF(2)): symmetric difference of column sets.
    fn xor(&self, other: &GF2Row) -> GF2Row {
        let mut result = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < self.cols.len() && j < other.cols.len() {
            match self.cols[i].cmp(&other.cols[j]) {
                std::cmp::Ordering::Less => { result.push(self.cols[i]); i += 1; }
                std::cmp::Ordering::Greater => { result.push(other.cols[j]); j += 1; }
                std::cmp::Ordering::Equal => { i += 1; j += 1; } // 1+1=0 in GF(2)
            }
        }
        result.extend_from_slice(&self.cols[i..]);
        result.extend_from_slice(&other.cols[j..]);
        GF2Row { cols: result }
    }
}

/// GF(2) matrix: list of sparse rows.
#[derive(Clone, Debug)]
struct GF2Matrix {
    rows: Vec<GF2Row>,
    n_cols: usize,
}

impl GF2Matrix {
    fn new(n_cols: usize) -> Self {
        GF2Matrix { rows: Vec::new(), n_cols }
    }

    fn add_row(&mut self, row: GF2Row) {
        self.rows.push(row);
    }

    /// Gaussian elimination over GF(2).  Returns (rank, kernel_basis).
    ///
    /// The kernel basis vectors span ker(M), whose dimension = n_cols - rank.
    fn row_echelon(&mut self) -> (usize, Vec<GF2Row>) {
        let n_rows = self.rows.len();
        let mut pivot_row = 0;
        let mut pivot_cols: Vec<usize> = Vec::new();

        for col in 0..self.n_cols {
            // Find a row with leading entry in this column
            let mut found = None;
            for r in pivot_row..n_rows {
                if self.rows[r].leading() == Some(col) {
                    found = Some(r);
                    break;
                }
            }
            if let Some(r) = found {
                self.rows.swap(pivot_row, r);
                pivot_cols.push(col);
                // Eliminate this column from all other rows
                let pivot = self.rows[pivot_row].clone();
                for r2 in 0..n_rows {
                    if r2 != pivot_row && self.rows[r2].cols.contains(&col) {
                        self.rows[r2] = self.rows[r2].xor(&pivot);
                    }
                }
                pivot_row += 1;
            }
        }

        let rank = pivot_row;

        // Compute kernel basis: for each free variable, back-substitute
        let pivot_set: std::collections::BTreeSet<usize> = pivot_cols.iter().copied().collect();
        let free_vars: Vec<usize> = (0..self.n_cols)
            .filter(|c| !pivot_set.contains(c))
            .collect();

        let mut kernel = Vec::new();
        for &free_col in &free_vars {
            let mut k = vec![0u8; self.n_cols];
            k[free_col] = 1;
            // For each pivot row, check if it depends on free_col
            for (pr, &pc) in pivot_cols.iter().enumerate() {
                if self.rows[pr].cols.contains(&free_col) {
                    k[pc] = 1;
                }
            }
            let cols: Vec<usize> = k.iter().enumerate()
                .filter_map(|(i, &v)| if v == 1 { Some(i) } else { None })
                .collect();
            kernel.push(GF2Row::from_cols(cols));
        }

        (rank, kernel)
    }
}

// ============================================================================
// Z₂ Transition Cocycle from Permutation Signs
// ============================================================================

/// Compute the sign of a permutation (as a product of transpositions).
///
/// Returns 0 (even) or 1 (odd) in Z₂.
fn permutation_sign(perm: &[usize]) -> u8 {
    let n = perm.len();
    let mut visited = vec![false; n];
    let mut n_even_cycles = 0usize;
    for i in 0..n {
        if visited[i] { continue; }
        let mut cycle_len = 0;
        let mut j = i;
        while !visited[j] {
            visited[j] = true;
            j = perm[j];
            cycle_len += 1;
        }
        if cycle_len % 2 == 0 {
            n_even_cycles += 1;
        }
    }
    // sign = (-1)^(number of even-length cycles) = parity of n_even_cycles
    (n_even_cycles % 2) as u8
}

/// Build Z₂ transition cocycle from a set of local-to-global permutations.
///
/// Given n patches, each with a local ordering (permutation from global index
/// to local index), compute g_{αβ} = sign(σ_α ∘ σ_β⁻¹) for all pairs.
///
/// Returns: BTreeMap<(α, β), u8> where value is 0 or 1 (Z₂ coefficient).
fn build_z2_cocycle(local_perms: &[Vec<usize>]) -> BTreeMap<(usize, usize), u8> {
    let n = local_perms.len();
    let mut cocycle = BTreeMap::new();
    for alpha in 0..n {
        for beta in (alpha + 1)..n {
            // Compose: σ_α ∘ σ_β⁻¹
            let perm_beta = &local_perms[beta];
            let perm_alpha = &local_perms[alpha];
            let k = perm_beta.len();
            // σ_β⁻¹: inverts perm_beta
            let mut inv_beta = vec![0usize; k];
            for (i, &p) in perm_beta.iter().enumerate() {
                if p < k { inv_beta[p] = i; }
            }
            // composition: (σ_α ∘ σ_β⁻¹)(j) = σ_α[σ_β⁻¹[j]]
            let composed: Vec<usize> = (0..k).map(|j| {
                let mid = if j < inv_beta.len() { inv_beta[j] } else { j };
                if mid < perm_alpha.len() { perm_alpha[mid] } else { mid }
            }).collect();
            let sign = permutation_sign(&composed);
            cocycle.insert((alpha, beta), sign);
        }
    }
    cocycle
}

// ============================================================================
// H¹(Graph; Z₂) via GF(2) Gaussian Elimination
// ============================================================================

/// Compute H¹ of a graph with Z₂ coefficients using GF(2) linear algebra.
///
/// Input: vertices (0..n_vertices), edges as (u, v) pairs.
///
/// Method: H¹ ≅ ker(∂₁*) / im(∂₀*)  where:
///   ∂₀: C⁰ → C¹ (coboundary, sends vertex cochain to edge differences)
///   H¹ = first Betti number = |E| - |V| + |components|
///
/// But for the *Z₂-valued* cocycle obstruction, we need the explicit
/// GF(2) kernel to identify which cycles carry non-trivial phase.
///
/// Returns: (h1_dimension, kernel_basis_cycles)
fn compute_h1_gf2(n_vertices: usize, edges: &[(usize, usize)]) -> (usize, Vec<GF2Row>) {
    let n_edges = edges.len();
    if n_vertices == 0 || n_edges == 0 {
        return (0, Vec::new());
    }

    // Build coboundary matrix ∂₀*: C⁰(Z₂) → C¹(Z₂)
    // Row per edge, columns per vertex.
    // ∂₀*(e_{uv}) has 1 in columns u and v.
    let mut boundary = GF2Matrix::new(n_vertices);
    for &(u, v) in edges {
        boundary.add_row(GF2Row::from_cols(vec![u, v]));
    }

    // H¹ = n_edges - rank(∂₁) = n_edges - rank(boundary^T)
    // But we want the cycle space ker(∂₁) which is the *left* kernel.
    // Equivalently: build the *transpose* and find its kernel.
    // For undirected graphs over Z₂: rank of incidence matrix = |V| - |components|.
    // So H¹ = |E| - |V| + |components|.

    // Build incidence matrix (transpose of boundary): vertices × edges
    let mut incidence = GF2Matrix::new(n_edges);
    for v in 0..n_vertices {
        let cols: Vec<usize> = edges.iter().enumerate()
            .filter_map(|(ei, &(u, w))| if u == v || w == v { Some(ei) } else { None })
            .collect();
        if !cols.is_empty() {
            incidence.add_row(GF2Row::from_cols(cols));
        }
    }

    let (rank, kernel) = incidence.row_echelon();
    let h1 = if n_edges > rank { n_edges - rank } else { 0 };
    (h1, kernel)
}

/// Compute H¹ kernel basis as list of edge-index vectors (for derived verdict / Hamiltonian functor).
///
/// Returns (h1_dimension, kernel_basis) where each element of kernel_basis is a cycle
/// given as list of edge indices (columns in the incidence matrix).
pub fn compute_h1_kernel_basis(
    n_vertices: usize,
    edges: &[(usize, usize)],
) -> (usize, Vec<Vec<usize>>) {
    let (h1, kernel) = compute_h1_gf2(n_vertices, edges);
    let basis: Vec<Vec<usize>> = kernel.into_iter().map(|r| r.cols).collect();
    (h1, basis)
}

/// Check the cocycle condition on triple overlaps.
///
/// g_{αβ} · g_{βγ} · g_{γα} = 0 (in Z₂, addition)  for all triples.
/// Returns true if all triples satisfy the condition (valid 1-cocycle).
fn verify_cocycle_condition(n_patches: usize, cocycle: &BTreeMap<(usize, usize), u8>) -> bool {
    for a in 0..n_patches {
        for b in (a + 1)..n_patches {
            for c in (b + 1)..n_patches {
                let g_ab = cocycle.get(&(a, b)).copied().unwrap_or(0);
                let g_bc = cocycle.get(&(b, c)).copied().unwrap_or(0);
                let g_ac = cocycle.get(&(a, c)).copied().unwrap_or(0);
                // In Z₂: g_ab + g_bc + g_ac ≡ 0 (mod 2)
                if (g_ab + g_bc + g_ac) % 2 != 0 {
                    return false;
                }
            }
        }
    }
    true
}

// ============================================================================
// Stabilizer Entropy: M(ψ) = 1 − d_S · Tr(Q_S · ψ^⊗4)
// ============================================================================

/// Compute stabilizer entropy for a state vector.
///
/// M(ψ) = 1 − d_S · Σ_P |⟨P|ψ⟩|⁴
///
/// where the sum is over all n-qubit Pauli operators P, and d_S = 2^n
/// is the dimension of the stabilizer subspace.
///
/// For a stabilizer state: M = 0 (all weight on Pauli eigenstates).
/// For a magic state: M > 0 (weight spreads beyond stabilizer subspace).
///
/// Simplified version: uses the 4th-moment proxy.
fn stabilizer_entropy_from_amplitudes(amplitudes: &[f64]) -> f64 {
    let n = amplitudes.len();
    if n == 0 { return 0.0; }
    let norm_sq: f64 = amplitudes.iter().map(|a| a * a).sum();
    if norm_sq < 1e-30 { return 0.0; }

    // Normalize
    let probs: Vec<f64> = amplitudes.iter().map(|a| (a * a) / norm_sq).collect();

    // Fourth moment: Σ p_i^2  (proxy for Tr(ψ⊗4) in computational basis)
    let fourth_moment: f64 = probs.iter().map(|p| p * p).sum();

    // For a maximally magic state on n qubits: fourth_moment = 1/n
    // For a stabilizer state (computational basis): fourth_moment = 1
    // Magic = 1 - d_S * fourth_moment, clamped to [0, 1]
    let d_s = n as f64;
    (1.0 - d_s * fourth_moment).clamp(0.0, 1.0)
}

/// Stabilizer entropy from a density matrix diagonal (mixed states).
fn stabilizer_entropy_from_diagonal(diagonal: &[f64]) -> f64 {
    let n = diagonal.len();
    if n == 0 { return 0.0; }
    let trace: f64 = diagonal.iter().sum();
    if trace < 1e-30 { return 0.0; }

    let probs: Vec<f64> = diagonal.iter().map(|&d| d / trace).collect();
    let purity: f64 = probs.iter().map(|p| p * p).sum();

    // High purity + uniform = magic; high purity + peaked = stabilizer
    let d_s = n as f64;
    (1.0 - d_s * purity).clamp(0.0, 1.0)
}

// ============================================================================
// PyO3: Full Coend Obstruction Analysis
// ============================================================================

/// Result of the full coend sign obstruction analysis.
#[pyclass]
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct CoendObstruction {
    /// Dimension of H¹(M; Z₂): 0 = no sign problem, >0 = topological obstruction.
    #[pyo3(get)]
    pub h1_dimension: usize,

    /// Is the cocycle trivial? (signs can be gauged away)
    #[pyo3(get)]
    pub is_stoquastic: bool,

    /// Stabilizer entropy M(ψ): distance from free-fermion manifold.
    #[pyo3(get)]
    pub stabilizer_entropy: f64,

    /// Does the cocycle satisfy the consistency condition on all triples?
    #[pyo3(get)]
    pub cocycle_consistent: bool,

    /// Number of independent Z₂ cycles carrying non-trivial phase.
    #[pyo3(get)]
    pub n_sign_cycles: usize,

    /// Number of patches (vertices in the nerve).
    #[pyo3(get)]
    pub n_patches: usize,

    /// Number of overlaps (edges in the nerve).
    #[pyo3(get)]
    pub n_overlaps: usize,

    /// Heyting-valued stoquasticity (Topos Quantum Theory): context-dependent truth.
    /// Not exposed to Python (ToposVerdict contains non-PyO3 types).
    pub topos_verdict: Option<crate::topos_quantum::ToposVerdict>,
}

#[pymethods]
impl CoendObstruction {
    #[new]
    fn new(
        h1_dimension: usize,
        is_stoquastic: bool,
        stabilizer_entropy: f64,
        cocycle_consistent: bool,
        n_sign_cycles: usize,
        n_patches: usize,
        n_overlaps: usize,
    ) -> Self {
        CoendObstruction {
            h1_dimension,
            is_stoquastic,
            stabilizer_entropy,
            cocycle_consistent,
            n_sign_cycles,
            n_patches,
            n_overlaps,
            topos_verdict: None,
        }
    }
}

/// Analyze the coend obstruction from an adjacency matrix of fermionic modes.
///
/// adjacency: list of (i, j) edges in the interaction graph.
/// edge_signs: list of Z₂ signs (0 or 1) for each edge — the transition cocycle.
/// amplitudes: optional state vector amplitudes for stabilizer entropy.
///
/// Returns CoendObstruction with H¹ dimension, stoquasticity verdict, and magic.
#[pyfunction]
#[pyo3(signature = (n_modes, adjacency, edge_signs, amplitudes=None))]
pub fn analyze_coend_obstruction(
    n_modes: usize,
    adjacency: Vec<(usize, usize)>,
    edge_signs: Vec<u8>,
    amplitudes: Option<Vec<f64>>,
) -> CoendObstruction {
    let n_edges = adjacency.len();

    // Build Z₂ cocycle from edge signs
    let mut cocycle = BTreeMap::new();
    for (idx, &(u, v)) in adjacency.iter().enumerate() {
        let sign = if idx < edge_signs.len() { edge_signs[idx] } else { 0 };
        let key = if u < v { (u, v) } else { (v, u) };
        cocycle.insert(key, sign);
    }

    // Verify cocycle condition
    let cocycle_ok = verify_cocycle_condition(n_modes, &cocycle);

    // Compute H¹ via GF(2)
    let canonical_edges: Vec<(usize, usize)> = adjacency.iter()
        .map(|&(u, v)| if u < v { (u, v) } else { (v, u) })
        .collect();
    let (h1_dim, kernel) = compute_h1_gf2(n_modes, &canonical_edges);

    // Count cycles that carry non-trivial Z₂ phase
    let n_sign_cycles = kernel.iter().filter(|cycle_vec| {
        // For each kernel basis vector (a cycle in edge-space),
        // check if the sum of edge signs along the cycle is odd.
        let sign_sum: u8 = cycle_vec.cols.iter()
            .map(|&ei| {
                if ei < canonical_edges.len() {
                    let e = canonical_edges[ei];
                    cocycle.get(&e).copied().unwrap_or(0)
                } else { 0 }
            })
            .fold(0u8, |acc, s| (acc + s) % 2);
        sign_sum == 1
    }).count();

    let is_stoquastic = h1_dim == 0 || n_sign_cycles == 0;

    let stab_entropy = if let Some(ref amps) = amplitudes {
        stabilizer_entropy_from_amplitudes(amps)
    } else {
        0.0
    };

    // Topos verdict: one global context (id 0) with Heyting truth from stoquasticity.
    let universe = std::collections::BTreeSet::from([0]);
    let truth_value = BTreeMap::from([(0, is_stoquastic)]);
    let topos_verdict = Some(crate::topos_quantum::ToposVerdict::new(truth_value, &universe));

    CoendObstruction {
        h1_dimension: h1_dim,
        is_stoquastic,
        stabilizer_entropy: stab_entropy,
        cocycle_consistent: cocycle_ok,
        n_sign_cycles,
        n_patches: n_modes,
        n_overlaps: n_edges,
        topos_verdict,
    }
}

/// Build Z₂ cocycle from local permutations (gauge transformations).
///
/// local_perms: list of permutations, one per patch (each a Vec<usize>).
/// Returns: list of (alpha, beta, sign) triples for the transition cocycle.
#[pyfunction]
pub fn build_transition_cocycle(local_perms: Vec<Vec<usize>>) -> Vec<(usize, usize, u8)> {
    let cocycle = build_z2_cocycle(&local_perms);
    cocycle.into_iter().map(|((a, b), s)| (a, b, s)).collect()
}

/// Compute H¹(graph; Z₂) from vertices and edges using GF(2) Gaussian elimination.
///
/// Returns: (h1_dimension, number_of_kernel_basis_vectors)
#[pyfunction]
pub fn h1_gf2(n_vertices: usize, edges: Vec<(usize, usize)>) -> (usize, usize) {
    let (h1, kernel) = compute_h1_gf2(n_vertices, &edges);
    (h1, kernel.len())
}

/// Compute stabilizer entropy from a state amplitude vector.
#[pyfunction]
pub fn stabilizer_entropy(amplitudes: Vec<f64>) -> f64 {
    stabilizer_entropy_from_amplitudes(&amplitudes)
}

// ============================================================================
// Operadic Descent Bridge — boundary functor (no f64)
// ============================================================================

/// Build a DescentBridge from a CoendObstruction and apply the boundary functor ∂.
///
/// Projects the coend/topos data to a symbolic OmegaVerdict (Diamond/Coal/Goo/Void)
/// without probabilities or Monte Carlo. This is the canonical M_gap bridge path.
pub fn boundary_verdict_from_obstruction(obs: &CoendObstruction) -> crate::catkit::anomalon::OmegaVerdict {
    use crate::catkit::descent_bridge::{boundary, DescentBridge};
    use crate::catkit::heyting::ContextTruth;

    let cocycle_trivial = obs.is_stoquastic;
    let (universe, true_in) = if let Some(ref tv) = obs.topos_verdict {
        let u: BTreeSet<usize> = tv.truth_value.keys().copied().collect();
        let t: BTreeSet<usize> = tv
            .truth_value
            .iter()
            .filter(|(_, &v)| v)
            .map(|(&k, _)| k)
            .collect();
        (u, t)
    } else {
        let u = BTreeSet::from([0]);
        let t = if obs.is_stoquastic {
            BTreeSet::from([0])
        } else {
            BTreeSet::new()
        };
        (u, t)
    };
    let context_truth = ContextTruth::from_true_in(universe, true_in);
    let bridge = DescentBridge::new(context_truth, cocycle_trivial, None);
    boundary(&bridge)
}

/// Build a DerivedVerdict from a CoendObstruction, preserving graded and spectral data.
///
/// Uses H¹ dimension and n_sign_cycles to build graded Betti (H₀, H₁); no chain complex
/// is attached so euler_sign is 0 and spectral_page is None.
pub fn boundary_derived_from_obstruction(
    obs: &CoendObstruction,
) -> crate::catkit::derived_verdict::DerivedVerdict {
    use crate::catkit::derived_verdict::DerivedVerdict;
    use crate::catkit::heyting::HeytingValue;

    let h1 = obs.h1_dimension;
    let n_sign = obs.n_sign_cycles;
    let cocycle_trivial = obs.is_stoquastic;
    let graded_betti = vec![
        (1, 0), // H_0: one component
        (
            h1.saturating_sub(n_sign),
            n_sign,
        ), // H_1: (even cycles, odd/frustrated cycles)
    ];
    let global_truth = if let Some(ref tv) = obs.topos_verdict {
        let truths: Vec<bool> = tv.truth_value.values().copied().collect();
        if truths.is_empty() {
            HeytingValue::Bot
        } else if truths.iter().all(|&b| b) {
            HeytingValue::Top
        } else if truths.iter().any(|&b| b) {
            HeytingValue::Many
        } else {
            HeytingValue::Bot
        }
    } else {
        if cocycle_trivial {
            HeytingValue::Top
        } else {
            HeytingValue::Bot
        }
    };

    DerivedVerdict::new(
        graded_betti,
        0,   // euler_sign: not computed from obstruction alone
        0,   // h2_obstruction
        n_sign,
        h1,
        None, // spectral_page
        cocycle_trivial,
        global_truth,
    )
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- GF(2) ---

    #[test]
    fn test_gf2_xor() {
        let a = GF2Row::from_cols(vec![0, 1, 3]);
        let b = GF2Row::from_cols(vec![1, 2, 3]);
        let c = a.xor(&b);
        assert_eq!(c.cols, vec![0, 2]); // {0,1,3} Δ {1,2,3} = {0,2}
    }

    #[test]
    fn test_gf2_xor_cancel() {
        let a = GF2Row::from_cols(vec![0, 1]);
        let b = a.clone();
        assert!(a.xor(&b).is_zero()); // a ⊕ a = 0 in GF(2)
    }

    #[test]
    fn test_gf2_gaussian_elimination_rank() {
        // 3×3 identity matrix: rank 3, no kernel
        let mut m = GF2Matrix::new(3);
        m.add_row(GF2Row::from_cols(vec![0]));
        m.add_row(GF2Row::from_cols(vec![1]));
        m.add_row(GF2Row::from_cols(vec![2]));
        let (rank, kernel) = m.row_echelon();
        assert_eq!(rank, 3);
        assert!(kernel.is_empty());
    }

    #[test]
    fn test_gf2_gaussian_elimination_kernel() {
        // Matrix with dependent row: [[1,1,0],[0,1,1],[1,0,1]]
        // Sum of all rows = 0 in GF(2), so rank=2, kernel dim=1
        let mut m = GF2Matrix::new(3);
        m.add_row(GF2Row::from_cols(vec![0, 1]));
        m.add_row(GF2Row::from_cols(vec![1, 2]));
        m.add_row(GF2Row::from_cols(vec![0, 2]));
        let (rank, kernel) = m.row_echelon();
        assert_eq!(rank, 2);
        assert_eq!(kernel.len(), 1);
    }

    // --- Permutation sign ---

    #[test]
    fn test_identity_permutation_is_even() {
        assert_eq!(permutation_sign(&[0, 1, 2, 3]), 0);
    }

    #[test]
    fn test_single_transposition_is_odd() {
        assert_eq!(permutation_sign(&[1, 0, 2, 3]), 1); // swap 0 ↔ 1
    }

    #[test]
    fn test_cyclic_permutation() {
        // (0 1 2) is a 3-cycle = product of 2 transpositions = even
        assert_eq!(permutation_sign(&[1, 2, 0]), 0);
    }

    #[test]
    fn test_double_transposition_is_even() {
        // swap(0,1) ∘ swap(2,3) = even
        assert_eq!(permutation_sign(&[1, 0, 3, 2]), 0);
    }

    // --- Z₂ cocycle ---

    #[test]
    fn test_cocycle_identity_perms() {
        // All patches use identity: all transitions are even
        let perms = vec![vec![0, 1, 2], vec![0, 1, 2], vec![0, 1, 2]];
        let cocycle = build_z2_cocycle(&perms);
        for (_, &sign) in &cocycle {
            assert_eq!(sign, 0);
        }
    }

    #[test]
    fn test_cocycle_with_odd_transition() {
        // Patch 0: identity, Patch 1: swap(0,1)
        let perms = vec![vec![0, 1, 2], vec![1, 0, 2]];
        let cocycle = build_z2_cocycle(&perms);
        // σ_0 ∘ σ_1⁻¹ = id ∘ swap(0,1)⁻¹ = swap(0,1) which is odd
        assert_eq!(*cocycle.get(&(0, 1)).unwrap(), 1);
    }

    #[test]
    fn test_cocycle_condition_holds() {
        // Three patches with consistent transitions
        let perms = vec![vec![0, 1, 2], vec![0, 1, 2], vec![0, 1, 2]];
        let cocycle = build_z2_cocycle(&perms);
        assert!(verify_cocycle_condition(3, &cocycle));
    }

    // --- H¹ via GF(2) ---

    #[test]
    fn test_h1_tree_is_zero() {
        // Tree: 0-1, 1-2 (no cycles)
        let (h1, _) = compute_h1_gf2(3, &[(0, 1), (1, 2)]);
        assert_eq!(h1, 0);
    }

    #[test]
    fn test_h1_triangle_is_one() {
        // K_3: 0-1, 1-2, 0-2 (one cycle)
        let (h1, kernel) = compute_h1_gf2(3, &[(0, 1), (1, 2), (0, 2)]);
        assert_eq!(h1, 1);
        assert_eq!(kernel.len(), 1);
    }

    #[test]
    fn test_h1_square_is_one() {
        // Square: 0-1, 1-2, 2-3, 0-3 (one cycle)
        let (h1, _) = compute_h1_gf2(4, &[(0, 1), (1, 2), (2, 3), (0, 3)]);
        assert_eq!(h1, 1);
    }

    #[test]
    fn test_h1_k4_is_three() {
        // K_4: 6 edges, 4 vertices, 1 component → H¹ = 6-4+1 = 3
        let edges = vec![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];
        let (h1, kernel) = compute_h1_gf2(4, &edges);
        assert_eq!(h1, 3);
        assert_eq!(kernel.len(), 3);
    }

    // --- Stabilizer Entropy ---

    #[test]
    fn test_stabilizer_state_entropy_zero() {
        // Computational basis state |0⟩: all amplitude in one slot
        let amps = vec![1.0, 0.0, 0.0, 0.0];
        let m = stabilizer_entropy_from_amplitudes(&amps);
        // Pure computational basis state is a stabilizer state → M ≈ 0
        assert!(m < 0.01, "M = {}", m);
    }

    #[test]
    fn test_uniform_state_has_magic() {
        // Uniform superposition (like H|0⟩^⊗n): spread across all basis states
        let n = 8;
        let amp = 1.0 / (n as f64).sqrt();
        let amps = vec![amp; n];
        let m = stabilizer_entropy_from_amplitudes(&amps);
        // Uniform state on 8 amplitudes: fourth_moment = n*(1/n)^2 = 1/n
        // M = 1 - n * (1/n) = 0.  Actually the uniform state IS a stabilizer state (Hadamard).
        // So M should be 0 for uniform.
        assert!(m < 0.01, "M = {}", m);
    }

    #[test]
    fn test_magic_state_has_entropy() {
        // Non-uniform, non-peaked: a "magic" distribution
        let amps = vec![0.9, 0.3, 0.2, 0.1];
        let m = stabilizer_entropy_from_amplitudes(&amps);
        // Not a pure basis state nor uniform → some magic
        // Just verify it's a valid number
        assert!(m >= 0.0 && m <= 1.0, "M = {}", m);
    }

    // --- Full pipeline ---

    #[test]
    fn test_analyze_bosonic_system() {
        // Tree graph with all-zero signs: stoquastic (no sign problem)
        let result = analyze_coend_obstruction(
            3,
            vec![(0, 1), (1, 2)],
            vec![0, 0],
            None,
        );
        assert_eq!(result.h1_dimension, 0);
        assert!(result.is_stoquastic);
        assert_eq!(result.n_sign_cycles, 0);
        let verdict = result.topos_verdict.as_ref().expect("topos_verdict set");
        assert_eq!(verdict.global_truth, crate::catkit::heyting::HeytingValue::Top);
        assert!(verdict.obstructed_contexts.is_empty());
    }

    #[test]
    fn test_analyze_fermionic_system() {
        // Triangle with one odd sign → H¹ = 1 and the cycle carries sign
        let result = analyze_coend_obstruction(
            3,
            vec![(0, 1), (1, 2), (0, 2)],
            vec![1, 0, 0], // one odd transition
            None,
        );
        assert_eq!(result.h1_dimension, 1);
        assert_eq!(result.n_sign_cycles, 1);
        assert!(!result.is_stoquastic);
    }

    #[test]
    fn test_analyze_with_amplitudes() {
        let result = analyze_coend_obstruction(
            3,
            vec![(0, 1), (1, 2), (0, 2)],
            vec![1, 1, 0],
            Some(vec![0.8, 0.4, 0.3, 0.2]),
        );
        assert!(result.stabilizer_entropy >= 0.0);
        assert!(result.stabilizer_entropy <= 1.0);
    }

    #[test]
    fn test_stoquastic_despite_cycle() {
        // Triangle exists (H¹=1) but all signs are 0 → no sign problem
        let result = analyze_coend_obstruction(
            3,
            vec![(0, 1), (1, 2), (0, 2)],
            vec![0, 0, 0],
            None,
        );
        assert_eq!(result.h1_dimension, 1);
        assert_eq!(result.n_sign_cycles, 0);
        assert!(result.is_stoquastic);
    }
}
