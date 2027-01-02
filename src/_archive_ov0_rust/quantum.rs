//! --- yaml
//! title: quantum
//! file_name: quantum.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/quantum.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use nalgebra::{DMatrix, DVector, SymmetricEigen};
use serde::{Deserialize, Serialize};
use crate::catkit::grassmann::Parity;

/// Represents a quantum density matrix ρ = Σ p_i |ψ_i⟩⟨ψ_i|
/// Used for measuring semantic ambiguity (Von Neumann entropy) and state fidelity.
///
/// Ref: "Quantum-Informed Semantic Measures for LLM Hallucination Detection"
#[derive(Debug, Clone)]
pub struct DensityMatrix {
    pub rho: DMatrix<f64>,
}

impl DensityMatrix {
    /// Construct ρ from a set of pure state vectors (embeddings).
    /// Assumes vectors are already normalized.
    ///
    /// The resulting density matrix represents the "mixed state" of meaning
    /// across the provided vectors. High entropy implies the vectors point
    /// in conflicting semantic directions (ambiguity/hallucination).
    pub fn from_states(states: &[Vec<f64>]) -> Option<Self> {
        if states.is_empty() {
            return None;
        }
        let dim = states[0].len();
        let k = states.len() as f64;

        // ρ = 1/K * Σ |ψ⟩⟨ψ|
        let mut rho = DMatrix::zeros(dim, dim);
        for vec_data in states {
            if vec_data.len() != dim {
                return None; // Dimension mismatch
            }
            let state = DVector::from_vec(vec_data.clone());
            // Outer product |ψ⟩⟨ψ|
            rho += &state * state.transpose();
        }
        rho /= k;

        Some(Self { rho })
    }

    /// Compute Von Neumann entropy: S(ρ) = -Tr(ρ ln ρ) = -Σ λ_i ln λ_i
    ///
    /// This is a genuine quantum info measure. Unlike Shannon entropy of a single
    /// vector's components, this measures intrinsic state mixing.
    /// - S(ρ) ≈ 0: Pure state (all vectors aligned). Clear meaning.
    /// - S(ρ) high: Mixed state (vectors scattered). Ambiguous/Incoherent.
    pub fn von_neumann_entropy(&self) -> f64 {
        // Density matrices are symmetric positive semi-definite.
        let eig = SymmetricEigen::new(self.rho.clone());
        let mut entropy = 0.0;
        for lambda in eig.eigenvalues.iter() {
            // p ln p goes to 0 as p -> 0
            if *lambda > 1e-12 {
                entropy -= lambda * lambda.ln();
            }
        }
        entropy / std::f64::consts::LN_2 // Convert nats to bits
    }

    /// Compute Purity: γ = Tr(ρ²)
    /// - γ = 1.0: Pure state (coherent semantic vector).
    /// - γ < 1.0: Mixed state (ambiguous).
    /// - γ = 1/d: Maximally mixed (white noise).
    ///
    /// Much cheaper than Von Neumann entropy (O(d^2) vs O(d^3)).
    pub fn purity(&self) -> f64 {
        // Tr(ρ²) is just sum of squared elements for symmetric matrix?
        // No, Tr(A*B) = sum(A_ij * B_ji). For symmetric A, Tr(A^2) = sum(A_ij^2).
        self.rho.iter().map(|x| x * x).sum()
    }

    /// Compute Fidelity with a pure reference state |ψ⟩.
    /// F(ρ, |ψ⟩) = ⟨ψ|ρ|ψ⟩
    ///
    /// This measures how much of the ensemble ρ is "aligned" with the target ideal |ψ⟩.
    pub fn fidelity_to_pure(&self, pure_state: &[f64]) -> f64 {
        let psi = DVector::from_row_slice(pure_state);
        // <ψ|ρ|ψ> = psi^T * rho * psi
        // dimension check
        if psi.len() != self.rho.nrows() {
            return 0.0;
        }
        let prod = &self.rho * &psi;
        psi.dot(&prod)
    }

    /// Compute Fidelity with another state: F(ρ, σ) = [Tr(√(√ρ σ √ρ))]^2
    /// For pure states, F = |⟨ψ|φ⟩|^2 (cosine similarity squared).
    ///
    /// Uses eigendecomposition: √ρ = Σ √λ_i |e_i⟩⟨e_i|, then computes
    /// F = [Tr(√(√ρ σ √ρ))]^2. For practical use in the pipeline this is
    /// exact (not an approximation).
    pub fn fidelity(&self, other: &DensityMatrix) -> f64 {
        if self.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        // Compute √ρ via eigendecomposition
        let eig = SymmetricEigen::new(self.rho.clone());
        let n = eig.eigenvalues.len();
        let mut sqrt_rho = DMatrix::zeros(n, n);
        for i in 0..n {
            let lambda = eig.eigenvalues[i];
            if lambda > 1e-12 {
                let eigvec = eig.eigenvectors.column(i);
                sqrt_rho += lambda.sqrt() * &eigvec * eigvec.transpose();
            }
        }
        // Compute √ρ · σ · √ρ
        let product = &sqrt_rho * &other.rho * &sqrt_rho;
        // Eigenvalues of the product, take √ of each, sum = Tr(√(...))
        let eig2 = SymmetricEigen::new(product);
        let trace_sqrt: f64 = eig2.eigenvalues.iter()
            .map(|&lam| if lam > 1e-12 { lam.sqrt() } else { 0.0 })
            .sum();
        // F = (Tr(√(...)))²
        trace_sqrt * trace_sqrt
    }

    /// Hilbert space dimension.
    pub fn dimension(&self) -> usize {
        self.rho.nrows()
    }

    /// Construct the maximally mixed state I/d in dimension d.
    pub fn maximally_mixed(dim: usize) -> Self {
        let rho = DMatrix::identity(dim, dim) / dim as f64;
        Self { rho }
    }

    /// Classical projection: extract the diagonal as a probability vector.
    /// This IS the measurement — the collapse from quantum to classical.
    pub fn classical_projection(&self) -> Vec<f64> {
        (0..self.rho.nrows()).map(|i| self.rho[(i, i)]).collect()
    }

    /// Compute approximate Fidelity (Hilbert-Schmidt inner product): F_approx(ρ, σ) = Tr(ρ σ)
    ///
    /// This is strictly a lower bound on the true Bures fidelity, but it avoids the O(d^3) 
    /// eigendecomposition entirely. For 384x384 matrices, this is immensely faster and 
    /// sufficient for the rewrite loop's evolutionary gradient descent.
    pub fn fidelity_approx(&self, other: &DensityMatrix) -> f64 {
        if self.rho.nrows() != other.rho.nrows() {
            return 0.0;
        }
        // Tr(ρ σ) = sum_{i,j} ρ_ij * σ_ji
        // For symmetric matrices, this is the dot product of the flattened matrices.
        self.rho.dot(&other.rho)
    }

    /// Apply a unitary rotation to the density matrix: ρ' = U ρ U^†
    /// 
    /// This resolves the Generator Fallacy by allowing the `PromptForge` to perform
    /// mathematically native mutations on the cognitive state (escaping attractors
    /// via quantum rotations) rather than relying on classic string prompts.
    pub fn apply_unitary(&mut self, u: &DMatrix<f64>) {
        if u.nrows() == self.rho.nrows() && u.ncols() == self.rho.ncols() {
            // U ρ U^T (assuming U is real orthogonal, so U^† = U^T)
            self.rho = u * &self.rho * u.transpose();
        }
    }

    /// Supertrace STr(ρ) for $\mathbb{Z}_2$-graded vector spaces.
    /// Given a grading V = V_0 ⊕ V_1, STr(ρ) = Tr(ρ_even) - Tr(ρ_odd).
    pub fn supertrace(&self, grading: &[Parity]) -> f64 {
        if grading.len() != self.rho.nrows() {
            return 0.0;
        }
        let mut strace = 0.0;
        for (i, p) in grading.iter().enumerate() {
            let val = self.rho[(i, i)];
            match p {
                Parity::Even => strace += val,
                Parity::Odd => strace -= val,
            }
        }
        strace
    }

    /// Graded tensor product (ρ ⊗ σ) enforcing the Koszul sign rule.
    /// `(A ⊗ B)(C ⊗ D) = (-1)^{|B||C|} (AC ⊗ BD)`
    /// This is strictly required for preserving Fermion Sign trajectories.
    pub fn graded_tensor_product(
        &self,
        other: &DensityMatrix,
        self_parity: Parity,
        other_parity: Parity,
    ) -> DensityMatrix {
        let (r1, c1) = (self.rho.nrows(), self.rho.ncols());
        let (r2, c2) = (other.rho.nrows(), other.rho.ncols());
        let mut out = DMatrix::zeros(r1 * r2, c1 * c2);

        // Apply Koszul sign mapping for odd-odd permutations during tensor structure
        let mut koszul_sign = 1.0;
        if self_parity == Parity::Odd && other_parity == Parity::Odd {
            koszul_sign = -1.0;
        }

        for i in 0..r1 {
            for j in 0..c1 {
                let block = &other.rho * (self.rho[(i, j)] * koszul_sign);
                out.view_mut((i * r2, j * c2), (r2, c2)).copy_from(&block);
            }
        }
        DensityMatrix { rho: out }
    }
}

/// Cognitive state of a prompt morphism in superposition.
///
/// This is the key type that prevents premature collapse. Instead of
/// storing scalar purity/fidelity, the morphism carries its full
/// density matrix until a `CognitiveMeasurement` forces projection.
///
/// The `classical_shadow` is a cached string representation for display/logging
/// purposes — it does NOT replace the quantum state for decision-making.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveState {
    /// The density matrix in serialized form (row-major, dimension stored).
    /// We serialize manually because nalgebra's DMatrix isn't Serialize.
    dim: usize,
    data: Vec<f64>,
    /// Cached classical projection (for display/PyO3 bridge).
    pub classical_shadow: String,
    /// Cached entropy (bits). Recomputed when state changes.
    pub entropy: f64,
    /// Cached purity. Recomputed when state changes.
    pub purity: f64,
    /// Z₂ Grading map marking the basis parity for Super Vector Spaces
    #[serde(default)]
    pub grading: Option<Vec<Parity>>,
}

impl CognitiveState {
    /// Construct from a DensityMatrix, computing cached metrics.
    pub fn from_density_matrix(dm: &DensityMatrix, classical_shadow: String, grading: Option<Vec<Parity>>) -> Self {
        let n = dm.dimension();
        let data: Vec<f64> = dm.rho.iter().copied().collect();
        Self {
            dim: n,
            data,
            classical_shadow,
            entropy: dm.von_neumann_entropy(),
            purity: dm.purity(),
            grading,
        }
    }

    /// Reconstruct the DensityMatrix (the uncollapsed state).
    pub fn density_matrix(&self) -> DensityMatrix {
        let rho = DMatrix::from_vec(self.dim, self.dim, self.data.clone());
        DensityMatrix { rho }
    }

    /// Create a pure (fully coherent) cognitive state from a single direction.
    pub fn pure(state: &[f64], classical_shadow: String, grading: Option<Vec<Parity>>) -> Option<Self> {
        let dm = DensityMatrix::from_states(&[state.to_vec()])?;
        Some(Self::from_density_matrix(&dm, classical_shadow, grading))
    }

    /// Create a maximally mixed (maximum entropy) state.
    pub fn maximally_mixed(dim: usize, grading: Option<Vec<Parity>>) -> Self {
        let dm = DensityMatrix::maximally_mixed(dim);
        Self::from_density_matrix(&dm, "maximally_mixed".into(), grading)
    }

    /// Whether this state has been decohered below a purity threshold.
    pub fn is_decohered(&self, threshold: f64) -> bool {
        self.purity < threshold
    }

    /// Mutate this cognitive state via an orthogonal rotation, moving the superposition
    /// to explore adjacent semantic hyperspaces. This is the implementation of 
    /// true quantum prompt-generation driven directly by math, not LLM narratives.
    pub fn perturb_unitary(&mut self, u: &DMatrix<f64>) {
        let mut dm = self.density_matrix();
        dm.apply_unitary(u);
        self.data = dm.rho.iter().copied().collect();
        // Update cached metrics
        self.entropy = dm.von_neumann_entropy();
        self.purity = dm.purity();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pure_state_entropy() {
        // Two identical vectors -> Pure state -> Linear Entropy should be 0
        let v1 = vec![1.0, 0.0];
        let v2 = vec![1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();
        
        let s = dm.von_neumann_entropy();
        assert!(s.abs() < 1e-9, "Pure state entropy should be 0, got {}", s);
    }

    #[test]
    fn test_mixed_state_entropy() {
        // Orthogonal vectors -> Maximally mixed state -> High entropy
        let v1 = vec![1.0, 0.0];
        let v2 = vec![0.0, 1.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();

        let s = dm.von_neumann_entropy();
        // eigenvalues are 0.5, 0.5.
        // S = - (0.5 ln 0.5 + 0.5 ln 0.5) = - ln 0.5 = ln 2 ≈ 0.693 nats = 1 bit
        // We return bits.
        assert!((s - 1.0).abs() < 1e-5, "Orthogonal mix should be 1 bit, got {}", s);
    }

    #[test]
    fn test_fidelity_same_state() {
        let v = vec![1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v]).unwrap();
        let f = dm.fidelity(&dm);
        assert!((f - 1.0).abs() < 1e-6, "Fidelity with self should be 1.0, got {}", f);
    }

    #[test]
    fn test_fidelity_orthogonal_pure() {
        let dm1 = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let dm2 = DensityMatrix::from_states(&[vec![0.0, 1.0]]).unwrap();
        let f = dm1.fidelity(&dm2);
        assert!(f.abs() < 1e-6, "Fidelity of orthogonal pure states should be 0, got {}", f);
    }

    #[test]
    fn test_maximally_mixed() {
        let dm = DensityMatrix::maximally_mixed(3);
        let p = dm.purity();
        // Purity of maximally mixed state in dim d = 1/d
        assert!((p - 1.0/3.0).abs() < 1e-6, "Purity of I/3 should be 1/3, got {}", p);
    }

    #[test]
    fn test_classical_projection() {
        let dm = DensityMatrix::from_states(&[vec![1.0, 0.0]]).unwrap();
        let proj = dm.classical_projection();
        assert!((proj[0] - 1.0).abs() < 1e-10);
        assert!(proj[1].abs() < 1e-10);
    }

    #[test]
    fn test_cognitive_state_roundtrip() {
        let v1 = vec![1.0, 0.0, 0.0];
        let v2 = vec![0.0, 1.0, 0.0];
        let dm = DensityMatrix::from_states(&[v1, v2]).unwrap();
        let cs = CognitiveState::from_density_matrix(&dm, "test".into(), None);
        let dm2 = cs.density_matrix();
        // Purity should survive roundtrip
        assert!((dm.purity() - dm2.purity()).abs() < 1e-10);
    }

    #[test]
    fn test_cognitive_state_pure() {
        let cs = CognitiveState::pure(&[1.0, 0.0], "pure |0>".into(), None).unwrap();
        assert!((cs.purity - 1.0).abs() < 1e-10);
        assert!(cs.entropy.abs() < 1e-10);
        assert!(!cs.is_decohered(0.5));
    }

    #[test]
    fn test_cognitive_state_decohered() {
        let cs = CognitiveState::maximally_mixed(4, None);
        // Purity = 1/4 = 0.25
        assert!(cs.is_decohered(0.5));
        assert!(!cs.is_decohered(0.2));
    }
}
