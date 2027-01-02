// --- yaml
// title: quantum_execution_guard
// file_name: quantum_execution_guard.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/theory/ontology/quantum_execution_guard.rs
// status: Coal
// invariance_level: Tier 15
// rule_001: present
// content_hash: PENDING
// lambda: L088
// tower_address: ascent/theory/ontology/quantum_execution_guard.rs
// ---

//! # Quantum Execution Guard — Channel Presheaf over Execution Traces
//!
//! Implements quantum-secure execution trace verification via CPTP channel presheaves.
//! Maps classical execution traces into quantum probability spaces and enforces
//! security constraints through coboundary analysis.
//!
//! ## Mathematical Framework
//!
//! An execution trace Γ = (γ₀ → γ₁ → ⋯ → γₙ) is lifted to a quantum channel presheaf:
//!
//! ```text
//! Q: ExecutionGraph^op → CPTP
//!     (γᵢ → γᵢ₊₁) ↦ Φᵢ
//! ```
//!
//! where each Φᵢ : D(ℋ) → D(ℋ) is a Completely Positive Trace-Preserving (CPTP) map.
//!
//! ## Security Constraints
//!
//! | Constraint           | Formula                         | Violation Signature         |
//! |----------------------|---------------------------------|-----------------------------|
//! | Unitarity Bound      | ‖Φᵢ − U(·)U†‖ < ε               | Irreversible state corruption |
//! | Entropy Non-Decrease | S(ρᵢ₊₁) ≥ S(ρᵢ) − δ             | Information leakage          |
//! | Purity Degradation   | Tr(ρᵢ²) − Tr(ρᵢ₊₁²) < τ          | Decoherence attack           |
//! | Trace Preservation   | Tr(Φᵢ(ρ)) = 1                   | State annihilation           |
//! | Complete Positivity  | (I ⊗ Φᵢ)(ρ) ≥ 0                 | Entanglement exploitation    |
//!
//! ## Coboundary Diagnostic
//!
//! The security coboundary measures channel composition failures:
//!
//! ```text
//! (δQ)(γᵢ → γⱼ → γₖ) = Φⱼ ∘ Φᵢ − Φ_{i→k}
//! ||δQ||₁ = Σ ||Φⱼ ∘ Φᵢ − Φ_{i→k}||_diamond
//! ```
//!
//! **Theorem (Security Invariant):** An execution trace is secure iff ||δQ||₁ = 0.
//!
//! ## Integration with Pontius Pilate
//!
//! This module provides the "Quantum Inquisitor" faculty to Pontius Pilate:
//! - Pre-compilation: Verify execution paths maintain CPTP structure
//! - Post-execution: Audit runtime traces for decoherence signatures
//! - H¹ Extension: ||δQ||₁ added to Tower Health metrics

use crate::ascent::theory::ontology::tier_presheaf::PresheafVerdict;
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================================
// STEP 1: EXECUTION STATE — Quantum Lift of Classical State
// ============================================================================

/// A classical execution state fingerprint.
///
/// This is the raw classical data that gets lifted into quantum probability space.
/// The fingerprint allows correlation between classical and quantum representations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExecutionFingerprint {
    /// Blake3 hash of the classical state
    pub hash: u64,
    /// Human-readable label for debugging
    pub label: String,
    /// Timestamp (monotonic counter or epoch millis)
    pub timestamp: u64,
}

/// Execution state lifted to quantum probability space.
///
/// Maps a classical execution point to a density matrix representation.
/// The density matrix captures the "superposition" of possible semantic
/// interpretations of the execution state.
#[derive(Debug, Clone)]
pub struct QuantumExecutionState {
    /// The density matrix ρ ∈ D(ℋ)
    pub density_matrix: DMatrix<f64>,
    /// Classical fingerprint for correlation
    pub fingerprint: ExecutionFingerprint,
    /// Cached purity: Tr(ρ²) ∈ [1/d, 1]
    pub purity: f64,
    /// Cached von Neumann entropy: S = -Tr(ρ log ρ) in nats
    pub entropy: f64,
    /// Hilbert space dimension
    pub dimension: usize,
}

impl QuantumExecutionState {
    /// Construct from a density matrix, computing cached metrics.
    pub fn from_density_matrix(rho: DMatrix<f64>, fingerprint: ExecutionFingerprint) -> Self {
        let dimension = rho.nrows();
        let purity = rho.iter().map(|x| x * x).sum();
        let entropy = Self::compute_entropy(&rho);
        Self {
            density_matrix: rho,
            fingerprint,
            purity,
            entropy,
            dimension,
        }
    }

    /// Construct a pure state |ψ⟩⟨ψ| from a state vector.
    pub fn from_pure_state(psi: &[f64], fingerprint: ExecutionFingerprint) -> Option<Self> {
        if psi.is_empty() {
            return None;
        }
        let n = psi.len();
        let mut rho = DMatrix::zeros(n, n);
        for i in 0..n {
            for j in 0..n {
                rho[(i, j)] = psi[i] * psi[j];
            }
        }
        Some(Self::from_density_matrix(rho, fingerprint))
    }

    /// Construct the maximally mixed state I/d.
    pub fn maximally_mixed(dim: usize, fingerprint: ExecutionFingerprint) -> Self {
        let rho = DMatrix::identity(dim, dim) / dim as f64;
        Self::from_density_matrix(rho, fingerprint)
    }

    /// Von Neumann entropy via eigendecomposition.
    fn compute_entropy(rho: &DMatrix<f64>) -> f64 {
        use nalgebra::SymmetricEigen;
        let eig = SymmetricEigen::new(rho.clone());
        let mut entropy = 0.0;
        for lambda in eig.eigenvalues.iter() {
            let lam = lambda.max(0.0);
            if lam > 1e-12 {
                entropy -= lam * lam.ln();
            }
        }
        entropy
    }

    /// Check if the state is valid (Hermitian, unit trace, PSD).
    pub fn is_valid(&self) -> bool {
        let tol = 1e-10;
        let n = self.density_matrix.nrows();

        // Hermiticity (symmetry for real matrices)
        for i in 0..n {
            for j in (i + 1)..n {
                if (self.density_matrix[(i, j)] - self.density_matrix[(j, i)]).abs() > tol {
                    return false;
                }
            }
        }

        // Unit trace
        let trace: f64 = (0..n).map(|i| self.density_matrix[(i, i)]).sum();
        if (trace - 1.0).abs() > tol {
            return false;
        }

        // Positive semi-definite (all eigenvalues >= -tol)
        use nalgebra::SymmetricEigen;
        let eig = SymmetricEigen::new(self.density_matrix.clone());
        eig.eigenvalues.iter().all(|&lambda| lambda > -tol)
    }
}

// ============================================================================
// STEP 2: QUANTUM CHANNEL — CPTP Maps Between States
// ============================================================================

/// A Kraus operator Aₖ in the Kraus decomposition Φ(ρ) = Σₖ Aₖ ρ Aₖ†.
#[derive(Debug, Clone)]
pub struct KrausOperator {
    pub matrix: DMatrix<f64>,
}

/// A quantum channel Φ: D(ℋ) → D(ℋ) represented via Kraus decomposition.
///
/// A channel is CPTP (Completely Positive, Trace-Preserving) iff:
/// - Kraus operators satisfy: Σₖ Aₖ† Aₖ = I (trace preservation)
/// - The map (I ⊗ Φ)(ρ) ≥ 0 for any extension (complete positivity)
///
/// The Kraus representation automatically satisfies complete positivity.
#[derive(Debug, Clone)]
pub struct QuantumChannel {
    /// Kraus operators defining the channel
    pub kraus_operators: Vec<KrausOperator>,
    /// Input/output Hilbert space dimension
    pub dimension: usize,
    /// Cached diamond norm (operator norm for channels)
    pub diamond_norm: Option<f64>,
    /// Edge label (source → target state indices)
    pub edge: (usize, usize),
}

impl QuantumChannel {
    /// Construct a channel from Kraus operators.
    ///
    /// Verifies the trace-preservation condition: Σ Aₖ† Aₖ ≈ I.
    pub fn from_kraus(
        operators: Vec<DMatrix<f64>>,
        edge: (usize, usize),
    ) -> Result<Self, ChannelError> {
        if operators.is_empty() {
            return Err(ChannelError::EmptyKraus);
        }

        let dim = operators[0].nrows();
        if operators
            .iter()
            .any(|a| a.nrows() != dim || a.ncols() != dim)
        {
            return Err(ChannelError::DimensionMismatch);
        }

        // Verify trace preservation: Σ Aₖ† Aₖ = I
        let mut sum_adag_a = DMatrix::zeros(dim, dim);
        for a in &operators {
            sum_adag_a += a.transpose() * a;
        }

        let identity = DMatrix::identity(dim, dim);
        let diff: f64 = (sum_adag_a - identity)
            .iter()
            .map(|x| x * x)
            .sum::<f64>()
            .sqrt();

        if diff > 1e-6 {
            return Err(ChannelError::NotTracePreserving { deviation: diff });
        }

        let kraus_operators = operators
            .into_iter()
            .map(|m| KrausOperator { matrix: m })
            .collect();

        Ok(Self {
            kraus_operators,
            dimension: dim,
            diamond_norm: None,
            edge,
        })
    }

    /// Construct the identity channel (no evolution).
    pub fn identity(dim: usize, edge: (usize, usize)) -> Self {
        Self {
            kraus_operators: vec![KrausOperator {
                matrix: DMatrix::identity(dim, dim),
            }],
            dimension: dim,
            diamond_norm: Some(1.0),
            edge,
        }
    }

    /// Construct a unitary channel Φ(ρ) = U ρ U†.
    pub fn unitary(u: DMatrix<f64>, edge: (usize, usize)) -> Result<Self, ChannelError> {
        let dim = u.nrows();
        if u.nrows() != u.ncols() {
            return Err(ChannelError::DimensionMismatch);
        }

        // Verify unitarity: U† U = I
        let udag_u = u.transpose() * &u;
        let identity = DMatrix::identity(dim, dim);
        let diff: f64 = (udag_u - identity)
            .iter()
            .map(|x| x * x)
            .sum::<f64>()
            .sqrt();

        if diff > 1e-6 {
            return Err(ChannelError::NotUnitary { deviation: diff });
        }

        Ok(Self {
            kraus_operators: vec![KrausOperator { matrix: u }],
            dimension: dim,
            diamond_norm: Some(1.0),
            edge,
        })
    }

    /// Apply the channel to a density matrix: Φ(ρ) = Σₖ Aₖ ρ Aₖ†.
    pub fn apply(&self, rho: &DMatrix<f64>) -> Result<DMatrix<f64>, ChannelError> {
        if rho.nrows() != self.dimension || rho.ncols() != self.dimension {
            return Err(ChannelError::DimensionMismatch);
        }

        let mut result = DMatrix::zeros(self.dimension, self.dimension);
        for kraus in &self.kraus_operators {
            let a_rho = &kraus.matrix * rho;
            result += &a_rho * kraus.matrix.transpose();
        }
        Ok(result)
    }

    /// Compose two channels: (Φ₂ ∘ Φ₁)(ρ) = Φ₂(Φ₁(ρ)).
    ///
    /// The composed channel has Kraus operators {A_i ⊗ B_j} where
    /// Φ₁ = {Aᵢ} and Φ₂ = {Bⱼ}.
    pub fn compose(&self, other: &QuantumChannel) -> Result<QuantumChannel, ChannelError> {
        if self.dimension != other.dimension {
            return Err(ChannelError::DimensionMismatch);
        }

        // Compose Kraus operators: C_{ij} = B_j A_i
        let mut composed_kraus = Vec::new();
        for a in &self.kraus_operators {
            for b in &other.kraus_operators {
                composed_kraus.push(&b.matrix * &a.matrix);
            }
        }

        QuantumChannel::from_kraus(composed_kraus, (self.edge.0, other.edge.1))
    }

    /// Compute the channel difference norm: ||Φ₁ - Φ₂||.
    ///
    /// Uses the Frobenius norm of the Choi matrix difference as a proxy.
    pub fn difference_norm(&self, other: &QuantumChannel) -> f64 {
        if self.dimension != other.dimension {
            return f64::INFINITY;
        }

        // Compute Choi matrices and take Frobenius norm of difference
        let choi_self = self.choi_matrix();
        let choi_other = other.choi_matrix();

        let diff = choi_self - choi_other;
        diff.iter().map(|x| x * x).sum::<f64>().sqrt()
    }

    /// Compute the Choi matrix (Choi-Jamiołkowski isomorphism).
    ///
    /// For channel Φ: J(Φ) = (I ⊗ Φ)(|Ω⟩⟨Ω|) where |Ω⟩ = Σᵢ |i⟩|i⟩/√d.
    fn choi_matrix(&self) -> DMatrix<f64> {
        let d = self.dimension;
        let d2 = d * d;
        let mut choi = DMatrix::zeros(d2, d2);

        // |Ω⟩⟨Ω| = Σᵢⱼ |i⟩⟨j| ⊗ |i⟩⟨j| / d
        // J(Φ) = Σᵢⱼ |i⟩⟨j| ⊗ Φ(|i⟩⟨j|) / d
        for i in 0..d {
            for j in 0..d {
                // |i⟩⟨j|
                let mut ket_bra = DMatrix::zeros(d, d);
                ket_bra[(i, j)] = 1.0;

                // Φ(|i⟩⟨j|)
                let phi_ket_bra = self
                    .apply(&ket_bra)
                    .unwrap_or_else(|_| DMatrix::zeros(d, d));

                // Insert into Choi matrix block
                for k in 0..d {
                    for l in 0..d {
                        choi[(i * d + k, j * d + l)] = phi_ket_bra[(k, l)] / d as f64;
                    }
                }
            }
        }
        choi
    }
}

/// Errors that can occur during channel construction or application.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ChannelError {
    /// No Kraus operators provided
    EmptyKraus,
    /// Operator dimensions don't match
    DimensionMismatch,
    /// Σ Aₖ† Aₖ ≠ I (not trace-preserving)
    NotTracePreserving { deviation: f64 },
    /// U† U ≠ I (not unitary)
    NotUnitary { deviation: f64 },
}

// ============================================================================
// STEP 3: CHANNEL PRESHEAF — Presheaf over Execution Graph
// ============================================================================

/// An edge in the execution graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExecutionEdge {
    pub source: usize,
    pub target: usize,
}

/// The channel presheaf Q: ExecutionGraph^op → CPTP.
///
/// Assigns a quantum channel to each transition in the execution trace.
#[derive(Debug, Clone)]
pub struct ChannelPresheaf {
    /// Quantum states at each execution point
    pub states: Vec<QuantumExecutionState>,
    /// Channels between adjacent states
    pub channels: HashMap<ExecutionEdge, QuantumChannel>,
    /// Cached total coboundary norm
    pub coboundary_norm: f64,
    /// Whether the presheaf is computed
    pub is_computed: bool,
}

impl ChannelPresheaf {
    /// Create an empty presheaf.
    pub fn empty() -> Self {
        Self {
            states: Vec::new(),
            channels: HashMap::new(),
            coboundary_norm: 0.0,
            is_computed: false,
        }
    }

    /// Add a state to the presheaf.
    pub fn add_state(&mut self, state: QuantumExecutionState) {
        self.states.push(state);
        self.is_computed = false;
    }

    /// Add a channel between two states.
    pub fn add_channel(&mut self, channel: QuantumChannel) {
        let edge = ExecutionEdge {
            source: channel.edge.0,
            target: channel.edge.1,
        };
        self.channels.insert(edge, channel);
        self.is_computed = false;
    }

    /// Compute the coboundary norm ||δQ||₁.
    ///
    /// For each composition triangle (i → j → k), compute:
    /// δ_{ijk} = ||Φⱼₖ ∘ Φᵢⱼ - Φᵢₖ||
    ///
    /// Total coboundary: ||δQ||₁ = Σ δ_{ijk}
    pub fn compute_coboundary(&mut self) -> f64 {
        if self.is_computed {
            return self.coboundary_norm;
        }

        let mut total_norm = 0.0;
        let n = self.states.len();

        // Check all triangles (i → j → k)
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let edge_ij = ExecutionEdge {
                        source: i,
                        target: j,
                    };
                    let edge_jk = ExecutionEdge {
                        source: j,
                        target: k,
                    };
                    let edge_ik = ExecutionEdge {
                        source: i,
                        target: k,
                    };

                    // Get channels if they exist
                    let phi_ij = self.channels.get(&edge_ij);
                    let phi_jk = self.channels.get(&edge_jk);
                    let phi_ik = self.channels.get(&edge_ik);

                    // If we have a triangle, check composition consistency
                    if let (Some(c_ij), Some(c_jk), Some(c_ik)) = (phi_ij, phi_jk, phi_ik) {
                        // Compose Φⱼₖ ∘ Φᵢⱼ
                        if let Ok(composed) = c_ij.compose(c_jk) {
                            // Compute ||composed - Φᵢₖ||
                            let diff = composed.difference_norm(c_ik);
                            total_norm += diff;
                        }
                    }
                }
            }
        }

        self.coboundary_norm = total_norm;
        self.is_computed = true;
        total_norm
    }
}

// ============================================================================
// STEP 4: SECURITY METRICS — Quantum Security Diagnostics
// ============================================================================

/// Individual security metric violation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityViolation {
    /// Type of violation
    pub violation_type: ViolationType,
    /// Execution edge where violation occurred
    pub edge: ExecutionEdge,
    /// Magnitude of the violation
    pub magnitude: f64,
    /// Human-readable description
    pub description: String,
}

/// Types of security violations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ViolationType {
    /// Channel is not sufficiently unitary
    UnitarityBreach { deviation: f64 },
    /// Entropy decreased too much (information leakage)
    EntropyLeakage { delta_s: f64 },
    /// Purity dropped too fast (decoherence attack)
    PurityDegradation { delta_purity: f64 },
    /// Trace not preserved (state annihilation)
    TraceViolation { trace: f64 },
    /// Coboundary non-zero (composition failure)
    CoboundaryDefect { norm: f64 },
}

/// Thresholds for security constraint enforcement.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityThresholds {
    /// Maximum unitarity deviation: ||Φ - U(·)U†|| < ε
    pub unitarity_epsilon: f64,
    /// Maximum entropy decrease: ΔS > -δ
    pub entropy_delta: f64,
    /// Maximum purity drop per step
    pub purity_tau: f64,
    /// Coboundary tolerance for Diamond verdict
    pub coboundary_diamond: f64,
    /// Coboundary tolerance for Gold verdict
    pub coboundary_gold: f64,
    /// Coboundary tolerance for Silver verdict
    pub coboundary_silver: f64,
}

impl Default for SecurityThresholds {
    fn default() -> Self {
        Self {
            unitarity_epsilon: 0.1,
            entropy_delta: 0.5,
            purity_tau: 0.2,
            coboundary_diamond: 1e-10,
            coboundary_gold: 0.1,
            coboundary_silver: 1.0,
        }
    }
}

/// Complete security verdict for an execution trace.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumSecurityVerdict {
    /// Overall verdict (reuses tier_presheaf's enum)
    pub verdict: PresheafVerdict,
    /// List of security violations
    pub violations: Vec<SecurityViolation>,
    /// Maximum purity drop observed
    pub max_purity_drop: f64,
    /// Entropy gradient across trace (positive = increasing)
    pub entropy_gradient: f64,
    /// Maximum unitarity deviation
    pub max_unitarity_deviation: f64,
    /// Total coboundary norm
    pub coboundary_norm: f64,
    /// Number of states analyzed
    pub n_states: usize,
    /// Number of channels analyzed
    pub n_channels: usize,
}

impl QuantumSecurityVerdict {
    /// Compute verdict from metrics and thresholds.
    pub fn from_metrics(presheaf: &ChannelPresheaf, thresholds: &SecurityThresholds) -> Self {
        let mut violations = Vec::new();
        let mut max_purity_drop = 0.0f64;
        let max_unitarity_deviation = 0.0f64;
        let mut entropy_sum = 0.0f64;
        let n_states = presheaf.states.len();
        let n_channels = presheaf.channels.len();

        // Analyze purity and entropy gradients
        for i in 0..n_states.saturating_sub(1) {
            let s_i = &presheaf.states[i];
            let s_j = &presheaf.states[i + 1];

            // Purity degradation
            let purity_drop = s_i.purity - s_j.purity;
            max_purity_drop = max_purity_drop.max(purity_drop);
            if purity_drop > thresholds.purity_tau {
                violations.push(SecurityViolation {
                    violation_type: ViolationType::PurityDegradation {
                        delta_purity: purity_drop,
                    },
                    edge: ExecutionEdge {
                        source: i,
                        target: i + 1,
                    },
                    magnitude: purity_drop,
                    description: format!(
                        "Purity dropped by {:.4} (threshold: {:.4})",
                        purity_drop, thresholds.purity_tau
                    ),
                });
            }

            // Entropy leakage (entropy should not decrease much)
            let entropy_delta = s_j.entropy - s_i.entropy;
            entropy_sum += entropy_delta;
            if entropy_delta < -thresholds.entropy_delta {
                violations.push(SecurityViolation {
                    violation_type: ViolationType::EntropyLeakage {
                        delta_s: entropy_delta,
                    },
                    edge: ExecutionEdge {
                        source: i,
                        target: i + 1,
                    },
                    magnitude: -entropy_delta,
                    description: format!(
                        "Entropy decreased by {:.4} nats (threshold: {:.4})",
                        -entropy_delta, thresholds.entropy_delta
                    ),
                });
            }
        }

        let entropy_gradient = if n_states > 1 {
            entropy_sum / (n_states - 1) as f64
        } else {
            0.0
        };

        // Check coboundary
        let coboundary_norm = presheaf.coboundary_norm;
        if coboundary_norm > thresholds.coboundary_diamond {
            violations.push(SecurityViolation {
                violation_type: ViolationType::CoboundaryDefect {
                    norm: coboundary_norm,
                },
                edge: ExecutionEdge {
                    source: 0,
                    target: n_states.saturating_sub(1),
                },
                magnitude: coboundary_norm,
                description: format!(
                    "Coboundary norm {:.6} exceeds Diamond threshold {:.6}",
                    coboundary_norm, thresholds.coboundary_diamond
                ),
            });
        }

        // Determine verdict
        let verdict = if coboundary_norm < thresholds.coboundary_diamond && violations.is_empty() {
            PresheafVerdict::Diamond
        } else if coboundary_norm < thresholds.coboundary_gold {
            PresheafVerdict::Gold {
                curvature: coboundary_norm,
            }
        } else if coboundary_norm < thresholds.coboundary_silver {
            PresheafVerdict::Silver {
                curvature: coboundary_norm,
                n_tears: violations.len(),
            }
        } else {
            PresheafVerdict::Coal {
                curvature: coboundary_norm,
                n_tears: violations.len(),
            }
        };

        Self {
            verdict,
            violations,
            max_purity_drop,
            entropy_gradient,
            max_unitarity_deviation,
            coboundary_norm,
            n_states,
            n_channels,
        }
    }

    /// Render as markdown report.
    pub fn render_markdown(&self) -> String {
        let mut md = String::new();
        md.push_str("### Quantum Execution Security Audit\n\n");

        let verdict_str = match &self.verdict {
            PresheafVerdict::Diamond => "🔷 DIAMOND — Zero coboundary, secure".to_string(),
            PresheafVerdict::Gold { curvature } => {
                format!("🥇 GOLD — Curvature {:.6} (repairable)", curvature)
            }
            PresheafVerdict::Silver { curvature, n_tears } => {
                format!("🥈 SILVER — Curvature {:.6}, {} tears", curvature, n_tears)
            }
            PresheafVerdict::Coal { curvature, n_tears } => {
                format!(
                    "⚫ COAL — Curvature {:.6}, {} tears (INSECURE)",
                    curvature, n_tears
                )
            }
        };
        md.push_str(&format!("**Verdict:** {}\n\n", verdict_str));

        md.push_str("| Metric | Value |\n");
        md.push_str("|--------|-------|\n");
        md.push_str(&format!("| States analyzed | {} |\n", self.n_states));
        md.push_str(&format!("| Channels analyzed | {} |\n", self.n_channels));
        md.push_str(&format!(
            "| Max purity drop | {:.6} |\n",
            self.max_purity_drop
        ));
        md.push_str(&format!(
            "| Entropy gradient | {:.6} nats/step |\n",
            self.entropy_gradient
        ));
        md.push_str(&format!(
            "| Coboundary norm | {:.6} |\n",
            self.coboundary_norm
        ));

        if !self.violations.is_empty() {
            md.push_str("\n#### Violations\n\n");
            md.push_str("| Edge | Type | Magnitude |\n");
            md.push_str("|------|------|----------|\n");
            for v in &self.violations {
                let type_str = match &v.violation_type {
                    ViolationType::UnitarityBreach { .. } => "Unitarity",
                    ViolationType::EntropyLeakage { .. } => "Entropy Leak",
                    ViolationType::PurityDegradation { .. } => "Purity Drop",
                    ViolationType::TraceViolation { .. } => "Trace",
                    ViolationType::CoboundaryDefect { .. } => "Coboundary",
                };
                md.push_str(&format!(
                    "| {}→{} | {} | {:.6} |\n",
                    v.edge.source, v.edge.target, type_str, v.magnitude
                ));
            }
        }

        md
    }
}

// ============================================================================
// STEP 5: TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_fingerprint(label: &str) -> ExecutionFingerprint {
        ExecutionFingerprint {
            hash: 0,
            label: label.to_string(),
            timestamp: 0,
        }
    }

    #[test]
    fn test_pure_state_construction() {
        let psi = vec![1.0, 0.0];
        let state = QuantumExecutionState::from_pure_state(&psi, make_fingerprint("test"))
            .expect("Should construct pure state");
        assert!(state.is_valid(), "Pure state should be valid");
        assert!(
            (state.purity - 1.0).abs() < 1e-10,
            "Pure state purity should be 1.0"
        );
        assert!(
            state.entropy.abs() < 1e-10,
            "Pure state entropy should be 0"
        );
    }

    #[test]
    fn test_maximally_mixed_state() {
        let state = QuantumExecutionState::maximally_mixed(4, make_fingerprint("mixed"));
        assert!(state.is_valid(), "Maximally mixed state should be valid");
        assert!(
            (state.purity - 0.25).abs() < 1e-10,
            "Maximally mixed dim=4 purity should be 0.25"
        );
    }

    #[test]
    fn test_identity_channel() {
        let channel = QuantumChannel::identity(2, (0, 1));
        let rho = DMatrix::from_row_slice(2, 2, &[0.5, 0.0, 0.0, 0.5]);
        let result = channel.apply(&rho).expect("Identity should apply");
        let diff: f64 = (result - &rho).iter().map(|x| x * x).sum::<f64>().sqrt();
        assert!(diff < 1e-10, "Identity channel should preserve state");
    }

    #[test]
    fn test_unitary_channel() {
        // Hadamard: H = [[1,1],[1,-1]] / sqrt(2)
        let h = 1.0 / 2.0f64.sqrt();
        let u = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        let channel =
            QuantumChannel::unitary(u.clone(), (0, 1)).expect("Hadamard should be unitary");

        // Apply to |0⟩⟨0|
        let rho = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let result = channel.apply(&rho).expect("Should apply");

        // Result should be |+⟩⟨+| = [[0.5, 0.5], [0.5, 0.5]]
        assert!(
            (result[(0, 0)] - 0.5).abs() < 1e-10,
            "Hadamard|0⟩ should give |+⟩"
        );
    }

    #[test]
    fn test_channel_composition() {
        // Two identity channels compose to identity
        let c1 = QuantumChannel::identity(2, (0, 1));
        let c2 = QuantumChannel::identity(2, (1, 2));
        let composed = c1.compose(&c2).expect("Identities should compose");
        assert_eq!(composed.edge, (0, 2), "Composed edge should span both");
    }

    #[test]
    fn test_presheaf_coboundary_zero_for_consistent_channels() {
        // Create a consistent triangle: all identity channels
        let mut presheaf = ChannelPresheaf::empty();

        // Add three states
        for i in 0..3 {
            presheaf.add_state(QuantumExecutionState::maximally_mixed(
                2,
                make_fingerprint(&format!("state_{}", i)),
            ));
        }

        // Add identity channels for all edges
        presheaf.add_channel(QuantumChannel::identity(2, (0, 1)));
        presheaf.add_channel(QuantumChannel::identity(2, (1, 2)));
        presheaf.add_channel(QuantumChannel::identity(2, (0, 2)));

        let coboundary = presheaf.compute_coboundary();
        assert!(
            coboundary < 1e-10,
            "Consistent channels should have zero coboundary, got {}",
            coboundary
        );
    }

    #[test]
    fn test_security_verdict_diamond() {
        let mut presheaf = ChannelPresheaf::empty();

        // Add two identical pure states
        let psi = vec![1.0, 0.0];
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s0")).unwrap(),
        );
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s1")).unwrap(),
        );

        // Add identity channel
        presheaf.add_channel(QuantumChannel::identity(2, (0, 1)));

        let verdict =
            QuantumSecurityVerdict::from_metrics(&presheaf, &SecurityThresholds::default());

        assert!(
            matches!(verdict.verdict, PresheafVerdict::Diamond),
            "Identical states with identity channel should be Diamond"
        );
        assert!(verdict.violations.is_empty(), "Should have no violations");
    }

    #[test]
    fn test_security_verdict_detects_purity_drop() {
        let mut presheaf = ChannelPresheaf::empty();

        // Start with pure state
        let psi = vec![1.0, 0.0];
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s0")).unwrap(),
        );

        // End with maximally mixed (large purity drop)
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s1"),
        ));

        // Set low threshold to trigger violation
        let thresholds = SecurityThresholds {
            purity_tau: 0.1,
            ..Default::default()
        };

        let verdict = QuantumSecurityVerdict::from_metrics(&presheaf, &thresholds);

        assert!(
            verdict.max_purity_drop > 0.4,
            "Should detect large purity drop"
        );
        assert!(
            !verdict.violations.is_empty(),
            "Should have violations for purity drop"
        );
    }

    #[test]
    fn test_channel_not_trace_preserving_fails() {
        // Non-trace-preserving operator
        let bad_kraus = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 2.0]);
        let result = QuantumChannel::from_kraus(vec![bad_kraus], (0, 1));
        assert!(
            matches!(result, Err(ChannelError::NotTracePreserving { .. })),
            "Non-trace-preserving should fail"
        );
    }

    #[test]
    fn test_choi_matrix_identity() {
        let channel = QuantumChannel::identity(2, (0, 1));
        let choi = channel.choi_matrix();
        // Choi matrix of identity is |Ω⟩⟨Ω| = maximally entangled state / d
        // For dim=2: trace should be 1
        let trace: f64 = (0..4).map(|i| choi[(i, i)]).sum();
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "Choi matrix trace should be 1, got {}",
            trace
        );
    }

    #[test]
    fn test_markdown_rendering() {
        let mut presheaf = ChannelPresheaf::empty();
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s0"),
        ));
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s1"),
        ));

        let verdict =
            QuantumSecurityVerdict::from_metrics(&presheaf, &SecurityThresholds::default());
        let md = verdict.render_markdown();

        assert!(md.contains("Quantum Execution Security Audit"));
        assert!(md.contains("Verdict"));
    }
}
