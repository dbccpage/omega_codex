//! --- yaml
//! title: trace
//! file_name: trace.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/trace.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Epistemic Trace — The Missing Join Table
//!
//! This module provides the `EpistemicTrace`: the unified record that links
//! Rust forensics (TrapAlert, EpistemicVerdict, MorphismOutcome) with
//! Python-side geometry (PromptGeometry, CategoricalSignature, SBE state).
//!
//! **Why this exists:**
//! Before this module, Rust knew WHAT went wrong (traps, evidence, rounds)
//! but not WHAT the prompt looked like (geometry, IR). Python knew the prompt
//! geometry but not the trap evidence (reduced to "high"/"low" string).
//! Anti-morphism synthesis quality requires both in the same record.
//!
//! **The Immune System Types:**
//! `TrapSignature` aggregates raw failures → stable epistemic pathology.
//! `AntiMorphismConstraint` encodes deterministic escape strategies (NOT
//! LLM-generated narratives — structural constraint mutations).

use serde::{Deserialize, Serialize};

use super::genealogy::MorphismOutcome;
use super::sieve::TrapDetector;

pub type FailurePattern = TrapDetector;

// ---------------------------------------------------------------------------
// 1. Geometry & Signature Snapshots (captured at execution time)
// ---------------------------------------------------------------------------

/// Snapshot of the PromptGeometry at the time of morphism execution.
/// Captured from Python's `perceive()` output and frozen for forensic use.
///
/// This is NOT the live geometry — it's the geometry the system SAW
/// when it made the decision. Later analysis uses this to compute deltas.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptGeometrySnapshot {
    /// Morphism type (Compute, Generate, Transform, Verify, etc.)
    pub morphism_type: String,
    /// Prompt class (Simple, Compound, Adversarial, etc.)
    pub prompt_class: String,
    /// Entropy of the input [0.0, 1.0] — 0 = crystal clear, 1 = noise
    pub entropy: f64,
    /// Coherence score from SBE [0.0, 1.0]
    pub coherence: f64,
    /// Decidability: can the system determine truth? [0.0, 1.0]
    pub decidability: f64,
    /// Cost estimate of processing [0.0, 1.0]
    pub cost: f64,
    /// How novel this prompt is relative to known patterns [0.0, 1.0]
    pub novelty: f64,
    /// Intent clarity: how unambiguous the request is [0.0, 1.0]
    #[serde(default)]
    pub intent_clarity: f64,
    /// Hostility score [0.0, 1.0]
    #[serde(default)]
    pub hostility: f64,
}

/// Snapshot of the CategoricalSignature at execution time.
/// Captures domain routing decisions for forensic analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CategoricalSignatureSnapshot {
    /// Domain (e.g., "quantum_mechanics", "category_theory")
    pub domain: String,
    /// Operation type (e.g., "derive", "verify", "compute")
    pub operation: String,
    /// Tier that was selected for execution
    pub tier: u32,
    /// Enrichment metadata (optional domain-specific fields)
    #[serde(default)]
    pub enrichment: Option<String>,
}

/// Snapshot of the SBE CognitiveState measurements.
///
/// Phase 11 upgrade: optionally carries the full `CognitiveState` (density matrix)
/// instead of just scalar projections. When `quantum_state` is `Some`, the scalar
/// fields (`coherence`, `entropy`) are derived from it. When `None`, the scalar
/// fields are primary (legacy/classical mode).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveSnapshot {
    /// Inner-product coherence [0.0, 1.0]
    pub coherence: f64,
    /// Shannon/Von Neumann entropy >= 0 (bits)
    pub entropy: f64,
    /// Detected symmetry group label
    pub symmetry_group: String,
    /// The full quantum cognitive state (Phase 11).
    /// When present, `coherence` and `entropy` are derived from this.
    #[serde(default)]
    pub quantum_state: Option<crate::quantum::CognitiveState>,
}

impl CognitiveSnapshot {
    /// Create a classical snapshot (no density matrix).
    pub fn classical(coherence: f64, entropy: f64, symmetry_group: String) -> Self {
        Self {
            coherence,
            entropy,
            symmetry_group,
            quantum_state: None,
        }
    }

    /// Create a quantum snapshot from a CognitiveState.
    /// Scalars are derived from the density matrix.
    pub fn quantum(state: crate::quantum::CognitiveState, symmetry_group: String) -> Self {
        Self {
            coherence: state.purity, // Purity ≈ coherence for prompt states
            entropy: state.entropy,
            symmetry_group,
            quantum_state: Some(state),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. EpistemicTrace — The Complete Forensic Record
// ---------------------------------------------------------------------------

/// The complete epistemic trace for one morphism execution.
///
/// This is the substrate for anti-morphism synthesis. It co-locates:
/// - Prompt geometry (HOW the input was perceived)
/// - Categorical signature (HOW it was routed)
/// - Morphism outcome (WHAT happened — traps, verdict, SBE score)
/// - Cognitive state (HOW the output measured in Hilbert space)
/// - Canonical content (THE ACTUAL PROMPT TEXT)
///
/// Without this join table, anti-morphism synthesis operates on
/// surface prompt strings instead of geometry + IR deltas —
/// orders of magnitude less effective.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EpistemicTrace {
    // -- Identity --

    /// Morphism that was executed
    pub morphism_id: String,
    /// Problem that was processed
    pub problem_id: String,
    /// Generation of the morphism at execution time
    pub generation: u32,
    /// ISO 8601 timestamp
    pub timestamp: String,

    // -- Context snapshots (captured at execution time) --

    /// How the prompt was perceived by the geometry layer
    pub geometry: PromptGeometrySnapshot,
    /// How the prompt was categorically routed
    pub signature: CategoricalSignatureSnapshot,
    /// The complete outcome (traps, verdict, SBE, cost)
    pub outcome: MorphismOutcome,
    /// SBE Hilbert-space measurement (if available)
    #[serde(default)]
    pub cognitive_state: Option<CognitiveSnapshot>,
    /// The actual prompt text at execution time
    /// The actual prompt text at execution time
    #[serde(default)]
    pub canonical_content: Option<String>,

    // -- Cognitive Trajectory (The Semantic Trace) --

    /// Structured round-by-round cognitive state (Distilled)
    #[serde(default)]
    pub rounds: Vec<RoundTrace>,
    
    /// Raw execution phases (Received from Python Shim)
    #[serde(default, rename = "phases")]
    pub raw_phases: Vec<PhaseLog>,

    /// Ensemble dynamics metrics
    #[serde(default)]
    pub ensemble_dynamics: Option<EnsembleDynamics>,

    /// Recognized failure patterns (TrapDetectors) that triggered
    #[serde(default)]
    pub failure_patterns: Vec<FailurePattern>,

    /// Extracted semantic artifacts (immune gold)
    #[serde(default)]
    pub poison_phrases: Vec<String>,
    
    /// Abstraction drift score [0.0, 1.0] (Measure of concept inflation)
    #[serde(default)]
    pub abstraction_drift_score: f64,
    
    /// Compression layer for long-term storage
    #[serde(default)]
    pub semantic_fingerprint: Option<TraceFingerprint>,
}

/// A raw execution phase log from the Python runtime.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseLog {
    pub iteration: u8,
    pub round_label: String,
    pub phase: String,
    pub agent: String,
    pub output_summary: String,
    #[serde(default)]
    pub flags: std::collections::HashMap<String, bool>,
}

/// Metrics measuring the interaction quality between ensemble agents.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EnsembleDynamics {
    pub monkey_divergence_score: f64,
    pub jester_critique_density: f64,
    pub sentinel_rejection_flags: u32,
    pub convergence_round: Option<u8>,
}

/// A structured record of a single round's cognitive state.
/// This is NOT just the raw tokens, but the extracted semantic moves.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundTrace {
    pub round_number: u8,
    // pub phase: RoundPhase, 
    pub phase_label: String,
    
    /// Explicit label from Python (e.g. "Manifold Identification")
    #[serde(default)]
    pub round_label: String,

    // Extracted Semantic Features
    pub key_claims: Vec<String>,
    pub assumptions_introduced: Vec<String>, // Legacy simple extraction
    pub invariants_proposed: Vec<String>,
    pub tests_suggested: Vec<String>,
    
    /// Deep causal tracking of assumptions (Assumption Causality Graph)
    #[serde(default)]
    pub assumption_causality_graph: Vec<AssumptionTrace>,
    
    // Uncollapsed Divergent Epistemic Trajectories
    #[serde(default)]
    pub competing_hypotheses: Vec<HypothesisTrace>,
    #[serde(default)]
    pub dominant_path_index: Option<usize>,
    
    // Drift & Quality Metrics
    pub abstraction_level: f64,
    pub novelty_score: f64,
    pub constraint_density: f64,
}

/// A structured record tracking one variant of a hypothesis during a round
/// before measurement/collapse forces the selection of a dominant path.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisTrace {
    pub formulation: String,
    pub supporting_claims: Vec<String>,
    
    /// Constructor Theory: Counterfactuals defining physics by what is Possible vs Impossible
    #[serde(default)]
    pub constructor_tasks: Vec<ConstructorTask>,

    pub divergence_score: f64, 
    pub viability_estimate: f64,
}

/// Exact Thermodynamic Boundary as formulated by Constructor Theory.
/// Used to enforce macroscopic irreversibility without relying on probabilities, 
/// entropy, or statistical coarse-graining.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExactThermodynamicBoundary {
    pub task_name: String,
    pub forward_possible: bool,
    pub transpose_possible: bool,
    pub irreversibility_gap: bool,
}

/// A Constructor Theory Task (Deutsch, Marletto).
/// Instead of focusing on dynamical equations, physics is structurally defined
/// by what tasks are physically possible or impossible under specific invariants.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConstructorTask {
    pub description: String,
    pub is_possible: bool,
    /// Exact constructor-based macroscopic task definition that bypasses probabilities
    #[serde(default)]
    pub topological_boundary: Option<ExactThermodynamicBoundary>,
    /// The specific invariant or topological boundary governing this counterfactual
    #[serde(default)]
    pub governing_invariant: Option<String>,
}

/// Tracks the origin and cascading failures of assumptions across multiple rounds.
/// This prevents naive "Textbook Regression" traps by preserving the causality graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AssumptionTrace {
    pub formulation: String,
    pub origin_round: u8,
    /// Other assumptions or key claims this assumption explicitly depends on
    #[serde(default)]
    pub dependency_chain: Vec<String>,
    /// The specific trap, contradiction, or collapse metric triggered by this assumption
    #[serde(default)]
    pub failure_link: Option<String>,
}

/// A compressed semantic signature of the full trace.
/// Used for O(1) matching against known attractor basins.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceFingerprint {
    pub attractor_signature: Vec<String>, // Recurring semantic motifs
    pub loop_probability: f64,
    pub orthodoxy_regression_score: f64,
}

// ---------------------------------------------------------------------------
// 2b. Hypothesis Superposition (Audit Layer 2)
// ---------------------------------------------------------------------------

/// Maintains competing hypotheses in superposition during morphism execution.
///
/// From the audit: "In frontier physics, premature collapse is epistemic death.
/// The superposition of competing claims is where the real research lives."
///
/// This type tracks ALL active hypotheses, their relative weights, and any
/// decoherence events that eliminated or promoted a hypothesis. The key
/// invariant: coherence should NOT drop without justified new evidence.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HypothesisSuperposition {
    /// Active hypotheses during this morphism execution.
    pub hypotheses: Vec<Hypothesis>,
    /// Superposition coherence [0.0, 1.0].
    /// 1.0 = all hypotheses equally weighted (maximum uncertainty).
    /// 0.0 = single hypothesis dominant (collapsed).
    pub coherence: f64,
    /// Decoherence events observed during execution.
    pub decoherence_log: Vec<CognitiveDecoherenceEvent>,
}

/// A single hypothesis in the superposition.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Hypothesis {
    /// Unique identifier within this superposition.
    pub id: String,
    /// The claim (e.g., "FSP is NP-hard", "FSP admits quasi-poly approximation").
    pub claim: String,
    /// Prior confidence [0.0, 1.0] — weight in the superposition.
    pub confidence: f64,
    /// Evidence supporting this hypothesis.
    pub evidence_for: Vec<String>,
    /// Evidence against this hypothesis.
    pub evidence_against: Vec<String>,
}

/// A decoherence event: the moment a hypothesis was eliminated or promoted
/// without sufficient justification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CognitiveDecoherenceEvent {
    /// Which round this occurred in.
    pub round: u8,
    /// What evidence (if any) triggered the collapse.
    pub evidence: String,
    /// Which hypothesis became dominant after collapse.
    pub new_dominant: Option<String>,
    /// Which hypotheses were lost/eliminated.
    pub lost_hypotheses: Vec<String>,
    /// Was the collapse justified by new evidence?
    /// false = premature decoherence (trap should fire).
    pub was_justified: bool,
    /// Coherence before this event.
    pub coherence_before: f64,
    /// Coherence after this event.
    pub coherence_after: f64,
}

impl HypothesisSuperposition {
    /// Create a new superposition with initial hypotheses.
    pub fn new(hypotheses: Vec<Hypothesis>) -> Self {
        let n = hypotheses.len() as f64;
        let coherence = if n > 1.0 { 1.0 } else { 0.0 };
        Self {
            hypotheses,
            coherence,
            decoherence_log: Vec::new(),
        }
    }

    /// Empty superposition (no hypotheses tracked).
    pub fn empty() -> Self {
        Self {
            hypotheses: Vec::new(),
            coherence: 0.0,
            decoherence_log: Vec::new(),
        }
    }

    /// Recompute coherence from hypothesis weights.
    /// Uses normalized entropy: H = -Σ p_i ln(p_i) / ln(N).
    /// 1.0 when all equal, 0.0 when one dominates.
    pub fn recompute_coherence(&mut self) {
        let n = self.hypotheses.len();
        if n <= 1 {
            self.coherence = 0.0;
            return;
        }
        let total: f64 = self.hypotheses.iter().map(|h| h.confidence).sum();
        if total < 1e-12 {
            self.coherence = 0.0;
            return;
        }
        let mut entropy = 0.0;
        for h in &self.hypotheses {
            let p = h.confidence / total;
            if p > 1e-12 {
                entropy -= p * p.ln();
            }
        }
        self.coherence = entropy / (n as f64).ln();
    }

    /// Record a decoherence event and update coherence.
    pub fn record_decoherence(&mut self, event: CognitiveDecoherenceEvent) {
        self.coherence = event.coherence_after;
        self.decoherence_log.push(event);
    }

    /// Did unjustified decoherence occur?
    pub fn has_unjustified_collapse(&self) -> bool {
        self.decoherence_log.iter().any(|e| !e.was_justified)
    }

    /// Largest single-round coherence drop without justification.
    pub fn max_unjustified_drop(&self) -> f64 {
        self.decoherence_log
            .iter()
            .filter(|e| !e.was_justified)
            .map(|e| e.coherence_before - e.coherence_after)
            .fold(0.0f64, f64::max)
    }
}

// ---------------------------------------------------------------------------
// 3. TrapSignature — Aggregated Pathology Pattern
// ---------------------------------------------------------------------------

/// Aggregated trap pattern extracted from genealogical evidence.
///
/// Converts raw `Vec<TrapAlert>` across multiple outcomes into a
/// stable pathology signature. This is the "antigen" that triggers
/// anti-morphism synthesis.
///
/// Activation condition (from architecture decision):
/// ```text
/// if conceptual_loop_count >= 3
///     && trap_trigger_rate > 0.6
///     && epistemic_value < threshold
///     && lineage_span > N
/// then spawn_anti_morphism(trap_signature)
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapSignature {
    /// The dominant trap detector across all outcomes
    pub dominant_trap: TrapDetector,
    /// How frequently this trap fires [0.0, 1.0]
    pub frequency: f64,
    /// Average round at which failure occurs (earlier = worse)
    pub average_round_of_failure: f64,
    /// How many generations this pattern spans
    pub lineage_span: usize,
    /// Total epistemic cost burned by this pathology
    pub cost_burden: f64,
    /// All unique detectors that have fired (the full pathology profile)
    pub detector_profile: Vec<TrapDetector>,
    /// Representative evidence strings (for forensic review)
    pub evidence_samples: Vec<String>,
}

// ---------------------------------------------------------------------------
// 4. AntiMorphismConstraint — Deterministic Escape Strategy
// ---------------------------------------------------------------------------

use super::topos::{CohomologicalObstruction, AffineResourceCost};
use super::physics::PhysicalInvariant;

/// A structurally synthesized escape strategy.
///
/// **Critical design rule:** Anti-morphisms are NOT LLM-generated narratives.
/// They are deterministic constraint mutations derived from trap evidence.
/// The Jester warned: "Do NOT let the LLM freely invent anti-morphisms."
///
/// Anti-morphisms target CONSTRAINTS, not prompt text:
/// - Round protocol mutations
/// - Mandatory output requirements
/// - Trap detector sensitivity adjustments
/// - Solution shape changes
///
/// This shifts the search manifold itself, not just the surface prompt.
///
/// ## FSP Protocol Upgrades (Phase 10)
/// - **Rule 2 (Topos):** Forbidden cohomology checks.
/// - **Rule 4 (Affine):** Resource burning limits.
/// - **Rule 9 (Limits):** Mandatory physical invariants.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphismConstraint {
    /// The trap signature this anti-morphism guards against
    pub target_signature: TrapSignature,

    /// 1. TOPOS LAYER: Forbidden Cohomology
    /// We do not just forbid "words"; we forbid "topological shapes" of reasoning.
    /// e.g. "Do not use trivial bundle topology for Fermionic phases"
    #[serde(default)]
    pub forbidden_topology: Vec<CohomologicalObstruction>,

    /// 2. AFFINE LAYER: Resource Burning
    /// impose a cost function that makes "brute force" impossible.
    #[serde(default)]
    pub minimum_resource_burn: Option<AffineResourceCost>,

    /// 3. INVARIANT LAYER: Mandatory Physical Checks (Typed)
    /// Hard linkage to `physics.rs` types
    #[serde(default)]
    pub enforced_invariants: Vec<PhysicalInvariant>,

    /// Constraint mutations to apply (deterministic, not narrative):

    /// Override round protocol (e.g., reduce from 5 to 3 for attractor loops)
    #[serde(default)]
    pub round_protocol_override: Option<u8>,

    /// Additional trap detectors to activate for this basin
    #[serde(default)]
    pub additional_detectors: Vec<TrapDetector>,

    /// Mandatory output requirements (e.g., "FalsifiableTests")
    /// Injected into the prompt as hard constraints
    #[serde(default)]
    pub mandatory_outputs: Vec<String>,

    /// Solution shape to enforce (overrides parent's)
    #[serde(default)]
    pub solution_shape_override: Option<String>,

    /// Intent classification override (e.g., force "ReframingRequired")
    #[serde(default)]
    pub intent_override: Option<String>,

    // --- B-FIELD CANCELLATION FIELDS (BOUNTY 012C) ---
    #[serde(default)]
    pub target_dimension: Option<usize>,
    
    #[serde(default)]
    pub constraint_type: Option<ConstraintType>,
    
    #[serde(default)]
    pub strength: Option<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum ConstraintType {
    ProjectOut,
    Restrain,
    Enforce,
}

// ---------------------------------------------------------------------------
// 5. TrapSignature extraction from outcome history
// ---------------------------------------------------------------------------

impl TrapSignature {
    /// Extract a TrapSignature from a sequence of MorphismOutcomes.
    ///
    /// This is the "aggregation" step that converts raw failures
    /// into stable epistemic pathology. Only meaningful when called
    /// on outcomes that show a persistent pattern.
    pub fn extract(outcomes: &[MorphismOutcome]) -> Option<Self> {
        if outcomes.is_empty() {
            return None;
        }

        // Count trap detector frequencies
        let mut detector_counts: std::collections::HashMap<TrapDetector, usize> =
            std::collections::HashMap::new();
        let mut total_alerts = 0usize;
        let mut round_sum = 0f64;
        let mut round_count = 0usize;
        let mut cost_sum = 0f64;
        let mut evidence: Vec<String> = Vec::new();

        for outcome in outcomes {
            cost_sum += outcome.epistemic_cost;
            for alert in &outcome.alerts {
                *detector_counts.entry(alert.detector.clone()).or_insert(0) += 1;
                total_alerts += 1;
                round_sum += alert.round as f64;
                round_count += 1;
                if evidence.len() < 5 {
                    evidence.push(alert.evidence.clone());
                }
            }
        }

        if total_alerts == 0 {
            return None;
        }

        // Find dominant detector
        let dominant_trap = detector_counts.iter()
            .max_by_key(|(_, count)| *count)
            .map(|(detector, _)| detector.clone())?;

        let frequency = total_alerts as f64 / outcomes.len() as f64;
        let avg_round = if round_count > 0 {
            round_sum / round_count as f64
        } else {
            0.0
        };

        let detector_profile: Vec<TrapDetector> = detector_counts.keys().cloned().collect();

        Some(TrapSignature {
            dominant_trap,
            frequency: frequency.min(1.0),
            average_round_of_failure: avg_round,
            lineage_span: outcomes.len(),
            cost_burden: cost_sum,
            detector_profile,
            evidence_samples: evidence,
        })
    }
}

// ---------------------------------------------------------------------------
// 6. Deterministic Anti-Morphism Synthesis
// ---------------------------------------------------------------------------

impl AntiMorphismConstraint {
    /// Synthesize an anti-morphism constraint from a trap signature.
    ///
    /// This is a DETERMINISTIC mapping, not an LLM call.
    /// Each trap type maps to specific structural constraint mutations.
    ///
    /// The Jester's rule: "Anti-morphisms should target CONSTRAINTS, not prompts."
    pub fn synthesize(signature: &TrapSignature) -> Self {
        let mut constraint = AntiMorphismConstraint {
            target_signature: signature.clone(),
            forbidden_topology: Vec::new(),
            minimum_resource_burn: None,
            enforced_invariants: Vec::new(),
            round_protocol_override: None,
            additional_detectors: Vec::new(),
            mandatory_outputs: Vec::new(),
            solution_shape_override: None,
            intent_override: None,
            target_dimension: None,
            constraint_type: None,
            strength: None,
        };

        match signature.dominant_trap {
            TrapDetector::ConceptualAttractorLoop => {
                // Rule 4: Burn resources to exit loop
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 3,
                    cohomological_complexity: 2,
                    standard_derivations_burned: 1, // Force novelty
                });
                // Rule 2: Forbid "smoothing" the problem
                constraint.forbidden_topology.push(CohomologicalObstruction::SignSmoothingForbidden);
                // Force structural disruption
                constraint.round_protocol_override = Some(3);
                constraint.mandatory_outputs.push("FalsifiableTests".into());
                constraint.mandatory_outputs.push("ExplicitCounterexample".into());
                constraint.solution_shape_override = Some("TestableFunction".into());
            }
            TrapDetector::TextbookRegression => {
                // Inject anti-canonical constraint: force reframing
                constraint.intent_override = Some("ReframingRequired".into());
                constraint.mandatory_outputs.push("NovelFormulation".into());
            }
            TrapDetector::ElegantNonsense => {
                // Increase testability pressure
                constraint.mandatory_outputs.push("FalsifiableTests".into());
                constraint.mandatory_outputs.push("NumericalPrediction".into());
                constraint.additional_detectors.push(TrapDetector::CircularFormalism);
            }
            TrapDetector::CircularFormalism => {
                // Require step-by-step non-circular argument
                constraint.mandatory_outputs.push("ExplicitStepDerivation".into());
                constraint.mandatory_outputs.push("IndependentPremises".into());
            }
            TrapDetector::RenormalizedRestatement => {
                // Force new structure, not relabeling
                constraint.mandatory_outputs.push("NewConstraintRequired".into());
                constraint.mandatory_outputs.push("StructuralNovelty".into());
                constraint.solution_shape_override = Some("SymbolicDerivation".into());
            }
            TrapDetector::DimensionalAbstractionDrift => {
                // Lock dimensions, require concrete grounding
                constraint.mandatory_outputs.push("PhysicalConstraintCheck".into());
                constraint.mandatory_outputs.push("DimensionalAnalysis".into());
            }
            TrapDetector::MisappliedSymmetry => {
                // Rule 2 check: Is the bundle trivial?
                constraint.forbidden_topology.push(CohomologicalObstruction::NonTrivialHolonomy);
                constraint.mandatory_outputs.push("SymmetryProof".into());
                constraint.mandatory_outputs.push("CounterexampleCheck".into());
            }
            TrapDetector::HiddenBoundaryCondition => {
                // Rule 4: Burn extra iterations to force boundary enumeration
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 5,
                    cohomological_complexity: 1,
                    standard_derivations_burned: 2, 
                });
                constraint.mandatory_outputs.push("ExplicitBoundaryConditions".into());
                constraint.mandatory_outputs.push("AssumptionList".into());
            }
            TrapDetector::FixedNodeApproximation
            | TrapDetector::ConstrainedPathMonteCarlo
            | TrapDetector::ClassicalSignAnsatz
            | TrapDetector::SignSmoothingRegression
            | TrapDetector::CanonicalMCRegression
            | TrapDetector::ExactDiagSaturationRegression
            | TrapDetector::TopologicalBerryPhaseOmission => {
                // FSP Traps: Force Cohomological Obstruction check and burn resources
                // The Jester's mechanism to enforce FSP compliance.
                constraint.forbidden_topology.push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 10,
                    cohomological_complexity: 5,
                    standard_derivations_burned: 3,
                });
                constraint.mandatory_outputs.push("FermionSignResolution".into());
            }

            // --- Audit Layer Traps ---

            TrapDetector::QuantumInterferenceErased => {
                // Fatal: core FSP physics destroyed. Require full sign analysis.
                constraint.forbidden_topology.push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint.minimum_resource_burn = Some(AffineResourceCost {
                    computation_cycles: 15,
                    cohomological_complexity: 5,
                    standard_derivations_burned: 3,
                });
                constraint.mandatory_outputs.push("QuantumInterferencePreservation".into());
                constraint.mandatory_outputs.push("SignCoherenceProof".into());
            }
            TrapDetector::ThermodynamicLimitAvoidance => {
                constraint.mandatory_outputs.push("ThermodynamicLimitScaling".into());
                constraint.mandatory_outputs.push("FiniteSizeAnalysis".into());
                constraint.additional_detectors.push(TrapDetector::ExactDiagSaturationRegression);
            }
            TrapDetector::NodalAnsatzValidationMissing => {
                constraint.mandatory_outputs.push("NodalSurfaceValidation".into());
                constraint.mandatory_outputs.push("WavefunctionAnsatzJustification".into());
                constraint.additional_detectors.push(TrapDetector::FixedNodeApproximation);
            }
            TrapDetector::ImplicitSymmetryAssumption => {
                constraint.mandatory_outputs.push("ExplicitSymmetryProof".into());
                constraint.mandatory_outputs.push("SymmetryBreakingCheck".into());
                constraint.additional_detectors.push(TrapDetector::MisappliedSymmetry);
            }
            TrapDetector::ComputationalAdvantageUnquantified => {
                constraint.mandatory_outputs.push("ComplexityAnalysis".into());
                constraint.mandatory_outputs.push("BenchmarkComparison".into());
            }
            TrapDetector::PrematureCognitiveDecoherence => {
                // Force hypothesis maintenance
                constraint.mandatory_outputs.push("HypothesisSuperpositionMaintained".into());
                constraint.mandatory_outputs.push("EvidenceJustifiedCollapse".into());
                constraint.additional_detectors.push(TrapDetector::PrematureHypothesisCollapse);
            }
            TrapDetector::PrematureHypothesisCollapse => {
                constraint.mandatory_outputs.push("AlternativeHypothesesConsidered".into());
                constraint.mandatory_outputs.push("EliminationEvidence".into());
                constraint.additional_detectors.push(TrapDetector::PrematureCognitiveDecoherence);
            }
            TrapDetector::ConstructorCounterfactualViolation => {
                constraint.mandatory_outputs.push("CounterfactualPossibilityProof".into());
                constraint.mandatory_outputs.push("TopologicalInvariantVerification".into());
            }
            TrapDetector::StatisticalThermodynamicApproximation => {
                constraint.mandatory_outputs.push("NonProbabilisticIrreversibilityProof".into());
                constraint.mandatory_outputs.push("ExactConstructorBoundaryDefinition".into());
            }
            TrapDetector::NonZWTransformProposed => {
                constraint.forbidden_topology.push(CohomologicalObstruction::SignSmoothingForbidden);
                constraint.mandatory_outputs.push("StrictZWGraphRewrite".into());
                constraint.mandatory_outputs.push("SpiderFusionIdentity".into());
                constraint.solution_shape_override = Some("TopologicalDiagramSimplification".into());
            }
            TrapDetector::NPHardnessBarrierViolation => {
                constraint.mandatory_outputs.push("BipartiteLatticeProof".into());
                constraint.mandatory_outputs.push("NPHardnessBypassJustification".into());
            }
            _ => {}
        }

        // If failure happens early (average round < 2), reduce max rounds
        // to surface the pathology faster instead of burning budget
        if signature.average_round_of_failure < 2.0
            && constraint.round_protocol_override.is_none()
        {
            constraint.round_protocol_override = Some(3);
        }

        constraint
    }
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::sieve::{EpistemicVerdict, EpistemicConfidence, TrapAlert};

    fn make_outcome_with_trap(trap: TrapDetector, round: u8) -> MorphismOutcome {
        MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            sbe_score: 0.3,
            verdict: EpistemicVerdict::Falsified {
                reason: "Trapped".into(),
                primary_trap: Some(trap.clone()),
                known_dead_ends: vec![],
                uncertainty_statement: "Unknown".into(),
            },
            alerts: vec![TrapAlert {
                detector: trap,
                severity: 0.8,
                evidence: "Test evidence".into(),
                historical_context: "Known pattern".into(),
                round,
            }],
            rounds_used: round + 1,
            human_validated: false,
            timestamp: "2026-02-19T16:00:00Z".into(),
            epistemic_cost: 0.5,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        }
    }

    #[test]
    fn test_trap_signature_extraction() {
        let outcomes = vec![
            make_outcome_with_trap(TrapDetector::ConceptualAttractorLoop, 3),
            make_outcome_with_trap(TrapDetector::ConceptualAttractorLoop, 4),
            make_outcome_with_trap(TrapDetector::TextbookRegression, 2),
        ];

        let sig = TrapSignature::extract(&outcomes).unwrap();
        assert!(matches!(sig.dominant_trap, TrapDetector::ConceptualAttractorLoop));
        assert_eq!(sig.lineage_span, 3);
        assert!(sig.frequency > 0.9); // 3 alerts across 3 outcomes
        assert!(!sig.evidence_samples.is_empty());
    }

    #[test]
    fn test_anti_morphism_synthesis_attractor_loop() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::ConceptualAttractorLoop,
            frequency: 0.8,
            average_round_of_failure: 3.5,
            lineage_span: 5,
            cost_burden: 2.5,
            detector_profile: vec![TrapDetector::ConceptualAttractorLoop],
            evidence_samples: vec!["Loop detected".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert_eq!(anti.round_protocol_override, Some(3));
        assert!(anti.mandatory_outputs.contains(&"FalsifiableTests".into()));
        assert_eq!(anti.solution_shape_override, Some("TestableFunction".into()));
    }

    #[test]
    fn test_anti_morphism_synthesis_elegant_nonsense() {
        let sig = TrapSignature {
            dominant_trap: TrapDetector::ElegantNonsense,
            frequency: 0.7,
            average_round_of_failure: 1.5,
            lineage_span: 3,
            cost_burden: 1.0,
            detector_profile: vec![TrapDetector::ElegantNonsense],
            evidence_samples: vec!["Untestable claim".into()],
        };

        let anti = AntiMorphismConstraint::synthesize(&sig);
        assert!(anti.mandatory_outputs.contains(&"FalsifiableTests".into()));
        assert!(anti.additional_detectors.contains(&TrapDetector::CircularFormalism));
        // Early failure → round reduction
        assert_eq!(anti.round_protocol_override, Some(3));
    }

    #[test]
    fn test_no_signature_from_empty_outcomes() {
        let sig = TrapSignature::extract(&[]);
        assert!(sig.is_none());
    }

    #[test]
    fn test_no_signature_from_clean_outcomes() {
        let outcome = MorphismOutcome {
            morphism_id: "test".into(),
            problem_id: "prob".into(),
            sbe_score: 0.9,
            verdict: EpistemicVerdict::Constructed {
                confidence: EpistemicConfidence::High,
                invariant_summary: "Clean".into(),
                tests: vec!["t1".into()],
            },
            alerts: vec![],  // No traps
            rounds_used: 3,
            human_validated: false,
            timestamp: "2026-02-19T16:00:00Z".into(),
            epistemic_cost: 0.1,
            purity: 0.0,
            fidelity: 0.0,
            hilbert_bridge: None,
        };
        let sig = TrapSignature::extract(&[outcome]);
        assert!(sig.is_none()); // No traps = no pathology
    }
}
