//! --- yaml
//! title: morphism
//! file_name: morphism.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/morphism.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Prompt Morphism — The Typed Arrow from Problem to Solution
//!
//! A prompt is NOT a string. It is a morphism:
//!
//! ```text
//!   f : Problem(domain, shape) → LLMInstruction(constraints, protocol)
//! ```
//!
//! The Rust type system enforces:
//! - Domain tagging (QFT, GR, QG, etc.)
//! - Solution shape expectations (symbolic, numeric, hybrid, proof)
//! - Round protocol bounds (5 max, mandatory adversarial by round 2)
//! - Trap detector configuration (which bullshit patterns to watch for)
//! - Genealogical lineage (who generated this, what's its ancestry)
//!
//! These fields are NOT optional metadata. They are structural constraints
//! that the EpistemicSieve enforces. If a prompt morphism doesn't carry
//! proper domain tagging, it cannot enter the pipeline.

use serde::{Deserialize, Serialize};

use crate::catkit::morphism::{MorphismKind, MorphismMeta};

use super::fitness::FitnessVector;
use super::physics::{PhysicsDomain, SolutionShape};
use super::sieve::TrapDetector;

// ---------------------------------------------------------------------------
// 1. Epistemic Priority — the value ordering that governs everything
// ---------------------------------------------------------------------------

/// The Epistemic Priority Order (from prompt_evolution_document_v000):
///
/// This is NOT a suggestion. It's the objective function.
/// Every decision in the pipeline respects this ordering.
///
/// Truth > Testability > Invariant Consistency > Clarity > Fluency
///
/// Fluency is LAST. We do NOT optimize for how nice the output reads.
/// We optimize for whether it adds genuine knowledge.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EpistemicPriority {
    /// Lowest — we never optimize for this
    Fluency = 1,
    /// Clear communication of reasoning
    Clarity = 2,
    /// Consistency with known physical invariants
    InvariantConsistency = 3,
    /// Can this be tested? If not, it's not knowledge — it's narrative
    Testability = 4,
    /// Highest — alignment with physical/mathematical truth
    Truth = 5,
}

// ---------------------------------------------------------------------------
// 2. Round Protocol — bounded epistemic search
// ---------------------------------------------------------------------------

/// The Bounded Rounds Protocol from the Epistemic Sieve.
///
/// 5 rounds maximum. Each has a distinct cognitive function.
/// After round 2, mandatory adversarial pressure.
/// After round 4, either deliver or terminate.
///
/// From the design document:
/// "Round 1–2: explore. Round 3: stress test.
///  Round 4–5: summarize, cite, test, terminate."
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundProtocol {
    pub max_rounds: u8,
    pub rounds: Vec<Round>,
}

impl Default for RoundProtocol {
    fn default() -> Self {
        Self {
            max_rounds: 5,
            rounds: vec![
                Round {
                    number: 1,
                    phase: RoundPhase::ManifoldIdentification,
                    forbidden: vec![
                        "Skip symmetry classification".into(),
                        "Assume canonical framework without explicit justification".into(),
                    ],
                    mandatory_outputs: vec![
                        "Framework identification".into(),
                        "Symmetry group classification".into(),
                        "Explicit statement of implicit assumptions".into(),
                    ],
                },
                Round {
                    number: 2,
                    phase: RoundPhase::StructuredExpansion,
                    forbidden: vec![
                        "Accept first derivation without adversarial check".into(),
                        "Proceed without testing limiting cases".into(),
                    ],
                    mandatory_outputs: vec![
                        "Red team critique of round 1 output".into(),
                        "Alternative formulation attempt".into(),
                        "Dimensional analysis check".into(),
                    ],
                },
                Round {
                    number: 3,
                    phase: RoundPhase::AdversarialStressTest,
                    forbidden: vec![
                        "Ignore structural criticisms".into(),
                        "Strengthen conclusion without new evidence".into(),
                    ],
                    mandatory_outputs: vec![
                        "Self-critique of reasoning chain".into(),
                        "Identification of conceptual attractor loops".into(),
                        "Explicit dead-end classification".into(),
                    ],
                },
                Round {
                    number: 4,
                    phase: RoundPhase::ConvergenceOrTermination,
                    forbidden: vec![
                        "Continue without testable output".into(),
                        "Aesthetic refinement without structural gain".into(),
                    ],
                    mandatory_outputs: vec![
                        "Summary of results OR explicit termination reason".into(),
                        "Four reference papers (or justification for fewer)".into(),
                        "Proposed test cases (if results exist)".into(),
                    ],
                },
                Round {
                    number: 5,
                    phase: RoundPhase::FinalEpistemicSieve,
                    forbidden: vec![
                        "New exploration".into(),
                        "Changing framework".into(),
                        "Breakthrough tone".into(),
                    ],
                    mandatory_outputs: vec![
                        "Final epistemic verdict: publishable or terminate".into(),
                        "Honest uncertainty assessment".into(),
                        "Known limitations and open questions".into(),
                    ],
                },
            ],
        }
    }
}

/// A single round in the protocol.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Round {
    pub number: u8,
    pub phase: RoundPhase,
    /// Explicit anti-patterns that are NOT ALLOWED in this round.
    pub forbidden: Vec<String>,
    /// Deliverables that MUST be present in the output.
    pub mandatory_outputs: Vec<String>,
}

/// The cognitive function of each round.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum RoundPhase {
    /// Round 1: Classify the problem's manifold. Detect textbook bias.
    ManifoldIdentification,
    /// Round 2: Expand reasoning + mandatory early adversarial pressure.
    StructuredExpansion,
    /// Round 3: Full red team. Attack every assumption.
    AdversarialStressTest,
    /// Round 4: Either converge to deliverables or explicitly terminate.
    ConvergenceOrTermination,
    /// Round 5: Final sieve. Publishable or reject. No middle ground.
    FinalEpistemicSieve,
}

// ---------------------------------------------------------------------------
// 3. PromptMorphism — the core typed arrow
// ---------------------------------------------------------------------------

/// A prompt morphism: the typed arrow from problem → LLM instruction.
///
/// This is the fundamental unit of the rewrite pipeline.
/// It carries ALL the metadata needed for:
/// - Execution (geometry, canonical form, round protocol)
/// - Validation (trap detectors, SBE config)
/// - Evolution (genealogy, fitness, convergence)
/// - Memory (lineage, outcomes, survival statistics)
///
/// A morphism is NOT immutable — it evolves across generations.
/// But each generation is a snapshot with a fixed id.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptMorphism {
    /// Categorical metadata: source, target, kind, id
    pub meta: MorphismMeta,

    /// The prompt text as classified by the perception layer
    pub intent_classification: IntentClassification,

    // -- Genealogy --

    /// Which generation of the evolutionary process
    pub generation: u32,
    /// Parent morphism id (None for seed morphisms)
    pub parent_id: Option<String>,
    /// Full ancestry chain (most recent first)
    pub lineage: Vec<String>,

    // -- Epistemic constraints --

    /// The physical domain this morphism operates on
    pub domain: PhysicsDomain,
    /// Expected solution shape
    pub solution_shape: SolutionShape,
    /// Round protocol (default: 5-round bounded)
    pub round_protocol: RoundProtocol,
    /// Active trap detectors for this morphism
    pub trap_detectors: Vec<TrapDetector>,
    /// Epistemic priority ordering (default: Truth > Testability > ...)
    pub priority_order: Vec<EpistemicPriority>,

    // -- Performance history --

    /// Fitness vector (updated after each use)
    pub fitness: Option<FitnessVector>,
    /// SBE scores across all uses
    pub sbe_history: Vec<f64>,
    /// Times the curator approved output from this morphism
    pub survival_count: u32,
    /// Times the curator rejected output from this morphism
    pub rejection_count: u32,
    /// Times the sieve triggered trap alerts on this morphism
    pub trap_alert_count: u32,
    /// Active antibodies protecting this morphism from known traps
    /// SAFE default: empty vec — no antibodies is valid for fresh morphisms.
    #[serde(default)]
    pub active_antibodies: Vec<crate::prompt::AntiMorphismConstraint>,

    // -- Content (KILL-002 fix) --

    /// The actual prompt text this morphism generates.
    /// Without this, "rewrite evolution" was evolving metadata
    /// around a void — the thing being evolved wasn't in the struct.
    /// SAFE default: None — seed morphisms start without content.
    #[serde(default)]
    pub canonical_content: Option<String>,

    // -- FSP Integration (Phase 1) --

    /// Z2 Parity tracking for Fermionic morphisms.
    /// Tracks if this prompt transformation is parity-even or parity-odd,
    /// feeding the SignAccumulator during execution.
    /// SAFE default: Even — valid for non-fermionic morphisms.
    #[serde(default = "default_parity_even")]
    pub parity: crate::catkit::grassmann::Parity,

    // -- Quantum Prompt Integration (Phase 11) --

    /// The uncollapsed cognitive state of this morphism.
    /// Holds the full density matrix representing hypothesis superposition.
    /// When `None`, the morphism operates in classical mode (legacy behavior).
    /// When `Some`, the sieve and forge can reason about the quantum state
    /// WITHOUT collapsing it to scalars until a `CognitiveMeasurement` occurs.
    /// CAUTION default: None means no quantum state tracked — classical fallback.
    #[serde(default)]
    pub cognitive_state: Option<crate::quantum::CognitiveState>,

    // -- QUIP Integration (Phase 12) --

    /// The QUIP density matrix state over prompt fragment space.
    /// When `Some`, the forge uses verdict-driven unitary evolution on the
    /// fragment basis. When `None`, classical prompt evolution (legacy).
    #[serde(default)]
    pub quip_state: Option<crate::prompt::quip::QuipState>,
}

fn default_parity_even() -> crate::catkit::grassmann::Parity {
    crate::catkit::grassmann::Parity::Even
}

/// Intent classification from prompt geometry perception.
/// This is the first-pass structural analysis before morphism construction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IntentClassification {
    /// Morphism type (Compute, Generate, Transform, Verify, etc.)
    pub morphism_type: String,
    /// Entropy of the input (0.0 = crystal clear, 1.0 = noise)
    pub entropy: f64,
    /// Coherence score from SBE
    pub coherence: f64,
    /// Whether inference is required (vs. direct computation)
    pub requires_inference: bool,
    /// Detected threat level (Crystal, Low, Noise, Hostile)
    pub threat_level: String,
}

impl PromptMorphism {
    /// Create a new seed morphism (generation 0, no parent).
    pub fn seed(
        id: &str,
        name: &str,
        domain: PhysicsDomain,
        solution_shape: SolutionShape,
    ) -> Self {
        Self {
            meta: MorphismMeta::new(
                id,
                name,
                &domain.source_object(),
                &solution_shape.target_object(),
                MorphismKind::Prompt,
            ),
            intent_classification: IntentClassification {
                morphism_type: "Compute".into(),
                entropy: 0.0,
                coherence: 1.0,
                requires_inference: true,
                threat_level: "Crystal".into(),
            },
            generation: 0,
            parent_id: None,
            lineage: Vec::new(),
            domain,
            solution_shape,
            round_protocol: RoundProtocol::default(),
            trap_detectors: TrapDetector::all(),
            priority_order: vec![
                EpistemicPriority::Truth,
                EpistemicPriority::Testability,
                EpistemicPriority::InvariantConsistency,
                EpistemicPriority::Clarity,
                EpistemicPriority::Fluency,
            ],
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies: Vec::new(),
            canonical_content: None,
            parity: crate::catkit::grassmann::Parity::Even,
            cognitive_state: None,
            quip_state: None,
        }
    }

    /// Create a child morphism (next generation, inheriting lineage).
    pub fn evolve(&self, new_id: &str, new_name: &str, new_constraints: Vec<crate::prompt::AntiMorphismConstraint>) -> Self {
        let mut lineage = vec![self.meta.id.clone()];
        lineage.extend(self.lineage.iter().cloned());

        let mut active_antibodies = self.active_antibodies.clone();
        active_antibodies.extend(new_constraints);

        Self {
            meta: MorphismMeta::new(
                new_id,
                new_name,
                &self.meta.source,
                &self.meta.target,
                MorphismKind::Prompt,
            ),
            intent_classification: self.intent_classification.clone(),
            generation: self.generation + 1,
            parent_id: Some(self.meta.id.clone()),
            lineage,
            domain: self.domain.clone(),
            solution_shape: self.solution_shape.clone(),
            round_protocol: self.round_protocol.clone(),
            trap_detectors: self.trap_detectors.clone(),
            priority_order: self.priority_order.clone(),
            // Fresh performance slate
            fitness: None,
            sbe_history: Vec::new(),
            survival_count: 0,
            rejection_count: 0,
            trap_alert_count: 0,
            active_antibodies,
            // Inherit parent's canonical content — LLM rewrites it in K15 Fusion
            canonical_content: self.canonical_content.clone(),
            // Parity is generally conserved through evolution unless explicitly mutated
            parity: self.parity,
            // Cognitive state is NOT inherited — child starts with fresh quantum state.
            // The parent's density matrix captured its specific hypothesis superposition;
            // the child will develop its own through execution.
            cognitive_state: None,
            // QUIP state IS inherited with small perturbation — the child starts
            // near the parent's fragment distribution, not from scratch.
            quip_state: self.quip_state.as_ref().map(|qs| {
                let mut child_qs = qs.clone();
                // Small decoherence perturbation so the child explores nearby
                crate::prompt::quip::apply_decoherence(&mut child_qs, 0.05);
                child_qs
            }),
        }
    }

    /// Survival rate: approval / (approval + rejection).
    /// Returns None if no verdict has been recorded yet.
    pub fn survival_rate(&self) -> Option<f64> {
        let total = self.survival_count + self.rejection_count;
        if total == 0 {
            None
        } else {
            Some(self.survival_count as f64 / total as f64)
        }
    }

    /// Average SBE score across all uses.
    pub fn mean_sbe_score(&self) -> Option<f64> {
        if self.sbe_history.is_empty() {
            None
        } else {
            let sum: f64 = self.sbe_history.iter().sum();
            Some(sum / self.sbe_history.len() as f64)
        }
    }
}

// ---------------------------------------------------------------------------
// 4. SkillMorphism — atomic capability arrow
// ---------------------------------------------------------------------------

/// A skill morphism: Input → Output (atomic capability).
///
/// Skills are the leaves of the morphism tree. They don't compose
/// with prompts — they ARE what prompts eventually invoke.
///
/// A skill morphism must have:
/// - Explicit input/output types
/// - At least one test case
/// - An SBE score ≥ threshold
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillMorphism {
    pub meta: MorphismMeta,
    pub input_type: String,
    pub output_type: String,
    pub implementation_path: String,
    pub test_cases: Vec<super::physics::TestCase>,
    pub sbe_score: f64,
    pub generation: u32,
    pub parent_id: Option<String>,
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prompt::physics::{PhysicsDomain, SolutionShape};

    #[test]
    fn test_seed_morphism_creation() {
        let m = PromptMorphism::seed(
            "prompt-001",
            "QFT Derivation v1",
            PhysicsDomain::QuantumFieldTheory {
                subfield: super::super::physics::QFTSubfield::Perturbative,
            },
            SolutionShape::SymbolicDerivation,
        );

        assert_eq!(m.generation, 0);
        assert!(m.parent_id.is_none());
        assert_eq!(m.lineage.len(), 0);
        assert_eq!(m.round_protocol.max_rounds, 5);
        assert_eq!(m.priority_order[0], EpistemicPriority::Truth);
        assert!(m.survival_rate().is_none());
        assert!(m.mean_sbe_score().is_none());
    }

    #[test]
    fn test_evolve_preserves_lineage() {
        let parent = PromptMorphism::seed(
            "parent-001",
            "Parent",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        let child = parent.evolve("child-001", "Child v1", vec![]);
        assert_eq!(child.generation, 1);
        assert_eq!(child.parent_id.as_deref(), Some("parent-001"));
        assert_eq!(child.lineage, vec!["parent-001"]);

        let grandchild = child.evolve("grandchild-001", "Grandchild v1", vec![]);
        assert_eq!(grandchild.generation, 2);
        assert_eq!(grandchild.parent_id.as_deref(), Some("child-001"));
        assert_eq!(grandchild.lineage, vec!["child-001", "parent-001"]);
    }

    #[test]
    fn test_survival_rate() {
        let mut m = PromptMorphism::seed(
            "test-001",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.survival_rate().is_none());

        m.survival_count = 3;
        m.rejection_count = 1;
        let rate = m.survival_rate().unwrap();
        assert!((rate - 0.75).abs() < 1e-10);
    }

    #[test]
    fn test_mean_sbe_score() {
        let mut m = PromptMorphism::seed(
            "test-002",
            "Test",
            PhysicsDomain::Unknown,
            SolutionShape::SymbolicDerivation,
        );

        assert!(m.mean_sbe_score().is_none());

        m.sbe_history = vec![0.8, 0.9, 0.7];
        let mean = m.mean_sbe_score().unwrap();
        assert!((mean - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_epistemic_priority_ordering() {
        // Truth must be strictly greater than all others
        assert!(EpistemicPriority::Truth > EpistemicPriority::Testability);
        assert!(EpistemicPriority::Testability > EpistemicPriority::InvariantConsistency);
        assert!(EpistemicPriority::InvariantConsistency > EpistemicPriority::Clarity);
        assert!(EpistemicPriority::Clarity > EpistemicPriority::Fluency);
    }
}
