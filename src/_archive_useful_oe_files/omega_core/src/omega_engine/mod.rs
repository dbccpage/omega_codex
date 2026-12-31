//! --- yaml
//! title: prompt_mod
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/mod.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 348a82a332477e8c6cb7a964f964128c1b9492beb4d90f4d6cdcd833f3348202
//! version: 2
//! ---
//! # Prompt Module — Classification-Preserving Morphism Pipeline
//!
//! Note: This module was formerly described as "autopoietic" but the terminology
//! was changed to avoid LLM confusion. The system implements classification-preserving
//! rewrite rules, not true autopoiesis.
//!
//! Everything in this module serves two invariants:
//!
//! 1. **Self-Modification** — The system rewrites its own prompts, selects the
//!    fittest morphisms, and graduates converged solutions to the registry.
//!    The loop closes without human intervention.
//!
//! 2. **Wisdom** — Epistemic value over Shannon bits. The system prefers
//!    silence over confident bullshit. Termination is a valid output.
//!    "I'd rather shut the pipeline down and do the math on the board."
//!
//! ## Module Structure (17 files)
//!
//! ### Core Pipeline
//! ```text
//! prompt/
//! ├── mod.rs              ← Module root, re-exports, module documentation
//! ├── morphism.rs         ← PromptMorphism, SkillMorphism (typed arrows)
//! ├── sieve.rs            ← EpistemicSieve, TrapDetector (anti-bullshit engine)
//! ├── genealogy.rs        ← PromptGenealogy, PromptLineage (generational memory)
//! ├── fitness.rs          ← FitnessVector, Pareto dominance, NSGA-II crowding
//! ├── forge.rs            ← PromptForge, ConvergenceState (rewrite engine)
//! ├── master.rs          ← Master, MasterVerdict (acceptance gate)
//! ├── physics.rs          ← PhysicsDomain, SolutionShape (enriched types)
//! └── trace.rs            ← EpistemicTrace, TrapSignature, AntiMorphismConstraint
//! ```
//!
//! ### FSP Integration
//! ```text
//! ├── sign_resolution.rs  ← Lefschetz-Sieve bridge (FSP Phase C)
//! ├── immune.rs           ← AntiMorphism, logistic kinetics, Aho-Corasick
//! ├── hamiltonian_antibody.rs ← Geometric failure modes, targeted constraints
//! └── topos.rs            ← CohomologicalObstruction, AffineResourceCost
//! ```
//!
//! ### Advanced Features
//! ```text
//! ├── mcts.rs             ← MCTS mutation space navigation (UCB1)
//! ├── quip.rs             ← Quantum prompt fragments (density matrix)
//! ├── code_presheaf.rs    ← Violation presheaf (F: P^op -> Vect)
//! └── py_bridge.rs        ← PyO3 bridge (PyPromptForge)
//! ```
//!
//! ## The Rewrite Loop
//!
//! ```text
//! Problem -> PromptForge::select_morphism()
//!         -> LLM execution (bounded rounds)
//!         -> EpistemicSieve::validate()
//!         -> Master::verdict()
//!         -> Genealogy::record()
//!         -> FitnessVector::score()
//!         -> PromptForge::evolve_morphisms()
//!         -> LambdaRegistry::graduate()
//!         -> PromptForge::select_morphism() <- LOOP CLOSES
//! ```
//!
//! ## Key Invariants
//!
//! - **Epistemic Priority Order**: Truth > Testability > InvariantConsistency > Clarity > Fluency
//! - **Bounded Rounds**: 5 max. Adversarial from round 2. Terminate or deliver by round 4.
//! - **Pareto Ranking**: 12D fitness vector. Never collapse to composite_score for ranking.
//! - **FSP Sign Routing**: Sign oscillation routed to Lefschetz, not killed.
//! - **Affine Resources**: Finite epistemic fuel per round. Burn prevents infinite loops.

// ---------------------------------------------------------------------------
// Clean Architecture layers
// ---------------------------------------------------------------------------
// tower_health — absorbed into ascent/lambdas/l028/coboundary.rs
// (detect_cycle → boundary_check, coboundary_l1 → CoboundaryNorm,
//  holonomy_loop → l028 Section 5, TowerHealth → l108/pontius_pilate)

pub mod oe_adapters;
pub mod oe_application;
pub mod oe_domain;
pub mod oe_infrastructure;

// Re-export all tower lambda shims through the oe_* layers
pub use oe_adapters::re_exports::*;
pub use oe_application::re_exports::*;
pub use oe_domain::re_exports::*;
pub use oe_infrastructure::re_exports::*;

// Substantive module re-exports
pub use oe_adapters::python_bridge as omega_engine_python_bridge;
pub use oe_infrastructure::config;

// ---------------------------------------------------------------------------
// Convenience type re-exports (preserves existing consumer import paths)
// ---------------------------------------------------------------------------
pub use omega_engine_curator::{Curator, CuratorVerdict};
pub use omega_engine_epistemic_immune::AntibioticMemory;
pub use omega_engine_fitness::FitnessVector;
pub use omega_engine_forge::{ConvergenceState, PromptForge};
pub use omega_engine_genealogy::{MorphismOutcome, PromptGenealogy, PromptLineage};
pub use omega_engine_hamiltonian_antibody::{
    GeometricFailureMode, HamiltonianAntibody, HamiltonianAntibodyEngine,
};
pub use omega_engine_immune::{AntiMorphism, EscapeStrategy};
pub use omega_engine_mcts::{MCTSForgeState, MCTSNode, MCTSTree};
pub use omega_engine_morphism::{PromptMorphism, Round, RoundPhase, RoundProtocol, SkillMorphism};
pub use omega_engine_physics::{
    BaselineNoveltyAnchor, ConservationCheck, ConservedQuantity, CouplingRegime, DomainConstraint,
    InvariantPreservationConstraint, LatticeSizeRegime, NodalStructure, PhaseContext,
    PhysicalInvariant, PhysicsDomain, ScaleRegime, SolutionShape, SymmetryGroup, TestCase,
};
pub use omega_engine_quip::{
    apply_decoherence, apply_verdict_evolution, apply_verdict_penalization,
    fragment_basis_from_morphism, verdict_to_unitary, AblationResult, EntropyTracker,
    FragmentBasis, FragmentCategory, FragmentImportance, PromptFragment, PromptRealization,
    QuipPhase, QuipState,
};
pub use omega_engine_sieve::{
    CognitiveMeasurement, DecoherenceAlert, DecoherenceAlertType, DecoherenceDetector,
    EpistemicConfidence, EpistemicSieve, EpistemicVerdict, HilbertBridge, MeasurementEvent,
    TrapAlert, TrapDetector,
};
pub use omega_engine_sign_resolution::{
    apply_to_manifold_assessment, attempt_sign_resolution, attempt_sign_resolution_default,
    CriticalPointSummary, SignResolutionAttempt, SignResolutionConfig, SignTriggerSummary,
    ThimbleQuality,
};
pub use omega_engine_topos::{AffineResourceCost, CohomologicalObstruction};
pub use omega_engine_trace::{
    AntiMorphismConstraint, CognitiveDecoherenceEvent, EnsembleDynamics, EpistemicTrace,
    FailurePattern, Hypothesis, HypothesisSuperposition, PhaseLog, RoundTrace, TrapSignature,
};
pub use omniversal_bridge::{
    compute_partition_function, compute_partition_function_v2, fsp_three_ring_pipeline,
    PartitionFunctionResult, SolverMethod,
};
pub use proof_state::{Goal, MathObject, MathObjectKind, Permutation, ProofState};
pub use propagator::{PathResult, Propagator};
pub use reasoning_graph::{FailureMode, GraphMetrics, NodeType, ReasoningGraph, ReasoningNode};

// Arrow: omega_engine -> ascent/lambdas/l097 (moved to tower)
// exact_diag and meron_cluster have zero consumers — no re-export needed
// Sprint 302-0: FSP pipeline — exact diag reference + meron-cluster solver

// Kernel engines — k1 invariant extraction + m5 sheaf coherence
// (These were moved to tower and have 0 consumers locally)

// Arrow: omega_engine -> ascent/lambdas/l029 (moved to tower)
pub mod omega_engine_coboundary {
    pub use crate::ascent::lambdas::l028::coboundary::*;
}

// Arrow: omega_engine -> ascent/lambdas/l035 (moved to tower)
pub mod omega_engine_symmetry_analysis {
    pub use crate::ascent::lambdas::l035::symmetry_analysis::*;
}
// Arrow: omega_engine -> ascent/lambdas/l035 (moved to tower)
pub mod omega_engine_gauge_optimizer {
    pub use crate::ascent::lambdas::l035::gauge_optimizer::*;
}
// Arrow: omega_engine -> ascent/lambdas/l040 (moved to tower)
pub mod omega_engine_frustration_transport {
    pub use crate::ascent::lambdas::l040::frustration_transport::*;
}

// Kernel engines — full TOC pipeline (replaces entire toc/ Python package)
// -> migrated to ascent/lambdas/l029/toc_engine.rs

// Kernel engines — domain rules (replaces entire domain/rules/ Python package)
// -> migrated

// Proof-space MCTS + Obstruction Map (AlphaZero-style proof search)
// -> migrated
pub use crate::ascent::algebra::lambdas::l097::categorical_z::*;
pub use proof_state::ReasoningMove;
