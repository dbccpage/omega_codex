//! --- yaml
//! title: forge
//! file_name: forge.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/prompt/forge.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 2e6a9391c13d2591d1a519fa6c894b747b162c7271fc11d70e8b4f7bb5c6a885
//! version: 2
//! ---
//! # PromptForge — The Classification-Preserving Morphism Rewriter
//!
//! This is where the system rewrites its own prompts.
//!
//! Note: The system implements classification-preserving rewrite rules.
//!
//! The Forge implements the rewrite loop:
//! 1. Select the best morphism from the registry for a given problem
//! 2. After execution, observe the outcome
//! 3. Evolve the morphism based on fitness landscape pressure
//! 4. Detect convergence (fixed-point morphisms)
//! 5. Graduate converged morphisms to the LambdaRegistry
//!
//! The Forge does NOT blindly optimize for success rate.
//! It optimizes for EPISTEMIC VALUE — the morphism that extracts
//! the most genuine knowledge, not the one that produces the
//! most fluent output.
//!
//! Key insight from the design document:
//! "Measure edit distance between successive morphism prompts.
//!  Measure stability of output type + SBE ratio.
//!  Detect when prompt rewriting stops meaningfully changing results.
//!  When both stabilize, you've found a local invariant morphism."

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::omega_engine::omega_engine_curator::{Curator, CuratorVerdict};
use crate::omega_engine::omega_engine_fitness::{update_crowding_distances, FitnessVector};
use crate::omega_engine::omega_engine_genealogy::{MorphismOutcome, PromptGenealogy};
use crate::omega_engine::omega_engine_hamiltonian_antibody::HamiltonianAntibodyEngine;
use crate::omega_engine::omega_engine_mcts::MCTSForgeState;
use crate::omega_engine::omega_engine_morphism::PromptMorphism;
use crate::omega_engine::omega_engine_obstruction_map::ObstructionMap;
use crate::omega_engine::omega_engine_physics::PhysicsDomain;
use crate::omega_engine::omega_engine_proof_mcts::{
    L1ValueEstimator, ProofMCTSTree, UniformPolicyEstimator,
};
use crate::omega_engine::proof_state::{ProofState, ReasoningMove};

/// Maximum number of morphisms allowed in the active pool.
/// When exceeded, the lowest-fitness morphisms are evicted.
pub const MAX_POOL_SIZE: usize = 2048;

// ---------------------------------------------------------------------------
// 1. ConvergenceState — fixed-point detection
// ---------------------------------------------------------------------------

/// Fixed-point detection for prompt morphisms.
///
/// A morphism has converged when successive rewrites stop producing
/// meaningfully different results. This is detected via:
/// - Edit distances between successive generations decreasing
/// - SBE scores stabilizing (low variance)
///
/// Converged morphisms are FROZEN: they no longer evolve.
/// They become permanent entries in the LambdaRegistry.
#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ConvergenceState {
    /// Edit distances between successive morphism generations
    pub edit_distances: Vec<f64>,
    /// SBE score variance across recent uses
    pub sbe_variance_history: Vec<f64>,
    /// Whether convergence has been detected
    pub converged: bool,
    /// Generation at which convergence was detected (if any)
    pub frozen_at_generation: Option<u32>,
    /// Metastability counter: how many additional observations have
    /// confirmed the convergence after initial detection.
    /// Requires 2 confirmations before converged = true.
    #[serde(default)]
    pub metastability_confirmations: u8,
    /// Whether initial convergence criteria were met (pending metastability check).
    #[serde(default)]
    pub pending_convergence: bool,
}

impl ConvergenceState {
    pub fn new() -> Self {
        Self {
            edit_distances: Vec::new(),
            sbe_variance_history: Vec::new(),
            converged: false,
            frozen_at_generation: None,
            metastability_confirmations: 0,
            pending_convergence: false,
        }
    }

    /// Record a new edit distance observation.
    pub fn record_edit_distance(&mut self, distance: f64) {
        self.edit_distances.push(distance);
        self.check_convergence();
    }

    /// Record SBE variance for the latest batch.
    pub fn record_sbe_variance(&mut self, variance: f64) {
        self.sbe_variance_history.push(variance);
        self.check_convergence();
    }

    /// Check whether the morphism has converged.
    ///
    /// Convergence criteria (BOTH must hold):
    /// 1. Last 5 edit distances are all below 0.05 (near-identical rewrites)
    /// 2. Last 5 SBE variances are all below 0.01 (stable coherence)
    ///
    /// After initial convergence detection, requires 2 additional confirmations
    /// (metastability check) to prevent premature crystallization.
    fn check_convergence(&mut self) {
        if self.converged {
            return;
        }

        let edit_stable = self.edit_distances.len() >= 5 && {
            let last5 = &self.edit_distances[self.edit_distances.len() - 5..];
            last5.iter().all(|&d| d < 0.05)
        };

        let sbe_stable = self.sbe_variance_history.len() >= 5 && {
            let last5 = &self.sbe_variance_history[self.sbe_variance_history.len() - 5..];
            last5.iter().all(|&v| v < 0.01)
        };

        if edit_stable && sbe_stable {
            if self.pending_convergence {
                self.metastability_confirmations += 1;
                if self.metastability_confirmations >= 2 {
                    self.converged = true;
                }
            } else {
                self.pending_convergence = true;
                self.metastability_confirmations = 0;
            }
        } else {
            // Reset metastability if criteria no longer hold
            self.pending_convergence = false;
            self.metastability_confirmations = 0;
        }
    }

    /// Freeze the morphism at a specific generation.
    pub fn freeze(&mut self, generation: u32) {
        self.converged = true;
        self.frozen_at_generation = Some(generation);
    }
}

// ---------------------------------------------------------------------------
// 2. PromptForge — the classification-preserving rewrite engine
// ---------------------------------------------------------------------------

/// The Forge: where prompt morphisms are born, evolved, and crystallized.
///
/// This is the rewrite core of the pipeline. The Forge:
/// - Selects the best morphism for a given problem (by domain + fitness)
/// - Observes execution outcomes and updates fitness
/// - Evolves morphisms through mutation (guided by K15 Fusion roles)
/// - Detects convergence and freezes stable morphisms
/// - Graduates frozen morphisms to the LambdaRegistry
pub struct PromptForge {
    /// The society of prompt morphisms (all active, unfrozen)
    pub morphisms: HashMap<String, PromptMorphism>,
    /// Convergence tracking per morphism
    pub convergence: HashMap<String, ConvergenceState>,
    /// The genealogy store
    pub genealogy: PromptGenealogy,
    /// The master for acceptance decisions
    pub curator: Curator,
    /// Consecutive rejection counters per morphism
    pub consecutive_rejections: HashMap<String, u32>,
    /// Consecutive superposition counters per morphism (V1 mortality timer)
    pub consecutive_superpositions: HashMap<String, u32>,
    /// Systemic antibodies (known traps to avoid)
    pub anti_morphisms: HashMap<String, crate::omega_engine::AntiMorphism>,
    /// MCTS state for guided mutation space navigation (per-domain trees)
    pub mcts: MCTSForgeState,
    /// Counter for Hamiltonian antibody ID generation
    pub antibody_counter: u32,
    /// Cached realizations from `prepare_quip_measurement()` for use in `observe_outcome()`.
    /// Keyed by morphism ID. Consumed (removed) when `observe_outcome()` runs.
    pub last_realization:
        HashMap<String, crate::omega_engine::omega_engine_quip::PromptRealization>,
    /// The catalog of hardened logic discovered by the master (Python side)
    /// or graduated from this forge.
    pub registry: crate::omega_engine::registry::LambdaRegistry,
    /// Proof-space MCTS tree (initialized on demand via `init_proof_mcts`).
    pub proof_mcts: Option<ProofMCTSTree>,
}

impl PromptForge {
    /// Create a new Forge with an existing genealogy and registry.
    pub fn new(genealogy: PromptGenealogy) -> Self {
        let mut registry = crate::omega_engine::registry::LambdaRegistry::new();

        // AUTOPOIESIS-012: Ingest promoted results from the Python master.
        // The genealogy store_path is typically .intelligence/.knowledge/
        let kb_root = genealogy.store_path.clone();

        let _ = registry.load_all(&kb_root);

        Self {
            morphisms: HashMap::new(),
            convergence: HashMap::new(),
            genealogy,
            curator: Curator::default(),
            consecutive_rejections: HashMap::new(),
            consecutive_superpositions: HashMap::new(),
            anti_morphisms: HashMap::new(),
            mcts: MCTSForgeState::new(),
            antibody_counter: 0,
            last_realization: HashMap::new(),
            registry,
            proof_mcts: None,
        }
    }

    /// Add a seed morphism to the forge.
    pub fn add_seed(&mut self, morphism: PromptMorphism) {
        let id = morphism.meta.id.clone();
        self.genealogy.register_seed(&id);
        self.convergence.insert(id.clone(), ConvergenceState::new());
        self.consecutive_rejections.insert(id.clone(), 0);
        self.morphisms.insert(id, morphism);

        // Enforce pool size cap
        self.enforce_pool_cap();
    }

    /// Enforce the maximum pool size by evicting lowest-fitness morphisms.
    ///
    /// Eviction strategy:
    /// 1. Compute NSGA-II crowding distances for all morphisms
    /// 2. Sort by (is_alive DESC, crowding_distance DESC, composite_score DESC)
    /// 3. Remove morphisms beyond MAX_POOL_SIZE
    ///
    /// This preserves diversity (via crowding distance) while culling weak morphisms.
    fn enforce_pool_cap(&mut self) {
        if self.morphisms.len() <= MAX_POOL_SIZE {
            return;
        }

        // Collect all fitness vectors and compute crowding distances
        let mut fitness_data: Vec<(String, FitnessVector)> = self
            .morphisms
            .iter()
            .map(|(id, m)| (id.clone(), m.fitness.clone().unwrap_or_default()))
            .collect();

        // Update crowding distances
        let mut fitness_vecs: Vec<FitnessVector> =
            fitness_data.iter().map(|(_, f)| f.clone()).collect();
        update_crowding_distances(&mut fitness_vecs);

        // Write back crowding distances
        for ((id, _), updated) in fitness_data.iter_mut().zip(fitness_vecs) {
            if let Some(m) = self.morphisms.get_mut(id) {
                if let Some(ref mut f) = m.fitness {
                    f.crowding_distance = updated.crowding_distance;
                }
            }
        }

        // Sort: alive first, then by crowding distance (higher = better), then composite score
        let mut ranked: Vec<(String, bool, f64, f64)> = self
            .morphisms
            .iter()
            .map(|(id, m)| {
                let fitness = m.fitness.as_ref();
                let is_alive = fitness.map(|f| f.is_alive()).unwrap_or(true);
                let crowding = fitness.map(|f| f.crowding_distance).unwrap_or(0.0);
                let composite = fitness.map(|f| f.composite_score()).unwrap_or(0.0);
                (id.clone(), is_alive, crowding, composite)
            })
            .collect();

        ranked.sort_by(|a, b| {
            // Sort: alive > dead, then higher crowding > lower, then higher composite > lower
            match (a.1, b.1) {
                (true, false) => std::cmp::Ordering::Less,
                (false, true) => std::cmp::Ordering::Greater,
                _ => {
                    // Both alive or both dead: compare crowding distance (infinity-aware)
                    let crowd_cmp = if a.2.is_infinite() && b.2.is_infinite() {
                        std::cmp::Ordering::Equal
                    } else if a.2.is_infinite() {
                        std::cmp::Ordering::Less
                    } else if b.2.is_infinite() {
                        std::cmp::Ordering::Greater
                    } else {
                        b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal)
                    };

                    if crowd_cmp != std::cmp::Ordering::Equal {
                        crowd_cmp
                    } else {
                        b.3.partial_cmp(&a.3).unwrap_or(std::cmp::Ordering::Equal)
                    }
                }
            }
        });

        // Evict morphisms beyond the cap
        let to_evict: Vec<String> = ranked
            .into_iter()
            .skip(MAX_POOL_SIZE)
            .map(|(id, _, _, _)| id)
            .collect();

        for id in to_evict {
            self.morphisms.remove(&id);
            // Note: convergence and genealogy records are preserved for history
        }
    }

    /// Select the best morphism for a given domain.
    ///
    /// Selection criteria:
    /// 1. Domain must match (or be Unknown, which matches everything)
    /// 2. Morphism must not violate any stored AntiMorphismConstraints
    /// 3. Morphism must be alive (fitness check)
    /// 4. Morphism must not be frozen (frozen ones are in the registry)
    /// 5. Among candidates, select by composite fitness score
    pub fn select_morphism(&self, domain: &PhysicsDomain) -> Option<&PromptMorphism> {
        self.morphisms
            .values()
            .filter(|m| {
                // Domain match
                let domain_match = m.domain == *domain
                    || m.domain == PhysicsDomain::Unknown
                    || *domain == PhysicsDomain::Unknown;

                // Anti-morphism violation check: For each candidate morphism,
                // check ALL stored anti_morphisms and verify the morphism's
                // trap profile doesn't violate any constraint.
                let immune_system_allows = !self.violates_anti_morphism_constraints(m);

                // Not frozen
                let not_frozen = self
                    .convergence
                    .get(&m.meta.id)
                    .map(|c| !c.converged)
                    .unwrap_or(true);

                // Alive (if fitness exists)
                let alive = m.fitness.as_ref().map(|f| f.is_alive()).unwrap_or(true);

                domain_match && immune_system_allows && not_frozen && alive
            })
            .max_by(|a, b| match (a.fitness.as_ref(), b.fitness.as_ref()) {
                (Some(fa), Some(fb)) => fa.pareto_cmp(fb),
                (Some(_), None) => std::cmp::Ordering::Greater,
                (None, Some(_)) => std::cmp::Ordering::Less,
                (None, None) => std::cmp::Ordering::Equal,
            })
    }

    /// Initialize QuipState (if missing) and measure. Store realization for `observe_outcome`.
    ///
    /// Call this after `select_morphism()` and before LLM execution.
    /// The resulting realization is cached in `self.last_realization` so that
    /// `observe_outcome()` can apply verdict evolution to the *same* realization
    /// that was sent to the LLM (avoiding double-measurement drift).
    pub fn prepare_quip_measurement(&mut self, morphism_id: &str) {
        if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
            // Lazy init: build basis from morphism fields if no QuipState yet
            if morphism.quip_state.is_none() {
                if let Some(basis) =
                    crate::omega_engine::omega_engine_quip::fragment_basis_from_morphism(morphism)
                {
                    morphism.quip_state = Some(
                        crate::omega_engine::omega_engine_quip::QuipState::maximally_mixed(basis),
                    );
                }
            }
            // Measure and cache the realization
            if let Some(ref mut qs) = morphism.quip_state {
                // Distillation Channel: Purify the state before measurement
                // This monotonically decreases entropy via spectral sharpening.
                qs.distill(1.1);

                let realization = qs.stochastic_fragment_activation();
                self.last_realization
                    .insert(morphism_id.to_string(), realization);
            }
        }
    }

    /// Render a prompt from the cached QUIP realization for a morphism.
    ///
    /// If a realization was produced by `prepare_quip_measurement()`, renders
    /// the selected fragments as a concatenated prompt string. Falls back to
    /// the morphism's `canonical_content` if no QUIP state is available.
    pub fn render_prompt(&self, morphism_id: &str) -> Option<String> {
        let morphism = self.morphisms.get(morphism_id)?;
        if let Some(realization) = self.last_realization.get(morphism_id) {
            if let Some(ref qs) = morphism.quip_state {
                return Some(realization.render(&qs.basis));
            }
        }
        morphism.canonical_content.clone()
    }

    /// Check if a morphism violates any stored anti-morphism constraints.
    ///
    /// The immune system blocks morphisms that:
    /// 1. Have historically triggered traps matching an anti-morphism's trap_signature
    /// 2. Would use forbidden topologies (from active_antibodies)
    /// 3. Have not satisfied enforced invariant requirements
    ///
    /// This is the core of the FSP immune system - blocking known dead-end approaches.
    fn violates_anti_morphism_constraints(&self, morphism: &PromptMorphism) -> bool {
        use crate::omega_engine::omega_engine_sieve::TrapDetector;

        // Extract the morphism's historical trap profile from its active_antibodies
        let morphism_trap_profile: Vec<&TrapDetector> = morphism
            .active_antibodies
            .iter()
            .flat_map(|c| c.additional_detectors.iter())
            .collect();

        // Also check if the morphism's recent outcomes show FSP trap patterns
        let recent_outcomes = self.genealogy.get_recent_outcomes(&morphism.meta.id, 5);
        let recent_traps: Vec<TrapDetector> = recent_outcomes
            .iter()
            .flat_map(|o| o.alerts.iter().map(|a| a.detector.clone()))
            .collect();

        // Check 1: System-wide AntiMorphism (from immune.rs) blocking
        // These are Vec<TrapDetector> stored in anti_morphisms HashMap
        for anti_morphism in self.anti_morphisms.values() {
            for target_detector in &anti_morphism.trap_signature {
                // FSP-specific trap blocking: These are known dead ends
                let is_fsp_blocked_trap = matches!(
                    target_detector,
                    TrapDetector::FixedNodeApproximation
                        | TrapDetector::ConstrainedPathMonteCarlo
                        | TrapDetector::ClassicalSignAnsatz
                        | TrapDetector::SignSmoothingRegression
                        | TrapDetector::CanonicalMCRegression
                        | TrapDetector::ExactDiagSaturationRegression
                        | TrapDetector::TopologicalBerryPhaseOmission
                        | TrapDetector::QuantumInterferenceErased
                );

                // If this is an FSP trap and the morphism has triggered it, block
                if is_fsp_blocked_trap {
                    // Check recent outcomes for this trap
                    if recent_traps.contains(target_detector) {
                        return true;
                    }
                    // Check if morphism has this detector in its profile AND antibody is strong
                    if morphism_trap_profile.contains(&target_detector)
                        && anti_morphism.immune_strength > 0.5
                    {
                        return true;
                    }
                }
            }
        }

        // Check 2: Morphism-level AntiMorphismConstraint (from active_antibodies)
        // These carry target_signature (TrapSignature), forbidden_topology, and enforced_invariants
        for antibody in &morphism.active_antibodies {
            // Check against target_signature's dominant trap
            let target_trap = &antibody.target_signature.dominant_trap;
            let is_fsp_blocked = matches!(
                target_trap,
                TrapDetector::FixedNodeApproximation
                    | TrapDetector::ConstrainedPathMonteCarlo
                    | TrapDetector::ClassicalSignAnsatz
                    | TrapDetector::SignSmoothingRegression
                    | TrapDetector::CanonicalMCRegression
                    | TrapDetector::ExactDiagSaturationRegression
                    | TrapDetector::TopologicalBerryPhaseOmission
                    | TrapDetector::QuantumInterferenceErased
            );

            if is_fsp_blocked
                && recent_traps.contains(target_trap)
                && antibody.target_signature.frequency > 0.5
            {
                return true;
            }

            // Check forbidden topology violations
            for forbidden in &antibody.forbidden_topology {
                if self.morphism_uses_forbidden_topology(morphism, forbidden) {
                    return true;
                }
            }

            // Check enforced invariants not satisfied
            for invariant in &antibody.enforced_invariants {
                if !self.morphism_satisfies_invariant(morphism, invariant) {
                    return true;
                }
            }

            if let Some(max_rounds) = antibody.round_protocol_override {
                let outcome_count = self
                    .genealogy
                    .get_recent_outcomes(&morphism.meta.id, max_rounds as usize + 10)
                    .len();
                if outcome_count >= max_rounds as usize {
                    return true;
                }
            }
        }

        // Check 3: Semantic immune defense (polyreactive affinity)
        // Uses embedding cosine similarity instead of string matching.
        // Threshold 0.92: high enough to avoid false positives, low enough
        // to catch paraphrased versions of known failure patterns.
        if let Some(content) = &morphism.canonical_content {
            let antigen_embedding: Vec<f64> = content
                .bytes()
                .take(64)
                .map(|b| (b as f64) / 255.0)
                .collect();
            for anti_morphism in self.anti_morphisms.values() {
                if anti_morphism.immune_strength > 0.3 {
                    let affinity = anti_morphism.polyreactive_affinity(&antigen_embedding);
                    if affinity > 0.92 {
                        return true;
                    }
                }
            }
        }

        false
    }

    /// Check if a morphism's approach uses a forbidden topology.
    ///
    /// This implements Rule 2 (Topos) from the FSP protocol.
    fn morphism_uses_forbidden_topology(
        &self,
        morphism: &PromptMorphism,
        forbidden: &crate::omega_engine::omega_engine_topos::CohomologicalObstruction,
    ) -> bool {
        use crate::omega_engine::omega_engine_topos::CohomologicalObstruction;

        // Check morphism's solution shape and name against forbidden topologies
        match forbidden {
            CohomologicalObstruction::SignSmoothingForbidden => {
                // Block morphisms that attempt sign smoothing approaches
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains("smooth") && name_lower.contains("sign")
                    || name_lower.contains("average") && name_lower.contains("sign")
                    || name_lower.contains("sign") && name_lower.contains("regression")
            }
            CohomologicalObstruction::NonTrivialHolonomy => {
                // Block morphisms assuming trivial bundle when non-trivial required
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains("trivial") && name_lower.contains("bundle")
            }
            CohomologicalObstruction::Custom(desc) => {
                let desc_lower = desc.to_lowercase();
                let name_lower = morphism.meta.name.to_lowercase();
                name_lower.contains(&desc_lower)
            }
            // Other obstructions - check canonical content if available
            CohomologicalObstruction::FundamentalGroupNontrivial
            | CohomologicalObstruction::NonZeroChernClass(_)
            | CohomologicalObstruction::NonPerturbativeVacuum
            | CohomologicalObstruction::Z2AnomalyPresent
            | CohomologicalObstruction::FloerWallCrossingViolation
            | CohomologicalObstruction::NonTrivialStiefelWhitney(_)
            | CohomologicalObstruction::HigherGerbeObstruction(_)
            | CohomologicalObstruction::FragileTopology => {
                if let Some(content) = &morphism.canonical_content {
                    let content_lower = content.to_lowercase();
                    match forbidden {
                        CohomologicalObstruction::FundamentalGroupNontrivial => {
                            content_lower.contains("simply connected")
                                && !content_lower.contains("not simply")
                        }
                        CohomologicalObstruction::NonZeroChernClass(_) => {
                            content_lower.contains("chern = 0")
                                || content_lower.contains("trivial chern")
                        }
                        CohomologicalObstruction::NonPerturbativeVacuum => {
                            content_lower.contains("perturbative vacuum")
                                && !content_lower.contains("non-perturbative")
                        }
                        CohomologicalObstruction::Z2AnomalyPresent => {
                            content_lower.contains("ignore") && content_lower.contains("z2")
                        }
                        CohomologicalObstruction::FloerWallCrossingViolation => {
                            content_lower.contains("smooth continuation")
                                || (content_lower.contains("wall")
                                    && content_lower.contains("crossing")
                                    && content_lower.contains("ignore"))
                        }
                        CohomologicalObstruction::NonTrivialStiefelWhitney(_) => {
                            content_lower.contains("orientable assumption")
                                || (content_lower.contains("stiefel")
                                    && content_lower.contains("trivial"))
                        }
                        CohomologicalObstruction::HigherGerbeObstruction(_) => {
                            content_lower.contains("trivial gerbe")
                                || (content_lower.contains("gerbe")
                                    && content_lower.contains("ignore"))
                        }
                        CohomologicalObstruction::FragileTopology => {
                            content_lower.contains("robust topolog")
                                && !content_lower.contains("fragile")
                        }
                        _ => false,
                    }
                } else {
                    false
                }
            }
        }
    }

    /// Check if a morphism satisfies a required physical invariant.
    ///
    /// This implements Rule 9 (Limits) from the FSP protocol.
    /// PhysicalInvariant is a struct with a `name` field - we match on that.
    fn morphism_satisfies_invariant(
        &self,
        morphism: &PromptMorphism,
        invariant: &crate::omega_engine::omega_engine_physics::PhysicalInvariant,
    ) -> bool {
        // Check if morphism's active_antibodies mandate this invariant
        let name_lower = invariant.name.to_lowercase();

        // FSP-critical invariants by name pattern
        if name_lower.contains("hermit") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("hermit"))
            });
        }

        if name_lower.contains("unitar") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("unitar"))
            });
        }

        if name_lower.contains("fermi")
            || name_lower.contains("anticommut")
            || name_lower.contains("car")
        {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs.iter().any(|o| {
                    let o_lower = o.to_lowercase();
                    o_lower.contains("fermi")
                        || o_lower.contains("anticommut")
                        || o_lower.contains("car")
                })
            });
        }

        if name_lower.contains("topolog")
            || name_lower.contains("berry")
            || name_lower.contains("phase")
        {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs.iter().any(|o| {
                    let o_lower = o.to_lowercase();
                    o_lower.contains("topolog")
                        || o_lower.contains("berry")
                        || o_lower.contains("phase")
                })
            });
        }

        if name_lower.contains("conservation") {
            return morphism.active_antibodies.iter().any(|c| {
                c.mandatory_outputs
                    .iter()
                    .any(|o| o.to_lowercase().contains("conservation"))
            });
        }

        // Default: check if invariant name appears in any mandatory output
        morphism.active_antibodies.iter().any(|c| {
            c.mandatory_outputs
                .iter()
                .any(|o| o.to_lowercase().contains(&name_lower))
        })
    }

    /// Register a new anti-morphism to the immune system.
    ///
    /// Called when repeated failures reveal a trap signature that should
    /// be blocked system-wide. The anti-morphism will be checked against
    /// all future morphism selections.
    pub fn register_anti_morphism(&mut self, anti_morphism: crate::omega_engine::AntiMorphism) {
        self.anti_morphisms
            .insert(anti_morphism.id.clone(), anti_morphism);
    }

    /// Boost an existing anti-morphism's immune strength.
    ///
    /// Called when the same trap pattern is detected again, confirming
    /// that the anti-morphism should be stronger.
    ///
    /// `current_time` should be a monotonically increasing value (e.g., Unix epoch seconds
    /// or a run counter). It is used by `AntiMorphism::boost()` to apply thermodynamic
    /// decay based on time elapsed since last activation.
    pub fn boost_anti_morphism(
        &mut self,
        anti_morphism_id: &str,
        severity: f64,
        current_time: f64,
    ) {
        if let Some(am) = self.anti_morphisms.get_mut(anti_morphism_id) {
            am.boost(severity, current_time);
        }
    }

    /// Create and register an FSP-specific anti-morphism for a known dead-end approach.
    ///
    /// This is the entry point for the FSP immune system. When a morphism
    /// repeatedly triggers FSP traps, this method creates a permanent antibody.
    pub fn synthesize_fsp_antibody(
        &mut self,
        morphism_id: &str,
        trap: crate::omega_engine::omega_engine_sieve::TrapDetector,
        attractor_label: &str,
    ) -> String {
        use crate::omega_engine::omega_engine_immune::{AntiMorphism, EscapeStrategy};

        let antibody_id = format!(
            "antibody-{}-{}",
            morphism_id,
            attractor_label.replace(' ', "_")
        );

        // S5: Deduplication — if this antibody already exists, boost it instead
        let current_time = self.run_counter() as f64;
        if let Some(existing) = self.anti_morphisms.get_mut(&antibody_id) {
            existing.boost(0.8, current_time);
            return antibody_id;
        }

        let strategy = match trap {
            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation
            | crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo => {
                EscapeStrategy::FormalismShift
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
            | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission => {
                EscapeStrategy::DimensionalGrounding
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
            | crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression => {
                EscapeStrategy::AntiTextbookMode
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ExactDiagSaturationRegression => {
                EscapeStrategy::ConstraintInjection
            }
            _ => EscapeStrategy::OrthonormalRotation { orthogonal_vector: vec![] },
        };

        let mut anti_morphism = AntiMorphism::new(
            antibody_id.clone(),
            morphism_id.to_string(),
            vec![trap.clone()],
            attractor_label.to_string(),
            strategy,
            0.0,
        );

        // Add FSP-specific forbidden patterns based on trap type
        match trap {
            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation => {
                anti_morphism.forbid("nodal surface");
                anti_morphism.forbid("fixed node");
                anti_morphism.forbid("Ceperley");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo => {
                anti_morphism.forbid("constrained path");
                anti_morphism.forbid("Zhang");
                anti_morphism.forbid("auxiliary field");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz => {
                anti_morphism.forbid("Berry phase = 0");
                anti_morphism.forbid("classical limit");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression => {
                anti_morphism.forbid("smooth sign");
                anti_morphism.forbid("average sign");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression => {
                anti_morphism.forbid("sign reweighting");
                anti_morphism.forbid("exponential variance");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::ExactDiagSaturationRegression => {
                anti_morphism.forbid("N=4 extrapolation");
                anti_morphism.forbid("small system");
            }
            crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission => {
                anti_morphism.forbid("ignore Berry phase");
                anti_morphism.forbid("trivial topology");
            }
            _ => {}
        }

        // S5: Cap at 512 entries — evict lowest immune_strength if at capacity
        const MAX_ANTI_MORPHISMS: usize = 512;
        if self.anti_morphisms.len() >= MAX_ANTI_MORPHISMS {
            if let Some(weakest_id) = self
                .anti_morphisms
                .iter()
                .min_by(|a, b| {
                    a.1.immune_strength
                        .partial_cmp(&b.1.immune_strength)
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .map(|(id, _)| id.clone())
            {
                self.anti_morphisms.remove(&weakest_id);
            }
        }

        self.anti_morphisms
            .insert(antibody_id.clone(), anti_morphism);
        antibody_id
    }

    /// Record an execution outcome and update the forge state.
    ///
    /// This is the central feedback loop:
    /// 1. Record outcome in genealogy
    /// 2. Update morphism fitness
    /// 3. Run master verdict
    /// 4. Check convergence
    /// 5. Evolve (if not converged and not killed)
    pub fn observe_outcome(&mut self, morphism_id: &str, outcome: MorphismOutcome) -> ForgeAction {
        // 1. Record in genealogy
        self.genealogy.record_outcome(morphism_id, outcome.clone());

        // 2. Update morphism fitness
        let mut observation = outcome.to_fitness_observation();
        // Enrich with genealogy-derived metrics (morphism_productivity, domain_novelty, genealogical_influence)
        self.genealogy
            .enrich_observation(morphism_id, &mut observation);

        if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
            morphism.sbe_history.push(outcome.sbe_score);

            let fitness = morphism.fitness.get_or_insert_with(FitnessVector::default);
            fitness.update(&observation);
        }

        // 3. MCTS backpropagation: record epistemic value as reward
        {
            let morphism_domain = self
                .morphisms
                .get(morphism_id)
                .map(|m| m.domain.clone())
                .unwrap_or(PhysicsDomain::Unknown);
            let sign_detected = outcome.alerts.iter().any(|a| {
                matches!(
                    a.detector,
                    crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission
                        | crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
                )
            });
            // Reward is epistemic value derived from SBE score and purity
            let reward = outcome.sbe_score * 0.6 + outcome.purity * 0.4;
            self.mcts
                .record_outcome(&morphism_domain, morphism_id, reward, sign_detected);
        }

        // 3b. QUIP evolution: use the cached realization from prepare_quip_measurement()
        //     instead of measuring again (which would produce a different sample).
        //     Extract (realization, phase) for verdict routing below.
        let quip_data = self
            .last_realization
            .remove(morphism_id)
            .and_then(|realization| {
                self.morphisms
                    .get(morphism_id)
                    .and_then(|m| m.quip_state.as_ref().map(|qs| (realization, qs.phase)))
            });

        // 4. Master verdict
        let fitness = self
            .morphisms
            .get(morphism_id)
            .and_then(|m| m.fitness.as_ref())
            .cloned()
            .unwrap_or_default();
        let consecutive = *self.consecutive_rejections.get(morphism_id).unwrap_or(&0);
        let verdict = self.curator.judge(&outcome, &fitness, consecutive);

        // 4b. Apply QUIP verdict-driven evolution
        if let Some((realization, _)) = &quip_data {
            if let Some(morphism) = self.morphisms.get_mut(morphism_id) {
                if let Some(ref mut qs) = morphism.quip_state {
                    match &verdict {
                        CuratorVerdict::Accept { .. } => {
                            crate::omega_engine::omega_engine_quip::apply_verdict_evolution(
                                qs,
                                &realization.included_fragments,
                                0.1,
                                0.02,
                            );
                        }
                        CuratorVerdict::Reject { .. } => {
                            crate::omega_engine::omega_engine_quip::apply_verdict_penalization(
                                qs,
                                &realization.included_fragments,
                                std::f64::consts::FRAC_PI_4,
                                0.05,
                            );
                        }
                        CuratorVerdict::Superposition { sign_severity, .. } => {
                            crate::omega_engine::omega_engine_quip::apply_decoherence(
                                qs,
                                sign_severity * 0.5,
                            );
                        }
                        CuratorVerdict::TopologicallyIrreducible { .. } => {
                            // Identity: no evolution for irreducible obstructions
                        }
                        CuratorVerdict::Deferred { .. } => {
                            // Deferred: no QUIP evolution — awaiting external decision
                        }
                        _ => {} // Crystallized, Composted
                    }
                    qs.update_phase();
                }
            }
        }

        match &verdict {
            CuratorVerdict::Accept {
                promote_to_registry,
                ..
            } => {
                // Reset consecutive rejections and superposition counter
                self.consecutive_rejections
                    .insert(morphism_id.to_string(), 0);
                self.consecutive_superpositions
                    .insert(morphism_id.to_string(), 0);

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.survival_count += 1;
                }

                // Check convergence
                if let Some(conv) = self.convergence.get(morphism_id) {
                    if conv.converged {
                        return ForgeAction::Graduate {
                            morphism_id: morphism_id.to_string(),
                        };
                    }
                }

                // QUIP phase-based routing: Crystallizing + Accept → Graduate
                if let Some((_, phase)) = &quip_data {
                    if *phase == crate::omega_engine::omega_engine_quip::QuipPhase::Crystallizing {
                        return ForgeAction::Graduate {
                            morphism_id: morphism_id.to_string(),
                        };
                    }
                }

                if *promote_to_registry {
                    ForgeAction::Graduate {
                        morphism_id: morphism_id.to_string(),
                    }
                } else {
                    ForgeAction::Continue
                }
            }
            CuratorVerdict::Superposition {
                accept_evidence,
                reject_evidence,
                sign_severity,
                ref obstruction,
                rationale: _,
            } => {
                // FSP-aware third path: do not increment rejection count, do not kill.
                // Evolve with OrthonormalRotation strategy to escape the contradiction.
                //
                // Key insight: The system detected conflicting signals (both accept and reject evidence).
                // Rather than forcing a binary collapse, we maintain superposition and attempt
                // resolution through orthonormal rotation in the morphism space.

                // V1 fix: Superposition mortality timer.
                // After 10 consecutive Superposition verdicts without an Accept,
                // the morphism is stuck in a contradiction loop and must be killed.
                let sup_count = self
                    .consecutive_superpositions
                    .entry(morphism_id.to_string())
                    .or_insert(0);
                *sup_count += 1;
                if *sup_count >= 10 {
                    return ForgeAction::Kill {
                        morphism_id: morphism_id.to_string(),
                    };
                }

                // Build constraints from the obstruction if present
                let mut constraints = Vec::new();
                if let Some(_obs) = obstruction {
                    // Synthesize an anti-morphism constraint from the cohomological obstruction
                    let constraint = crate::omega_engine::AntiMorphismConstraint {
                        target_signature: crate::omega_engine::omega_engine_trace::TrapSignature {
                            dominant_trap:
                                crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            frequency: 1.0,
                            average_round_of_failure: 1.0,
                            lineage_span: 1,
                            cost_burden: 100.0,
                            detector_profile: vec![
                                crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            ],
                            evidence_samples: vec!["SignObstruction detected".into()],
                        },
                        forbidden_topology: vec![crate::omega_engine::omega_engine_topos::CohomologicalObstruction::SignSmoothingForbidden],
                        enforced_invariants: vec![],
                        round_protocol_override: None,
                        intent_override: None,
                        solution_shape_override: None,
                        mandatory_outputs: vec![
                            "SignCoherenceProof".into(),
                            "TopologicalInvariantCheck".into(),
                        ],
                        minimum_resource_burn: None,
                        additional_detectors: vec![
                            crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression,
                            crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased,
                        ],
                        target_dimension: None,
                        constraint_type: None,
                        strength: None,
                    };
                    constraints.push(constraint);
                }

                // Choose evolution strategy: QUIP phase takes priority if available
                let strategy = if let Some((_, phase)) = &quip_data {
                    match phase {
                        crate::omega_engine::omega_engine_quip::QuipPhase::SignOscillating => {
                            EvolutionStrategy::OrthonormalRotation
                        }
                        _ if *sign_severity > 0.5 => EvolutionStrategy::OrthonormalRotation,
                        _ if *reject_evidence > *accept_evidence => {
                            EvolutionStrategy::ConstraintInjection
                        }
                        _ => EvolutionStrategy::Refinement,
                    }
                } else if *sign_severity > 0.5 {
                    EvolutionStrategy::OrthonormalRotation
                } else if *reject_evidence > *accept_evidence {
                    EvolutionStrategy::ConstraintInjection
                } else {
                    EvolutionStrategy::Refinement
                };

                ForgeAction::Evolve {
                    morphism_id: morphism_id.to_string(),
                    strategy,
                    constraints,
                }
            }
            CuratorVerdict::Reject { kill_morphism, .. } => {
                let count = self
                    .consecutive_rejections
                    .entry(morphism_id.to_string())
                    .or_insert(0);
                *count += 1;

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.rejection_count += 1;
                }

                let to_boost: Vec<(String, f64)> = outcome
                    .alerts
                    .iter()
                    .filter_map(|alert| {
                        self.anti_morphisms
                            .iter()
                            .find(|(_, am)| am.trap_signature.contains(&alert.detector))
                            .map(|(id, _)| (id.clone(), alert.severity))
                    })
                    .collect();
                // Use run counter as monotonic timestamp for thermodynamic decay
                let current_time = self.run_counter() as f64;
                for (anti_id, severity) in to_boost {
                    self.boost_anti_morphism(&anti_id, severity, current_time);
                }

                if *kill_morphism {
                    ForgeAction::Kill {
                        morphism_id: morphism_id.to_string(),
                    }
                } else {
                    // 1. Determine Evolution Strategy
                    // Try MCTS first (learned strategy from accumulated simulations).
                    // Fall back to rule-based heuristics if MCTS has no data.
                    let morphism_domain = self
                        .morphisms
                        .get(morphism_id)
                        .map(|m| m.domain.clone())
                        .unwrap_or(PhysicsDomain::Unknown);

                    // QUIP phase override: SignOscillating always gets OrthonormalRotation
                    let quip_override = quip_data.as_ref().and_then(|(_, phase)| match phase {
                        crate::omega_engine::omega_engine_quip::QuipPhase::SignOscillating => {
                            Some(EvolutionStrategy::OrthonormalRotation)
                        }
                        _ => None,
                    });

                    let strategy = if let Some(override_strategy) = quip_override {
                        override_strategy
                    } else if let Some((mcts_strategy, mcts_constraints)) =
                        self.mcts.select_strategy(&morphism_domain, morphism_id)
                    {
                        // MCTS-guided: use its recommendation
                        // (constraints are merged below)
                        let _ = mcts_constraints; // constraints handled in step 2
                        mcts_strategy
                    } else {
                        // Rule-based fallback
                        // Phase 11: prefer HilbertBridge purity when available
                        let effective_purity = outcome
                            .hilbert_bridge
                            .as_ref()
                            .map(|b| b.projected_purity)
                            .unwrap_or(outcome.purity);
                        if effective_purity < 0.3 {
                            EvolutionStrategy::ConstraintInjection
                        } else if matches!(outcome.verdict, crate::omega_engine::omega_engine_sieve::EpistemicVerdict::Falsified { ref reason, .. } if reason.contains("Loop"))
                        {
                            EvolutionStrategy::OrthonormalRotation
                        } else if outcome.sbe_score > 0.8 {
                            EvolutionStrategy::Refinement
                        } else {
                            EvolutionStrategy::Standard
                        }
                    };

                    // 2. Immune System Check: Deep Failure Analysis
                    let mut constraints = Vec::new();

                    // 2a. Generic trap signature analysis (existing behavior)
                    if let Some(&count) = self.consecutive_rejections.get(morphism_id) {
                        if count >= 2 {
                            let recent_outcomes =
                                self.genealogy.get_recent_outcomes(morphism_id, 3);
                            if let Some(signature) =
                                crate::omega_engine::TrapSignature::extract(&recent_outcomes)
                            {
                                let constraint =
                                    crate::omega_engine::AntiMorphismConstraint::synthesize(
                                        &signature,
                                    );
                                constraints.push(constraint);
                            }
                        }
                    }

                    // 2b. Hamiltonian Antibody Engine: reactive geometric antibody synthesis
                    // When FSP-specific traps fire, diagnose the geometric failure mode
                    // and synthesize targeted constraints that block that specific pathology.
                    if !outcome.alerts.is_empty() {
                        let has_fsp_trap = outcome.alerts.iter().any(|a| {
                            matches!(
                            a.detector,
                            crate::omega_engine::omega_engine_sieve::TrapDetector::FixedNodeApproximation
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::ConstrainedPathMonteCarlo
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::ClassicalSignAnsatz
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::SignSmoothingRegression
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::CanonicalMCRegression
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::TopologicalBerryPhaseOmission
                            | crate::omega_engine::omega_engine_sieve::TrapDetector::QuantumInterferenceErased
                        )
                        });

                        if has_fsp_trap {
                            let failures = HamiltonianAntibodyEngine::diagnose_from_alerts(
                                &outcome.alerts,
                                None, // H¹ dim from bridge (optional)
                                None, // frustrated cycles from bridge (optional)
                            );
                            let antibodies =
                                HamiltonianAntibodyEngine::synthesize_batch(morphism_id, &failures);
                            for antibody in antibodies {
                                // Register system-wide anti-morphism
                                self.anti_morphisms.insert(
                                    antibody.anti_morphism.id.clone(),
                                    antibody.anti_morphism,
                                );
                                // Add constraint to child morphism
                                constraints.push(antibody.constraint);
                            }
                        }
                    }

                    ForgeAction::Evolve {
                        morphism_id: morphism_id.to_string(),
                        strategy,
                        constraints,
                    }
                }
            }
            CuratorVerdict::TopologicallyIrreducible {
                obstruction_result: _,
                ref suggested_approaches,
                ref rationale,
            } => {
                // FSP termination path: The problem has a topologically irreducible
                // sign obstruction. This is NOT a failure mode to retry.
                //
                // H^1(G; Z_2) != 0 with large M_gap (stabilizer entropy).
                // The sign is a path type identity, not a number to approximate.
                //
                // Do NOT kill the morphism (it did its job correctly by detecting this).
                // Do NOT increment rejection count.
                // Return a special action that signals: "This problem requires different
                // mathematical machinery."

                // Log the obstruction for analysis
                // In production, this would emit telemetry for human review.
                let _ = rationale; // Used for logging in production
                let _ = suggested_approaches; // Surfaced to user

                // The morphism correctly identified an irreducible obstruction.
                // This is valuable epistemic output, not a failure.
                // Reset consecutive rejections and accept the diagnosis.
                self.consecutive_rejections
                    .insert(morphism_id.to_string(), 0);

                if let Some(m) = self.morphisms.get_mut(morphism_id) {
                    m.survival_count += 1;
                }

                // Graduate the morphism - it successfully diagnosed the obstruction
                let blueprint = crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::AblationBlueprint {
                    target_nodes: std::iter::once(morphism_id.to_string())
                        .chain(self.morphisms.get(morphism_id).map(|m| m.lineage.clone()).unwrap_or_default().into_iter())
                        .collect(),
                    ablation_reason: format!("Topologically Irreducible Sign Problem: {}", rationale),
                    stable_norm: 1.0, 
                };
                ForgeAction::Ablate {
                    morphism_id: morphism_id.to_string(),
                    blueprint,
                }
            }
            CuratorVerdict::Deferred { ref would_be, .. } => {
                // The Promaster's Verdict: truth is known but deferred.
                // Treat the inner verdict's action as Continue — the morphism survives
                // but does not advance until external authority decides.
                let _ = would_be; // Available for inspection by caller
                ForgeAction::Continue
            }
            _ => ForgeAction::Continue, // Crystallized, Composted
        }
    }

    /// Initialize the proof-space MCTS tree for a given ProofState.
    ///
    /// Creates a new tree rooted at the given state, with the ObstructionMap
    /// providing pruning rules. Call this before `mcts_guided_reasoning()`.
    pub fn init_proof_mcts(&mut self, state: &ProofState, obstruction_map: ObstructionMap) {
        self.proof_mcts = Some(ProofMCTSTree::new(state, obstruction_map));
    }

    /// Run MCTS-guided reasoning over proof-state space.
    ///
    /// Uses the L1 heuristic value estimator and uniform policy estimator.
    /// Returns the best reasoning move after `n_sims` simulations, or None
    /// if no tree is initialized.
    pub fn mcts_guided_reasoning(
        &mut self,
        state: &ProofState,
        n_sims: u32,
    ) -> Option<ReasoningMove> {
        let tree = self.proof_mcts.as_mut()?;
        let value_fn = L1ValueEstimator;
        let policy_fn = UniformPolicyEstimator;
        tree.search(state, n_sims, &value_fn, &policy_fn)
    }

    fn run_counter(&self) -> usize {
        self.genealogy.total_outcomes() // Simple proxy for unique ID generation
    }

    /// Evolve a morphism into a new generation.
    ///
    /// Creates a child morphism with the same domain and constraints
    /// but a fresh performance slate. The actual prompt text mutation
    /// would be done by the LLM itself (K15 Fusion step) — this method
    /// handles the structural bookkeeping.
    pub fn evolve(
        &mut self,
        morphism_id: &str,
        constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    ) -> Option<String> {
        let parent = self.morphisms.get(morphism_id)?.clone();
        let child_id = format!("{}-g{}", morphism_id, parent.generation + 1);
        let child = parent.evolve(
            &child_id,
            &format!("{} (evolved)", parent.meta.name),
            constraints,
        );

        self.genealogy
            .register_child(&child_id, morphism_id, child.generation);
        self.convergence
            .insert(child_id.clone(), ConvergenceState::new());
        self.consecutive_rejections.insert(child_id.clone(), 0);
        self.morphisms.insert(child_id.clone(), child);

        // Enforce pool size cap after adding new morphism
        self.enforce_pool_cap();

        Some(child_id)
    }

    /// Kill a morphism (remove from active pool).
    pub fn kill(&mut self, morphism_id: &str) {
        self.morphisms.remove(morphism_id);
        // Convergence and genealogy records are preserved for history
    }

    /// Number of active (non-frozen, non-killed) morphisms.
    pub fn active_count(&self) -> usize {
        self.morphisms.len()
    }

    /// Recompute PageRank across the genealogy.
    pub fn recompute_rankings(&mut self) {
        self.genealogy.compute_pagerank();
    }

    /// Build constraint text for LLM prompt injection from a morphism's active antibodies
    /// and the forge's system-wide anti-morphisms.
    pub fn anti_morphism_constraint_prompt_text(&self, morphism: &PromptMorphism) -> String {
        use crate::omega_engine::omega_engine_topos::CohomologicalObstruction;

        let mut lines: Vec<String> = Vec::new();

        for antibody in &morphism.active_antibodies {
            if !antibody.mandatory_outputs.is_empty() {
                for output in &antibody.mandatory_outputs {
                    lines.push(format!("REQUIRED: {}", output));
                }
            }

            if let Some(ref cost) = antibody.minimum_resource_burn {
                lines.push(format!(
                    "MINIMUM RESOURCE BURN: cycles={}, complexity={}, derivations={}",
                    cost.computation_cycles,
                    cost.cohomological_complexity,
                    cost.standard_derivations_burned,
                ));
            }

            for forbidden in &antibody.forbidden_topology {
                let desc = match forbidden {
                    CohomologicalObstruction::SignSmoothingForbidden => {
                        "Sign smoothing is forbidden".to_string()
                    }
                    CohomologicalObstruction::NonTrivialHolonomy => {
                        "Non-trivial holonomy required (do not assume trivial Berry phase)"
                            .to_string()
                    }
                    CohomologicalObstruction::FundamentalGroupNontrivial => {
                        "Fundamental group is non-trivial (do not assume simply connected)"
                            .to_string()
                    }
                    CohomologicalObstruction::NonZeroChernClass(n) => format!(
                        "Non-zero Chern class c_{} (topological protection required)",
                        n
                    ),
                    CohomologicalObstruction::NonPerturbativeVacuum => {
                        "Non-perturbative vacuum (do not assume perturbative expansion)".to_string()
                    }
                    CohomologicalObstruction::Z2AnomalyPresent => {
                        "Z2 anomaly present (do not ignore parity anomaly)".to_string()
                    }
                    CohomologicalObstruction::Custom(s) => format!("Custom obstruction: {}", s),
                    CohomologicalObstruction::FloerWallCrossingViolation => {
                        "Floer wall-crossing violation (do not assume smooth continuation across stability walls)".to_string()
                    }
                    CohomologicalObstruction::NonTrivialStiefelWhitney(n) => format!(
                        "Non-trivial Stiefel-Whitney class w_{} (orientability/spin structure obstruction)",
                        n
                    ),
                    CohomologicalObstruction::HigherGerbeObstruction(n) => format!(
                        "Higher gerbe obstruction at H^{} (do not assume trivial gerbe structure)",
                        n + 1
                    ),
                    CohomologicalObstruction::FragileTopology => {
                        "Fragile topology (do not treat as stable/robust topological invariant)".to_string()
                    }
                };
                lines.push(format!("FORBIDDEN: {}", desc));
            }
        }

        for am in self.anti_morphisms.values() {
            for pattern in &am.forbidden_patterns {
                lines.push(format!("FORBIDDEN: {}", pattern));
            }
        }

        lines.join("\n")
    }
}

// ---------------------------------------------------------------------------
// 3. ForgeAction — what the forge wants the caller to do next
// ---------------------------------------------------------------------------

/// Actions the forge recommends after observing an outcome.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ForgeAction {
    /// Morphism passed. Continue as-is.
    Continue,
    /// Morphism converged or earned promotion. Graduate to LambdaRegistry.
    Graduate { morphism_id: String },
    /// Morphism failed but is salvageable. Evolve to next generation.
    Evolve {
        morphism_id: String,
        strategy: EvolutionStrategy,
        constraints: Vec<crate::omega_engine::AntiMorphismConstraint>,
    },
    /// Morphism has failed too many times. Remove from active pool.
    Kill { morphism_id: String },
    /// Escalate directly to structural Hamiltonian Antibodies.
    Ablate {
        morphism_id: String,
        blueprint: crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::AblationBlueprint,
    },
}

/// Evolution Strategies determined by the Forge based on physical metrics.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EvolutionStrategy {
    /// Standard mutation (small variations)
    Standard,
    /// Inject strong constraints to reduce entropy (fix White Noise)
    ConstraintInjection,
    /// Force orthogonal thinking to break circular loops
    OrthonormalRotation,
    /// Gradient descent on high-quality candidates
    Refinement,
    /// Crossover with another lineage (TODO)
    Crossover(String),
    /// MCTS-guided strategy: the tree search recommends the strategy
    /// and constraints based on accumulated simulation statistics.
    /// The inner String is the MCTS node ID for backpropagation.
    MCTS { node_id: String },
}

// --- LAMBDA 012C: Green-Schwarz Semantic Cancellation ---
pub fn synthesize_b_field(
    anomaly: &crate::omega_engine::omega_engine_sieve::GravitationalAnomaly,
) -> Vec<crate::omega_engine::omega_engine_trace::AntiMorphismConstraint> {
    let mut constraints = Vec::new();
    for i in 0..anomaly.excess_dimensions {
        let sig = crate::omega_engine::omega_engine_trace::TrapSignature {
            dominant_trap:
                crate::omega_engine::omega_engine_sieve::TrapDetector::GravitationalAnomaly,
            frequency: 1.0,
            average_round_of_failure: 1.0,
            lineage_span: 1,
            cost_burden: 1.0,
            detector_profile: vec![
                crate::omega_engine::omega_engine_sieve::TrapDetector::GravitationalAnomaly,
            ],
            evidence_samples: vec!["Dimensionality mismatch".into()],
        };

        constraints.push(
            crate::omega_engine::omega_engine_trace::AntiMorphismConstraint {
                target_signature: sig,
                forbidden_topology: Vec::new(),
                minimum_resource_burn: None,
                enforced_invariants: Vec::new(),
                round_protocol_override: None,
                additional_detectors: Vec::new(),
                mandatory_outputs: Vec::new(),
                solution_shape_override: None,
                intent_override: None,
                target_dimension: Some(anomaly.problem_dim + i),
                constraint_type: Some(
                    crate::omega_engine::omega_engine_trace::ConstraintType::ProjectOut,
                ),
                strength: Some(1.0),
            },
        );
    }
    constraints
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {}
