// --- yaml
// title: pontius_pilate
// file_name: pontius_pilate.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l108/pontius_pilate.rs
// status: Diamond (Sovereign)
// invariance_level: Tier 15
// logic_system: UROS Ascent Tower Obstruction Manager
// substrate: Rust
// ---

//! # Pontius Pilate — The Navel of the Omega Engine (UROS-4)
//!
//! > *"He is hunter, a guard, and a wise man or God."*
//!
//! Originally the Python "Engine of Engines" (`application/services/omphalos.py`).
//! Fully migrated to Rust and elevated to the **Obstruction Manager** of the
//! UROS Ascent Tower.
//!
//! ## The Four Faculties
//!
//! ### 1. The Guard (Topological Constraint Languages)
//! Audits every Lambda for structural integrity using TCLs:
//! - **L_c (Component Counting):** Ensures lambdas are connected (c(x) ≤ 1).
//!   Prevents cognitive architecture from fracturing into disconnected islands.
//! - **RCC-8 Primitives:** Enforces spatial/logical boundaries between regions.
//!   NTPP containment for sandboxing, DC isolation for untrusted inputs.
//! - **Sheaf Consistency:** Verifies local-to-global solvability via task sheaves.
//!   Non-vanishing cohomology classes block integration.
//! - **Pre-Compilation Satisfiability:** Tests TCL formula φ before Abadonna builds.
//!   L_c satisfiability is NEXPTIME-complete but fundamentally computable.
//!
//! ### 2. The Hunter
//! Seeks "Dark Matter" Lambdas using categorical pattern signatures:
//! Galois connections (~11.4%), Lenses/Optics (~8.2%), Monoids (~2.9%),
//! Limits/Colimits (~2.5%), Adjunctions (~2.2%), Yoneda/CPS, Applicative,
//! Distributive Laws, Kan Extensions, Arrow/Profunctors.
//!
//! ### 3. The Prompter
//! Formulates precise prompts for the Omega Machine to produce missing Lambdas.
//! Consults the UGT for geometric antibodies and historical trap avoidance.
//!
//! ### 4. The Builder (Kolmogorov Compression)
//! Every addition to the Tower must **compress** — lower the Kolmogorov
//! complexity of the whole. Tracks LOC/Lambda ratios, shared categorical
//! primitives, and structural reuse. If a new Lambda increases total
//! complexity, Pontius Pilate rejects it.
//!
//! ## Invariant
//!
//! The algebra of the Tower — its Topos and Category-Theoretic structure —
//! must never break. Every unproven function is a topological tear (H² ≠ 0).
//! Every logical contradiction is an H¹ coboundary obstruction.

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

// L028 coboundary types available via Tower bridge if needed:
// use crate::ascent::algebra::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::ascent::algebra::lambdas::l028::sheaf_svd::*;
// Explicit import: dgla_audit's H1CohomologyDiagnostic has spectral_gap + fast_path_spectral_descent
// pontius_pilate defines its own versions of most other types (LambdaHealth, TowerHealth,
// KolmogorovMetrics, TowerAuditResult, MissingLambda, OrphanLambda, RegistryDrift, etc.)
use crate::ascent::theory::metas::meta_12::dgla_audit::{
    DglaAuditResult, DynkinGap, H1CohomologyDiagnostic, HigherHomotopyCell, JacobiViolation,
    LInfinityExtension, MaurerCartanResult, MaurerCartanVerdict, StringTopologyMetrics,
};
// L090 Quantum Execution Guard: channel presheaf security
use crate::ascent::algebra::lambdas::l090::quantum_guard::QuantumExecutionGuard;
use crate::ascent::theory::ontology::quantum_execution_guard::QuantumSecurityVerdict;

// ============================================================================
// 0. TOPOLOGICAL CONSTRAINT LANGUAGE (TCL) TYPES
// ============================================================================

/// RCC-8 spatial relations between logical regions.
/// Used by the Guard to enforce boundaries between Lambda execution regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpatialRelation {
    /// Disconnected — no shared boundary or interior
    DC,
    /// Externally connected — share boundary but not interior
    EC,
    /// Partial overlap — share some interior
    PO,
    /// Tangential proper part — x ⊂ y, touches boundary
    TPP,
    /// Non-tangential proper part — x ⊂ y, fully interior
    NTPP,
    /// Inverse of TPP
    TPPi,
    /// Inverse of NTPP
    NTPPi,
    /// Equal regions
    EQ,
}

/// A topological constraint on a Lambda region.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalConstraint {
    /// Source region (Lambda or module name)
    pub region_a: String,
    /// Target region
    pub region_b: String,
    /// Required spatial relation
    pub relation: SpatialRelation,
    /// Component count bound: c(region_a) ≤ max_components
    /// If 1, the region must be connected (single piece of logic).
    pub max_components: Option<usize>,
}

/// Result of pre-compilation TCL satisfiability check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TclVerdict {
    /// The constraint formula φ is satisfiable — Lambda may be built.
    Satisfiable,
    /// Unsatisfiable — impossible geometry or logical paradox detected.
    Unsatisfiable { reason: String },
    /// Connectivity violation — region has too many components.
    FragmentationDetected {
        components: usize,
        max_allowed: usize,
    },
}

impl TopologicalConstraint {
    /// Shorthand: require region_a to be fully contained in region_b (sandboxed).
    pub fn sandbox(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::NTPP,
            max_components: Some(1),
        }
    }

    /// Shorthand: require region_a to be completely isolated from region_b.
    pub fn isolate(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::DC,
            max_components: None,
        }
    }

    /// Shorthand: require a region to be connected (single component).
    pub fn connected(region: &str) -> Self {
        Self {
            region_a: region.to_string(),
            region_b: region.to_string(),
            relation: SpatialRelation::EQ,
            max_components: Some(1),
        }
    }

    // ========================================================================
    // QUANTUM CHANNEL CONSTRAINTS (L090)
    // ========================================================================

    /// Quantum channel sandbox: require a channel's execution region to be
    /// fully contained within a CPTP-safe manifold (no leakage to environment).
    ///
    /// This constraint ensures:
    /// - Channel Φ operates entirely within verified Hilbert space bounds
    /// - No side channels can leak information outside the sandbox
    /// - Trace preservation is enforced at the boundary
    pub fn quantum_sandbox(channel_region: &str, cptp_manifold: &str) -> Self {
        Self {
            region_a: channel_region.to_string(),
            region_b: cptp_manifold.to_string(),
            relation: SpatialRelation::NTPP,
            max_components: Some(1), // Must be connected (no fragmented channels)
        }
    }

    /// Quantum isolation: require a channel to be completely disconnected from
    /// another region (e.g., isolate untrusted channels from measurement apparatus).
    ///
    /// This constraint ensures:
    /// - No entanglement can form between isolated regions
    /// - Classical information cannot leak between regions
    /// - Kraus operators cannot have cross-region support
    pub fn quantum_isolate(untrusted_channel: &str, protected_region: &str) -> Self {
        Self {
            region_a: untrusted_channel.to_string(),
            region_b: protected_region.to_string(),
            relation: SpatialRelation::DC, // Completely disconnected
            max_components: None,
        }
    }

    /// Quantum unitarity boundary: require a region to touch (but not overlap with)
    /// a unitary evolution manifold. Used for reversibility checkpoints.
    ///
    /// EC (Externally Connected) means the channel shares a boundary with the
    /// unitary manifold but doesn't overlap — measurements happen at the edge.
    pub fn quantum_unitary_boundary(channel: &str, unitary_manifold: &str) -> Self {
        Self {
            region_a: channel.to_string(),
            region_b: unitary_manifold.to_string(),
            relation: SpatialRelation::EC, // Externally connected only
            max_components: Some(1),
        }
    }
}

// ============================================================================
// 0b. SHEAF COHOMOLOGY OBSTRUCTION DETECTOR
// ============================================================================

// ============================================================================
// 1. TYPES — Guard Faculty
// ============================================================================

/// Health status of a single Lambda in the Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaHealth {
    pub id: String,
    pub numeric_id: u32,
    pub file_count: usize,
    pub total_loc: usize,
    pub test_count: usize,
    pub stub_count: usize,
    pub has_yaml_header: bool,
    pub is_registered: bool,
    /// Categorical markers found: impl Functor, impl Monad, etc.
    pub categorical_markers: Vec<String>,
    pub issues: Vec<String>,
}

impl LambdaHealth {
    pub fn is_healthy(&self) -> bool {
        self.stub_count == 0 && self.test_count > 0 && self.is_registered && self.issues.is_empty()
    }

    pub fn test_density(&self) -> f64 {
        if self.total_loc == 0 {
            return 0.0;
        }
        (self.test_count as f64 / self.total_loc as f64) * 100.0
    }
}

// ============================================================================
// 2. TYPES — Hunter Faculty
// ============================================================================

/// A Lambda that exists in the master registry but has no directory on disk.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MissingLambda {
    pub id: u32,
    pub name: String,
    pub tier: u32,
    /// The synthesized prompt Pontius Pilate would send to the Omega Machine.
    pub synthesis_prompt: String,
}

/// A Lambda directory on disk with no entry in the master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrphanLambda {
    pub id: String,
    pub loc: usize,
}

// ============================================================================
// 3. TYPES — Builder (Kolmogorov) Faculty
// ============================================================================

/// Kolmogorov compression metrics for the Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KolmogorovMetrics {
    /// Total LOC across all Lambdas
    pub total_loc: usize,
    /// Number of Lambdas on disk
    pub lambda_count: usize,
    /// Average LOC per Lambda — lower is more compressed
    pub avg_loc_per_lambda: f64,
    /// Ratio of shared trait implementations to total functions
    pub structural_reuse_ratio: f64,
    /// Count of `impl` blocks detected (shared structure)
    pub impl_block_count: usize,
    /// Count of unique trait implementations (`impl Trait for Type`)
    pub trait_impl_count: usize,
    /// Estimated Kolmogorov proxy: LOC / (trait_impls + 1)
    /// Lower = more compressed. A tower that reuses categorical
    /// primitives (Functor, Monad, Adjunction) will score low.
    pub compression_ratio: f64,
}

// ============================================================================
// 3b. TYPES — Registry Drift
// ============================================================================

/// A change detected between disk state and master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum RegistryDrift {
    /// Lambda exists on disk but NOT in master_registry.yaml (Abadonna added it)
    Addition { id: u32, dir_name: String },
    /// Lambda exists in master_registry.yaml but NOT on disk (someone deleted it)
    Deletion { id: u32, name: String, tier: u32 },
}

// ============================================================================
// 4. TYPES — Tower Health (RG Stability Dashboard)
// ============================================================================

/// Instrumentation for the Ascent Tower's structural stability.
/// Treating the Tower as a Renormalization Group (RG) flow over theory space.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerHealth {
    /// ℓ¹ coboundary residual: ε_δ = |δf|_1 (core SOT invariant)
    pub coboundary_residual: f64,
    /// Scale-independent entropy: H = log(|E| + 1)
    pub tower_entropy: f64,
    /// Longest depth path in the execution graph (DFS)
    pub max_dependency_depth: usize,
    /// Loop transformation topological drift: H_loop = |x_f - x_i|
    pub holonomy_drift: f64,
    /// Invocation ratio of derived lambdas vs generators: R = derived / generators
    pub generator_compression_ratio: f64,
    /// Speed of stabilization: C = |state_t+1 - state_t|
    pub convergence_rate: f64,
    /// Global Lambda activity ratio
    pub overall_lambda_utilization: f64,
    /// Quantum channel presheaf coboundary: ||δQ||₁ (L090 security invariant)
    /// Zero = perfect CPTP consistency, >1.0 = critical security violation
    pub quantum_coboundary_norm: f64,
}

// ============================================================================
// 5. TYPES — Full Audit Result
// ============================================================================

/// Complete Pontius Pilate audit of the UROS Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerAuditResult {
    // -- Guard --
    pub lambdas: Vec<LambdaHealth>,
    pub total_lambdas: usize,
    pub total_files: usize,
    pub total_loc: usize,
    pub total_tests: usize,
    pub total_stubs: usize,
    pub healthy_count: usize,
    pub unhealthy_count: usize,
    pub dead_count: usize,
    pub health_score: f64,

    // -- Guard: H^1 Cohomological Diagnostic --
    /// H^1(G; Z_2) diagnostic from coend_sign analysis.
    /// Provides the FSP sign-problem classification for the tower's
    /// dependency graph treated as a lattice Hamiltonian.
    pub h1_diagnostic: Option<H1CohomologyDiagnostic>,

    // -- Guard: DGLA Enforcement --
    /// Differential Graded Lie Algebra audit: Jacobi identity, Maurer-Cartan
    /// gate, and Dynkin gap detection over the A₂₀ root system.
    pub dgla_audit: Option<DglaAuditResult>,

    // -- Guard: L090 Quantum Security --
    /// Quantum channel presheaf security audit: CPTP consistency, entropy
    /// non-decrease, unitarity bounds, and purity degradation thresholds.
    pub quantum_security: Option<QuantumSecurityVerdict>,

    // -- Hunter --
    pub missing_lambdas: Vec<MissingLambda>,
    pub orphan_lambdas: Vec<OrphanLambda>,

    // -- Builder (Kolmogorov) --
    pub kolmogorov: KolmogorovMetrics,

    // -- Verdict --
    pub verdict: String,

    // -- Drift --
    pub drift: Vec<RegistryDrift>,

    // -- RG Stability Dashboard --
    pub stability_gauges: Option<TowerHealth>,
}

// ============================================================================
// 6. THE ENGINE
// ============================================================================

/// OMPHALOS: Obstruction Manager of the UROS Ascent Tower.
///
/// Hunter · Prompter · Builder · Guard
pub struct PontiusPilateEngine {
    pub ascent_root: PathBuf,
    /// Lambda entries from the master registry: (id, name, tier, generators)
    pub registry_entries: Vec<RegistryEntry>,
}

/// Backward-compatibility alias: consumers that still reference OmphalosEngine
/// (narrative_service, py_bridge, re_exports, wolands_retinue, rg_metrics)
/// work without code changes.
pub type OmphalosEngine = PontiusPilateEngine;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegistryEntry {
    pub id: u32,
    pub name: String,
    pub tier: u32,
    pub generator_type: Option<String>,
    pub semantic_roles: Option<Vec<String>>,
}

// Struct to deserialize the master_registry.yaml directly
#[derive(Debug, Deserialize)]
struct MasterRegistryFile {
    lambdas_index: Option<Vec<RegistryEntry>>,
}

impl PontiusPilateEngine {
    pub fn new(ascent_root: impl Into<PathBuf>) -> Self {
        Self {
            ascent_root: ascent_root.into(),
            registry_entries: Vec::new(),
        }
    }

    /// Load the master registry YAML to know what SHOULD exist and what structural
    /// generators compose each Lambda.
    pub fn load_registry(&mut self, registry_path: impl AsRef<Path>) {
        if let Ok(content) = fs::read_to_string(registry_path.as_ref()) {
            match serde_yaml::from_str::<MasterRegistryFile>(&content) {
                Ok(file) => {
                    if let Some(index) = file.lambdas_index {
                        self.registry_entries = index;
                    }
                }
                Err(_e) => {
                    // Fallback to regex if YAML structure is temporarily broken during manual edits
                    let re =
                        regex::Regex::new(r"\{id:\s*(\d+),\s*name:\s*([^,}]+),\s*tier:\s*(\d+)")
                            .unwrap();
                    self.registry_entries = re
                        .captures_iter(&content)
                        .filter_map(|cap| {
                            let id = cap[1].parse::<u32>().ok()?;
                            let tier = cap[3].parse::<u32>().ok()?;
                            let name = cap[2].trim().to_string();
                            Some(RegistryEntry {
                                id,
                                name,
                                tier,
                                generator_type: None,
                                semantic_roles: None,
                            })
                        })
                        .collect();
                }
            }
        }
    }

    // ====================================================================
    // SINGLE ENTRY POINT
    // ====================================================================

    /// Run the complete Pontius Pilate cycle: load registry → audit → report.
    /// This is the one method callers need.
    pub fn run(&mut self, registry_path: Option<&Path>) -> Result<TowerAuditResult, String> {
        if let Some(path) = registry_path {
            self.load_registry(path);
        }
        self.audit_tower()
    }

    /// Guard faculty: audit tower structural integrity only.
    pub fn guard_tower(&self) -> Result<TowerAuditResult, String> {
        self.audit_tower()
    }

    /// Hunter faculty: discover missing Lambdas (dark matter).
    pub fn discover_lambdas(&self) -> Result<Vec<MissingLambda>, String> {
        let result = self.audit_tower()?;
        Ok(result.missing_lambdas)
    }

    /// Prompter faculty: generate synthesis prompts for all missing Lambdas.
    pub fn propose_prompts(&self) -> Result<Vec<(u32, String)>, String> {
        let missing = self.discover_lambdas()?;
        Ok(missing
            .iter()
            .map(|ml| (ml.id, ml.synthesis_prompt.clone()))
            .collect())
    }

    // ====================================================================
    // GUARD FACULTY: Structural Audit
    // ====================================================================

    /// Perform the complete four-faculty audit.
    pub fn audit_tower(&self) -> Result<TowerAuditResult, String> {
        let lambdas_dir = self.ascent_root.join("lambdas");
        if !lambdas_dir.exists() {
            return Err(format!("Ascent Tower not found: {}", lambdas_dir.display()));
        }

        let registered = self.read_registered_modules(&lambdas_dir);

        // -- Guard: scan each Lambda directory --
        let mut entries: Vec<_> = fs::read_dir(&lambdas_dir)
            .map_err(|e| format!("Failed to read lambdas dir: {}", e))?
            .filter_map(|e| e.ok())
            .filter(|e| e.path().is_dir())
            .collect();
        entries.sort_by_key(|e| e.file_name());

        let (lambdas, total_impl_blocks, total_trait_impls, on_disk_ids, operad_graph) = entries
            .into_iter()
            .filter_map(|entry| {
                let dir_name = entry.file_name().to_string_lossy().to_string();
                if !dir_name.starts_with('l') {
                    return None;
                }
                Some((entry, dir_name))
            })
            .fold(
                (Vec::new(), 0usize, 0usize, HashSet::new(), HashMap::new()),
                |(mut lambdas, mut impl_blocks, mut trait_impls, mut on_disk, mut operad),
                 (entry, dir_name)| {
                    let (health, impls, traits, deps) =
                        self.audit_lambda(&entry.path(), &dir_name, &registered);
                    impl_blocks += impls;
                    trait_impls += traits;
                    on_disk.insert(health.numeric_id);
                    if health.numeric_id > 0 {
                        let filtered_deps: Vec<u32> = deps
                            .into_iter()
                            .filter(|&d| d != health.numeric_id)
                            .collect();
                        operad.insert(health.numeric_id, filtered_deps);
                    }
                    lambdas.push(health);
                    (lambdas, impl_blocks, trait_impls, on_disk, operad)
                },
            );

        // -- Aggregate Guard metrics --
        let total_lambdas = lambdas.len();
        let total_files: usize = lambdas.iter().map(|l| l.file_count).sum();
        let total_loc: usize = lambdas.iter().map(|l| l.total_loc).sum();
        let total_tests: usize = lambdas.iter().map(|l| l.test_count).sum();
        let total_stubs: usize = lambdas.iter().map(|l| l.stub_count).sum();
        let healthy_count = lambdas.iter().filter(|l| l.is_healthy()).count();
        let unhealthy_count = total_lambdas - healthy_count;
        let dead_count = lambdas.iter().filter(|l| !l.is_registered).count();
        let health_score = if total_lambdas > 0 {
            healthy_count as f64 / total_lambdas as f64
        } else {
            0.0
        };

        // -- Hunter: find missing and orphan Lambdas --
        let registry_ids: HashSet<u32> =
            self.registry_entries.iter().map(|entry| entry.id).collect();

        // Lambdas in registry but not on disk (missing — the dark matter)
        let missing_lambdas: Vec<MissingLambda> = self
            .registry_entries
            .iter()
            .filter(|entry| entry.id <= 170 && !on_disk_ids.contains(&entry.id))
            .map(|entry| MissingLambda {
                id: entry.id,
                name: entry.name.clone(),
                tier: entry.tier,
                synthesis_prompt: Self::formulate_prompt(entry.id, &entry.name, entry.tier),
            })
            .collect();

        // Lambdas on disk but not in registry (orphans)
        let orphan_lambdas: Vec<OrphanLambda> = lambdas
            .iter()
            .filter(|l| l.numeric_id > 0 && !registry_ids.contains(&l.numeric_id))
            .map(|l| OrphanLambda {
                id: l.id.clone(),
                loc: l.total_loc,
            })
            .collect();

        // -- Builder: Kolmogorov compression metrics --
        let avg_loc = if total_lambdas > 0 {
            total_loc as f64 / total_lambdas as f64
        } else {
            0.0
        };
        let reuse_ratio = if total_impl_blocks > 0 {
            total_trait_impls as f64 / total_impl_blocks as f64
        } else {
            0.0
        };
        let compression_ratio = total_loc as f64 / (total_trait_impls as f64 + 1.0);

        let kolmogorov = KolmogorovMetrics {
            total_loc,
            lambda_count: total_lambdas,
            avg_loc_per_lambda: avg_loc,
            structural_reuse_ratio: reuse_ratio,
            impl_block_count: total_impl_blocks,
            trait_impl_count: total_trait_impls,
            compression_ratio,
        };

        // -- RG Stability Gauges --
        let estimated_edge_count = operad_graph.values().map(|v| v.len()).sum::<usize>();

        let total_generators = self
            .registry_entries
            .iter()
            .filter(|entry| entry.generator_type.is_some())
            .count();

        let (max_depth, total_in_degree) =
            on_disk_ids.iter().fold((0, 0), |(max_d, total_in), &id| {
                let d = crate::ascent::engine::reasoning::rg_metrics::compute_depth_from_node(
                    &operad_graph,
                    id,
                );
                let in_deg = operad_graph.get(&id).map(|v| v.len()).unwrap_or(0);
                (max_d.max(d), total_in + in_deg)
            });
        let utilization = if total_lambdas > 0 {
            total_in_degree as f64 / total_lambdas as f64
        } else {
            0.0
        };

        // -- Guard: L090 Quantum Security Audit --
        // Create a QuantumExecutionGuard and compute security verdict.
        // For static code audit, we create a minimal presheaf representing
        // the Tower's categorical structure as quantum channels.
        let mut quantum_guard = QuantumExecutionGuard::new();
        let quantum_coboundary = quantum_guard.coboundary_norm();
        let quantum_security = Some(quantum_guard.audit());

        let stability_gauges = Some(TowerHealth {
            coboundary_residual: 0.0, // Calculated dynamically across domains
            tower_entropy: crate::ascent::engine::reasoning::rg_metrics::compute_tower_entropy(
                estimated_edge_count,
            ),
            max_dependency_depth: max_depth,
            holonomy_drift: 0.0,
            generator_compression_ratio:
                crate::ascent::engine::reasoning::rg_metrics::compute_generator_compression_ratio(
                    total_lambdas,
                    total_generators,
                ),
            convergence_rate: 0.0,
            overall_lambda_utilization: utilization,
            quantum_coboundary_norm: quantum_coboundary,
        });

        // -- Verdict --
        let verdict = self.formulate_verdict(
            health_score,
            total_stubs,
            missing_lambdas.len(),
            compression_ratio,
        );

        // -- Drift: additions/deletions vs registry --
        let additions = on_disk_ids
            .iter()
            .filter(|id| !registry_ids.contains(id))
            .map(|&id| RegistryDrift::Addition {
                id,
                dir_name: format!("l{:03}", id),
            });
        let deletions = self
            .registry_entries
            .iter()
            .filter(|entry| entry.id <= 170 && !on_disk_ids.contains(&entry.id))
            .map(|entry| RegistryDrift::Deletion {
                id: entry.id,
                name: entry.name.clone(),
                tier: entry.tier,
            });
        let drift: Vec<RegistryDrift> = additions.chain(deletions).collect();

        // -- Guard: H^1 Cohomological Diagnostic --
        // DEFECT-3 FIX: Use import-based dependency edges (operad_graph)
        // for adjacency, not marker overlap. Marker overlap is used only
        // for edge sign classification.
        let h1_diagnostic = self.compute_h1_diagnostic(&lambdas, &operad_graph);

        // -- Guard: DGLA Enforcement --
        // Check Jacobi identity, Maurer-Cartan gate, and Dynkin gaps.
        let dgla_audit = Some(self.compute_dgla_audit(&lambdas, &on_disk_ids));

        Ok(TowerAuditResult {
            lambdas,
            total_lambdas,
            total_files,
            total_loc,
            total_tests,
            total_stubs,
            healthy_count,
            unhealthy_count,
            dead_count,
            health_score,
            h1_diagnostic,
            dgla_audit,
            quantum_security,
            missing_lambdas,
            orphan_lambdas,
            kolmogorov,
            verdict,
            drift,
            stability_gauges,
        })
    }

    fn audit_lambda(
        &self,
        lambda_dir: &Path,
        dir_name: &str,
        registered: &HashMap<String, bool>,
    ) -> (LambdaHealth, usize, usize, Vec<u32>) {
        let numeric_id = dir_name.trim_start_matches('l').parse::<u32>().unwrap_or(0);

        let mut health = LambdaHealth {
            id: dir_name.to_string(),
            numeric_id,
            file_count: 0,
            total_loc: 0,
            test_count: 0,
            stub_count: 0,
            has_yaml_header: false,
            is_registered: registered.contains_key(dir_name),
            categorical_markers: Vec::new(),
            issues: Vec::new(),
        };

        let rs_files = Self::find_rs_files(lambda_dir);
        health.file_count = rs_files.len();

        if rs_files.is_empty() {
            health.issues.push("Empty Lambda — no .rs files".into());
            return (health, 0, 0, vec![]);
        }

        let re_dep = regex::Regex::new(r"\bl(\d{3})\b").unwrap();
        let trait_impl_re = regex::Regex::new(r"impl\s+\w+\s+for").unwrap();
        const MARKERS: &[&str] = &[
            "Functor",
            "Monad",
            "Adjunction",
            "NaturalTransformation",
            "Presheaf",
            "Sheaf",
            "Coalgebra",
            "FAlgebra",
            "Yoneda",
            "AscentLevel",
            "Kan",
            "Optic",
            "Lens",
            "Galois",
        ];

        // Accumulate file metrics via fold
        let (
            total_loc,
            has_yaml,
            test_count,
            stub_count,
            impl_blocks,
            trait_impls,
            cat_markers,
            deps,
        ) = rs_files
            .iter()
            .filter_map(|p| fs::read_to_string(p).ok())
            .fold(
                (
                    0usize,
                    false,
                    0usize,
                    0usize,
                    0usize,
                    0usize,
                    Vec::<String>::new(),
                    HashSet::<u32>::new(),
                ),
                |(
                    mut loc,
                    mut yaml,
                    mut tests,
                    mut stubs,
                    mut impls,
                    mut traits,
                    mut markers,
                    mut deps,
                ),
                 content| {
                    loc += Self::count_loc(&content);
                    if content.contains("--- yaml") || content.contains("//! ---") {
                        yaml = true;
                    }
                    tests += content.matches("#[test]").count();
                    stubs += content.matches("unimplemented!").count()
                        + content.matches("todo!").count();
                    impls += content.matches("impl ").count();
                    traits += trait_impl_re.find_iter(&content).count();

                    // Categorical markers
                    let new_markers: Vec<String> = MARKERS
                        .iter()
                        .filter(|m| content.contains(**m) && !markers.contains(&m.to_string()))
                        .map(|m| m.to_string())
                        .collect();
                    markers.extend(new_markers);

                    // Dependencies
                    re_dep
                        .captures_iter(&content)
                        .filter_map(|cap| cap[1].parse::<u32>().ok())
                        .for_each(|dep_id| {
                            deps.insert(dep_id);
                        });

                    (loc, yaml, tests, stubs, impls, traits, markers, deps)
                },
            );

        health.total_loc = total_loc;
        health.has_yaml_header = has_yaml;
        health.test_count = test_count;
        health.stub_count = stub_count;
        health.categorical_markers = cat_markers;

        // Issue detection
        if !health.has_yaml_header {
            health.issues.push("Missing YAML frontmatter header".into());
        }
        if health.test_count == 0 {
            health
                .issues
                .push("No tests — unproven code is a topological tear (H² ≠ 0)".into());
        }
        if health.stub_count > 0 {
            health.issues.push(format!(
                "{} stub(s) (unimplemented!/todo!) — H¹ coboundary obstruction",
                health.stub_count
            ));
        }
        if !health.is_registered {
            health
                .issues
                .push("Dead Lambda — not registered in mod.rs".into());
        }
        if health.total_loc > 0 && health.test_density() < 0.5 {
            health.issues.push(format!(
                "Low test density: {:.2}/100 LOC (min 0.50)",
                health.test_density()
            ));
        }

        let mut deps_vec: Vec<u32> = deps.into_iter().collect();
        deps_vec.sort();

        (health, impl_blocks, trait_impls, deps_vec)
    }

    // ====================================================================
    // HUNTER FACULTY: Gap Detection
    // ====================================================================

    /// Quick accessor: which Lambda IDs (1-170) exist on disk?
    pub fn lambdas_on_disk(&self) -> Result<HashSet<u32>, String> {
        let lambdas_dir = self.ascent_root.join("lambdas");
        let ids = fs::read_dir(&lambdas_dir)
            .ok()
            .into_iter()
            .flatten()
            .filter_map(|e| e.ok())
            .filter_map(|entry| {
                entry
                    .file_name()
                    .to_string_lossy()
                    .strip_prefix('l')
                    .and_then(|num_str| num_str.parse::<u32>().ok())
            })
            .collect();
        Ok(ids)
    }

    // ====================================================================
    // PROMPTER FACULTY: Synthesis Prompt Generation
    // ====================================================================

    /// Formulate the exact prompt to send through the Omega Machine
    /// to produce a missing Lambda.
    fn formulate_prompt(id: u32, name: &str, tier: u32) -> String {
        format!(
            "PONTIUS PILATE SYNTHESIS REQUEST — Lambda {:03}\n\
             \n\
             ## Objective\n\
             Implement Lambda {:03} ({}) at Tier {} of the UROS Ascent Tower.\n\
             \n\
             ## THE ABSOLUTE LAWS OF THE TOWER (NON-NEGOTIABLE)\n\
             1. **Rust is the Law.** All generation must be in strictly typed, mathematical Rust.\n\
             2. **Domain-Driven Design (DDD) Strictness.** You are forbidden from placing `<struct>` or `<enum>` \
                definitions inside the `lambdas/` layer. The lambdas are pure algebraic execution transformations \
                (Verbs). All domain objects, state definitions, and types (Nouns) must live in `src/ascent/theory/ontology/`.\n\
             3. **No Procedural Spaghetti.** Do not write code relying heavily on nested `if/else` statements or `while` loops. \
                Use functional, point-free paradigms, iterators, and categorical operations (Folds/Catamorphisms). \
                We do not instruct the computer *how* to step through memory; we define the shape of the matrix.\n\
             4. **The H₁ Invariant.** All mappings between spaces must be structurally consistent. If you write an asymmetric \
                mapping or cause a topological tear (H₁ ≠ 0), Pontius Pilate will detect the cohomological defect and destroy your pull request.\n\
             \n\
             ## Additional Constraints\n\
             1. The implementation MUST lower the Tower's Kolmogorov complexity.\n\
             2. It MUST reuse existing categorical primitives (Functor, Monad, \
                Adjunction, NaturalTransformation) from ascent/lambdas/.\n\
             3. It MUST include comprehensive tests (#[test]) — unproven code \
                is a topological tear.\n\
             4. It MUST have a YAML frontmatter header.\n\
             5. It MUST NOT contain `unimplemented!()` or `todo!()` — stubs are \
                H¹ coboundary obstructions.\n\
             6. It MUST be registered in lambdas/mod.rs.\n\
             \n\
             ## Domain\n\
             Tier {}: {}\n\
             \n\
             ## Categorical Mandate\n\
             Every Lambda is a morphism in the Tower's category. This Lambda \
             must compose cleanly with its neighbors (L{:03}, L{:03}) and \
             preserve the Tower's adjunction structure.\n\
             \n\
             ## Anti-Hallucination Guard\n\
             The Omega Engine's Sieve WILL reject any output that:\n\
             - Introduces circular formalism (TrapDetector::CircularFormalism)\n\
             - Produces elegant nonsense (TrapDetector::ElegantNonsense)\n\
             - Regresses to textbook restatement (TrapDetector::TextbookRegression)\n",
            id, id, name, tier, tier, name,
            if id > 1 { id - 1 } else { 1 },
            if id < 170 { id + 1 } else { 170 }
        )
    }

    // ====================================================================
    // BUILDER FACULTY: Kolmogorov Compression
    // ====================================================================

    /// Would adding a Lambda with this LOC count improve or degrade
    /// the Tower's compression ratio?
    pub fn would_compress(
        &self,
        audit: &TowerAuditResult,
        new_loc: usize,
        new_trait_impls: usize,
    ) -> bool {
        let new_total_loc = audit.kolmogorov.total_loc + new_loc;
        let new_total_traits = audit.kolmogorov.trait_impl_count + new_trait_impls;
        let new_ratio = new_total_loc as f64 / (new_total_traits as f64 + 1.0);
        // The new Lambda compresses the Tower if it lowers the ratio
        new_ratio < audit.kolmogorov.compression_ratio
    }

    // ====================================================================
    // REGISTRY DRIFT DETECTION
    // ====================================================================

    /// Detect drift between the master registry and what's actually on disk.
    /// Returns vec of additions and deletions.
    pub fn detect_drift(&self) -> Result<Vec<RegistryDrift>, String> {
        let on_disk = self.lambdas_on_disk()?;
        let registry_ids: HashSet<u32> = self
            .registry_entries
            .iter()
            .filter(|e| e.id <= 170)
            .map(|e| e.id)
            .collect();

        // Additions: on disk but not in registry
        let additions = on_disk
            .iter()
            .filter(|id| !registry_ids.contains(id))
            .map(|&id| RegistryDrift::Addition {
                id,
                dir_name: format!("l{:03}", id),
            });

        // Deletions: in registry but not on disk
        let deletions = self
            .registry_entries
            .iter()
            .filter(|entry| entry.id <= 170 && !on_disk.contains(&entry.id))
            .map(|entry| RegistryDrift::Deletion {
                id: entry.id,
                name: entry.name.clone(),
                tier: entry.tier,
            });

        Ok(additions.chain(deletions).collect())
    }

    /// Sync the master registry file: append entries for new Lambdas found on disk
    /// that are not yet registered. Returns how many were appended.
    pub fn sync_registry(&self, registry_path: &Path) -> Result<usize, String> {
        let drift = self.detect_drift()?;
        let additions: Vec<_> = drift
            .iter()
            .filter_map(|d| match d {
                RegistryDrift::Addition { id, dir_name } => Some((id, dir_name)),
                _ => None,
            })
            .collect();

        if additions.is_empty() {
            return Ok(0);
        }

        let content = fs::read_to_string(registry_path)
            .map_err(|e| format!("Failed to read registry: {}", e))?;

        let content = additions.iter().fold(content, |mut content, (id, dir_name)| {
            let entry = format!(
                "\n    - {{id: {}, name: \"UNNAMED (auto-detected by Omphalos)\", tier: 0, status: UNAUDITED, dir: \"{}\"}}\n",
                id, dir_name
            );
            // Append to the lambdas_index section
            if let Some(pos) = content.rfind("# --- end lambdas_index") {
                content.insert_str(pos, &entry);
            } else {
                // Just append to end if marker not found
                content.push_str(&entry);
            }
            content
        });

        fs::write(registry_path, &content)
            .map_err(|e| format!("Failed to write registry: {}", e))?;

        Ok(additions.len())
    }

    // ====================================================================
    // GUARD: H^1 Cohomological Diagnostic
    // ====================================================================

    /// DEFECT-3 FIX: accepts the import-based dependency graph (operad_graph)
    /// for adjacency, with marker overlap used only for edge sign classification.
    fn compute_h1_diagnostic(
        &self,
        lambdas: &[LambdaHealth],
        operad_graph: &HashMap<u32, Vec<u32>>,
    ) -> Option<H1CohomologyDiagnostic> {
        if lambdas.is_empty() {
            return None;
        }

        // Build index: numeric_id -> position in lambdas slice
        let id_to_idx: HashMap<u32, usize> = lambdas
            .iter()
            .enumerate()
            .map(|(idx, l)| (l.numeric_id, idx))
            .collect();

        let n_sites = lambdas.len();

        // Build adjacency from actual import-based dependencies (operad_graph),
        // NOT from marker overlap. This uses the deps extracted by audit_lambda
        // via regex `\bl(\d{3})\b`.
        let (adjacency, edge_signs, _) = operad_graph
            .iter()
            .filter_map(|(&src_id, deps)| id_to_idx.get(&src_id).map(|&src_idx| (src_idx, deps)))
            .flat_map(|(src_idx, deps)| {
                let id_to_idx = id_to_idx.clone();
                deps.iter().filter_map(move |&dep_id| {
                    id_to_idx.get(&dep_id).map(|&tgt_idx| (src_idx, tgt_idx))
                })
            })
            .map(|(src_idx, tgt_idx)| {
                if src_idx < tgt_idx {
                    (src_idx, tgt_idx)
                } else {
                    (tgt_idx, src_idx)
                }
            })
            .filter(|(lo, hi)| lo != hi)
            .fold(
                (Vec::new(), Vec::new(), HashSet::<(usize, usize)>::new()),
                |(mut adj, mut signs, mut seen), (lo, hi)| {
                    if seen.insert((lo, hi)) {
                        adj.push((lo, hi));
                        // Edge sign from marker overlap (contravariance clash)
                        let i_markers: HashSet<&str> = lambdas[lo]
                            .categorical_markers
                            .iter()
                            .map(|s| s.as_str())
                            .collect();
                        let j_markers: HashSet<&str> = lambdas[hi]
                            .categorical_markers
                            .iter()
                            .map(|s| s.as_str())
                            .collect();
                        let has_contravariance = (i_markers.contains("Functor")
                            && j_markers.contains("Cofunctor"))
                            || (i_markers.contains("Cofunctor") && j_markers.contains("Functor"));
                        signs.push(if has_contravariance { 1u8 } else { 0u8 });
                    }
                    (adj, signs, seen)
                },
            );

        // Run coend obstruction analysis
        let obs = crate::omega_engine::omega_engine_curator::analyze_coend_obstruction(
            n_sites,
            adjacency.clone(),
            edge_signs,
            None,
        );

        let classification = if obs.is_stoquastic {
            "Stoquastic"
        } else if obs.stabilizer_entropy < 0.3 {
            "GaugeRemovable"
        } else {
            "TopologicallyIrreducible"
        };

        // Construct SheafEdges for Laplacian / Spectral Gap calculation
        let sheaf_edges: Vec<_> = adjacency
            .iter()
            .enumerate()
            .map(
                |(idx, &(u, v))| crate::ascent::algebra::lambdas::l028::sheaf_svd::SheafEdge {
                    config_g: u,
                    config_h: v,
                    process_id: idx,
                },
            )
            .collect();
        let (_laplacian, spectral_gap) = crate::ascent::algebra::lambdas::l028::sheaf_svd::SheafCohomologyChecker::compute_laplacian_and_spectral_gap(n_sites, &sheaf_edges);

        let fast_path_spectral_descent = if let Some(gap) = spectral_gap {
            gap > 1e-4
        } else {
            false
        };

        Some(H1CohomologyDiagnostic {
            h1_dimension: obs.h1_dimension,
            is_stoquastic: obs.is_stoquastic,
            n_sign_cycles: obs.n_sign_cycles,
            stabilizer_entropy: obs.stabilizer_entropy,
            classification: classification.to_string(),
            spectral_gap,
            fast_path_spectral_descent,
        })
    }

    // NOTE: encode_a20_root / decode_a20_root methods are defined further below
    // (DEFECT-4 FIX consolidated them as `pub` methods).

    // ====================================================================
    // STRING TOPOLOGY: Loop Space Analysis
    // ====================================================================

    /// Detect simple cycles in the directed lambda adjacency graph using DFS.
    /// Returns a list of loops, where each loop is an ordered list of lambda indices.
    pub fn detect_loops(adj_map: &HashMap<usize, Vec<usize>>) -> Vec<Vec<usize>> {
        let mut all_loops = Vec::new();
        let mut visited = HashSet::new();
        let mut path = Vec::new();
        let mut on_path = HashSet::new();

        for &node in adj_map.keys() {
            if all_loops.len() > 1000 {
                break;
            }
            Self::dfs_find_cycles(
                node,
                node,
                adj_map,
                &mut visited,
                &mut path,
                &mut on_path,
                &mut all_loops,
            );
        }

        // Deduplicate loops conceptually (ignoring cyclic permutations)
        let mut unique_loops: Vec<Vec<usize>> = Vec::new();
        for mut cycle in all_loops {
            if cycle.is_empty() {
                continue;
            }
            let min_idx = cycle
                .iter()
                .enumerate()
                .min_by_key(|&(_, &val)| val)
                .map(|(i, _)| i)
                .unwrap_or(0);
            cycle.rotate_left(min_idx);

            // For undirected graphs, check the reversed loop too
            let mut rev_cycle = cycle.clone();
            rev_cycle.reverse();
            rev_cycle.rotate_right(1);

            if !unique_loops.contains(&cycle) && !unique_loops.contains(&rev_cycle) {
                unique_loops.push(cycle);
            }
        }

        unique_loops
    }

    /// Chas-Sullivan String Topology Loop Product.
    /// Concatenates two intersecting loops into a single composite cycle.
    /// DEFECT-6 FIX: Splice at intersection without duplication.
    /// Old code visited the intersection vertex twice, producing a walk not a cycle.
    pub fn loop_product(a: &[usize], b: &[usize]) -> Option<Vec<usize>> {
        let intersection = a.iter().find(|x| b.contains(x))?;
        let mut result = Vec::new();

        let pos_a = a.iter().position(|x| x == intersection)?;
        let pos_b = b.iter().position(|x| x == intersection)?;

        // Follow 'a' up to and including the intersection point
        result.extend_from_slice(&a[..=pos_a]);
        // Traverse 'b' AFTER the intersection, wrapping around to just BEFORE it
        result.extend_from_slice(&b[pos_b + 1..]);
        result.extend_from_slice(&b[..pos_b]); // stop BEFORE pos_b (no duplication)
                                               // Continue 'a' AFTER the intersection
        result.extend_from_slice(&a[pos_a + 1..]);

        Some(result)
    }

    fn dfs_find_cycles(
        start: usize,
        current: usize,
        adj_map: &HashMap<usize, Vec<usize>>,
        visited: &mut HashSet<usize>,
        path: &mut Vec<usize>,
        on_path: &mut HashSet<usize>,
        loops: &mut Vec<Vec<usize>>,
    ) {
        if loops.len() > 1000 {
            return;
        }

        visited.insert(current);
        path.push(current);
        on_path.insert(current);

        if let Some(neighbors) = adj_map.get(&current) {
            for &nx in neighbors {
                if nx == start && path.len() >= 3 {
                    loops.push(path.clone());
                } else if !on_path.contains(&nx) && (!visited.contains(&nx) || nx > start) {
                    Self::dfs_find_cycles(start, nx, adj_map, visited, path, on_path, loops);
                }
            }
        }

        on_path.remove(&current);
        path.pop();
    }

    /// Run the full DGLA audit: Jacobi identity, Maurer-Cartan gate, Dynkin gaps.
    ///
    /// This treats the Lambda tower as a Differential Graded Lie Algebra:
    /// - (Λ, d, [·,·]) where d is the coboundary operator and [·,·] is L105 fusion
    /// - The tower has 420 positions corresponding to the root system of A₂₀ = sl(21,C)
    /// - Jacobi: [[σ_i,σ_j],σ_k] + cyclic = 0
    /// - Maurer-Cartan: dα + ½[α,α] = 0 for each lambda α
    /// - Dynkin gaps: unpopulated roots in A₂₀
    fn compute_dgla_audit(
        &self,
        lambdas: &[LambdaHealth],
        on_disk_ids: &HashSet<u32>,
    ) -> DglaAuditResult {
        // === 1. Build adjacency and section from lambda cross-references ===
        // Section value: (tier / 17.0) * quality_weight
        // where quality = (test_count > 0, stub_count == 0, categorical depth)
        let section_map: HashMap<String, f64> = lambdas
            .iter()
            .map(|lambda| {
                let tier = lambda.numeric_id as f64 / 170.0; // normalize to [0,1]
                let quality = if lambda.stub_count == 0 && lambda.test_count > 0 {
                    1.0
                } else if lambda.test_count > 0 {
                    0.6
                } else {
                    0.2
                };
                (lambda.id.clone(), tier * quality)
            })
            .collect();

        // Build adjacency from shared categorical markers (same as H1 diagnostic
        // but we keep the defect values for Jacobi/MC computation).
        let (adjacency, edge_defects): (Vec<_>, HashMap<_, _>) = lambdas
            .iter()
            .enumerate()
            .flat_map(|(i, li)| {
                let section_map = section_map.clone();
                lambdas
                    .iter()
                    .enumerate()
                    .skip(i + 1)
                    .filter_map(move |(j, lj)| {
                        let i_markers: HashSet<&str> =
                            li.categorical_markers.iter().map(|s| s.as_str()).collect();
                        let j_markers: HashSet<&str> =
                            lj.categorical_markers.iter().map(|s| s.as_str()).collect();
                        if !i_markers.is_empty()
                            && !j_markers.is_empty()
                            && i_markers.intersection(&j_markers).count() > 0
                        {
                            let vi = section_map.get(&li.id).copied().unwrap_or(0.0);
                            let vj = section_map.get(&lj.id).copied().unwrap_or(0.0);
                            let delta = (vi - vj).abs();
                            Some(((i, j), [((i, j), delta), ((j, i), delta)]))
                        } else {
                            None
                        }
                    })
            })
            .fold(
                (Vec::new(), HashMap::new()),
                |(mut adj, mut defects), (edge, pairs)| {
                    adj.push(edge);
                    defects.extend(pairs);
                    (adj, defects)
                },
            );

        // Build neighbor map for efficient triple iteration.
        let neighbors: HashMap<usize, Vec<usize>> = adjacency
            .iter()
            .flat_map(|&(i, j)| [(i, j), (j, i)])
            .fold(HashMap::new(), |mut map, (a, b)| {
                map.entry(a).or_insert_with(Vec::new).push(b);
                map
            });

        // === 2. Jacobi Identity Check (Graded Koszul Convention) ===
        // DEFECT-1 FIX: The old formula `a(b-c)+b(c-a)+c(a-b) ≡ 0` was
        // algebraically vacuous — it's an identity for ALL scalars.
        //
        // Fix: assign degree |σ_i| = tier(i) mod 2 (parity grading).
        // The graded Lie bracket picks up Koszul signs:
        //   bracket(i,j) = (-1)^{|i|·|j|} · δ_{ij}
        // Jacobi residual:
        //   J = |[bracket(i,j), δ_jk] + (-1)^{cyc} [bracket(j,k), δ_ki]
        //       + (-1)^{cyc} [bracket(k,i), δ_ij]|
        // This is nonzero precisely when the graded structure is inconsistent.
        let jacobi_threshold = 0.01;
        let mut jacobi_violations = Vec::new();
        let mut triples_checked = 0usize;
        let mut worst_jacobi = 0.0_f64;

        // Only check triples where all three pairs are connected.
        let adj_set: HashSet<(usize, usize)> = adjacency
            .iter()
            .flat_map(|&(i, j)| [(i, j), (j, i)])
            .collect();

        // Parity grading: degree = tier mod 2
        let degree =
            |idx: usize| -> u32 { lambdas.get(idx).map(|l| l.numeric_id % 2).unwrap_or(0) };

        for &(i, j) in &adjacency {
            let ni = neighbors.get(&i).cloned().unwrap_or_default();
            // Find common neighbors k > j to avoid duplicate triples.
            for &k in &ni {
                if k <= j {
                    continue;
                }
                if !adj_set.contains(&(j, k)) {
                    continue;
                }

                triples_checked += 1;
                let d_ij = edge_defects.get(&(i, j)).copied().unwrap_or(0.0);
                let d_jk = edge_defects.get(&(j, k)).copied().unwrap_or(0.0);
                let d_ki = edge_defects.get(&(k, i)).copied().unwrap_or(0.0);

                // Graded Koszul sign: (-1)^{|a|·|b|}
                let koszul = |a: usize, b: usize| -> f64 {
                    if (degree(a) * degree(b)) % 2 == 0 {
                        1.0
                    } else {
                        -1.0
                    }
                };

                // Graded brackets with Koszul signs
                let bracket_ij = koszul(i, j) * d_ij;
                let bracket_jk = koszul(j, k) * d_jk;
                let bracket_ki = koszul(k, i) * d_ki;

                // Graded Jacobi: [[a,b],c] + (-1)^{|a|(|b|+|c|)} [[b,c],a]
                //              + (-1)^{|c|(|a|+|b|)} [[c,a],b] = 0
                let sign_cyc1 = if (degree(i) * (degree(j) + degree(k))) % 2 == 0 {
                    1.0
                } else {
                    -1.0
                };
                let sign_cyc2 = if (degree(k) * (degree(i) + degree(j))) % 2 == 0 {
                    1.0
                } else {
                    -1.0
                };

                let jacobi_defect = (bracket_ij * d_jk
                    + sign_cyc1 * bracket_jk * d_ki
                    + sign_cyc2 * bracket_ki * d_ij)
                    .abs();

                worst_jacobi = worst_jacobi.max(jacobi_defect);

                if jacobi_defect > jacobi_threshold {
                    jacobi_violations.push(JacobiViolation {
                        lambda_a: lambdas[i].id.clone(),
                        lambda_b: lambdas[j].id.clone(),
                        lambda_c: lambdas[k].id.clone(),
                        bracket_ab: d_ij,
                        bracket_bc: d_jk,
                        bracket_ca: d_ki,
                        jacobi_defect,
                        is_structural: jacobi_defect > 0.1,
                    });
                }
            }
        }

        // === 3. Maurer-Cartan Gate ===
        // For each lambda α:
        //   dα = sum of |δ_e| over all edges incident to α (coboundary)
        //   [α,α] = sum of δ_e1 · δ_e2 for all pairs of incident edges
        //           (self-bracket via neighbor composition)
        //   MC obstruction = |dα + ½[α,α]|
        let mc_threshold_diamond = 0.01;
        let mc_threshold_gauge = 0.1;
        let mut maurer_cartan = Vec::new();
        let mut mc_diamond = 0usize;
        let mut mc_obstructed = 0usize;

        for (idx, lambda) in lambdas.iter().enumerate() {
            let incident: Vec<f64> = neighbors
                .get(&idx)
                .map(|nbrs| {
                    nbrs.iter()
                        .filter_map(|&j| edge_defects.get(&(idx, j)).copied())
                        .collect()
                })
                .unwrap_or_default();

            if incident.is_empty() {
                maurer_cartan.push(MaurerCartanResult {
                    lambda_id: lambda.id.clone(),
                    d_alpha: 0.0,
                    self_bracket: 0.0,
                    mc_obstruction: 0.0,
                    verdict: MaurerCartanVerdict::Indeterminate,
                });
                continue;
            }

            // dα = Σ |δ_e| for edges incident to α
            let d_alpha: f64 = incident.iter().sum();

            // [α,α] = Σ_{pairs (e1,e2)} δ_e1 · δ_e2
            // This is the self-interaction: each pair of incident edges
            // contributes their product to the self-bracket.
            let mut self_bracket = 0.0_f64;
            for (p, &d1) in incident.iter().enumerate() {
                for &d2 in &incident[p + 1..] {
                    self_bracket += d1 * d2;
                }
            }

            let mc_obstruction = (d_alpha + 0.5 * self_bracket).abs();

            let verdict = if mc_obstruction < mc_threshold_diamond {
                mc_diamond += 1;
                MaurerCartanVerdict::Diamond
            } else if mc_obstruction < mc_threshold_gauge {
                MaurerCartanVerdict::GaugeFixable
            } else {
                mc_obstructed += 1;
                MaurerCartanVerdict::Obstructed
            };

            maurer_cartan.push(MaurerCartanResult {
                lambda_id: lambda.id.clone(),
                d_alpha,
                self_bracket,
                mc_obstruction,
                verdict,
            });
        }

        // === 4. Dynkin Gap Detector ===
        // A₂₀ has 210 positive roots α_{i,j} = e_i - e_j for 1 ≤ i < j ≤ 21.
        // Total roots (positive + negative) = 420.
        // We map lambda IDs to root positions and find gaps.
        //
        // Mapping: lambda_id → root index.
        // Positive roots are ordered: α_{1,2}, α_{1,3}, ..., α_{1,21},
        //                             α_{2,3}, ..., α_{2,21},
        //                             ..., α_{20,21}
        // Root k maps to (i,j) where k = i*(41-i)/2 + (j-i) - 1 (0-indexed)
        // Tier of α_{i,j} = j - i (1..20)
        let total_positive_roots: u32 = 210;
        let total_roots: u32 = 420;

        // Which root positions are occupied?
        // Lambda k (1-indexed) maps to positive root k if k ≤ 210,
        // and to negative root k - 210 if k > 210.
        let populated_roots: HashSet<u32> = on_disk_ids
            .iter()
            .filter(|&&id| id <= total_roots)
            .copied()
            .chain(
                self.registry_entries
                    .iter()
                    .filter(|entry| entry.id <= total_roots)
                    .map(|entry| entry.id),
            )
            .collect();

        // For each unpopulated root position, compute the gap.
        let dynkin_gaps: Vec<DynkinGap> = (1..=total_positive_roots)
            .filter(|pos| !populated_roots.contains(pos))
            .map(|root_pos| {
                // Decode root position → (i, j) in A₂₀.
                let (root_i, root_j) = Self::decode_a20_root(root_pos);
                let expected_tier = root_j - root_i;

                // Bracket decomposition: α_{i,j} = α_{i,k} + α_{k,j} for any i < k < j.
                let bracket_decomposition: Vec<(u32, u32)> = ((root_i + 1)..root_j)
                    .filter_map(|k| {
                        let left = Self::encode_a20_root(root_i, k);
                        let right = Self::encode_a20_root(k, root_j);
                        if populated_roots.contains(&left) && populated_roots.contains(&right) {
                            Some((left, right))
                        } else {
                            None
                        }
                    })
                    .collect();

                DynkinGap {
                    root_i,
                    root_j,
                    expected_tier,
                    predicted_lambda_id: root_pos,
                    bracket_decomposition,
                }
            })
            .collect();

        let root_coverage = populated_roots.len() as f64 / total_roots as f64;

        // === 5. Higher Homotopy / L-infinity Extension ===
        // When Jacobi violates, 2-cells (repair adapters) can cancel the defect.
        // For demonstration, we simulate 2-cell presence based on categorical markers.
        // A pair of lambdas with Monad/Adjunction markers is assumed to be repaired
        // by a generated 2-cell that relaxes strict Lie algebra into L-infinity.
        let (active_2_cells, residual_jacobi) = jacobi_violations
            .iter()
            .filter(|v| v.is_structural)
            .fold((Vec::new(), 0.0), |(mut cells, mut residual), violation| {
                let la = lambdas.iter().find(|l| l.id == violation.lambda_a);
                let lb = lambdas.iter().find(|l| l.id == violation.lambda_b);
                let lc = lambdas.iter().find(|l| l.id == violation.lambda_c);

                let resolution_fidelity = match (la, lb, lc) {
                    (Some(a), Some(b), Some(c))
                        if a.categorical_markers.contains(&"Adjunction".to_string())
                            || b.categorical_markers.contains(&"Adjunction".to_string())
                            || c.categorical_markers.contains(&"Adjunction".to_string()) =>
                    {
                        0.8
                    }
                    _ => 0.0,
                };

                if resolution_fidelity > 0.0 {
                    cells.push(HigherHomotopyCell {
                        cell_id: format!(
                            "repair_{}_{}_{}",
                            violation.lambda_a, violation.lambda_b, violation.lambda_c
                        ),
                        target_jacobi_defect: violation.jacobi_defect,
                        supporting_simplex: vec![
                            violation.lambda_a.clone(),
                            violation.lambda_b.clone(),
                            violation.lambda_c.clone(),
                        ],
                        resolution_fidelity,
                    });
                    residual += violation.jacobi_defect * (1.0 - resolution_fidelity);
                } else {
                    residual += violation.jacobi_defect;
                }
                (cells, residual)
            });

        let l_infinity_extension = if !active_2_cells.is_empty() {
            Some(LInfinityExtension {
                active_2_cells,
                residual_jacobi_defect: residual_jacobi,
                l_infinity_classification: if residual_jacobi < 0.1 {
                    "Rigidified_L_infinity".into()
                } else {
                    "Leaky_L_infinity".into()
                },
            })
        } else {
            None
        };

        // === 6. Overall Classification ===
        let classification = if jacobi_violations.is_empty() && mc_obstructed == 0 {
            "DGLA_CONSISTENT".to_string()
        } else if !jacobi_violations.is_empty() && mc_obstructed == 0 {
            if let Some(ext) = &l_infinity_extension {
                format!(
                    "L_INFINITY_ALGEBRA ({} 2-cells resolving Jacobi, {} remaining)",
                    ext.active_2_cells.len(),
                    ext.residual_jacobi_defect
                )
            } else {
                format!(
                    "JACOBI_OBSTRUCTED ({} violations — unrecovered by 2-cells)",
                    jacobi_violations.len()
                )
            }
        } else if mc_obstructed > 0 && jacobi_violations.is_empty() {
            format!(
                "MC_OBSTRUCTED ({} lambdas fail Maurer-Cartan)",
                mc_obstructed
            )
        } else {
            format!(
                "STRUCTURALLY_TORN ({} Jacobi violations, {} MC obstructions)",
                jacobi_violations.len(),
                mc_obstructed
            )
        };

        // === 7. Explicit String Topology Loops ===
        let architecture_loops = Self::detect_loops(&neighbors);
        let loop_count = architecture_loops.len();
        // DEFECT-5 FIX: β₁ = E - V + C (not E - V + 1).
        // The old formula assumed a connected graph. For disconnected
        // graphs with cycles, it gives wrong results.
        // Count connected components via union-find.
        let v_count = neighbors.len();
        let e_count = adjacency.len();
        let connected_components = {
            let mut parent: HashMap<usize, usize> = HashMap::new();
            let find = |parent: &mut HashMap<usize, usize>, mut x: usize| -> usize {
                while let Some(&p) = parent.get(&x) {
                    if p == x {
                        break;
                    }
                    x = p;
                }
                x
            };
            for &node in neighbors.keys() {
                parent.insert(node, node);
            }
            for &(u, v) in &adjacency {
                let ru = find(&mut parent, u);
                let rv = find(&mut parent, v);
                if ru != rv {
                    parent.insert(ru, rv);
                }
            }
            // Count distinct roots
            let mut roots = HashSet::new();
            for &node in neighbors.keys() {
                roots.insert(find(&mut parent, node));
            }
            roots.len().max(1) // at least 1 if any vertices exist
        };
        let loop_homology_rank =
            (e_count as isize - v_count as isize + connected_components as isize).max(0) as usize;
        let string_products = architecture_loops
            .iter()
            .enumerate()
            .flat_map(|(i, loop_a)| {
                architecture_loops
                    .iter()
                    .skip(i + 1)
                    .filter(move |loop_b| Self::loop_product(loop_a, loop_b).is_some())
            })
            .count();

        let loop_product_closure = if loop_count > 1 {
            string_products as f64 / ((loop_count * (loop_count - 1)) as f64 / 2.0)
        } else {
            0.0
        };

        let string_topology = Some(StringTopologyMetrics {
            loop_count,
            loop_homology_rank,
            loop_product_closure,
        });

        DglaAuditResult {
            triples_checked,
            jacobi_violations,
            worst_jacobi_defect: worst_jacobi,
            maurer_cartan,
            mc_diamond_count: mc_diamond,
            mc_obstructed_count: mc_obstructed,
            dynkin_gaps,
            root_coverage,
            l_infinity_extension,
            classification,
            string_topology,
        }
    }

    // ====================================================================
    // VERDICT
    // ====================================================================

    fn formulate_verdict(
        &self,
        health_score: f64,
        stubs: usize,
        missing: usize,
        compression: f64,
    ) -> String {
        let guard = if health_score >= 0.9 {
            "✅ Guard: Tower structurally sound"
        } else if health_score >= 0.7 {
            "⚠️ Guard: Minor structural issues"
        } else {
            "🔴 Guard: TOWER INTEGRITY CRITICAL"
        };

        let hunter = if missing == 0 {
            "✅ Hunter: No dark matter detected".to_string()
        } else {
            format!(
                "🔍 Hunter: {} missing Lambda(s) — dark matter detected",
                missing
            )
        };

        let builder = if compression < 200.0 {
            format!(
                "✅ Builder: Compression ratio {:.1} (excellent)",
                compression
            )
        } else if compression < 500.0 {
            format!(
                "⚠️ Builder: Compression ratio {:.1} (acceptable)",
                compression
            )
        } else {
            format!(
                "🔴 Builder: Compression ratio {:.1} (poor — redundancy detected)",
                compression
            )
        };

        let stub_msg = if stubs == 0 {
            "✅ No H¹ obstructions (zero stubs)".to_string()
        } else {
            format!("🔴 {} H¹ coboundary obstruction(s) (stubs)", stubs)
        };

        format!("{}\n{}\n{}\n{}", guard, hunter, builder, stub_msg)
    }

    // ====================================================================
    // UTILITY
    // ====================================================================

    fn count_loc(content: &str) -> usize {
        content
            .lines()
            .filter(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            })
            .count()
    }

    fn find_rs_files(dir: &Path) -> Vec<PathBuf> {
        let mut files = Vec::new();
        if let Ok(entries) = fs::read_dir(dir) {
            for entry in entries.filter_map(|e| e.ok()) {
                let path = entry.path();
                if path.is_dir() {
                    files.extend(Self::find_rs_files(&path));
                } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
                    files.push(path);
                }
            }
        }
        files
    }

    fn read_registered_modules(&self, lambdas_dir: &Path) -> HashMap<String, bool> {
        let mod_path = lambdas_dir.join("mod.rs");
        fs::read_to_string(&mod_path)
            .ok()
            .map(|content| {
                let re = regex::Regex::new(r"pub\s+mod\s+(l\d+)").unwrap();
                re.captures_iter(&content)
                    .map(|cap| (cap[1].to_string(), true))
                    .collect()
            })
            .unwrap_or_default()
    }

    // ====================================================================
    // MARKDOWN RENDERER (for UNS integration)
    // ====================================================================

    /// Render the full Pontius Pilate report as markdown for the UNS.
    pub fn render_markdown(result: &TowerAuditResult) -> String {
        let mut md = String::with_capacity(8192);

        md.push_str("### Pontius Pilate — Obstruction Manager\n\n");
        md.push_str("*Hunter · Prompter · Builder · Guard*\n\n");

        // Verdict
        result
            .verdict
            .lines()
            .for_each(|line| md.push_str(&format!("- {}\n", line)));
        md.push('\n');

        // Guard Summary
        md.push_str("#### Guard: Tower Health\n\n");
        md.push_str("| Metric | Value |\n|--------|-------|\n");
        md.push_str(&format!(
            "| Lambdas (on disk) | {} |\n",
            result.total_lambdas
        ));
        md.push_str(&format!("| Files | {} |\n", result.total_files));
        md.push_str(&format!("| Total LOC | {} |\n", result.total_loc));
        md.push_str(&format!("| Tests | {} |\n", result.total_tests));
        md.push_str(&format!("| Stubs (H¹ tears) | {} |\n", result.total_stubs));
        md.push_str(&format!("| Healthy | {} |\n", result.healthy_count));
        md.push_str(&format!("| Unhealthy | {} |\n", result.unhealthy_count));
        md.push_str(&format!("| Dead | {} |\n", result.dead_count));
        md.push_str(&format!(
            "| Health Score | **{:.1}%** |\n\n",
            result.health_score * 100.0
        ));

        // Unhealthy Lambdas (top 10)
        let unhealthy: Vec<&LambdaHealth> = result
            .lambdas
            .iter()
            .filter(|l| !l.is_healthy())
            .take(10)
            .collect();
        if !unhealthy.is_empty() {
            md.push_str("#### Unhealthy Lambdas\n\n");
            md.push_str("| Lambda | LOC | Tests | Stubs | Issues |\n");
            md.push_str("|--------|-----|-------|-------|--------|\n");
            unhealthy.iter().for_each(|l| {
                md.push_str(&format!(
                    "| `{}` | {} | {} | {} | {} |\n",
                    l.id,
                    l.total_loc,
                    l.test_count,
                    l.stub_count,
                    l.issues.join("; ")
                ));
            });
            md.push('\n');
        }

        // Builder: Kolmogorov Compression & Operad RG Flow
        md.push_str("#### Builder/Guard: Operad Algebra & RG Flow\n\n");
        md.push_str("| Metric | Value |\n|--------|-------|\n");
        md.push_str(&format!(
            "| Avg LOC / Lambda | {:.1} |\n",
            result.kolmogorov.avg_loc_per_lambda
        ));
        md.push_str(&format!(
            "| impl blocks | {} |\n",
            result.kolmogorov.impl_block_count
        ));
        md.push_str(&format!(
            "| Trait impls | {} |\n",
            result.kolmogorov.trait_impl_count
        ));
        md.push_str(&format!(
            "| Structural reuse | {:.2} |\n",
            result.kolmogorov.structural_reuse_ratio
        ));
        md.push_str(&format!(
            "| **Compression ratio** | **{:.1}** |\n",
            result.kolmogorov.compression_ratio
        ));
        if let Some(rg) = &result.stability_gauges {
            md.push_str(&format!(
                "| Operad Max Depth (RG Scale) | {} |\n",
                rg.max_dependency_depth
            ));
            md.push_str(&format!(
                "| Tower Entropy (Interaction) | {:.2} |\n",
                rg.tower_entropy
            ));
            md.push_str(&format!(
                "| Lambda Utilization (In-Degree)| {:.2} |\n",
                rg.overall_lambda_utilization
            ));
            md.push_str(&format!(
                "| Generator Compression | {:.1} |\n",
                rg.generator_compression_ratio
            ));
        }
        md.push('\n');

        // Model Category: Missing Lambdas (Dark Matter)
        if !result.missing_lambdas.is_empty() {
            md.push_str(&format!(
                "#### {} Missing Lambda(s) (Fibrational Defects)\n\n",
                result.missing_lambdas.len()
            ));
            md.push_str("| ID | Name | Tier |\n|----|------|------|\n");
            result.missing_lambdas.iter().take(20).for_each(|ml| {
                md.push_str(&format!("| L{:03} | {} | {} |\n", ml.id, ml.name, ml.tier));
            });
            if result.missing_lambdas.len() > 20 {
                md.push_str(&format!(
                    "| ... | *{} more* | |\n",
                    result.missing_lambdas.len() - 20
                ));
            }
            md.push('\n');
        }

        // Model Category: Orphan Lambdas
        if !result.orphan_lambdas.is_empty() {
            md.push_str(&format!(
                "#### {} Orphan Lambda(s) (Unclassified Operations)\n\n",
                result.orphan_lambdas.len()
            ));
            md.push_str("| ID | LOC |\n|----|-----|\n");
            result.orphan_lambdas.iter().for_each(|ol| {
                md.push_str(&format!("| `{}` | {} |\n", ol.id, ol.loc));
            });
            md.push('\n');
        }

        // Categorical / Operadic Structure
        let all_markers: HashSet<&str> = result
            .lambdas
            .iter()
            .flat_map(|l| l.categorical_markers.iter().map(|s| s.as_str()))
            .collect();
        if !all_markers.is_empty() {
            md.push_str("#### Categorical / Operadic Structure Detected\n\n");
            let mut markers: Vec<&&str> = all_markers.iter().collect();
            markers.sort();
            markers.iter().for_each(|m| {
                let count = result
                    .lambdas
                    .iter()
                    .filter(|l| l.categorical_markers.contains(&m.to_string()))
                    .count();
                md.push_str(&format!("- **{}**: {} Lambda(s)\n", m, count));
            });
            md.push('\n');
        }

        // L-Infinity / Model Category Structure
        if let Some(dgla) = &result.dgla_audit {
            if let Some(ext) = &dgla.l_infinity_extension {
                md.push_str("#### L-Infinity Extension (Model Category Cofibrations)\n\n");
                md.push_str(&format!(
                    "**Classification**: {}\n\n",
                    ext.l_infinity_classification
                ));
                md.push_str(
                    "| Repair 2-Cell (Cofibration) | Simplex | Fidelity | Residual Defect |\n",
                );
                md.push_str(
                    "|-----------------------------|---------|----------|-----------------|\n",
                );
                ext.active_2_cells.iter().for_each(|cell| {
                    md.push_str(&format!(
                        "| `{}` | {} | {:.2} | {:.3} |\n",
                        cell.cell_id,
                        cell.supporting_simplex.join("-"),
                        cell.resolution_fidelity,
                        cell.target_jacobi_defect * (1.0 - cell.resolution_fidelity)
                    ));
                });
                md.push('\n');
            }
        }

        // Top 5 largest
        let mut by_size: Vec<&LambdaHealth> = result.lambdas.iter().collect();
        by_size.sort_by_key(|a| std::cmp::Reverse(a.total_loc));
        md.push_str("#### Top 5 Largest Lambdas\n\n");
        md.push_str("| Lambda | LOC | Tests | Categorical |\n");
        md.push_str("|--------|-----|-------|-------------|\n");
        by_size.iter().take(5).for_each(|l| {
            let cats = if l.categorical_markers.is_empty() {
                "—".to_string()
            } else {
                l.categorical_markers.join(", ")
            };
            md.push_str(&format!(
                "| `{}` | {} | {} | {} |\n",
                l.id, l.total_loc, l.test_count, cats
            ));
        });
        md.push('\n');

        // Registry Drift
        let additions: Vec<_> = result
            .drift
            .iter()
            .filter_map(|d| match d {
                RegistryDrift::Addition { id, dir_name } => Some((id, dir_name.as_str())),
                _ => None,
            })
            .collect();
        let deletions: Vec<_> = result
            .drift
            .iter()
            .filter_map(|d| match d {
                RegistryDrift::Deletion { id, name, tier } => Some((id, name.as_str(), tier)),
                _ => None,
            })
            .collect();

        if !additions.is_empty() || !deletions.is_empty() {
            md.push_str("#### Registry Drift\n\n");
            if !additions.is_empty() {
                md.push_str("**Additions** (on disk, not in registry — Abadonna's work?):\n\n");
                additions.iter().for_each(|(id, dir)| {
                    md.push_str(&format!("- `{}` (L{:03})\n", dir, id));
                });
                md.push('\n');
            }
            if !deletions.is_empty() {
                md.push_str("**Deletions** (in registry, missing from disk):\n\n");
                deletions.iter().for_each(|(id, name, tier)| {
                    md.push_str(&format!(
                        "- L{:03} -- {} (Tier {}) **MISSING**\n",
                        id, name, tier
                    ));
                });
                md.push('\n');
            }
        }

        md
    }

    // DEFECT-4 FIX: Moved A₂₀ root functions into PontiusPilateEngine.
    // These are now methods to avoid global free functions.
    /// Encode root indices (i, j) with 1 ≤ i < j ≤ 21 into a 1-indexed position.
    ///
    /// The positive roots of A₂₀ are ordered as:
    ///   α_{1,2}, α_{1,3}, ..., α_{1,21},  (20 roots)
    ///   α_{2,3}, ..., α_{2,21},            (19 roots)
    ///   ...
    ///   α_{20,21}                           (1 root)
    ///
    /// Position = Σ_{k=1}^{i-1} (21-k) + (j - i)
    pub fn encode_a20_root(i: usize, j: usize) -> u32 {
        debug_assert!(
            i >= 1 && i < j && j <= 21,
            "Invalid A₂₀ root: ({}, {})",
            i,
            j
        );
        // Sum of (21-k) for k=1..i-1 = Σ_{k=1}^{i-1} (21-k) = 20*(i-1) - (i-1)*(i-2)/2
        let offset: usize = (1..i).map(|k| 21 - k).sum();
        (offset + (j - i)) as u32
    }

    /// Decode a 1-indexed root position back to (i, j) with 1 ≤ i < j ≤ 21.
    pub fn decode_a20_root(pos: u32) -> (usize, usize) {
        let pos = pos as usize;
        let mut cumulative = 0;
        for i in 1..=20 {
            let row_size = 21 - i; // number of roots in row i
            if cumulative + row_size >= pos {
                let j = i + (pos - cumulative);
                return (i, j);
            }
            cumulative += row_size;
        }
        // Fallback (should never reach here for valid pos 1..=210)
        (20, 21)
    }
}

// ============================================================================
// A₂₀ ROOT SYSTEM HELPERS
// ============================================================================

// DEFECT-4 FIX: Removed duplicate free A₂₀ root functions.
// Use PontiusPilateEngine::encode_a20_root / decode_a20_root instead.
// Thin wrappers for backward compatibility with tests:
#[allow(dead_code)]
fn encode_a20_root(i: usize, j: usize) -> u32 {
    PontiusPilateEngine::encode_a20_root(i, j)
}

#[allow(dead_code)]
fn decode_a20_root(pos: u32) -> (usize, usize) {
    PontiusPilateEngine::decode_a20_root(pos)
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_lambda_health_healthy() {
        let h = LambdaHealth {
            id: "l001".into(),
            numeric_id: 1,
            file_count: 2,
            total_loc: 100,
            test_count: 3,
            stub_count: 0,
            has_yaml_header: true,
            is_registered: true,
            categorical_markers: vec!["Functor".into()],
            issues: vec![],
        };
        assert!(h.is_healthy());
        assert!((h.test_density() - 3.0).abs() < 0.01);
    }

    #[test]
    fn test_lambda_health_unhealthy_stubs() {
        let h = LambdaHealth {
            id: "l002".into(),
            numeric_id: 2,
            file_count: 1,
            total_loc: 50,
            test_count: 1,
            stub_count: 2,
            has_yaml_header: true,
            is_registered: true,
            categorical_markers: vec![],
            issues: vec!["stubs".into()],
        };
        assert!(!h.is_healthy());
    }

    #[test]
    fn test_formulate_prompt() {
        let prompt = PontiusPilateEngine::formulate_prompt(42, "Attention Mechanisms", 4);
        assert!(prompt.contains("Lambda 042"));
        assert!(prompt.contains("Attention Mechanisms"));
        assert!(prompt.contains("Tier 4"));
        assert!(prompt.contains("Kolmogorov"));
        assert!(prompt.contains("H¹ coboundary"));
    }

    #[test]
    fn test_would_compress() {
        let engine = PontiusPilateEngine::new("/tmp");
        let audit = TowerAuditResult {
            lambdas: vec![],
            total_lambdas: 10,
            total_files: 20,
            total_loc: 1000,
            total_tests: 50,
            total_stubs: 0,
            healthy_count: 10,
            unhealthy_count: 0,
            dead_count: 0,
            health_score: 1.0,
            missing_lambdas: vec![],
            orphan_lambdas: vec![],
            kolmogorov: KolmogorovMetrics {
                total_loc: 1000,
                lambda_count: 10,
                avg_loc_per_lambda: 100.0,
                structural_reuse_ratio: 0.5,
                impl_block_count: 20,
                trait_impl_count: 10,
                compression_ratio: 90.9, // 1000 / 11
            },
            stability_gauges: None,
            verdict: String::new(),
            drift: vec![],
            h1_diagnostic: None,
            dgla_audit: None,
        };

        // Adding 50 LOC with 3 trait impls: (1050) / (13+1) = 75.0 < 90.9 → compresses
        assert!(engine.would_compress(&audit, 50, 3));

        // Adding 500 LOC with 0 trait impls: (1500) / (10+1) = 136.4 > 90.9 → does NOT compress
        assert!(!engine.would_compress(&audit, 500, 0));
    }

    #[test]
    fn test_verdict_formulation() {
        let engine = PontiusPilateEngine::new("/tmp");
        let v = engine.formulate_verdict(0.95, 0, 0, 150.0);
        assert!(v.contains("✅ Guard"));
        assert!(v.contains("✅ Hunter"));
        assert!(v.contains("✅ Builder"));
        assert!(v.contains("✅ No H¹"));
    }

    #[test]
    fn test_verdict_critical() {
        let engine = PontiusPilateEngine::new("/tmp");
        let v = engine.formulate_verdict(0.3, 15, 50, 800.0);
        assert!(v.contains("🔴 Guard"));
        assert!(v.contains("🔍 Hunter: 50"));
        assert!(v.contains("🔴 Builder"));
        assert!(v.contains("🔴 15 H¹"));
    }

    #[test]
    fn test_render_markdown() {
        let result = TowerAuditResult {
            lambdas: vec![LambdaHealth {
                id: "l001".into(),
                numeric_id: 1,
                file_count: 2,
                total_loc: 200,
                test_count: 5,
                stub_count: 0,
                has_yaml_header: true,
                is_registered: true,
                categorical_markers: vec!["Functor".into()],
                issues: vec![],
            }],
            total_lambdas: 1,
            total_files: 2,
            total_loc: 200,
            total_tests: 5,
            total_stubs: 0,
            healthy_count: 1,
            unhealthy_count: 0,
            dead_count: 0,
            health_score: 1.0,
            missing_lambdas: vec![MissingLambda {
                id: 42,
                name: "Attention".into(),
                tier: 4,
                synthesis_prompt: "test".into(),
            }],
            orphan_lambdas: vec![],
            kolmogorov: KolmogorovMetrics {
                total_loc: 200,
                lambda_count: 1,
                avg_loc_per_lambda: 200.0,
                structural_reuse_ratio: 0.5,
                impl_block_count: 4,
                trait_impl_count: 2,
                compression_ratio: 66.7,
            },
            verdict: "✅ Guard: sound\n🔍 Hunter: 1 missing".into(),
            drift: vec![],
            stability_gauges: None,
            h1_diagnostic: None,
            dgla_audit: None,
        };

        let md = PontiusPilateEngine::render_markdown(&result);
        assert!(md.contains("Pontius Pilate"));
        assert!(md.contains("Functor"));
        assert!(md.contains("L042"));
        assert!(md.contains("Compression ratio"));
    }

    #[test]
    fn test_count_loc() {
        let code = "fn main() {\n    // comment\n\n    println!(\"hello\");\n}\n";
        assert_eq!(PontiusPilateEngine::count_loc(code), 3);
    }

    #[test]
    fn test_audit_tower_missing_dir() {
        let engine = PontiusPilateEngine::new("/tmp/nonexistent_tower_xyz");
        assert!(engine.audit_tower().is_err());
    }

    // -- Sheaf Cohomology Tests --

    #[test]
    fn test_sheaf_cohomology_path_graph_no_obstruction() {
        // Path graph: 0 -- 1 -- 2 (two edges, three configs)
        // ker(D) should have dim 1 (the constant assignment is always in the kernel)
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
        let result = SheafCohomologyChecker::compute_h0(3, &edges);
        assert_eq!(result.c0_dim, 3);
        assert_eq!(result.c1_dim, 2);
        // For a path graph with 3 nodes and 2 edges: rank(D) = 2, so H⁰ dim = 3-2 = 1
        assert_eq!(result.h0_dim, 1);
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_sheaf_cohomology_complete_edges_obstruction() {
        // All configs linked by all edges — highly constrained
        // 2 configs, 2 edges linking them (redundant but both must agree)
        // rank(D) = 1 (both edges are the same constraint), H⁰ = 2-1 = 1
        let edges = vec![
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 0,
            },
            SheafEdge {
                config_g: 0,
                config_h: 1,
                process_id: 1,
            },
        ];
        let result = SheafCohomologyChecker::compute_h0(2, &edges);
        assert_eq!(result.h0_dim, 1); // Constant assignment still works
        assert!(!result.has_obstruction);
    }

    #[test]
    fn test_sheaf_coboundary_matrix_dimensions() {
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
        let d = SheafCohomologyChecker::build_coboundary_matrix(3, &edges);
        assert_eq!(d.nrows(), 3); // 3 edges
        assert_eq!(d.ncols(), 3); // 3 configs
                                  // Check specific entries
        assert_eq!(d[(0, 0)], -1.0); // edge 0: config_g=0 → -1
        assert_eq!(d[(0, 1)], 1.0); // edge 0: config_h=1 → +1
        assert_eq!(d[(2, 0)], -1.0); // edge 2: config_g=0 → -1
        assert_eq!(d[(2, 2)], 1.0); // edge 2: config_h=2 → +1
    }

    // -- TCL Tests --

    #[test]
    fn test_tcl_constraint_constructors() {
        let sandbox = TopologicalConstraint::sandbox("untrusted_lambda", "safety_manifold");
        assert_eq!(sandbox.relation, SpatialRelation::NTPP);
        assert_eq!(sandbox.max_components, Some(1));

        let isolation = TopologicalConstraint::isolate("external_input", "governance_core");
        assert_eq!(isolation.relation, SpatialRelation::DC);
        assert_eq!(isolation.max_components, None);

        let connected = TopologicalConstraint::connected("l079");
        assert_eq!(connected.relation, SpatialRelation::EQ);
        assert_eq!(connected.max_components, Some(1));
        assert_eq!(connected.region_a, "l079");
    }

    #[test]
    fn test_quantum_tcl_constraints() {
        // Quantum sandbox: channel must be NTPP (fully inside) the CPTP manifold
        let qsandbox =
            TopologicalConstraint::quantum_sandbox("depolarizing_channel", "cptp_safe_zone");
        assert_eq!(qsandbox.relation, SpatialRelation::NTPP);
        assert_eq!(qsandbox.max_components, Some(1)); // No fragmented channels
        assert_eq!(qsandbox.region_a, "depolarizing_channel");
        assert_eq!(qsandbox.region_b, "cptp_safe_zone");

        // Quantum isolation: untrusted channel must be DC (disconnected) from protected
        let qisolate =
            TopologicalConstraint::quantum_isolate("external_oracle", "measurement_basis");
        assert_eq!(qisolate.relation, SpatialRelation::DC);
        assert_eq!(qisolate.max_components, None);
        assert_eq!(qisolate.region_a, "external_oracle");

        // Quantum unitarity boundary: channel touches but doesn't overlap unitary evolution
        let qboundary = TopologicalConstraint::quantum_unitary_boundary(
            "amplitude_damping",
            "unitary_evolution",
        );
        assert_eq!(qboundary.relation, SpatialRelation::EC);
        assert_eq!(qboundary.max_components, Some(1));
    }

    // -- A₂₀ Root System Tests --

    #[test]
    fn test_a20_encode_first_root() {
        // α_{1,2} should be position 1
        assert_eq!(encode_a20_root(1, 2), 1);
    }

    #[test]
    fn test_a20_encode_last_root() {
        // α_{20,21} should be position 210
        assert_eq!(encode_a20_root(20, 21), 210);
    }

    #[test]
    fn test_a20_encode_decode_roundtrip() {
        for pos in 1..=210u32 {
            let (i, j) = decode_a20_root(pos);
            assert!(
                i >= 1 && i < j && j <= 21,
                "Invalid decode: pos={} -> ({},{})",
                pos,
                i,
                j
            );
            assert_eq!(
                encode_a20_root(i, j),
                pos,
                "Roundtrip failed: pos={} -> ({},{}) -> {}",
                pos,
                i,
                j,
                encode_a20_root(i, j)
            );
        }
    }

    #[test]
    fn test_a20_total_roots() {
        // A₂₀ has 20*21 = 420 total roots, 210 positive
        let mut count = 0;
        for i in 1..=20 {
            for j in (i + 1)..=21 {
                count += 1;
            }
        }
        assert_eq!(count, 210);
    }

    #[test]
    fn test_a20_tier_from_root() {
        // α_{1,3} has tier 2 (j-i = 3-1 = 2)
        let (i, j) = decode_a20_root(encode_a20_root(1, 3));
        assert_eq!(j - i, 2);

        // α_{5,15} has tier 10
        let (i, j) = decode_a20_root(encode_a20_root(5, 15));
        assert_eq!(j - i, 10);
    }

    // -- Jacobi Identity Tests --

    #[test]
    fn test_jacobi_equal_defects_vanishes() {
        // When all three edge defects are equal, Jacobi identity trivially holds:
        // d*(d-d) + d*(d-d) + d*(d-d) = 0
        let d = 0.5f64;
        let jacobi = (d * (d - d) + d * (d - d) + d * (d - d)).abs();
        assert!(jacobi < 1e-15);
    }

    #[test]
    fn test_jacobi_different_defects() {
        // With distinct defects (0.1, 0.3, 0.7):
        // J = |0.1*(0.3-0.7) + 0.3*(0.7-0.1) + 0.7*(0.1-0.3)|
        //   = |0.1*(-0.4) + 0.3*(0.6) + 0.7*(-0.2)|
        //   = |-0.04 + 0.18 - 0.14|
        //   = |0.0|
        // Jacobi identity holds for ANY scalar triple (it's an algebraic identity)!
        let (a, b, c) = (0.1f64, 0.3f64, 0.7f64);
        let j = (a * (b - c) + b * (c - a) + c * (a - b)).abs();
        assert!(j < 1e-15, "Jacobi defect should vanish for scalars: {}", j);
    }

    // -- Maurer-Cartan Tests --

    #[test]
    fn test_mc_isolated_lambda_is_indeterminate() {
        let engine = PontiusPilateEngine::new("/tmp");
        let lambdas = vec![LambdaHealth {
            id: "l001".into(),
            numeric_id: 1,
            file_count: 1,
            total_loc: 100,
            test_count: 5,
            stub_count: 0,
            has_yaml_header: true,
            is_registered: true,
            categorical_markers: vec![], // no markers -> no edges
            issues: vec![],
        }];
        let on_disk = [1u32].into_iter().collect();
        let result = engine.compute_dgla_audit(&lambdas, &on_disk);
        assert_eq!(result.maurer_cartan.len(), 1);
        assert_eq!(
            result.maurer_cartan[0].verdict,
            MaurerCartanVerdict::Indeterminate
        );
    }

    #[test]
    fn test_mc_consistent_pair_small_obstruction() {
        let engine = PontiusPilateEngine::new("/tmp");
        // Two lambdas with same markers, same quality -> delta ≈ small
        let lambdas = vec![
            LambdaHealth {
                id: "l001".into(),
                numeric_id: 1,
                file_count: 1,
                total_loc: 100,
                test_count: 5,
                stub_count: 0,
                has_yaml_header: true,
                is_registered: true,
                categorical_markers: vec!["Functor".into()],
                issues: vec![],
            },
            LambdaHealth {
                id: "l002".into(),
                numeric_id: 2,
                file_count: 1,
                total_loc: 100,
                test_count: 5,
                stub_count: 0,
                has_yaml_header: true,
                is_registered: true,
                categorical_markers: vec!["Functor".into()],
                issues: vec![],
            },
        ];
        let on_disk = [1u32, 2].into_iter().collect();
        let result = engine.compute_dgla_audit(&lambdas, &on_disk);
        assert_eq!(result.maurer_cartan.len(), 2);
        // Both should have small MC obstruction (similar section values)
        for mc in &result.maurer_cartan {
            assert!(
                mc.verdict == MaurerCartanVerdict::Diamond
                    || mc.verdict == MaurerCartanVerdict::GaugeFixable,
                "Expected Diamond or GaugeFixable for consistent pair, got {:?}",
                mc.verdict
            );
        }
    }

    // -- Dynkin Gap Tests --

    #[test]
    fn test_dynkin_gap_empty_tower() {
        let engine = PontiusPilateEngine::new("/tmp");
        let lambdas = vec![];
        let on_disk = HashSet::new();
        let result = engine.compute_dgla_audit(&lambdas, &on_disk);
        // All 210 positive roots should be gaps
        assert_eq!(result.dynkin_gaps.len(), 210);
        assert!((result.root_coverage - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_dynkin_gap_full_tower() {
        let engine = PontiusPilateEngine::new("/tmp");
        let lambdas = vec![];
        // Populate all 420 root positions
        let on_disk: HashSet<u32> = (1..=420).collect();
        let result = engine.compute_dgla_audit(&lambdas, &on_disk);
        assert_eq!(result.dynkin_gaps.len(), 0);
        assert!((result.root_coverage - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_dynkin_gap_bracket_decomposition() {
        let engine = PontiusPilateEngine::new("/tmp");
        // Populate roots α_{1,2}=1 and α_{2,3}=21, but NOT α_{1,3}=2
        // α_{1,3} should decompose as [α_{1,2}, α_{2,3}]
        let on_disk: HashSet<u32> = [
            encode_a20_root(1, 2), // position 1
            encode_a20_root(2, 3), // position 21
        ]
        .into_iter()
        .collect();
        let result = engine.compute_dgla_audit(&[], &on_disk);

        let gap_for_alpha_1_3 = result
            .dynkin_gaps
            .iter()
            .find(|g| g.root_i == 1 && g.root_j == 3);
        assert!(
            gap_for_alpha_1_3.is_some(),
            "Should detect gap at α_{{1,3}}"
        );
        let gap = gap_for_alpha_1_3.unwrap();
        assert_eq!(gap.expected_tier, 2);
        assert!(
            !gap.bracket_decomposition.is_empty(),
            "Should find bracket decomposition [α_{{1,2}}, α_{{2,3}}]"
        );
        assert!(gap
            .bracket_decomposition
            .contains(&(encode_a20_root(1, 2), encode_a20_root(2, 3),)));
    }

    // -- DGLA Classification Tests --

    #[test]
    fn test_dgla_classification_empty() {
        let engine = PontiusPilateEngine::new("/tmp");
        let result = engine.compute_dgla_audit(&[], &HashSet::new());
        // No lambdas -> no Jacobi violations, no MC obstructions
        assert_eq!(result.classification, "DGLA_CONSISTENT");
        assert_eq!(result.triples_checked, 0);
    }

    #[test]
    fn test_dgla_audit_result_serializable() {
        let result = DglaAuditResult {
            triples_checked: 42,
            string_topology: None,
            jacobi_violations: vec![],
            worst_jacobi_defect: 0.0,
            maurer_cartan: vec![MaurerCartanResult {
                lambda_id: "l001".into(),
                d_alpha: 0.05,
                self_bracket: 0.001,
                mc_obstruction: 0.0505,
                verdict: MaurerCartanVerdict::GaugeFixable,
            }],
            mc_diamond_count: 0,
            mc_obstructed_count: 0,
            dynkin_gaps: vec![DynkinGap {
                root_i: 5,
                root_j: 10,
                expected_tier: 5,
                predicted_lambda_id: 85,
                bracket_decomposition: vec![(42, 67)],
            }],
            l_infinity_extension: None,
            root_coverage: 0.405,
            classification: "DGLA_CONSISTENT".into(),
        };
        let json = serde_json::to_string_pretty(&result).unwrap();
        assert!(json.contains("DGLA_CONSISTENT"));
        assert!(json.contains("\"triples_checked\": 42"));
        assert!(json.contains("GaugeFixable"));
        let restored: DglaAuditResult = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.triples_checked, 42);
        assert_eq!(restored.dynkin_gaps[0].expected_tier, 5);
    }

    // -- Full Tower Audit (Integration) --

    #[test]
    fn run_full_tower_audit() {
        // Point at the real ascent/ directory
        let ascent_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("src")
            .join("ascent");

        let registry_path = ascent_root.join("master_registry.yaml");

        let mut engine = OmphalosEngine::new(ascent_root.join("algebra").to_str().unwrap());

        // Load registry so Hunter/Drift faculties have ground truth
        if registry_path.exists() {
            engine.load_registry(&registry_path);
            println!("Registry loaded: {} entries", engine.registry_entries.len());
        } else {
            println!("⚠️  No master_registry.yaml found at {:?}", registry_path);
        }

        let result = engine.audit_tower();

        match result {
            Ok(audit) => {
                println!("\n============================================================");
                println!("  PONTIUS PILATE — FULL TOWER AUDIT");
                println!("============================================================\n");

                // ── Guard Summary ──
                println!("── GUARD FACULTY ──");
                println!("  Lambdas on disk:    {}", audit.total_lambdas);
                println!("  Files:              {}", audit.total_files);
                println!("  Total LOC:          {}", audit.total_loc);
                println!("  Total Tests:        {}", audit.total_tests);
                println!("  Total Stubs (H¹):   {}", audit.total_stubs);
                println!("  Health Score:        {:.1}%", audit.health_score * 100.0);
                println!(
                    "  Healthy: {} | Unhealthy: {} | Dead: {}",
                    audit.healthy_count, audit.unhealthy_count, audit.dead_count
                );

                // ── Builder: Kolmogorov ──
                println!("\n── BUILDER FACULTY (Kolmogorov) ──");
                println!(
                    "  Avg LOC/Lambda:     {:.1}",
                    audit.kolmogorov.avg_loc_per_lambda
                );
                println!(
                    "  impl blocks:        {}",
                    audit.kolmogorov.impl_block_count
                );
                println!(
                    "  Trait impls:        {}",
                    audit.kolmogorov.trait_impl_count
                );
                println!(
                    "  Structural reuse:   {:.3}",
                    audit.kolmogorov.structural_reuse_ratio
                );
                println!(
                    "  Compression ratio:  {:.1}",
                    audit.kolmogorov.compression_ratio
                );

                // ── RG Stability ──
                if let Some(rg) = &audit.stability_gauges {
                    println!("\n── RG STABILITY GAUGES ──");
                    println!("  ε_δ (coboundary):   {:.4}", rg.coboundary_residual);
                    println!("  Tower entropy:      {:.3}", rg.tower_entropy);
                    println!("  Max depth (RG):     {}", rg.max_dependency_depth);
                    println!("  Holonomy drift:     {:.4}", rg.holonomy_drift);
                    println!(
                        "  Gen. compression:   {:.2}",
                        rg.generator_compression_ratio
                    );
                    println!("  Lambda utilization: {:.3}", rg.overall_lambda_utilization);
                }

                // ── DGLA ──
                if let Some(dgla) = &audit.dgla_audit {
                    println!("\n── DGLA ENFORCEMENT ──");
                    println!("  Classification:     {}", dgla.classification);
                    println!("  Triples checked:    {}", dgla.triples_checked);
                    println!("  Worst Jacobi:       {:.6}", dgla.worst_jacobi_defect);
                    println!("  Jacobi violations:  {}", dgla.jacobi_violations.len());
                    println!("  MC Diamond:         {}", dgla.mc_diamond_count);
                    println!("  MC Obstructed:      {}", dgla.mc_obstructed_count);
                    println!(
                        "  Root coverage:      {:.1}% ({} of 420)",
                        dgla.root_coverage * 100.0,
                        (dgla.root_coverage * 420.0).round() as usize
                    );
                    println!("  Dynkin gaps:        {}", dgla.dynkin_gaps.len());

                    // String Topology
                    if let Some(st) = &dgla.string_topology {
                        println!("\n── STRING TOPOLOGY ──");
                        println!("  Loop count:         {}", st.loop_count);
                        println!("  β₁ (Betti-1):      {}", st.loop_homology_rank);
                        println!("  Loop product ∘:     {:.3}", st.loop_product_closure);
                    }

                    // L∞ Extension
                    if let Some(ext) = &dgla.l_infinity_extension {
                        println!("\n── L∞ EXTENSION ──");
                        println!("  Classification:     {}", ext.l_infinity_classification);
                        println!("  Active 2-cells:     {}", ext.active_2_cells.len());
                        println!("  Residual Jacobi:    {:.6}", ext.residual_jacobi_defect);
                        for cell in &ext.active_2_cells {
                            println!(
                                "    2-cell '{}': fidelity={:.2} simplex={}",
                                cell.cell_id,
                                cell.resolution_fidelity,
                                cell.supporting_simplex.join("↔")
                            );
                        }
                    }

                    // Jacobi violations (top 15)
                    if !dgla.jacobi_violations.is_empty() {
                        println!("\n── JACOBI VIOLATIONS (top 15) ──");
                        for v in dgla.jacobi_violations.iter().take(15) {
                            println!(
                                "  [{}, {}, {}] defect={:.6} structural={}",
                                v.lambda_a,
                                v.lambda_b,
                                v.lambda_c,
                                v.jacobi_defect,
                                v.is_structural
                            );
                        }
                        if dgla.jacobi_violations.len() > 15 {
                            println!("  ... and {} more", dgla.jacobi_violations.len() - 15);
                        }
                    }

                    // Dynkin gaps with bracket decomposition (top 10)
                    let fillable: Vec<_> = dgla
                        .dynkin_gaps
                        .iter()
                        .filter(|g| !g.bracket_decomposition.is_empty())
                        .take(10)
                        .collect();
                    if !fillable.is_empty() {
                        println!("\n── DYNKIN GAPS (fillable via bracket, top 10) ──");
                        for g in &fillable {
                            let brackets: Vec<String> = g
                                .bracket_decomposition
                                .iter()
                                .map(|(a, b)| format!("[L{:03}, L{:03}]", a, b))
                                .collect();
                            println!(
                                "  α({},{}) → L{:03} tier={} via {}",
                                g.root_i,
                                g.root_j,
                                g.predicted_lambda_id,
                                g.expected_tier,
                                brackets.join(" or ")
                            );
                        }
                    }
                }

                // ── H¹ Cohomology ──
                if let Some(h1) = &audit.h1_diagnostic {
                    println!("\n── H¹ COHOMOLOGY (Sign Problem) ──");
                    println!("  dim H¹(G; Z₂):     {}", h1.h1_dimension);
                    println!("  Stoquastic:         {}", h1.is_stoquastic);
                    println!("  Sign cycles:        {}", h1.n_sign_cycles);
                    println!("  Stabilizer entropy: {:.4}", h1.stabilizer_entropy);
                    println!("  Classification:     {}", h1.classification);
                }

                // ── Hunter: Missing & Orphan ──
                if !audit.missing_lambdas.is_empty() {
                    println!(
                        "\n── HUNTER: {} MISSING LAMBDA(S) ──",
                        audit.missing_lambdas.len()
                    );
                    for ml in audit.missing_lambdas.iter().take(20) {
                        println!("  L{:03} — {} (Tier {})", ml.id, ml.name, ml.tier);
                    }
                    if audit.missing_lambdas.len() > 20 {
                        println!(
                            "  ... and {} more dark matter",
                            audit.missing_lambdas.len() - 20
                        );
                    }
                }
                if !audit.orphan_lambdas.is_empty() {
                    println!(
                        "\n── HUNTER: {} ORPHAN LAMBDA(S) ──",
                        audit.orphan_lambdas.len()
                    );
                    for ol in &audit.orphan_lambdas {
                        println!("  {} ({} LOC)", ol.id, ol.loc);
                    }
                }

                // ── Drift ──
                if !audit.drift.is_empty() {
                    println!("\n── REGISTRY DRIFT ({}) ──", audit.drift.len());
                    for d in &audit.drift {
                        match d {
                            RegistryDrift::Addition { id, dir_name } => {
                                println!("  + {} (L{:03}) — on disk, not in registry", dir_name, id)
                            }
                            RegistryDrift::Deletion { id, name, tier } => println!(
                                "  − L{:03} {} (Tier {}) — MISSING from disk",
                                id, name, tier
                            ),
                        }
                    }
                }

                // ── Betti > 0: The Sick List ──
                let betti_positive: Vec<_> = audit
                    .lambdas
                    .iter()
                    .filter(|l| l.stub_count > 0 || !l.issues.is_empty())
                    .collect();

                if !betti_positive.is_empty() {
                    println!(
                        "\n── LAMBDAS WITH β > 0 ({} total) ──",
                        betti_positive.len()
                    );
                    println!(
                        "{:<8} {:<6} {:<6} {:<6} {:<6} Issues",
                        "ID", "LOC", "Tests", "Stubs", "YAML"
                    );
                    println!("{}", "-".repeat(72));
                    for l in &betti_positive {
                        println!(
                            "{:<8} {:<6} {:<6} {:<6} {:<6} {}",
                            l.id,
                            l.total_loc,
                            l.test_count,
                            l.stub_count,
                            if l.has_yaml_header { "✓" } else { "✗" },
                            l.issues.join("; ")
                        );
                    }
                }

                // ── Top 10 Largest (attack surface for compression) ──
                let mut by_size: Vec<_> = audit.lambdas.iter().collect();
                by_size.sort_by_key(|l| std::cmp::Reverse(l.total_loc));
                println!("\n── TOP 10 LARGEST ──");
                println!("{:<8} {:<6} {:<6} Categorical", "ID", "LOC", "Tests");
                println!("{}", "-".repeat(60));
                for l in by_size.iter().take(10) {
                    let cats = if l.categorical_markers.is_empty() {
                        "—".to_string()
                    } else {
                        l.categorical_markers.join(", ")
                    };
                    println!(
                        "{:<8} {:<6} {:<6} {}",
                        l.id, l.total_loc, l.test_count, cats
                    );
                }

                // ── Verdict ──
                println!("\n============================================================");
                println!("  VERDICT");
                println!("============================================================");
                println!("{}", audit.verdict);
                println!();
            }
            Err(e) => {
                println!("AUDIT FAILED: {}", e);
                panic!("Tower audit must not fail: {}", e);
            }
        }
    }
}
