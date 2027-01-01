// --- yaml
// title: l000_dependency
// file_name: dependency.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/dependency.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Dependency Graph Types
//!
//! Node, edge, and audit types for the agent-skill dependency graph.
//! The dependency graph is a FinitePoset with section values.
//! Obstructions are edges where ‖δ_e(σ)‖₁ > 0.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::ascent::algebra::lambdas::l000_1::heyting::DepStatus;
use crate::ascent::algebra::lambdas::l028::coboundary::{FinitePoset, Section};

// ============================================================================
// Dependency Graph Node Types
// ============================================================================

/// Node kind in the agent-skill dependency graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepNodeKind {
    Agent,
    Skill,
    Family,
    Representation,
}

/// A node in the agent-skill dependency graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DepNode {
    pub id: String,
    pub kind: DepNodeKind,
    pub tier: u8,
    pub status: DepStatus,
}

impl DepNode {
    /// Compute the section value: `(tier / 15) * status_weight`.
    pub fn section_value(&self) -> i64 {
        let normalized_tier = if self.tier > 15 { 15 } else { self.tier as i64 };
        (normalized_tier * 1000 / 15) * self.status.weight_i64()
    }
}

// ============================================================================
// Obstruction Types
// ============================================================================

/// Edge kind classifying the type of obstruction detected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionEdgeKind {
    /// Agent tier != skill tier
    TierMismatch,
    /// Diamond agent references Goo skill
    StatusInconsistency,
    /// Skill has incomplete RepSwitch
    MissingRepresentation,
    /// Skill with no agent reference
    OrphanNode,
    /// Skill violates family constraint
    FamilyViolation,
    /// Disk state != registry state
    RegistryDrift,
}

/// An obstruction = edge where `||delta_e(sigma)||_1 > 0`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillObstruction {
    pub source: String,
    pub target: String,
    pub delta: f64,
    pub edge_kind: ObstructionEdgeKind,
    pub description: String,
    /// Class key for Hardened Lambda deduplication.
    pub obstruction_class: String,
}

/// A resolved obstruction stored as an idempotent endofunctor.
/// Once registered, future audits auto-resolve matching obstructions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HardenedLambda {
    pub obstruction_class: String,
    pub correction_description: String,
    pub affected_paths: Vec<String>,
    pub resolved_at: String,
}

/// Correction proposal (replaces autoskill's proposal format).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorrectionProposal {
    pub obstruction: SkillObstruction,
    pub proposed_fix: String,
    pub target_file: String,
    pub confidence: f64,
    /// True if a Hardened Lambda already exists for this obstruction class.
    pub auto_resolvable: bool,
}

// ============================================================================
// Dependency Graph & Audit Result
// ============================================================================

/// The dependency graph as a FinitePoset with section values.
#[derive(Debug, Clone)]
pub struct DependencyGraph {
    pub poset: FinitePoset,
    pub section: Section,
    pub node_map: HashMap<String, DepNode>,
}

/// Full dependency audit result (companion to TowerAuditResult).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyAuditResult {
    pub total_nodes: usize,
    pub total_edges: usize,
    pub l1_norm: f64,
    pub per_bond_density: f64,
    pub obstructions: Vec<SkillObstruction>,
    pub orphan_skills: Vec<String>,
    pub missing_representations: Vec<String>,
    pub proposals: Vec<CorrectionProposal>,
    pub hardened_count: usize,
    pub trivially_resolved: Vec<String>,
    pub new_obstructions: Vec<String>,
}
