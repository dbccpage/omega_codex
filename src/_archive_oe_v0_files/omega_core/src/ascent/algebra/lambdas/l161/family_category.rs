//! --- yaml
//! title: family_category
//! file_name: family_category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/family_category.rs
//! lambda: L161
//! tower_address: ascent/lambdas/l161/family_category.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 3bd1bb3c1a239f3af00a393e1f69a3aa5e995a99aed068eb337783e61c842448
//! version: 1
//! ---
//!
//! # Family Category — Skill Families as Functors
//!
//! Agent families are functors `F: Constraint -> Capability`.
//! Skills are morphisms `Capability -> Capability`.
//! Meta-skills (autoskill, cartographer, review-skills) are natural
//! transformations `eta: F => G` between family functors.
//!
//! This module defines the categorical types for skill families,
//! composing with (never replacing) `AgentFunctor` from `agent_functor.rs`.

use std::collections::HashMap;

use crate::ascent::lambdas::l161::agent_functor::{Capability, Skill};

// ---------------------------------------------------------------------------
// 1. Constraint — Object in the source category
// ---------------------------------------------------------------------------

/// A shared invariant that all members of a family must satisfy.
/// Object in the Constraint category.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Constraint {
    /// Unique identifier (e.g. "EVIDENCE_FIRST", "NO_FORCE_PUSH")
    pub id: String,
    /// Human-readable description
    pub description: String,
    /// Severity level for violations
    pub severity: Severity,
}

impl Constraint {
    pub fn new(id: &str, description: &str, severity: Severity) -> Self {
        Self {
            id: id.to_string(),
            description: description.to_string(),
            severity,
        }
    }
}

/// Severity classification for constraint violations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Severity {
    Critical,
    High,
    Medium,
    Low,
}

impl Severity {
    pub fn from_str(s: &str) -> Self {
        match s.to_uppercase().as_str() {
            "CRITICAL" => Severity::Critical,
            "HIGH" => Severity::High,
            "MEDIUM" => Severity::Medium,
            _ => Severity::Low,
        }
    }
}

impl std::fmt::Display for Severity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Severity::Critical => write!(f, "CRITICAL"),
            Severity::High => write!(f, "HIGH"),
            Severity::Medium => write!(f, "MEDIUM"),
            Severity::Low => write!(f, "LOW"),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Propagation Rule — Morphism in the Constraint category
// ---------------------------------------------------------------------------

/// A propagation rule defines how corrections flow between family members.
/// Morphism in the Constraint category: Pattern -> Targets.
#[derive(Debug, Clone)]
pub struct PropagationRule {
    /// The pattern name (e.g. "Severity thresholds", "Tool configuration")
    pub pattern: String,
    /// Example of the pattern
    pub example: String,
    /// Target skills to propagate to
    pub targets: Vec<String>,
}

impl PropagationRule {
    pub fn new(pattern: &str, example: &str, targets: Vec<String>) -> Self {
        Self {
            pattern: pattern.to_string(),
            example: example.to_string(),
            targets,
        }
    }

    /// Does this rule target all members of the family?
    pub fn targets_all(&self) -> bool {
        self.targets.iter().any(|t| t == "All members")
    }
}

// ---------------------------------------------------------------------------
// 3. Member Status — Lifecycle state of a family member
// ---------------------------------------------------------------------------

/// Lifecycle state of a skill within a family.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MemberStatus {
    /// Active skill on disk
    Exists,
    /// Planned but not yet implemented
    Planned,
    /// Merged into another skill
    Consolidated { target: String },
    /// Deprecated in favor of another
    Deprecated { target: String },
}

impl MemberStatus {
    /// Parse from the `[STATUS]` annotation in family_registry.md
    pub fn parse(s: &str) -> Self {
        let s = s.trim();
        if s == "EXISTS" {
            MemberStatus::Exists
        } else if s == "PLANNED" {
            MemberStatus::Planned
        } else if let Some(target) = s.strip_prefix("CONSOLIDATED -> ") {
            MemberStatus::Consolidated {
                target: target.to_string(),
            }
        } else if let Some(target) = s.strip_prefix("DEPRECATED -> consolidated into ") {
            MemberStatus::Deprecated {
                target: target.to_string(),
            }
        } else if let Some(target) = s.strip_prefix("DEPRECATED -> ") {
            MemberStatus::Deprecated {
                target: target.to_string(),
            }
        } else {
            MemberStatus::Planned
        }
    }

    pub fn is_active(&self) -> bool {
        matches!(self, MemberStatus::Exists)
    }
}

// ---------------------------------------------------------------------------
// 4. Family Member — Annotated skill reference within a family
// ---------------------------------------------------------------------------

/// A skill's membership in a family, with lifecycle annotation.
#[derive(Debug, Clone)]
pub struct FamilyMember {
    /// Skill identifier (e.g. "lint", "code-review")
    pub skill_id: String,
    /// Lifecycle status
    pub status: MemberStatus,
}

impl FamilyMember {
    pub fn new(skill_id: &str, status: MemberStatus) -> Self {
        Self {
            skill_id: skill_id.to_string(),
            status,
        }
    }

    pub fn active(skill_id: &str) -> Self {
        Self::new(skill_id, MemberStatus::Exists)
    }
}

// ---------------------------------------------------------------------------
// 5. SkillFamily — Functor descriptor (static definition)
// ---------------------------------------------------------------------------

/// A skill family definition parsed from `family_registry.md`.
/// This is the *descriptor* — the static data before runtime activation.
#[derive(Debug, Clone)]
pub struct SkillFamily {
    /// Family identifier (e.g. "code-quality", "retinue")
    pub id: String,
    /// Human-readable description
    pub description: String,
    /// All members (active + planned + consolidated)
    pub members: Vec<FamilyMember>,
    /// Shared constraints (objects in the Constraint category)
    pub constraints: Vec<Constraint>,
    /// Propagation rules (morphisms in the Constraint category)
    pub propagation_rules: Vec<PropagationRule>,
    /// Cross-family related skills
    pub related_skills: Vec<String>,
}

impl SkillFamily {
    pub fn new(id: &str, description: &str) -> Self {
        Self {
            id: id.to_string(),
            description: description.to_string(),
            members: Vec::new(),
            constraints: Vec::new(),
            propagation_rules: Vec::new(),
            related_skills: Vec::new(),
        }
    }

    /// Get only active (EXISTS) members.
    pub fn active_members(&self) -> Vec<&FamilyMember> {
        self.members
            .iter()
            .filter(|m| m.status.is_active())
            .collect()
    }

    /// Get active member IDs.
    pub fn active_member_ids(&self) -> Vec<&str> {
        self.members
            .iter()
            .filter(|m| m.status.is_active())
            .map(|m| m.skill_id.as_str())
            .collect()
    }

    /// Check if a skill belongs to this family (active only).
    pub fn contains_active(&self, skill_id: &str) -> bool {
        self.members
            .iter()
            .any(|m| m.skill_id == skill_id && m.status.is_active())
    }

    /// Get propagation targets for a given skill within this family.
    pub fn get_propagation_targets(&self, skill_id: &str) -> Vec<String> {
        if !self.contains_active(skill_id) {
            return Vec::new();
        }
        let active_ids: Vec<String> = self
            .active_member_ids()
            .iter()
            .map(|s| s.to_string())
            .collect();
        let mut targets = Vec::new();
        for rule in &self.propagation_rules {
            if rule.targets_all() {
                // "All members" means all active members except source
                for m in &active_ids {
                    if m != skill_id && !targets.contains(m) {
                        targets.push(m.clone());
                    }
                }
            } else {
                for t in &rule.targets {
                    if t != skill_id && !targets.contains(t) && active_ids.contains(t) {
                        targets.push(t.clone());
                    }
                }
            }
        }
        targets
    }
}

// ---------------------------------------------------------------------------
// 6. FamilyFunctor — Runtime functor instance
// ---------------------------------------------------------------------------

/// Runtime functor `F: Constraint -> Capability` for a skill family.
///
/// Composes with `AgentFunctor` — it does NOT replace it.
/// A `FamilyFunctor` holds references to `Capability` and `Skill`
/// from `agent_functor.rs`.
#[derive(Debug)]
pub struct FamilyFunctor {
    /// The underlying family descriptor
    pub family: SkillFamily,
    /// Object mapping: Constraint.id -> Vec<Capability>
    /// Each constraint maps to the capabilities it enables across members
    pub constraint_to_capabilities: HashMap<String, Vec<Capability>>,
    /// Morphism mapping: PropagationRule.pattern -> Vec<Skill>
    /// Each propagation pattern maps to the skills it activates
    pub propagation_to_skills: HashMap<String, Vec<Skill>>,
}

impl FamilyFunctor {
    /// Create a new FamilyFunctor from a SkillFamily descriptor.
    pub fn from_family(family: SkillFamily) -> Self {
        Self {
            family,
            constraint_to_capabilities: HashMap::new(),
            propagation_to_skills: HashMap::new(),
        }
    }

    /// Register a capability that a constraint enables.
    pub fn map_constraint(&mut self, constraint_id: &str, capability: Capability) {
        self.constraint_to_capabilities
            .entry(constraint_id.to_string())
            .or_default()
            .push(capability);
    }

    /// Register a skill that a propagation rule activates.
    pub fn map_propagation(&mut self, pattern: &str, skill: Skill) {
        self.propagation_to_skills
            .entry(pattern.to_string())
            .or_default()
            .push(skill);
    }

    /// Query capabilities enabled by a constraint.
    pub fn apply_constraint(&self, constraint_id: &str) -> Vec<&Capability> {
        self.constraint_to_capabilities
            .get(constraint_id)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    /// Query skills activated by a propagation pattern.
    pub fn apply_propagation(&self, pattern: &str) -> Vec<&Skill> {
        self.propagation_to_skills
            .get(pattern)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    /// Get the family ID.
    pub fn id(&self) -> &str {
        &self.family.id
    }

    /// Get all propagation targets for a skill in this family.
    pub fn get_propagation_targets(&self, skill_id: &str) -> Vec<String> {
        self.family.get_propagation_targets(skill_id)
    }
}

// ---------------------------------------------------------------------------
// 7. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_severity_ordering() {
        assert!(Severity::Critical < Severity::High);
        assert!(Severity::High < Severity::Medium);
        assert!(Severity::Medium < Severity::Low);
    }

    #[test]
    fn test_severity_from_str() {
        assert_eq!(Severity::from_str("CRITICAL"), Severity::Critical);
        assert_eq!(Severity::from_str("high"), Severity::High);
        assert_eq!(Severity::from_str("unknown"), Severity::Low);
    }

    #[test]
    fn test_member_status_parse() {
        assert_eq!(MemberStatus::parse("EXISTS"), MemberStatus::Exists);
        assert_eq!(MemberStatus::parse("PLANNED"), MemberStatus::Planned);
        assert_eq!(
            MemberStatus::parse("CONSOLIDATED -> procurators"),
            MemberStatus::Consolidated {
                target: "procurators".to_string()
            }
        );
        assert_eq!(
            MemberStatus::parse("DEPRECATED -> consolidated into procurators"),
            MemberStatus::Deprecated {
                target: "procurators".to_string()
            }
        );
    }

    #[test]
    fn test_skill_family_active_members() {
        let mut family = SkillFamily::new("test", "Test family");
        family.members.push(FamilyMember::active("lint"));
        family.members.push(FamilyMember::active("code-review"));
        family
            .members
            .push(FamilyMember::new("security-scan", MemberStatus::Planned));

        assert_eq!(family.active_members().len(), 2);
        assert_eq!(family.active_member_ids(), vec!["lint", "code-review"]);
        assert!(family.contains_active("lint"));
        assert!(!family.contains_active("security-scan"));
    }

    #[test]
    fn test_propagation_targets() {
        let mut family = SkillFamily::new("code-quality", "Code quality");
        family.members.push(FamilyMember::active("lint"));
        family.members.push(FamilyMember::active("code-review"));
        family.members.push(FamilyMember::active("run-tests"));
        family.propagation_rules.push(PropagationRule::new(
            "Severity thresholds",
            "CRITICAL blocks merge",
            vec!["All members".to_string()],
        ));
        family.propagation_rules.push(PropagationRule::new(
            "Tool configuration",
            "ruff rules",
            vec!["lint".to_string(), "run-tests".to_string()],
        ));

        let targets = family.get_propagation_targets("lint");
        assert!(targets.contains(&"code-review".to_string()));
        assert!(targets.contains(&"run-tests".to_string()));
        assert!(!targets.contains(&"lint".to_string()));
    }

    #[test]
    fn test_family_functor_construction() {
        let family = SkillFamily::new("retinue", "Character skills");
        let functor = FamilyFunctor::from_family(family);
        assert_eq!(functor.id(), "retinue");
        assert!(functor.constraint_to_capabilities.is_empty());
        assert!(functor.propagation_to_skills.is_empty());
    }
}
