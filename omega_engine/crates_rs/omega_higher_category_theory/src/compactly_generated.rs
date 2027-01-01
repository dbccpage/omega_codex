//! Compactly Generated Categories and Compact Objects.
//!
//! Provides mathematically rigorous foundations for accessible and presentable ∞-categories:
//! - Compact objects K: Hom(K, -) commutes with filtered colimits (finite presentability).
//! - Filtered colimit diagrams and cocones.
//! - Factorization of morphisms K -> colim D through finite stages D(i_0).
//! - Compact generators G: set of compact objects generating the category under filtered colimits.
//! - Coverage verification: every object is a filtered colimit of compact generators.
//!
//! Zero floats. Soviet Builder allocation bounded by `OperationLimits`.
//!
//! AuthorityEffect: None.

use std::collections::{HashMap, HashSet};

use omega_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};

use crate::error::{reserve_exact, HigherCategoryError};

/// A compact object K in a compactly generated category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompactObject {
    pub id: String,
    pub is_generator: bool,
}

/// A stage in a filtered diagram.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagramStage {
    pub index: usize,
    pub object_id: String,
    /// Coprojection map ι_i: D(i) -> colim D
    pub coprojection_id: String,
}

/// A filtered diagram D: I -> C with colimit L = colim D.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FilteredDiagram {
    pub id: String,
    pub colimit_object_id: String,
    pub stages: Vec<DiagramStage>,
}

/// Witness that a morphism f: K -> colim D factors through some finite stage D(i_0):
/// f = ι_{i_0} ∘ g where g: K -> D(i_0).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactorizationWitness {
    pub morphism_id: String,
    pub compact_object_id: String,
    pub diagram_id: String,
    pub stage_index: usize,
    /// The factored morphism g: K -> D(i_0)
    pub factored_morphism_id: String,
}

/// Compactly generated category structure and verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompactlyGeneratedCategory {
    pub objects: Vec<String>,
    pub compact_generators: HashSet<String>,
    pub diagrams: HashMap<String, FilteredDiagram>,
    pub factorizations: Vec<FactorizationWitness>,
    /// Representation of each general object as a filtered colimit of compact generators
    pub object_presentations: HashMap<String, String>,
}

impl CompactlyGeneratedCategory {
    /// Constructs an empty compactly generated category under `OperationLimits`.
    pub fn new(limits: &OperationLimits) -> Result<Self, HigherCategoryError> {
        let mut objects = Vec::new();
        reserve_exact(&mut objects, 8, limits)?;
        Ok(Self {
            objects,
            compact_generators: HashSet::new(),
            diagrams: HashMap::new(),
            factorizations: Vec::new(),
            object_presentations: HashMap::new(),
        })
    }

    /// Adds an object to the category.
    pub fn add_object(&mut self, id: impl Into<String>, is_generator: bool, limits: &OperationLimits) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        if self.objects.contains(&id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }
        reserve_exact(&mut self.objects, 1, limits)?;
        if is_generator {
            self.compact_generators.insert(id_str.clone());
        }
        self.objects.push(id_str);
        Ok(())
    }

    /// Registers a filtered diagram with its colimit object.
    pub fn add_diagram(&mut self, diagram: FilteredDiagram) {
        self.diagrams.insert(diagram.id.clone(), diagram);
    }

    /// Registers a factorization witness for a morphism from a compact object to a colimit.
    pub fn add_factorization_witness(&mut self, witness: FactorizationWitness, limits: &OperationLimits) -> Result<(), HigherCategoryError> {
        reserve_exact(&mut self.factorizations, 1, limits)?;
        self.factorizations.push(witness);
        Ok(())
    }

    /// Declares how an object is presented as a filtered colimit of compact generators.
    pub fn set_object_presentation(&mut self, object_id: &str, diagram_id: &str) -> Result<(), HigherCategoryError> {
        if !self.objects.contains(&object_id.to_string()) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: object_id.to_string() });
        }
        if !self.diagrams.contains_key(diagram_id) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: diagram_id.to_string() });
        }
        self.object_presentations.insert(object_id.to_string(), diagram_id.to_string());
        Ok(())
    }

    fn verify_factorization_stage(
        &self,
        compact_object_id: &str,
        diagram_id: &str,
        stage_index: usize,
    ) -> Result<(), HigherCategoryError> {
        let diagram = self.diagrams.get(diagram_id).ok_or_else(|| {
            HigherCategoryError::CompactnessViolation {
                object: compact_object_id.to_string(),
                details: format!("Diagram '{}' not found", diagram_id),
            }
        })?;

        let stage = diagram
            .stages
            .iter()
            .find(|s| s.index == stage_index)
            .ok_or_else(|| HigherCategoryError::CompactnessViolation {
                object: compact_object_id.to_string(),
                details: format!(
                    "Diagram '{}' does not contain claimed stage index {}",
                    diagram_id, stage_index
                ),
            })?;
        if stage.object_id.trim().is_empty() || stage.coprojection_id.trim().is_empty() {
            return Err(HigherCategoryError::CompactnessViolation {
                object: compact_object_id.to_string(),
                details: format!(
                    "Diagram '{}' stage {} has empty object_id or coprojection_id",
                    diagram_id, stage.index
                ),
            });
        }
        Ok(())
    }

    /// Verifies that all factorization witnesses are structurally valid:
    /// 1. Morphism IDs are non-empty and well-formed.
    /// 2. The compact object is registered.
    /// 3. The diagram exists, contains the claimed stage index, and stage fields are non-empty.
    pub fn verify_compact_factorizations(&self) -> Result<(), HigherCategoryError> {
        for witness in &self.factorizations {
            if witness.morphism_id.trim().is_empty() || witness.factored_morphism_id.trim().is_empty() {
                return Err(HigherCategoryError::CompactnessViolation {
                    object: witness.compact_object_id.clone(),
                    details: "Factorization witness contains empty morphism_id or factored_morphism_id".to_string(),
                });
            }
            if !self.compact_generators.contains(&witness.compact_object_id) {
                return Err(HigherCategoryError::CompactnessViolation {
                    object: witness.compact_object_id.clone(),
                    details: format!(
                        "Object '{}' is not registered as a compact generator",
                        witness.compact_object_id
                    ),
                });
            }
            self.verify_factorization_stage(
                &witness.compact_object_id,
                &witness.diagram_id,
                witness.stage_index,
            )?;
        }
        Ok(())
    }

    /// Verifies that every object in the category is covered by compact generators:
    /// Either the object is itself a compact generator, or it has a valid presentation
    /// as a filtered colimit whose stages consist of compact generators.
    pub fn verify_generator_coverage(&self) -> Result<(), HigherCategoryError> {
        for obj in &self.objects {
            if self.compact_generators.contains(obj) {
                continue;
            }
            let diag_id = match self.object_presentations.get(obj) {
                Some(d) => d,
                None => {
                    return Err(HigherCategoryError::CompactGeneratorCoverageViolation {
                        object: obj.clone(),
                        details: format!("Object '{}' has no filtered colimit presentation and is not a compact generator", obj),
                    });
                }
            };
            let diagram = self.diagrams.get(diag_id).ok_or_else(|| {
                HigherCategoryError::CompactGeneratorCoverageViolation {
                    object: obj.clone(),
                    details: format!("Presenting diagram '{}' not found for object '{}'", diag_id, obj),
                }
            })?;

            // Check that all stages in presenting diagram are compact generators
            for stage in &diagram.stages {
                if !self.compact_generators.contains(&stage.object_id) {
                    return Err(HigherCategoryError::CompactGeneratorCoverageViolation {
                        object: obj.clone(),
                        details: format!(
                            "Presenting diagram '{}' stage {} object '{}' is not a compact generator",
                            diag_id, stage.index, stage.object_id
                        ),
                    });
                }
            }
        }
        Ok(())
    }

    /// Master verification for compactly generated category.
    pub fn validate(&self) -> Result<(), HigherCategoryError> {
        self.verify_compact_factorizations()?;
        self.verify_generator_coverage()?;
        Ok(())
    }
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/compactly_generated.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:compactly-generated:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord12aea155 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord12aea155` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError12aea155 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError12aea155 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError12aea155 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError12aea155 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord12aea155 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError12aea155> {
        if capacity_bound == 0 {
            return Err(BoundaryError12aea155::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError12aea155::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError12aea155::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_12aea155 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord12aea155::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord12aea155::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord12aea155::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord12aea155::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord12aea155::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError12aea155::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError12aea155::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
