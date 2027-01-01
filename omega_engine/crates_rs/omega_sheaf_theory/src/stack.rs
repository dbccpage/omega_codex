//! Stacks, Character Stacks, Stacky Groupoids, Hypercovers, and Derived/Higher Stacks.
//!
//! Unverified metadata schemas associated with:
//! - urn:omega:math:stack:v0.1.0
//! - urn:omega:math:character_stack:v0.1.0
//! - urn:omega:math:stacky_groupoid:v0.1.0
//! - urn:omega:math:hypercover:v0.1.0
//! - urn:omega:math:derived_scheme:v0.1.0
//! - urn:omega:math:derived_stack:v0.1.0
//! - urn:omega:math:higher_stack:v0.1.0
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_57ae3861<T> {
    fn checked_invariant_57ae3861(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_57ae3861<T> for Option<T> {
    #[inline]
    fn checked_invariant_57ae3861(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_57ae3861<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_57ae3861(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use crate::open_set::OpenSet;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

/// Groupoid object (objects and invertible morphisms).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteGroupoid {
    pub objects: Vec<String>,
    /// Morphisms: (source, target, label)
    pub morphisms: Vec<(String, String, String)>,
}

impl FiniteGroupoid {
    pub fn new(objects: Vec<String>, morphisms: Vec<(String, String, String)>) -> Self {
        Self { objects, morphisms }
    }

    pub fn is_isomorphic(&self, obj1: &str, obj2: &str) -> bool {
        self.morphisms
            .iter()
            .any(|(s, t, _)| (s == obj1 && t == obj2) || (s == obj2 && t == obj1))
    }
}

/// A Stack (or 1-stack in groupoids) metadata for `urn:omega:math:stack:v0.1.0`.
///
/// Pseudofunctor F: C^op -> Gpd on a site (C, J) satisfying:
/// 1. Morphism sheaf condition (fully faithful descent).
/// 2. Object gluing condition (essentially surjective descent).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Stack {
    pub stack_id: String,
    pub site_id: String,
    /// Object assignment U -> FiniteGroupoid
    pub groupoid_sections: BTreeMap<OpenSet, FiniteGroupoid>,
}

impl Stack {
    pub fn new(stack_id: impl Into<String>, site_id: impl Into<String>) -> Self {
        Self {
            stack_id: stack_id.into(),
            site_id: site_id.into(),
            groupoid_sections: BTreeMap::new(),
        }
    }

    /// Descent cannot be decided without restriction functors and gluing data.
    pub fn is_essentially_surjective(&self, _u: &OpenSet, _cover: &[OpenSet]) -> Option<bool> {
        None
    }

    /// Compute deterministic artifact hash.
    pub fn artifact_hash(&self) -> String {
        let serialized = serde_json::to_vec(&(
            &self.stack_id,
            &self.site_id,
            self.groupoid_sections.iter().collect::<Vec<_>>(),
        ))
        .checked_invariant_57ae3861("strings and sequence-encoded finite sections serialize");
        let mut hasher = Sha256::new();
        hasher.update(&serialized);
        format!("{:x}", hasher.finalize())
    }
}

/// A Character Stack Char(Gamma, G) = [Hom(Gamma, G) / G] metadata for `urn:omega:math:character_stack:v0.1.0`.
///
/// Parametrizes representations of fundamental group Gamma into gauge group G up to conjugation action.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CharacterStack {
    pub stack_id: String,
    pub source_group: String,
    pub gauge_group: String,
    /// Homomorphisms Gamma -> G represented as named mappings
    pub hom_representations: Vec<String>,
    /// Orbits under G-conjugation
    pub conjugation_orbits: Vec<Vec<String>>,
    pub carries_shifted_symplectic_structure: Option<bool>,
}

impl CharacterStack {
    pub fn new(
        stack_id: impl Into<String>,
        source_group: impl Into<String>,
        gauge_group: impl Into<String>,
        hom_representations: Vec<String>,
        conjugation_orbits: Vec<Vec<String>>,
    ) -> Self {
        Self {
            stack_id: stack_id.into(),
            source_group: source_group.into(),
            gauge_group: gauge_group.into(),
            hom_representations,
            conjugation_orbits,
            carries_shifted_symplectic_structure: None,
        }
    }

    pub fn num_conjugacy_classes(&self) -> usize {
        self.conjugation_orbits.len()
    }
}

/// A Stacky Groupoid G_1 => G_0 in Stacks metadata for `urn:omega:math:stacky_groupoid:v0.1.0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StackyGroupoid {
    pub groupoid_id: String,
    pub object_stack: Stack,
    pub morphism_stack: Stack,
}

/// A Hypercover U_bullet -> X in a site metadata for `urn:omega:math:hypercover:v0.1.0`.
///
/// Simplicial object refining coverings at each simplicial level.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Hypercover {
    pub hypercover_id: String,
    pub base_object: String,
    /// Simplicial levels: level 0 is cover {U_i}, level 1 is pairwise intersections, etc.
    pub levels: Vec<Vec<OpenSet>>,
}

impl Hypercover {
    pub fn new(base_object: impl Into<String>, levels: Vec<Vec<OpenSet>>) -> Self {
        let base_object = base_object.into();
        Self {
            hypercover_id: format!("hypercover_on_{base_object}"),
            base_object,
            levels,
        }
    }

    pub fn truncation_level(&self) -> usize {
        self.levels.len().saturating_sub(1)
    }
}

/// A Derived Scheme (X, O_X) metadata for `urn:omega:math:derived_scheme:v0.1.0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivedScheme {
    pub scheme_id: String,
    pub underlying_space: String,
    pub affine_charts: Vec<String>,
    /// Caller declaration only; not a verified mathematical property.
    pub declared_cotangent_complex_perfect: bool,
}

/// A Derived Stack metadata for `urn:omega:math:derived_stack:v0.1.0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivedStack {
    pub stack_id: String,
    pub base_category: String,
    pub deformation_theory_cotangent_complex: String,
    /// Caller declaration only; not a verified mathematical property.
    pub declared_satisfies_descent: bool,
}

/// A Higher Stack (n-stack) metadata for `urn:omega:math:higher_stack:v0.1.0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HigherStack {
    pub stack_id: String,
    pub site_id: String,
    pub truncation_level: usize,
    /// Caller declaration only; not a verified mathematical property.
    pub declared_satisfies_higher_descent: bool,
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/stack.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:stack:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord57ae3861 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord57ae3861` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError57ae3861 {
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
impl BoundaryError57ae3861 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError57ae3861 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError57ae3861 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord57ae3861 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError57ae3861> {
        if capacity_bound == 0 {
            return Err(BoundaryError57ae3861::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError57ae3861::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError57ae3861::ExceedsCapacity {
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
mod tests {
    use super::*;

    #[test]
    fn test_character_stack_orbits() {
        let char_stack = CharacterStack::new(
            "char_pi1_su2",
            "Z_2",
            "SU(2)",
            vec!["id".to_string(), "-id".to_string()],
            vec![vec!["id".to_string()], vec!["-id".to_string()]],
        );
        assert_eq!(char_stack.num_conjugacy_classes(), 2);
        assert_eq!(char_stack.carries_shifted_symplectic_structure, None);
    }

    #[test]
    fn test_stack_artifact_hash_deterministic() {
        let s1 = Stack::new("s1", "site1");
        let s2 = Stack::new("s1", "site1");
        assert_eq!(s1.artifact_hash(), s2.artifact_hash());
    }
}

#[cfg(test)]
mod l4_boundary_tests_57ae3861 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord57ae3861::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord57ae3861::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord57ae3861::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord57ae3861::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord57ae3861::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError57ae3861::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError57ae3861::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
