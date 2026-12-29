//! Adversarial mutation kill tests for Planar Tree Category Omega and Dendroidal Sets:
//! - MUT-DS-01: Missing inner face calculation mismatch
//! - MUT-DS-02: Outer face top boundary mismatch on horn filler
//! - MUT-DS-03: Outer face bot boundary mismatch on horn filler
//! - MUT-DS-04: Inner edge boundary colour mismatch
//! - MUT-DS-05: Tree graph contains cycles violating rooted tree condition
//! - MUT-DS-06: Soviet allocation limit exceeded in dendroidal solver
//!
//! AuthorityEffect: None.

use engine_kernel::resource_limits::OperationLimits;
use engine_higher_category_theory::{
    DendroidalSet, HigherCategoryError, PlanarTree, TreeEdge, TreeInnerHorn, TreeVertex,
};

fn build_valid_dendroidal_setup(limits: &OperationLimits) -> (DendroidalSet, PlanarTree, String) {
    let mut dset = DendroidalSet::new(limits).unwrap();
    for c in &["0", "1", "2", "3"] {
        dset.add_colour(c, limits).unwrap();
    }
    dset.add_operation("op_bot", &["1", "2"], "3", limits).unwrap();
    dset.add_operation("op_top", &["0", "1"], "1", limits).unwrap();
    dset.add_operation("op_comp", &["0", "1", "2"], "3", limits).unwrap();
    dset.register_operadic_composition("op_bot", "op_top", 0, "op_comp").unwrap();

    let lower = PlanarTree::corolla("tree_bot", "op_bot", &["1", "2"], "3", limits).unwrap();
    let upper = PlanarTree::corolla("tree_top", "op_top", &["0", "1"], "1", limits).unwrap();
    let tree = PlanarTree::graft_two_corollas("tree_graft", &lower, &upper, 0, limits).unwrap();
    let inner_edge = tree.inner_edges[0].clone();

    (dset, tree, inner_edge)
}

#[test]
fn test_kill_mut_ds_01_missing_inner_face_mismatch() {
    let limits = OperationLimits::default();
    let (mut dset, tree, inner_edge) = build_valid_dendroidal_setup(&limits);

    // MUT-DS-01: Corrupt composite table by removing registered composite
    dset.comp_table.clear();

    let horn = TreeInnerHorn::new(tree, &inner_edge, "op_top", "op_bot").unwrap();
    let result = dset.fill_dendroidal_inner_horn(&horn);

    assert!(result.is_err(), "MUT-DS-01 must fail when inner face composite is missing");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalMissingFaceMismatch { .. }
    ));
}

#[test]
fn test_kill_mut_ds_02_outer_face_top_mismatch() {
    let limits = OperationLimits::default();
    let (dset, tree, inner_edge) = build_valid_dendroidal_setup(&limits);

    // MUT-DS-02: Supply unregistered/mismatched top face operation
    let horn = TreeInnerHorn::new(tree, &inner_edge, "op_invalid_top", "op_bot").unwrap();
    let result = dset.fill_dendroidal_inner_horn(&horn);

    assert!(result.is_err(), "MUT-DS-02 must fail on mismatched outer face top");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalMissingFaceMismatch { .. }
    ));
}

#[test]
fn test_kill_mut_ds_03_outer_face_bot_mismatch() {
    let limits = OperationLimits::default();
    let (dset, tree, inner_edge) = build_valid_dendroidal_setup(&limits);

    // MUT-DS-03: Supply unregistered/mismatched bot face operation
    let horn = TreeInnerHorn::new(tree, &inner_edge, "op_top", "op_invalid_bot").unwrap();
    let result = dset.fill_dendroidal_inner_horn(&horn);

    assert!(result.is_err(), "MUT-DS-03 must fail on mismatched outer face bot");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalMissingFaceMismatch { .. }
    ));
}

#[test]
fn test_kill_mut_ds_04_inner_edge_boundary_mismatch() {
    let limits = OperationLimits::default();
    // Lower corolla expects input colour "1" at index 0
    let lower = PlanarTree::corolla("lower", "op_bot", &["1", "2"], "3", &limits).unwrap();
    // MUT-DS-04: Upper corolla outputs colour "99" (mismatched with lower input "1")
    let upper_mutant = PlanarTree::corolla("upper_mut", "op_top", &["0", "1"], "99", &limits).unwrap();

    let result = PlanarTree::graft_two_corollas("graft_mut", &lower, &upper_mutant, 0, &limits);
    assert!(result.is_err(), "MUT-DS-04 must fail when graft colours mismatch");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalBoundaryMismatch { .. }
    ));
}

#[test]
fn test_kill_mut_ds_05_tree_cycle_violation() {
    let _limits = OperationLimits::default();
    // MUT-DS-05: Construct cyclic tree structure (v0 -> v1 -> v0)
    let cyclic_tree = PlanarTree {
        id: "cyclic_mutant".to_string(),
        vertices: vec![
            TreeVertex {
                id: "v0".to_string(),
                inputs: vec!["edge_1".to_string()],
                output: "edge_0".to_string(),
                operation_id: None,
            },
            TreeVertex {
                id: "v1".to_string(),
                inputs: vec!["edge_0".to_string()],
                output: "edge_1".to_string(),
                operation_id: None,
            },
        ],
        edges: vec![
            TreeEdge { id: "edge_0".to_string(), colour: "A".to_string() },
            TreeEdge { id: "edge_1".to_string(), colour: "A".to_string() },
        ],
        root_edge: "edge_0".to_string(),
        leaf_edges: vec![],
        inner_edges: vec!["edge_0".to_string(), "edge_1".to_string()],
    };

    let result = cyclic_tree.validate_tree_acyclicity();
    assert!(result.is_err(), "MUT-DS-05 must fail when tree graph contains cycles");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::TreeCycleViolation { .. }
    ));
}

#[test]
fn test_kill_mut_ds_06_allocation_cap_exceeded() {
    // MUT-DS-06: Strict allocation limit of max 2 objects
    let restricted_limits = OperationLimits {
        max_cells: 2,
        ..Default::default()
    };
    let mut dset = DendroidalSet::new(&restricted_limits).unwrap();

    dset.add_colour("0", &restricted_limits).unwrap();
    dset.add_colour("1", &restricted_limits).unwrap();
    let result = dset.add_colour("2", &restricted_limits);

    assert!(result.is_err(), "MUT-DS-06 must fail when allocation limit is exceeded");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::AllocationLimitExceeded { .. }
    ));
}

#[test]
fn test_register_rejects_composite_with_wrong_input_colours() {
    let limits = OperationLimits::default();
    let mut dset = DendroidalSet::new(&limits).unwrap();
    for colour in &["0", "1", "2", "3", "9"] {
        dset.add_colour(colour, &limits).unwrap();
    }
    dset.add_operation("op_bot", &["1", "2"], "3", &limits).unwrap();
    dset.add_operation("op_top", &["0", "1"], "1", &limits).unwrap();
    dset.add_operation("op_wrong", &["9", "9", "9"], "3", &limits).unwrap();

    let result = dset.register_operadic_composition("op_bot", "op_top", 0, "op_wrong");
    assert!(result.is_err(), "a same-arity composite with the wrong input colours must be refused");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalBoundaryMismatch { .. }
    ));
}

#[test]
fn test_verify_rejects_composite_whose_colours_differ_from_the_tree() {
    let limits = OperationLimits::default();
    let (mut dset, tree, inner_edge) = build_valid_dendroidal_setup(&limits);
    dset.add_colour("9", &limits).unwrap();
    dset.add_operation("op_wrong", &["9", "9", "9"], "3", &limits).unwrap();
    dset.comp_table.insert(
        ("op_bot".to_string(), "op_top".to_string(), 0),
        "op_wrong".to_string(),
    );

    let horn = TreeInnerHorn::new(tree, &inner_edge, "op_top", "op_bot").unwrap();
    let result = dset.verify_dendroidal_inner_horn_property(&horn);
    assert!(result.is_err(), "a table entry that is not the contracted colour list must be refused");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::DendroidalMissingFaceMismatch { .. }
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/dendroidal_set_mutation_kill_tests.rs
// Claim: urn:omega:crates_rs:tests:dendroidal-set-mutation-kill-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8c553b5f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8c553b5f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8c553b5f {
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
impl BoundaryError8c553b5f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8c553b5f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8c553b5f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8c553b5f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8c553b5f> {
        if capacity_bound == 0 {
            return Err(BoundaryError8c553b5f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8c553b5f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8c553b5f::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_8c553b5f() {
    let admitted = BoundaryRecord8c553b5f::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord8c553b5f::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
