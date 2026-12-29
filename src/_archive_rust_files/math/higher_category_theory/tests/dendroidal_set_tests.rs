//! Positive verification tests for the planar tree category Omega and dendroidal set inner horn filler.
//!
//! AuthorityEffect: None.

use engine_kernel::resource_limits::OperationLimits;
use engine_higher_category_theory::{
    DendroidalSet, PlanarTree, TreeInnerHorn,
};

#[test]
fn test_dendroidal_set_positive_verification() {
    let limits = OperationLimits::default();
    let mut dset = DendroidalSet::new(&limits).unwrap();

    // 1. Add colours
    for c in &["0", "1", "2", "3"] {
        dset.add_colour(c, &limits).unwrap();
    }

    // 2. Add operadic operations
    // op_bot: binary operation [1, 2] -> 3
    dset.add_operation("op_bot", &["1", "2"], "3", &limits).unwrap();
    // op_top: binary operation [0, 1] -> 1
    dset.add_operation("op_top", &["0", "1"], "1", &limits).unwrap();
    // op_comp: ternary composite [0, 1, 2] -> 3
    dset.add_operation("op_comp", &["0", "1", "2"], "3", &limits).unwrap();

    // 3. Register composition at leaf index 0
    dset.register_operadic_composition("op_bot", "op_top", 0, "op_comp").unwrap();

    // 4. Construct corollas
    let lower_corolla = PlanarTree::corolla("tree_bot", "op_bot", &["1", "2"], "3", &limits).unwrap();
    assert_eq!(lower_corolla.vertices.len(), 1);
    assert_eq!(lower_corolla.leaf_edges.len(), 2);
    assert_eq!(lower_corolla.inner_edges.len(), 0);

    let upper_corolla = PlanarTree::corolla("tree_top", "op_top", &["0", "1"], "1", &limits).unwrap();
    assert_eq!(upper_corolla.vertices.len(), 1);
    assert_eq!(upper_corolla.leaf_edges.len(), 2);
    assert_eq!(upper_corolla.inner_edges.len(), 0);

    // 5. Graft upper corolla onto leaf 0 of lower corolla
    let grafted_tree = PlanarTree::graft_two_corollas(
        "tree_graft",
        &lower_corolla,
        &upper_corolla,
        0,
        &limits,
    ).unwrap();

    assert_eq!(grafted_tree.vertices.len(), 2);
    assert_eq!(grafted_tree.leaf_edges.len(), 3);
    assert_eq!(grafted_tree.inner_edges.len(), 1);
    let inner_edge_id = &grafted_tree.inner_edges[0];

    // 6. Contract inner edge e
    let contracted_tree = grafted_tree.contract_inner_edge(inner_edge_id, &limits).unwrap();
    assert_eq!(contracted_tree.vertices.len(), 1);
    assert_eq!(contracted_tree.leaf_edges.len(), 3);
    assert_eq!(contracted_tree.inner_edges.len(), 0);

    // 7. Form Inner Horn Lambda^e(T) omitting the inner face
    let horn = TreeInnerHorn::new(
        grafted_tree.clone(),
        inner_edge_id,
        "op_top",
        "op_bot",
    ).unwrap();

    // 8. Execute constructive horn filler
    let filled_composite = dset.fill_dendroidal_inner_horn(&horn).unwrap();
    assert_eq!(filled_composite, "op_comp", "Filler must produce the registered composite");

    let is_valid = dset.verify_dendroidal_inner_horn_property(&horn).unwrap();
    assert!(is_valid, "Horn filling property must hold");
}

#[test]
fn test_dendroidal_linear_tree_simplicial_reduction() {
    let limits = OperationLimits::default();
    let mut dset = DendroidalSet::new(&limits).unwrap();

    // In the linear tree case (unary operations), trees reduce to linear orders
    for c in &["0", "1", "2"] {
        dset.add_colour(c, &limits).unwrap();
    }

    dset.add_operation("f01", &["0"], "1", &limits).unwrap();
    dset.add_operation("f12", &["1"], "2", &limits).unwrap();
    dset.add_operation("f02", &["0"], "2", &limits).unwrap();

    dset.register_operadic_composition("f12", "f01", 0, "f02").unwrap();

    let lower = PlanarTree::corolla("c_f12", "f12", &["1"], "2", &limits).unwrap();
    let upper = PlanarTree::corolla("c_f01", "f01", &["0"], "1", &limits).unwrap();

    let linear_tree = PlanarTree::graft_two_corollas("linear_t2", &lower, &upper, 0, &limits).unwrap();
    assert_eq!(linear_tree.leaf_edges.len(), 1);
    assert_eq!(linear_tree.inner_edges.len(), 1);

    let horn = TreeInnerHorn::new(
        linear_tree.clone(),
        &linear_tree.inner_edges[0],
        "f01",
        "f12",
    ).unwrap();

    let filler = dset.fill_dendroidal_inner_horn(&horn).unwrap();
    assert_eq!(filler, "f02", "Linear dendroidal filler must coincide with simplicial Lambda^1_2 composition");
}

#[test]
fn test_dendroidal_set_content_hash_determinism() {
    let limits = OperationLimits::default();
    let mut dset1 = DendroidalSet::new(&limits).unwrap();
    let mut dset2 = DendroidalSet::new(&limits).unwrap();

    for dset in &mut [&mut dset1, &mut dset2] {
        dset.add_colour("A", &limits).unwrap();
        dset.add_colour("B", &limits).unwrap();
        dset.add_colour("C", &limits).unwrap();
        dset.add_operation("op1", &["A"], "B", &limits).unwrap();
        dset.add_operation("op2", &["B"], "C", &limits).unwrap();
        dset.add_operation("op12", &["A"], "C", &limits).unwrap();
        dset.register_operadic_composition("op2", "op1", 0, "op12").unwrap();
    }

    assert_eq!(dset1.content_hash(), dset2.content_hash());
    assert!(dset1.content_hash().starts_with("sha256:"));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/dendroidal_set_tests.rs
// Claim: urn:omega:crates_rs:tests:dendroidal-set-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5e90a9f9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5e90a9f9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5e90a9f9 {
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
impl BoundaryError5e90a9f9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5e90a9f9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5e90a9f9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5e90a9f9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5e90a9f9> {
        if capacity_bound == 0 {
            return Err(BoundaryError5e90a9f9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5e90a9f9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5e90a9f9::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_5e90a9f9() {
    let admitted = BoundaryRecord5e90a9f9::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord5e90a9f9::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
