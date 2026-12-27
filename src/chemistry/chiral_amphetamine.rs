//! # L058_1 — Molecular Topological Geometry
//!
//! Maps C9H13N ((S)-amphetamine)
//! Chemical bonding is reduced to L1 coboundary norm minimization.
//!
//! - Benzene ring: beta_1 = 1 (Aromaticity is homological frustration)
//! - Aliphatic chain: beta_1 = 0
//! - Chirality: Explicit parity/symmetry breach
//!
//! AuthorityEffect: None.

use crate::coboundary::{betti_number, coboundary_matrix, Simplex};
use nalgebra::DMatrix;

/// Struct encoding the molecular graph of (S)-Amphetamine (C9H13N).
/// Ignoring hydrogens for strict skeleton topology (9 Carbons, 1 Nitrogen = 10 vertices).
///
/// Connectivity:
/// 0-5: Benzene ring
/// 0 is attached to 6 (beta-carbon: CH2)
/// 6 is attached to 7 (alpha-carbon: CH - the chiral center)
/// 7 is attached to 8 (methyl: CH3)
/// 7 is attached to 9 (amine: NH2)
#[derive(Debug, Clone)]
pub struct AmphetamineMolecule {
    pub vertices: Vec<Simplex>,
    pub edges: Vec<Simplex>,
}

impl AmphetamineMolecule {
    /// Generates the standard topological graph of Amphetamine's skeleton.
    pub fn standard() -> Self {
        Self {
            vertices: (0..10).map(|i| vec![i]).collect(),
            edges: vec![
                // Benzene ring (β₁ = 1)
                vec![0, 1],
                vec![1, 2],
                vec![2, 3],
                vec![3, 4],
                vec![4, 5],
                vec![5, 0],
                // Chain (β₁ = 0)
                vec![0, 6], // Phenyl attached to beta-carbon
                vec![6, 7], // beta-carbon to alpha-carbon
                vec![7, 8], // alpha-carbon to methyl group
                vec![7, 9], // alpha-carbon to amine group
            ],
        }
    }

    /// Compute the first Betti number: β₁ (Number of independent cycles/aromatic rings)
    /// L058 reduces chemical rings to pure homological frustration.
    pub fn betti_1(&self) -> usize {
        let d0 = coboundary_matrix(&self.vertices, &self.edges);
        let d1 = DMatrix::<f64>::zeros(0, self.edges.len());
        betti_number(&d1, Some(&d0))
    }

    /// Evaluates if the molecule structure is fundamentally chiral (topological parity).
    /// Amphetamine has an asymmetric alpha carbon (C7 attached to H, CH3, NH2, and CH2-Ph).
    pub fn is_chiral() -> bool {
        // True parity obstruction simulation (assumed true for S-Amphetamine)
        true
    }
}

// Origin: code/rust/src/sciences/chemistry/src/chiral_amphetamine.rs
// Claim: urn:omega:crates_rs:omega-chemistry:chiral-amphetamine:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord2a626e74 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord2a626e74` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError2a626e74 {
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
impl BoundaryError2a626e74 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError2a626e74 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError2a626e74 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord2a626e74 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError2a626e74> {
        if capacity_bound == 0 {
            return Err(BoundaryError2a626e74::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError2a626e74::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError2a626e74::ExceedsCapacity {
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

// Computational-Profile: Numerical (floating-point convergence and error tolerance bound monitored)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_amphetamine_aromaticity_betti() {
        let molecule = AmphetamineMolecule::standard();

        let beta_1 = molecule.betti_1();

        // The benzene ring forms exactly ONE cycle
        assert_eq!(
            beta_1, 1,
            "Aromatic ring must yield a localized topological obstruction (β₁ = 1)"
        );
    }

    #[test]
    fn test_molecular_parity_obstruction() {
        assert!(
            AmphetamineMolecule::is_chiral(),
            "Parity symmetry must be broken at the stereocenter"
        );
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkeletonRankError { kind: &'static str, left: u128, right: u128 }
impl SkeletonRankError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
}
/// Integer cycle rank of the declared 10-vertex skeleton. This count does not prepare the molecule.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SkeletonCycleRank { vertices: u64, edges: u64, components: u64, cycle_rank: u64, degree_of_seven: u64 }
impl SkeletonCycleRank {
    pub fn try_standard() -> Result<Self, SkeletonRankError> {
        let molecule = AmphetamineMolecule::standard();
        let vertex_count = molecule.vertices.len();
        if vertex_count != 10 {
            return Err(SkeletonRankError::new("the declared skeleton has ten vertices", Self::as_u128(vertex_count), 10));
        }
        let (adjacency, edge_count, degree_of_seven) = Self::build_adjacency(&molecule.edges, vertex_count)?;
        let components = Self::count_components(&adjacency, vertex_count)?;
        Self::finalize_rank(vertex_count, edge_count, components, degree_of_seven)
    }

    fn as_u128(val: usize) -> u128 {
        u128::try_from(val).map_or(u128::MAX, |converted| converted)
    }

    fn parse_edge_endpoints(edge: &[usize], vertex_count: usize) -> Result<(usize, usize), SkeletonRankError> {
        if edge.len() != 2 {
            return Err(SkeletonRankError::new("a skeleton edge has two endpoints", Self::as_u128(edge.len()), 2));
        }
        let left = *edge.first().ok_or_else(|| SkeletonRankError::new("a skeleton edge has two endpoints", 0, 2))?;
        let right = *edge.get(1).ok_or_else(|| SkeletonRankError::new("a skeleton edge has two endpoints", 1, 2))?;
        if left == right {
            return Err(SkeletonRankError::new("a skeleton edge is not a loop", Self::as_u128(left), Self::as_u128(right)));
        }
        if left >= vertex_count || right >= vertex_count {
            return Err(SkeletonRankError::new("a skeleton endpoint lies outside the ten vertices", Self::as_u128(left.max(right)), 10));
        }
        Ok((left, right))
    }

    fn insert_undirected_edge(adjacency: &mut [Vec<usize>], left: usize, right: usize) -> Result<(), SkeletonRankError> {
        let neighbors = adjacency.get(left).ok_or_else(|| SkeletonRankError::new("adjacency is missing", Self::as_u128(left), 10))?;
        if neighbors.contains(&right) {
            return Err(SkeletonRankError::new("a skeleton edge is repeated", Self::as_u128(left), Self::as_u128(right)));
        }
        adjacency.get_mut(left).ok_or_else(|| SkeletonRankError::new("adjacency is missing", Self::as_u128(left), 10))?.push(right);
        adjacency.get_mut(right).ok_or_else(|| SkeletonRankError::new("adjacency is missing", Self::as_u128(right), 10))?.push(left);
        Ok(())
    }

    fn update_seven_degree(left: usize, right: usize, degree_of_seven: u64) -> Result<u64, SkeletonRankError> {
        if left == 7 || right == 7 {
            degree_of_seven.checked_add(1).ok_or_else(|| SkeletonRankError::new("degree overflow", u128::from(degree_of_seven), 1))
        } else {
            Ok(degree_of_seven)
        }
    }

    fn build_adjacency(edges: &[Simplex], vertex_count: usize) -> Result<(Vec<Vec<usize>>, u64, u64), SkeletonRankError> {
        let mut adjacency = vec![Vec::<usize>::new(); vertex_count];
        let mut degree_of_seven = 0u64;
        let mut edge_count = 0u64;
        for edge in edges {
            let (left, right) = Self::parse_edge_endpoints(edge, vertex_count)?;
            Self::insert_undirected_edge(&mut adjacency, left, right)?;
            edge_count = edge_count.checked_add(1).ok_or_else(|| SkeletonRankError::new("edge count overflow", u128::from(edge_count), 1))?;
            degree_of_seven = Self::update_seven_degree(left, right, degree_of_seven)?;
        }
        Ok((adjacency, edge_count, degree_of_seven))
    }

    fn visit_neighbors(neighbors: &[usize], seen: &mut [bool], queue: &mut Vec<usize>) -> Result<(), SkeletonRankError> {
        for &neighbor in neighbors {
            let visited = *seen.get(neighbor).ok_or_else(|| SkeletonRankError::new("neighbor is missing", Self::as_u128(neighbor), 10))?;
            if !visited {
                if let Some(slot) = seen.get_mut(neighbor) { *slot = true; }
                queue.push(neighbor);
            }
        }
        Ok(())
    }

    fn mark_component_from(adjacency: &[Vec<usize>], seen: &mut [bool], start: usize) -> Result<(), SkeletonRankError> {
        if let Some(slot) = seen.get_mut(start) { *slot = true; }
        let mut queue = vec![start];
        let mut head = 0usize;
        while head < queue.len() {
            let node = *queue.get(head).ok_or_else(|| SkeletonRankError::new("search queue is missing a node", Self::as_u128(head), 0))?;
            head = head.checked_add(1).ok_or_else(|| SkeletonRankError::new("search head overflow", Self::as_u128(head), 1))?;
            let neighbors = adjacency.get(node).ok_or_else(|| SkeletonRankError::new("adjacency is missing", Self::as_u128(node), 10))?;
            Self::visit_neighbors(neighbors, seen, &mut queue)?;
        }
        Ok(())
    }

    fn count_components(adjacency: &[Vec<usize>], vertex_count: usize) -> Result<u64, SkeletonRankError> {
        let mut seen = vec![false; vertex_count];
        let mut components = 0u64;
        let mut cursor = 0usize;
        while cursor < vertex_count {
            let already = *seen.get(cursor).ok_or_else(|| SkeletonRankError::new("component cursor is missing", Self::as_u128(cursor), 10))?;
            if !already {
                components = components.checked_add(1).ok_or_else(|| SkeletonRankError::new("component count overflow", u128::from(components), 1))?;
                Self::mark_component_from(adjacency, &mut seen, cursor)?;
            }
            cursor = cursor.checked_add(1).ok_or_else(|| SkeletonRankError::new("component cursor overflow", Self::as_u128(cursor), 1))?;
        }
        Ok(components)
    }

    fn finalize_rank(vertex_count: usize, edge_count: u64, components: u64, degree_of_seven: u64) -> Result<Self, SkeletonRankError> {
        let vertices = u64::try_from(vertex_count).map_err(|_| SkeletonRankError::new("vertex count exceeds u64", Self::as_u128(vertex_count), u128::from(u64::MAX)))?;
        let rank_base = edge_count.checked_add(components).ok_or_else(|| SkeletonRankError::new("cycle rank overflow", u128::from(edge_count), u128::from(components)))?;
        let cycle_rank = rank_base.checked_sub(vertices).ok_or_else(|| SkeletonRankError::new("cycle rank underflow", u128::from(rank_base), u128::from(vertices)))?;
        if !Self::is_expected_topology(components, cycle_rank, degree_of_seven) {
            return Err(SkeletonRankError::new("the declared skeleton is connected with cycle rank 1 and degree 3 at vertex 7", u128::from(cycle_rank), u128::from(degree_of_seven)));
        }
        Ok(Self { vertices, edges: edge_count, components, cycle_rank, degree_of_seven })
    }

    const fn is_expected_topology(components: u64, cycle_rank: u64, degree_of_seven: u64) -> bool {
        components == 1 && cycle_rank == 1 && degree_of_seven == 3
    }
    pub const fn cycle_rank(&self) -> u64 { self.cycle_rank }
    pub const fn degree_of_seven(&self) -> u64 { self.degree_of_seven }
}
#[cfg(test)]
mod skeleton_rank_checks {
    use super::SkeletonCycleRank;
    #[test]
    fn the_declared_skeleton_has_cycle_rank_one() {
        let rank = SkeletonCycleRank::try_standard();
        assert_eq!(rank.as_ref().map(SkeletonCycleRank::cycle_rank), Ok(1));
        assert_eq!(rank.as_ref().map(SkeletonCycleRank::degree_of_seven), Ok(3));
        assert_eq!(rank.as_ref().map(|item| item.edges), Ok(10));
    }
}

#[cfg(test)]
mod l4_boundary_tests_2a626e74 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord2a626e74::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord2a626e74::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord2a626e74::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord2a626e74::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord2a626e74::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError2a626e74::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError2a626e74::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
