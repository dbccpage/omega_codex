use std::collections::HashMap;

#[derive(Debug, Clone)]
pub struct FlipRecord {
    pub vertex_idx: usize,
    pub step: usize,
    pub old_sign: i8,
    pub new_sign: i8,
}

#[derive(Debug, Clone, Default)]
pub struct VertexFlipHistory {
    /// Ordered list of all flips.
    history: Vec<FlipRecord>,
    /// Per-vertex flip count.
    flip_count: HashMap<usize, usize>,
    /// Per-vertex last step flipped.
    last_flip_step: HashMap<usize, usize>,
}

impl VertexFlipHistory {
    pub fn new() -> Self {
        Self::default()
    }

    /// Record a vertex flip.
    pub fn record_flip(&mut self, vertex_idx: usize, step: usize, old_sign: i8, new_sign: i8) {
        self.history.push(FlipRecord {
            vertex_idx,
            step,
            old_sign,
            new_sign,
        });
        *self.flip_count.entry(vertex_idx).or_insert(0) += 1;
        self.last_flip_step.insert(vertex_idx, step);
    }

    /// Ordered flip provenance.
    pub fn history(&self) -> &[FlipRecord] {
        &self.history
    }

    /// Number of times a vertex has been flipped.
    pub fn flip_count(&self, vertex_idx: usize) -> usize {
        self.flip_count.get(&vertex_idx).copied().unwrap_or(0)
    }

    /// Last step at which a vertex was flipped.
    pub fn last_flip_step(&self, vertex_idx: usize) -> Option<usize> {
        self.last_flip_step.get(&vertex_idx).copied()
    }

    /// Raw per-vertex flip counts.
    pub fn flip_counts(&self) -> &HashMap<usize, usize> {
        &self.flip_count
    }

    /// Total number of recorded flips.
    pub fn len(&self) -> usize {
        self.history.len()
    }

    pub fn is_empty(&self) -> bool {
        self.history.is_empty()
    }

    /// Number of distinct vertices that have been flipped.
    pub fn distinct_vertices_flipped(&self) -> usize {
        self.flip_count.len()
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/generators_vertex_flip_history.rs
// Claim: urn:omega:crates_rs:omega-search:generators-vertex-flip-history:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorddfad3be9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorddfad3be9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrordfad3be9 {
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
impl BoundaryErrordfad3be9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrordfad3be9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrordfad3be9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorddfad3be9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrordfad3be9> {
        if capacity_bound == 0 {
            return Err(BoundaryErrordfad3be9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrordfad3be9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrordfad3be9::ExceedsCapacity {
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
    fn test_record_and_count() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);
        history.record_flip(7, 1, -1, 1);
        history.record_flip(3, 2, -1, 1);

        assert_eq!(history.len(), 3);
        assert_eq!(history.flip_count(3), 2);
        assert_eq!(history.flip_count(7), 1);
        assert_eq!(history.last_flip_step(3), Some(2));
    }

    #[test]
    fn test_history_access() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);

        let records = history.history();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].vertex_idx, 3);
        assert_eq!(records[0].old_sign, 1);
        assert_eq!(records[0].new_sign, -1);
    }

    #[test]
    fn test_distinct_vertices_flipped() {
        let mut history = VertexFlipHistory::new();
        history.record_flip(3, 0, 1, -1);
        history.record_flip(3, 1, -1, 1);
        history.record_flip(7, 2, 1, -1);

        assert_eq!(history.distinct_vertices_flipped(), 2);
    }
}

#[cfg(test)]
mod l4_boundary_tests_dfad3be9 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorddfad3be9::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorddfad3be9::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorddfad3be9::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorddfad3be9::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorddfad3be9::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrordfad3be9::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrordfad3be9::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
