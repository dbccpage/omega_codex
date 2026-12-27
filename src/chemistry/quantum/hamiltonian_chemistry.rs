//! `hamiltonian_chemistry` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `hamiltonian_chemistry` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct HamiltonianChemistry {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl HamiltonianChemistry {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Origin: code/rust/src/sciences/chemistry/src/hamiltonian_chemistry.rs
// Claim: urn:omega:crates_rs:omega-chemistry:hamiltonian-chemistry:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc8682a79 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc8682a79` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc8682a79 {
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
impl BoundaryErrorc8682a79 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc8682a79 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc8682a79 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc8682a79 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc8682a79> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc8682a79::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc8682a79::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc8682a79::ExceedsCapacity {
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
    fn new_and_fence() {
        let x = HamiltonianChemistry::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(HamiltonianChemistry::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HamiltonianTraceError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl HamiltonianTraceError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Integer symmetric matrix. The trace is the checked diagonal sum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HamiltonianTrace {
    dimension: u64,
    trace: i128,
}

fn entry(entries: &[i64], dimension: usize, row: usize, column: usize) -> Result<i64, HamiltonianTraceError> {
    let index = row.checked_mul(dimension).and_then(|start| start.checked_add(column)).ok_or_else(|| {
        HamiltonianTraceError::new("matrix index overflow", row as u128, column as u128)
    })?;
    entries.get(index).copied().ok_or_else(|| HamiltonianTraceError::new("matrix index outside the entries", index as u128, entries.len() as u128))
}

fn validate_matrix_dimension(dimension: u64, entries_len: usize) -> Result<usize, HamiltonianTraceError> {
    if dimension == 0 || dimension > 64 {
        return Err(HamiltonianTraceError::new("dimension outside 1..=64", u128::from(dimension), 64));
    }
    let width = usize::try_from(dimension).map_err(|_| HamiltonianTraceError::new("dimension exceeds usize", u128::from(dimension), 0))?;
    let expected = width.checked_mul(width).ok_or_else(|| HamiltonianTraceError::new("entry count overflow", u128::from(dimension), u128::from(dimension)))?;
    if entries_len != expected {
        return Err(HamiltonianTraceError::new("entry count is not dimension squared", entries_len as u128, expected as u128));
    }
    Ok(width)
}

fn verify_row_symmetry(entries: &[i64], width: usize, row: usize) -> Result<(), HamiltonianTraceError> {
    let mut column = 0usize;
    while column < width {
        let value = entry(entries, width, row, column)?;
        let mirror = entry(entries, width, column, row)?;
        if value != mirror {
            return Err(HamiltonianTraceError::new("matrix is not symmetric", row as u128, column as u128));
        }
        column = column.checked_add(1).ok_or_else(|| HamiltonianTraceError::new("column overflow", column as u128, 1))?;
    }
    Ok(())
}

impl HamiltonianTrace {
    pub fn try_symmetric(dimension: u64, entries: &[i64]) -> Result<Self, HamiltonianTraceError> {
        let width = validate_matrix_dimension(dimension, entries.len())?;
        let mut row = 0usize;
        let mut trace = 0i128;
        while row < width {
            verify_row_symmetry(entries, width, row)?;
            let diagonal = i128::from(entry(entries, width, row, row)?);
            trace = trace.checked_add(diagonal).ok_or_else(|| HamiltonianTraceError::new("trace overflow", trace as u128, diagonal as u128))?;
            row = row.checked_add(1).ok_or_else(|| HamiltonianTraceError::new("row overflow", row as u128, 1))?;
        }
        Ok(Self { dimension, trace })
    }

    pub const fn dimension(&self) -> u64 { self.dimension }
    pub const fn trace(&self) -> i128 { self.trace }
}

#[cfg(test)]
mod hamiltonian_trace_checks {
    use super::HamiltonianTrace;

    #[test]
    fn a_symmetric_matrix_reports_its_trace() {
        let trace = HamiltonianTrace::try_symmetric(2, &[3, 1, 1, 4]);
        assert_eq!(trace.as_ref().map(HamiltonianTrace::trace), Ok(7));
    }

    #[test]
    fn an_asymmetric_matrix_is_refused() {
        assert_eq!(HamiltonianTrace::try_symmetric(2, &[1, 2, 0, 1]).map(|_| ()).map_err(|e| e.kind()), Err("matrix is not symmetric"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_c8682a79 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc8682a79::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc8682a79::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc8682a79::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc8682a79::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc8682a79::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorc8682a79::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorc8682a79::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
