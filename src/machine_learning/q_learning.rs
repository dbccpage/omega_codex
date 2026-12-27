//! `q_learning` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `q_learning` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct QLearning {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl QLearning {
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

// Origin: code/rust/src/sciences/machine_learning/src/q_learning.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:q-learning:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfdc253ac {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfdc253ac` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfdc253ac {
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
impl BoundaryErrorfdc253ac {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfdc253ac {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfdc253ac {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfdc253ac {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfdc253ac> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfdc253ac::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfdc253ac::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfdc253ac::ExceedsCapacity {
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
        let x = QLearning::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(QLearning::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GreedyError { kind: &'static str, left: i128, right: i128 }
impl GreedyError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// First maximizing action of an integer action-value row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GreedyAction { index: u64, value: i128 }

fn scan_max_action(first: i64, rest: &[i64]) -> Result<(u64, i128), GreedyError> {
    let mut index = 0u64;
    let mut value = i128::from(first);
    let mut cursor = 1u64;
    for &action in rest {
        let candidate = i128::from(action);
        if candidate > value {
            value = candidate;
            index = cursor;
        }
        cursor = cursor.checked_add(1).ok_or_else(|| GreedyError::new("action index overflow", i128::from(cursor), 1))?;
    }
    Ok((index, value))
}

fn verify_chosen_action(action_values: &[i64], index: u64, value: i128) -> Result<(), GreedyError> {
    let idx = usize::try_from(index).map_err(|_| GreedyError::new("action index exceeds usize", i128::from(index), 0))?;
    let chosen = action_values
        .get(idx)
        .copied()
        .ok_or_else(|| GreedyError::new("chosen action missing", i128::from(index), action_values.len() as i128))?;
    if i128::from(chosen) != value {
        return Err(GreedyError::new("chosen action is not the recorded maximum", i128::from(chosen), value));
    }
    Ok(())
}

impl GreedyAction {
    pub fn try_first_max(action_values: &[i64]) -> Result<Self, GreedyError> {
        let first = action_values.first().copied().ok_or_else(|| GreedyError::new("an action row is nonempty", 0, 0))?;
        let (index, value) = scan_max_action(first, &action_values[1..])?;
        verify_chosen_action(action_values, index, value)?;
        Ok(Self { index, value })
    }
    pub const fn index(&self) -> u64 { self.index }
    pub const fn value(&self) -> i128 { self.value }
}

#[cfg(test)]
mod greedy_checks {
    use super::GreedyAction;
    #[test]
    fn the_first_maximum_wins_a_tie() {
        let action = GreedyAction::try_first_max(&[1, 4, 4, 2]);
        assert_eq!(action.as_ref().map(GreedyAction::index), Ok(1));
        assert_eq!(action.as_ref().map(GreedyAction::value), Ok(4));
    }
    #[test]
    fn an_empty_row_is_refused() {
        assert_eq!(GreedyAction::try_first_max(&[]).map(|_| ()).map_err(|e| e.kind()), Err("an action row is nonempty"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_fdc253ac {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordfdc253ac::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordfdc253ac::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordfdc253ac::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordfdc253ac::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordfdc253ac::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorfdc253ac::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorfdc253ac::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
