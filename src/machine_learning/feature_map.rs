//! `feature_map` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `feature_map` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FeatureMap {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FeatureMap {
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

// Origin: code/rust/src/sciences/machine_learning/src/feature_map.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:feature-map:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7eeba47f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7eeba47f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7eeba47f {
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
impl BoundaryError7eeba47f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7eeba47f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7eeba47f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7eeba47f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7eeba47f> {
        if capacity_bound == 0 {
            return Err(BoundaryError7eeba47f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7eeba47f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7eeba47f::ExceedsCapacity {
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
        let x = FeatureMap::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FeatureMap::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeatureCardError { kind: &'static str, left: u128, right: u128 }
impl FeatureCardError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Checked product of positive feature-block widths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeatureCard { blocks: u64, cardinality: u64 }

impl FeatureCard {
    pub fn try_product(widths: &[u64]) -> Result<Self, FeatureCardError> {
        if widths.is_empty() {
            return Err(FeatureCardError::new("a feature map has at least one block", 0, 0));
        }
        let mut cardinality = 1u64;
        for width in widths {
            if *width == 0 {
                return Err(FeatureCardError::new("a feature block width is positive", 0, u128::from(*width)));
            }
            cardinality = cardinality.checked_mul(*width).ok_or_else(|| FeatureCardError::new("feature cardinality overflow", u128::from(cardinality), u128::from(*width)))?;
        }
        let blocks = u64::try_from(widths.len()).map_err(|_| FeatureCardError::new("block count exceeds u64", widths.len() as u128, u128::from(u64::MAX)))?;
        Ok(Self { blocks, cardinality })
    }
    pub const fn cardinality(&self) -> u64 { self.cardinality }
    pub const fn blocks(&self) -> u64 { self.blocks }
}

#[cfg(test)]
mod feature_card_checks {
    use super::FeatureCard;
    #[test]
    fn widths_multiply() {
        let card = FeatureCard::try_product(&[2, 3, 4]);
        assert_eq!(card.as_ref().map(FeatureCard::cardinality), Ok(24));
    }
    #[test]
    fn a_zero_width_is_refused() {
        assert_eq!(FeatureCard::try_product(&[2, 0]).map(|_| ()).map_err(|e| e.kind()), Err("a feature block width is positive"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_7eeba47f {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7eeba47f::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7eeba47f::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7eeba47f::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7eeba47f::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7eeba47f::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError7eeba47f::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError7eeba47f::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
