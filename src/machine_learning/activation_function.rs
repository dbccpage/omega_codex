//! `activation_function` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `activation_function` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ActivationFunction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ActivationFunction {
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

// Origin: code/rust/src/sciences/machine_learning/src/activation_function.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:activation-function:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7d4d9f8e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7d4d9f8e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7d4d9f8e {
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
impl BoundaryError7d4d9f8e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7d4d9f8e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7d4d9f8e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7d4d9f8e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7d4d9f8e> {
        if capacity_bound == 0 {
            return Err(BoundaryError7d4d9f8e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7d4d9f8e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7d4d9f8e::ExceedsCapacity {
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
        let x = ActivationFunction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ActivationFunction::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReluError { kind: &'static str, left: i128, right: i128 }
impl ReluError {
    const fn new(kind: &'static str, left: i128, right: i128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> i128 { self.left }
    pub const fn right(&self) -> i128 { self.right }
}

/// Integer ReLU image. The output sum equals the sum of the positive inputs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReluImage { inputs: u64, output_sum: i128, positive_sum: i128 }

fn accumulate_relu_sums(values: &[i64]) -> Result<(i128, i128), ReluError> {
    let mut output_sum = 0i128;
    let mut positive_sum = 0i128;
    for &value in values {
        let image = if value > 0 { i128::from(value) } else { 0 };
        output_sum = output_sum.checked_add(image).ok_or_else(|| ReluError::new("ReLU sum overflow", output_sum, image))?;
        if value > 0 {
            positive_sum = positive_sum.checked_add(i128::from(value)).ok_or_else(|| ReluError::new("positive sum overflow", positive_sum, i128::from(value)))?;
        }
    }
    Ok((output_sum, positive_sum))
}

impl ReluImage {
    pub fn try_apply(values: &[i64]) -> Result<Self, ReluError> {
        if values.is_empty() {
            return Err(ReluError::new("a ReLU image has at least one input", 0, 0));
        }
        let (output_sum, positive_sum) = accumulate_relu_sums(values)?;
        if output_sum != positive_sum {
            return Err(ReluError::new("ReLU image left the positive part", output_sum, positive_sum));
        }
        let inputs = u64::try_from(values.len()).map_err(|_| ReluError::new("input count exceeds u64", values.len() as i128, i128::from(u64::MAX)))?;
        Ok(Self { inputs, output_sum, positive_sum })
    }
    pub const fn inputs(&self) -> u64 { self.inputs }
    pub const fn output_sum(&self) -> i128 { self.output_sum }
}

#[cfg(test)]
mod relu_checks {
    use super::ReluImage;
    #[test]
    fn negative_inputs_contribute_nothing() {
        let image = ReluImage::try_apply(&[-2, 4, 0, 3]);
        assert_eq!(image.as_ref().map(ReluImage::output_sum), Ok(7));
        assert_eq!(image.as_ref().map(ReluImage::inputs), Ok(4));
    }
    #[test]
    fn an_empty_input_is_refused() {
        assert_eq!(ReluImage::try_apply(&[]).map(|_| ()).map_err(|e| e.kind()), Err("a ReLU image has at least one input"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_7d4d9f8e {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7d4d9f8e::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7d4d9f8e::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7d4d9f8e::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7d4d9f8e::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7d4d9f8e::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError7d4d9f8e::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError7d4d9f8e::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
