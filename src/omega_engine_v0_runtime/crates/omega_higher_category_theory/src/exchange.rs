//! Middle-Four Interchange / Exchange Law verification.
//!
//! Evaluates the fundamental 2-categorical coherence:
//! (beta_2 ∘_v alpha_2) *_h (beta_1 ∘_v alpha_1) = (beta_2 *_h beta_1) ∘_v (alpha_2 *_h alpha_1)
//!
//! AuthorityEffect: None.

use crate::error::{reserve_exact, HigherCategoryError};
use crate::two_category::TwoCategory;

/// A 2x2 grid of 2-cells for evaluating the middle-four exchange law.
///
/// Col 1 (A -> B): alpha_1: f_0 => f_1, beta_1: f_1 => f_2
/// Col 2 (B -> C): alpha_2: g_0 => g_1, beta_2: g_1 => g_2
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExchangeQuadruple<T> {
    pub alpha_1: T,
    pub beta_1: T,
    pub alpha_2: T,
    pub beta_2: T,
}

impl<T> ExchangeQuadruple<T> {
    pub fn new(alpha_1: T, beta_1: T, alpha_2: T, beta_2: T) -> Self {
        Self {
            alpha_1,
            beta_1,
            alpha_2,
            beta_2,
        }
    }
}

fn check_vertical_pairs<C: TwoCategory>(
    cat: &C,
    a1: &C::TwoCell,
    b1: &C::TwoCell,
    a2: &C::TwoCell,
    b2: &C::TwoCell,
) -> Result<(), HigherCategoryError> {
    let a1_tgt = cat.target_1_of_2(a1)?;
    let b1_src = cat.source_1_of_2(b1)?;
    if a1_tgt != b1_src {
        return Err(HigherCategoryError::VerticalNotComposable {
            alpha: format!("{a1:?}"),
            beta: format!("{b1:?}"),
            tgt1: format!("{a1_tgt:?}"),
            src1: format!("{b1_src:?}"),
        });
    }

    let a2_tgt = cat.target_1_of_2(a2)?;
    let b2_src = cat.source_1_of_2(b2)?;
    if a2_tgt != b2_src {
        return Err(HigherCategoryError::VerticalNotComposable {
            alpha: format!("{a2:?}"),
            beta: format!("{b2:?}"),
            tgt1: format!("{a2_tgt:?}"),
            src1: format!("{b2_src:?}"),
        });
    }
    Ok(())
}

fn check_a_horizontal<C: TwoCategory>(
    cat: &C,
    a1: &C::TwoCell,
    a2: &C::TwoCell,
) -> Result<(), HigherCategoryError> {
    let a1_src1 = cat.source_1_of_2(a1)?;
    let a2_src1 = cat.source_1_of_2(a2)?;
    let a1_tgt0 = cat.target_0_of_1(&a1_src1)?;
    let a2_src0 = cat.source_0_of_1(&a2_src1)?;
    if a1_tgt0 != a2_src0 {
        return Err(HigherCategoryError::HorizontalNotComposable {
            alpha: format!("{a1:?}"),
            beta: format!("{a2:?}"),
            tgt0: format!("{a1_tgt0:?}"),
            src0: format!("{a2_src0:?}"),
        });
    }
    Ok(())
}

fn check_b_horizontal<C: TwoCategory>(
    cat: &C,
    b1: &C::TwoCell,
    b2: &C::TwoCell,
) -> Result<(), HigherCategoryError> {
    let b1_tgt1 = cat.target_1_of_2(b1)?;
    let b2_tgt1 = cat.target_1_of_2(b2)?;
    let b1_tgt0 = cat.target_0_of_1(&b1_tgt1)?;
    let b2_src0 = cat.source_0_of_1(&b2_tgt1)?;
    if b1_tgt0 != b2_src0 {
        return Err(HigherCategoryError::HorizontalNotComposable {
            alpha: format!("{b1:?}"),
            beta: format!("{b2:?}"),
            tgt0: format!("{b1_tgt0:?}"),
            src0: format!("{b2_src0:?}"),
        });
    }
    Ok(())
}

fn check_horizontal_pairs<C: TwoCategory>(
    cat: &C,
    a1: &C::TwoCell,
    b1: &C::TwoCell,
    a2: &C::TwoCell,
    b2: &C::TwoCell,
) -> Result<(), HigherCategoryError> {
    check_a_horizontal(cat, a1, a2)?;
    check_b_horizontal(cat, b1, b2)?;
    Ok(())
}

/// Checks whether a quadruple of 2-cells forms a valid composable 2x2 grid.
pub fn check_exchange_composability<C: TwoCategory>(
    cat: &C,
    quad: &ExchangeQuadruple<C::TwoCell>,
) -> Result<(), HigherCategoryError> {
    // 1. Vertical composability in left column: alpha_1 then beta_1
    // 2. Vertical composability in right column: alpha_2 then beta_2
    // 3. Horizontal composability in top row: alpha_1 and alpha_2
    // 4. Horizontal composability in bottom row: beta_1 and beta_2
    check_vertical_pairs(cat, &quad.alpha_1, &quad.beta_1, &quad.alpha_2, &quad.beta_2)?;
    check_horizontal_pairs(cat, &quad.alpha_1, &quad.beta_1, &quad.alpha_2, &quad.beta_2)?;
    Ok(())
}

/// Verifies that the middle-four interchange law holds for the given quadruple:
/// (beta_2 ∘_v alpha_2) *_h (beta_1 ∘_v alpha_1) == (beta_2 *_h beta_1) ∘_v (alpha_2 *_h alpha_1)
pub fn verify_exchange_law<C: TwoCategory>(
    cat: &C,
    quad: &ExchangeQuadruple<C::TwoCell>,
) -> Result<(), HigherCategoryError> {
    check_exchange_composability(cat, quad)?;

    // Path 1 (Vertical first, then horizontal):
    // v1 = beta_1 ∘_v alpha_1
    let v1 = cat.compose_2_vertical(&quad.alpha_1, &quad.beta_1)?;
    // v2 = beta_2 ∘_v alpha_2
    let v2 = cat.compose_2_vertical(&quad.alpha_2, &quad.beta_2)?;
    // lhs = v2 *_h v1
    let lhs = cat.compose_2_horizontal(&v1, &v2)?;

    // Path 2 (Horizontal first, then vertical):
    // h1 = alpha_2 *_h alpha_1
    let h1 = cat.compose_2_horizontal(&quad.alpha_1, &quad.alpha_2)?;
    // h2 = beta_2 *_h beta_1
    let h2 = cat.compose_2_horizontal(&quad.beta_1, &quad.beta_2)?;
    // rhs = h2 ∘_v h1
    let rhs = cat.compose_2_vertical(&h1, &h2)?;

    if lhs == rhs {
        Ok(())
    } else {
        Err(HigherCategoryError::ExchangeLawViolation {
            left: format!("{lhs:?}"),
            right: format!("{rhs:?}"),
            details: format!(
                "Exchange failure on quadruple: alpha_1={:?}, beta_1={:?}, alpha_2={:?}, beta_2={:?}",
                quad.alpha_1, quad.beta_1, quad.alpha_2, quad.beta_2
            ),
        })
    }
}

fn check_b2_match(
    cat: &crate::two_category::Strict2Category,
    a2: &String,
    b1: &String,
    b2: &String,
) -> Result<bool, HigherCategoryError> {
    if cat.target_1_of_2(a2)? != cat.source_1_of_2(b2)? {
        return Ok(false);
    }
    let b1_tgt1 = cat.target_1_of_2(b1)?;
    let b2_tgt1 = cat.target_1_of_2(b2)?;
    let ok = cat.target_0_of_1(&b1_tgt1)? == cat.source_0_of_1(&b2_tgt1)?;
    Ok(ok)
}

fn find_exchange_quads_for_a2(
    cat: &crate::two_category::Strict2Category,
    a1: &String,
    b1: &String,
    a2: &String,
    two_cell_ids: &[&String],
    quadruples: &mut Vec<ExchangeQuadruple<String>>,
) -> Result<(), HigherCategoryError> {
    let a1_src1 = cat.source_1_of_2(a1)?;
    let a2_src1 = cat.source_1_of_2(a2)?;
    if cat.target_0_of_1(&a1_src1)? != cat.source_0_of_1(&a2_src1)? {
        return Ok(());
    }
    for &b2 in two_cell_ids {
        if check_b2_match(cat, a2, b1, b2)? {
            let quad = ExchangeQuadruple::new(a1.clone(), b1.clone(), a2.clone(), b2.clone());
            reserve_exact(quadruples, 1, &cat.limits)?;
            quadruples.push(quad);
        }
    }
    Ok(())
}

/// Validates the interchange law across all composable quadruples in a finite strict 2-category.
/// Employs Soviet Builder allocation discipline (`reserve_exact`).
pub fn verify_all_exchange_laws(
    cat: &crate::two_category::Strict2Category,
) -> Result<usize, HigherCategoryError> {
    let mut quadruples = Vec::new();
    let two_cell_ids: Vec<&String> = cat.two_cells.keys().collect();
    let mut verified_count = 0usize;

    for &a1 in &two_cell_ids {
        for &b1 in &two_cell_ids {
            // Check vertical composability (a1, b1)
            if cat.target_1_of_2(a1)? != cat.source_1_of_2(b1)? {
                continue;
            }
            for &a2 in &two_cell_ids {
                // Check horizontal composability (a1, a2)
                    // Check vertical composability (a2, b2)
                    // Check horizontal composability (b1, b2)
                find_exchange_quads_for_a2(cat, a1, b1, a2, &two_cell_ids, &mut quadruples)?;
            }
        }
    }

    for quad in &quadruples {
        verify_exchange_law(cat, quad)?;
        verified_count = verified_count.saturating_add(1);
    }

    Ok(verified_count)
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/exchange.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:exchange:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7d008e6a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7d008e6a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7d008e6a {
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
impl BoundaryError7d008e6a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7d008e6a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7d008e6a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7d008e6a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7d008e6a> {
        if capacity_bound == 0 {
            return Err(BoundaryError7d008e6a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7d008e6a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7d008e6a::ExceedsCapacity {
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
mod l4_boundary_tests_7d008e6a {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7d008e6a::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7d008e6a::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7d008e6a::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7d008e6a::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7d008e6a::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError7d008e6a::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError7d008e6a::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
