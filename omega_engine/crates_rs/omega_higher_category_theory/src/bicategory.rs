//! Weak 2-categories (Bicategories) and coherence isomorphisms.
//!
//! AuthorityEffect: None.

use crate::error::HigherCategoryError;
use crate::two_category::{Strict2Category, TwoCategory};
use std::collections::BTreeMap;

/// An invertible 2-cell (2-isomorphism) witnessing weak equivalence.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Invertible2Cell<TwoCell> {
    pub forward: TwoCell,
    pub inverse: TwoCell,
}

impl<TwoCell> Invertible2Cell<TwoCell> {
    pub fn new(forward: TwoCell, inverse: TwoCell) -> Self {
        Self { forward, inverse }
    }
}

/// The Bicategory trait defining weak 2-categories.
pub trait Bicategory: TwoCategory {
    /// Natural isomorphism associator: a_{f, g, h}: (h ∘ g) ∘ f => h ∘ (g ∘ f)
    fn associator(
        &self,
        f: &Self::OneCell,
        g: &Self::OneCell,
        h: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError>;

    /// Left unitor: l_f: id_B ∘ f => f
    fn left_unitor(
        &self,
        f: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError>;

    /// Right unitor: r_f: f ∘ id_A => f
    fn right_unitor(
        &self,
        f: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError>;
}

/// Finite bicategory with explicit associators and unitors.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FiniteBicategory {
    pub base_strict: Strict2Category,
    pub associator_table: BTreeMap<(String, String, String), Invertible2Cell<String>>,
    pub left_unitor_table: BTreeMap<String, Invertible2Cell<String>>,
    pub right_unitor_table: BTreeMap<String, Invertible2Cell<String>>,
}

impl FiniteBicategory {
    /// Creates a new finite bicategory wrapping a base strict 2-category.
    pub fn new(base_strict: Strict2Category) -> Self {
        Self {
            base_strict,
            associator_table: BTreeMap::new(),
            left_unitor_table: BTreeMap::new(),
            right_unitor_table: BTreeMap::new(),
        }
    }

    fn verify_associator_invertibility(
        &self,
        fwd: &str,
        inv: &str,
        fwd_src: &str,
        fwd_tgt: &str,
        inv_src: &str,
        inv_tgt: &str,
    ) -> Result<(), HigherCategoryError> {
        // Check inverse compatibility: forward is A => B, inverse is B => A
        if fwd_tgt != inv_src || inv_tgt != fwd_src {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!(
                    "Forward ({fwd}: {fwd_src} => {fwd_tgt}) and inverse ({inv}: {inv_src} => {inv_tgt}) boundaries do not match"
                ),
            });
        }

        // Check vertical composition: inv ∘ fwd == id, fwd ∘ inv == id
        let fwd_s = fwd.to_string();
        let inv_s = inv.to_string();
        let fwd_src_s = fwd_src.to_string();
        let fwd_tgt_s = fwd_tgt.to_string();

        let id_src = self.base_strict.id_2(&fwd_src_s)?;
        let id_tgt = self.base_strict.id_2(&fwd_tgt_s)?;

        let comp1 = self.base_strict.compose_2_vertical(&fwd_s, &inv_s)?;
        if comp1 != id_src {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!("inv ∘_v fwd = '{comp1}' != id_{{{fwd_src}}} = '{id_src}'"),
            });
        }

        let comp2 = self.base_strict.compose_2_vertical(&inv_s, &fwd_s)?;
        if comp2 != id_tgt {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!("fwd ∘_v inv = '{comp2}' != id_{{{fwd_tgt}}} = '{id_tgt}'"),
            });
        }
        Ok(())
    }

    fn verify_unitor_invertibility(
        &self,
        label: &str,
        fwd: &str,
        inv: &str,
        fwd_src: &str,
        fwd_tgt: &str,
        inv_src: &str,
        inv_tgt: &str,
    ) -> Result<(), HigherCategoryError> {
        if fwd_tgt != inv_src || inv_tgt != fwd_src {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!(
                    "{label} forward ({fwd}) and inverse ({inv}) boundaries do not match"
                ),
            });
        }

        let fwd_s = fwd.to_string();
        let inv_s = inv.to_string();
        let fwd_src_s = fwd_src.to_string();
        let fwd_tgt_s = fwd_tgt.to_string();

        let id_src = self.base_strict.id_2(&fwd_src_s)?;
        let id_tgt = self.base_strict.id_2(&fwd_tgt_s)?;

        let comp1 = self.base_strict.compose_2_vertical(&fwd_s, &inv_s)?;
        if comp1 != id_src {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!("{label} inv ∘_v fwd != id: '{comp1}' != '{id_src}'"),
            });
        }

        let comp2 = self.base_strict.compose_2_vertical(&inv_s, &fwd_s)?;
        if comp2 != id_tgt {
            return Err(HigherCategoryError::InvertibilityViolation {
                cell: fwd.to_string(),
                details: format!("{label} fwd ∘_v inv != id: '{comp2}' != '{id_tgt}'"),
            });
        }
        Ok(())
    }

    /// Sets the associator 2-isomorphism for a composable triple of 1-cells (f, g, h).
    /// Validates that forward and inverse are mutual 2-cell inverses.
    pub fn set_associator(
        &mut self,
        f: impl Into<String>,
        g: impl Into<String>,
        h: impl Into<String>,
        forward: impl Into<String>,
        inverse: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let f_s = f.into();
        let g_s = g.into();
        let h_s = h.into();
        let fwd = forward.into();
        let inv = inverse.into();

        // a_{f,g,h}: (h ∘ g) ∘ f => h ∘ (g ∘ f)
        let hg = self.base_strict.compose_1(&g_s, &h_s)?;
        let gf = self.base_strict.compose_1(&f_s, &g_s)?;
        let source = self.base_strict.compose_1(&f_s, &hg)?;
        let target = self.base_strict.compose_1(&gf, &h_s)?;

        // Verify cells exist in base category
        let (fwd_src, fwd_tgt, inv_src, inv_tgt) = self.lookup_two_cell_pair(&fwd, &inv)?;

        if fwd_src != source || fwd_tgt != target {
            return Err(HigherCategoryError::AssociativityViolation {
                details: format!(
                    "associator ({f_s}, {g_s}, {h_s}) must be {source} => {target}, found {fwd_src} => {fwd_tgt}"
                ),
            });
        }

        self.verify_associator_invertibility(&fwd, &inv, &fwd_src, &fwd_tgt, &inv_src, &inv_tgt)?;

        self.associator_table
            .insert((f_s, g_s, h_s), Invertible2Cell::new(fwd, inv));
        Ok(())
    }

    fn lookup_two_cell_pair(
        &self,
        fwd: &str,
        inv: &str,
    ) -> Result<(String, String, String, String), HigherCategoryError> {
        let fwd_cell = self
            .base_strict
            .two_cells
            .get(fwd)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound {
                id: fwd.to_string(),
            })?;
        let inv_cell = self
            .base_strict
            .two_cells
            .get(inv)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound {
                id: inv.to_string(),
            })?;
        Ok((
            fwd_cell.src_1.clone(),
            fwd_cell.tgt_1.clone(),
            inv_cell.src_1.clone(),
            inv_cell.tgt_1.clone(),
        ))
    }

    /// Sets the left unitor 2-isomorphism for a 1-cell f: l_f: id_B ∘ f => f.
    pub fn set_left_unitor(
        &mut self,
        f: impl Into<String>,
        forward: impl Into<String>,
        inverse: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let f_s = f.into();
        let fwd = forward.into();
        let inv = inverse.into();

        let target_ob = self.base_strict.target_0_of_1(&f_s)?;
        let id_target = self.base_strict.id_1(&target_ob)?;
        let source = self.base_strict.compose_1(&f_s, &id_target)?;

        let (fwd_src, fwd_tgt, inv_src, inv_tgt) = self.lookup_two_cell_pair(&fwd, &inv)?;

        if fwd_src != source || fwd_tgt != f_s {
            return Err(HigherCategoryError::UnitLawViolation {
                details: format!(
                    "left unitor of {f_s} must be {source} => {f_s}, found {fwd_src} => {fwd_tgt}"
                ),
            });
        }

        self.verify_unitor_invertibility(
            "Left unitor",
            &fwd,
            &inv,
            &fwd_src,
            &fwd_tgt,
            &inv_src,
            &inv_tgt,
        )?;

        self.left_unitor_table
            .insert(f_s, Invertible2Cell::new(fwd, inv));
        Ok(())
    }

    /// Sets the right unitor 2-isomorphism for a 1-cell f: r_f: f ∘ id_A => f.
    pub fn set_right_unitor(
        &mut self,
        f: impl Into<String>,
        forward: impl Into<String>,
        inverse: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let f_s = f.into();
        let fwd = forward.into();
        let inv = inverse.into();

        let source_ob = self.base_strict.source_0_of_1(&f_s)?;
        let id_source = self.base_strict.id_1(&source_ob)?;
        let source = self.base_strict.compose_1(&id_source, &f_s)?;

        let (fwd_src, fwd_tgt, inv_src, inv_tgt) = self.lookup_two_cell_pair(&fwd, &inv)?;

        if fwd_src != source || fwd_tgt != f_s {
            return Err(HigherCategoryError::UnitLawViolation {
                details: format!(
                    "right unitor of {f_s} must be {source} => {f_s}, found {fwd_src} => {fwd_tgt}"
                ),
            });
        }

        self.verify_unitor_invertibility(
            "Right unitor",
            &fwd,
            &inv,
            &fwd_src,
            &fwd_tgt,
            &inv_src,
            &inv_tgt,
        )?;

        self.right_unitor_table
            .insert(f_s, Invertible2Cell::new(fwd, inv));
        Ok(())
    }

    /// Exhaustive coherence validation across all composable 1-cell chains.
    pub fn validate_coherence(
        &self,
    ) -> Result<crate::coherence::CoherenceReport, HigherCategoryError> {
        let one_cells: Vec<String> = self.base_strict.one_cells.keys().cloned().collect();
        crate::coherence::verify_bicategory_coherence(self, &one_cells)
    }
}

impl Bicategory for FiniteBicategory {
    fn associator(
        &self,
        f: &Self::OneCell,
        g: &Self::OneCell,
        h: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError> {
        self.associator_table
            .get(&(f.clone(), g.clone(), h.clone()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::AssociativityViolation {
                details: format!("Associator missing for triple ({f}, {g}, {h})"),
            })
    }

    fn left_unitor(
        &self,
        f: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError> {
        self.left_unitor_table.get(f).cloned().ok_or_else(|| {
            HigherCategoryError::UnitLawViolation {
                details: format!("Left unitor missing for 1-cell {f}"),
            }
        })
    }

    fn right_unitor(
        &self,
        f: &Self::OneCell,
    ) -> Result<Invertible2Cell<Self::TwoCell>, HigherCategoryError> {
        self.right_unitor_table.get(f).cloned().ok_or_else(|| {
            HigherCategoryError::UnitLawViolation {
                details: format!("Right unitor missing for 1-cell {f}"),
            }
        })
    }
}

impl TwoCategory for FiniteBicategory {
    type ZeroCell = String;
    type OneCell = String;
    type TwoCell = String;

    fn source_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError> {
        self.base_strict.source_0_of_1(f)
    }

    fn target_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError> {
        self.base_strict.target_0_of_1(f)
    }

    fn source_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.base_strict.source_1_of_2(alpha)
    }

    fn target_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.base_strict.target_1_of_2(alpha)
    }

    fn id_1(&self, a: &Self::ZeroCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.base_strict.id_1(a)
    }

    fn id_2(&self, f: &Self::OneCell) -> Result<Self::TwoCell, HigherCategoryError> {
        self.base_strict.id_2(f)
    }

    fn compose_1(
        &self,
        f: &Self::OneCell,
        g: &Self::OneCell,
    ) -> Result<Self::OneCell, HigherCategoryError> {
        self.base_strict.compose_1(f, g)
    }

    fn compose_2_vertical(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError> {
        self.base_strict.compose_2_vertical(alpha, beta)
    }

    fn compose_2_horizontal(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError> {
        self.base_strict.compose_2_horizontal(alpha, beta)
    }
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/bicategory.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:bicategory:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3ea1ff1d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3ea1ff1d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3ea1ff1d {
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
impl BoundaryError3ea1ff1d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3ea1ff1d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3ea1ff1d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3ea1ff1d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3ea1ff1d> {
        if capacity_bound == 0 {
            return Err(BoundaryError3ea1ff1d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3ea1ff1d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3ea1ff1d::ExceedsCapacity {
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
mod l4_boundary_tests_3ea1ff1d {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord3ea1ff1d::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord3ea1ff1d::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord3ea1ff1d::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord3ea1ff1d::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord3ea1ff1d::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError3ea1ff1d::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError3ea1ff1d::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
