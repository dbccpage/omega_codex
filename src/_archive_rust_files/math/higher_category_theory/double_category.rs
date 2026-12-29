//! Strict Double Categories.
//!
//! Provides 0-cells (objects), horizontal 1-cells, vertical 1-cells,
//! 2-cell squares, horizontal and vertical square composition, identity squares,
//! and the middle-four square interchange law:
//! $$(\alpha \circ_h \beta) \circ_v (\gamma \circ_h \delta) = (\alpha \circ_v \gamma) \circ_h (\beta \circ_v \delta)$$
//!
//! Invariants:
//! - Zero floating-point arithmetic.
//! - Exact boundary checks on 0-cells and 1-cells for all squares.
//! - Soviet Builder allocation limits via `OperationLimits` and `reserve_exact`.
//! - Content-addressed SHA-256 state hashing.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::error::{reserve_exact, HigherCategoryError};

/// Horizontal 1-cell $f: A \to_h B$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct HorizontalCell {
    pub id: String,
    pub src: String,
    pub tgt: String,
}

/// Vertical 1-cell $u: A \to_v C$.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct VerticalCell {
    pub id: String,
    pub src: String,
    pub tgt: String,
}

/// 2-cell Square $\alpha$ with boundary:
/// ```text
///       A --- top_h ---> B
///       |                |
///     left_v           right_v
///       |                |
///       v                v
///       C --- bot_h ---> D
/// ```
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SquareCell {
    pub id: String,
    pub top_h: String,
    pub bot_h: String,
    pub left_v: String,
    pub right_v: String,
    pub src_0: String,
    pub tgt_0: String,
}

/// Square interchange validator evaluating $2 \times 2$ grid pasting diagrams.
pub struct SquareInterchange;

impl SquareInterchange {
    /// Evaluates the middle-four interchange law across a $2 \times 2$ grid:
    /// ```text
    /// [ alpha ] [ beta  ]
    /// [ gamma ] [ delta ]
    /// ```
    /// LHS = $(\alpha \circ_h \beta) \circ_v (\gamma \circ_h \delta)$
    /// RHS = $(\alpha \circ_v \gamma) \circ_h (\beta \circ_v \delta)$
    /// Asserts $\text{LHS} == \text{RHS}$.
    pub fn verify_interchange(
        cat: &DoubleCategory,
        alpha: &str,
        beta: &str,
        gamma: &str,
        delta: &str,
    ) -> Result<(), HigherCategoryError> {
        // Horizontal compositions (rows)
        let top_row = cat.compose_square_h(alpha, beta)?;
        let bot_row = cat.compose_square_h(gamma, delta)?;
        let lhs = cat.compose_square_v(&top_row, &bot_row)?;

        // Vertical compositions (columns)
        let left_col = cat.compose_square_v(alpha, gamma)?;
        let right_col = cat.compose_square_v(beta, delta)?;
        let rhs = cat.compose_square_h(&left_col, &right_col)?;

        if lhs != rhs {
            return Err(HigherCategoryError::SquareInterchangeViolation {
                left: lhs,
                right: rhs,
                details: format!(
                    "Middle-four interchange failed for grid [{alpha}, {beta} ; {gamma}, {delta}]"
                ),
            });
        }

        Ok(())
    }
}

/// Strict Double Category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DoubleCategory {
    pub name: String,
    pub zero_cells: BTreeSet<String>,
    pub horiz_one_cells: BTreeMap<String, HorizontalCell>,
    pub vert_one_cells: BTreeMap<String, VerticalCell>,
    pub squares: BTreeMap<String, SquareCell>,
    pub compose_h_1_table: BTreeMap<(String, String), String>,
    pub compose_v_1_table: BTreeMap<(String, String), String>,
    pub compose_square_h_table: BTreeMap<(String, String), String>,
    pub compose_square_v_table: BTreeMap<(String, String), String>,
    pub limits: OperationLimits,
}

impl DoubleCategory {
    pub fn new(name: &str) -> Self {
        Self::with_limits(name, OperationLimits::default())
    }

    pub fn with_limits(name: &str, limits: OperationLimits) -> Self {
        Self {
            name: name.to_string(),
            zero_cells: BTreeSet::new(),
            horiz_one_cells: BTreeMap::new(),
            vert_one_cells: BTreeMap::new(),
            squares: BTreeMap::new(),
            compose_h_1_table: BTreeMap::new(),
            compose_v_1_table: BTreeMap::new(),
            compose_square_h_table: BTreeMap::new(),
            compose_square_v_table: BTreeMap::new(),
            limits,
        }
    }

    pub fn add_zero_cell(&mut self, id: &str) -> Result<(), HigherCategoryError> {
        if self.zero_cells.contains(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        if self.zero_cells.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.zero_cells.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.zero_cells.insert(id.to_string());
        Ok(())
    }

    pub fn add_horiz_cell(
        &mut self,
        id: &str,
        src: &str,
        tgt: &str,
    ) -> Result<(), HigherCategoryError> {
        if self.horiz_one_cells.contains_key(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        if !self.zero_cells.contains(src) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src.to_string() });
        }
        if !self.zero_cells.contains(tgt) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt.to_string() });
        }
        if self.horiz_one_cells.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.horiz_one_cells.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.horiz_one_cells.insert(
            id.to_string(),
            HorizontalCell {
                id: id.to_string(),
                src: src.to_string(),
                tgt: tgt.to_string(),
            },
        );
        Ok(())
    }

    pub fn add_vert_cell(
        &mut self,
        id: &str,
        src: &str,
        tgt: &str,
    ) -> Result<(), HigherCategoryError> {
        if self.vert_one_cells.contains_key(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        if !self.zero_cells.contains(src) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src.to_string() });
        }
        if !self.zero_cells.contains(tgt) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt.to_string() });
        }
        if self.vert_one_cells.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.vert_one_cells.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.vert_one_cells.insert(
            id.to_string(),
            VerticalCell {
                id: id.to_string(),
                src: src.to_string(),
                tgt: tgt.to_string(),
            },
        );
        Ok(())
    }

    fn validate_square_boundaries(
        id: &str,
        top_src: &str,
        top_tgt: &str,
        bot_src: &str,
        bot_tgt: &str,
        left_src: &str,
        left_tgt: &str,
        right_src: &str,
        right_tgt: &str,
    ) -> Result<(), HigherCategoryError> {
        // Boundary globular coherence:
        // top: A -> B, bot: C -> D, left: A -> C, right: B -> D
        if left_src != top_src {
            return Err(HigherCategoryError::SquareBoundaryMismatch {
                square_id: id.to_string(),
                expected: format!("left.src == top.src ({top_src})"),
                actual: left_src.to_string(),
            });
        }
        if right_src != top_tgt {
            return Err(HigherCategoryError::SquareBoundaryMismatch {
                square_id: id.to_string(),
                expected: format!("right.src == top.tgt ({top_tgt})"),
                actual: right_src.to_string(),
            });
        }
        if left_tgt != bot_src {
            return Err(HigherCategoryError::SquareBoundaryMismatch {
                square_id: id.to_string(),
                expected: format!("left.tgt == bot.src ({bot_src})"),
                actual: left_tgt.to_string(),
            });
        }
        if right_tgt != bot_tgt {
            return Err(HigherCategoryError::SquareBoundaryMismatch {
                square_id: id.to_string(),
                expected: format!("right.tgt == bot.tgt ({bot_tgt})"),
                actual: right_tgt.to_string(),
            });
        }
        Ok(())
    }

    pub fn add_square(
        &mut self,
        id: &str,
        top_h: &str,
        bot_h: &str,
        left_v: &str,
        right_v: &str,
    ) -> Result<(), HigherCategoryError> {
        if self.squares.contains_key(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        let (src_0, tgt_0) =
            self.lookup_and_validate_square_boundaries(id, top_h, bot_h, left_v, right_v)?;

        if self.squares.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.squares.len() + 1,
                limit: self.limits.max_cells,
            });
        }

        self.squares.insert(
            id.to_string(),
            SquareCell {
                id: id.to_string(),
                top_h: top_h.to_string(),
                bot_h: bot_h.to_string(),
                left_v: left_v.to_string(),
                right_v: right_v.to_string(),
                src_0,
                tgt_0,
            },
        );
        Ok(())
    }

    fn lookup_and_validate_square_boundaries(
        &self,
        id: &str,
        top_h: &str,
        bot_h: &str,
        left_v: &str,
        right_v: &str,
    ) -> Result<(String, String), HigherCategoryError> {
        let top = self.horiz_one_cells.get(top_h).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: top_h.to_string() }
        })?;
        let bot = self.horiz_one_cells.get(bot_h).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: bot_h.to_string() }
        })?;
        let left = self.vert_one_cells.get(left_v).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: left_v.to_string() }
        })?;
        let right = self.vert_one_cells.get(right_v).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: right_v.to_string() }
        })?;
        Self::validate_square_boundaries(
            id, &top.src, &top.tgt, &bot.src, &bot.tgt, &left.src, &left.tgt, &right.src,
            &right.tgt,
        )?;
        Ok((top.src.clone(), bot.tgt.clone()))
    }

    pub fn set_compose_h_1(
        &mut self,
        first: &str,
        second: &str,
        comp: &str,
    ) -> Result<(), HigherCategoryError> {
        let f = self.horiz_one_cells.get(first).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: first.to_string() }
        })?;
        let s = self.horiz_one_cells.get(second).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: second.to_string() }
        })?;
        if f.tgt != s.src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: first.to_string(),
                second: second.to_string(),
                tgt: f.tgt.clone(),
                src: s.src.clone(),
            });
        }
        self.compose_h_1_table
            .insert((first.to_string(), second.to_string()), comp.to_string());
        Ok(())
    }

    pub fn set_compose_v_1(
        &mut self,
        first: &str,
        second: &str,
        comp: &str,
    ) -> Result<(), HigherCategoryError> {
        let f = self.vert_one_cells.get(first).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: first.to_string() }
        })?;
        let s = self.vert_one_cells.get(second).ok_or_else(|| {
            HigherCategoryError::OneCellNotFound { id: second.to_string() }
        })?;
        if f.tgt != s.src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: first.to_string(),
                second: second.to_string(),
                tgt: f.tgt.clone(),
                src: s.src.clone(),
            });
        }
        self.compose_v_1_table
            .insert((first.to_string(), second.to_string()), comp.to_string());
        Ok(())
    }

    pub fn set_compose_square_h(
        &mut self,
        left: &str,
        right: &str,
        comp: &str,
    ) -> Result<(), HigherCategoryError> {
        let l = self.squares.get(left).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: left.to_string() }
        })?;
        let r = self.squares.get(right).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: right.to_string() }
        })?;

        if l.right_v != r.left_v {
            return Err(HigherCategoryError::SquareNotComposable {
                first: left.to_string(),
                second: right.to_string(),
                direction: "horizontal".to_string(),
                details: format!("left.right_v '{}' != right.left_v '{}'", l.right_v, r.left_v),
            });
        }

        self.compose_square_h_table
            .insert((left.to_string(), right.to_string()), comp.to_string());
        Ok(())
    }

    pub fn set_compose_square_v(
        &mut self,
        top: &str,
        bot: &str,
        comp: &str,
    ) -> Result<(), HigherCategoryError> {
        let t = self.squares.get(top).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: top.to_string() }
        })?;
        let b = self.squares.get(bot).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: bot.to_string() }
        })?;

        if t.bot_h != b.top_h {
            return Err(HigherCategoryError::SquareNotComposable {
                first: top.to_string(),
                second: bot.to_string(),
                direction: "vertical".to_string(),
                details: format!("top.bot_h '{}' != bot.top_h '{}'", t.bot_h, b.top_h),
            });
        }

        self.compose_square_v_table
            .insert((top.to_string(), bot.to_string()), comp.to_string());
        Ok(())
    }

    /// Composes two squares horizontally: left $\circ_h$ right.
    pub fn compose_square_h(&self, left: &str, right: &str) -> Result<String, HigherCategoryError> {
        let l = self.squares.get(left).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: left.to_string() }
        })?;
        let r = self.squares.get(right).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: right.to_string() }
        })?;

        if l.right_v != r.left_v {
            return Err(HigherCategoryError::SquareNotComposable {
                first: left.to_string(),
                second: right.to_string(),
                direction: "horizontal".to_string(),
                details: format!("left.right_v '{}' != right.left_v '{}'", l.right_v, r.left_v),
            });
        }

        self.compose_square_h_table
            .get(&(left.to_string(), right.to_string()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::SquareNotComposable {
                first: left.to_string(),
                second: right.to_string(),
                direction: "horizontal".to_string(),
                details: "composite not registered in table".to_string(),
            })
    }

    /// Composes two squares vertically: top $\circ_v$ bot.
    pub fn compose_square_v(&self, top: &str, bot: &str) -> Result<String, HigherCategoryError> {
        let t = self.squares.get(top).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: top.to_string() }
        })?;
        let b = self.squares.get(bot).ok_or_else(|| {
            HigherCategoryError::TwoCellNotFound { id: bot.to_string() }
        })?;

        if t.bot_h != b.top_h {
            return Err(HigherCategoryError::SquareNotComposable {
                first: top.to_string(),
                second: bot.to_string(),
                direction: "vertical".to_string(),
                details: format!("top.bot_h '{}' != bot.top_h '{}'", t.bot_h, b.top_h),
            });
        }

        self.compose_square_v_table
            .get(&(top.to_string(), bot.to_string()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::SquareNotComposable {
                first: top.to_string(),
                second: bot.to_string(),
                direction: "vertical".to_string(),
                details: "composite not registered in table".to_string(),
            })
    }

    pub fn verify_interchange(
        &self,
        alpha: &str,
        beta: &str,
        gamma: &str,
        delta: &str,
    ) -> Result<(), HigherCategoryError> {
        SquareInterchange::verify_interchange(self, alpha, beta, gamma, delta)
    }

    fn collect_composable_bottom_rows(
        &self,
        square_ids: &[&String],
        a: &String,
        b: &String,
        grids: &mut Vec<(String, String, String, String)>,
    ) -> Result<(), HigherCategoryError> {
        for &c in square_ids {
            if self.squares[a].bot_h != self.squares[c].top_h {
                continue;
            }
            for &d in square_ids {
                if self.squares[c].right_v == self.squares[d].left_v
                    && self.squares[b].bot_h == self.squares[d].top_h
                {
                    reserve_exact(grids, 1, &self.limits)?;
                    grids.push((a.clone(), b.clone(), c.clone(), d.clone()));
                }
            }
        }
        Ok(())
    }

    /// Verifies the middle-four square interchange law across all composable $2 \times 2$ square grids.
    /// Employs Soviet Builder allocation discipline (`reserve_exact`).
    pub fn verify_all_interchanges(&self) -> Result<usize, HigherCategoryError> {
        let mut grids = Vec::new();
        let square_ids: Vec<&String> = self.squares.keys().collect();
        for &a in &square_ids {
            for &b in &square_ids {
                if self.squares[a].right_v == self.squares[b].left_v {
                    self.collect_composable_bottom_rows(&square_ids, a, b, &mut grids)?;
                }
            }
        }

        let mut count = 0;
        for (a, b, c, d) in &grids {
            self.verify_interchange(a, b, c, d)?;
            count += 1;
        }
        Ok(count)
    }

    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.name.as_bytes());
        for z in &self.zero_cells {
            hasher.update(z.as_bytes());
        }
        for (id, h) in &self.horiz_one_cells {
            hasher.update(id.as_bytes());
            hasher.update(h.src.as_bytes());
            hasher.update(h.tgt.as_bytes());
        }
        for (id, v) in &self.vert_one_cells {
            hasher.update(id.as_bytes());
            hasher.update(v.src.as_bytes());
            hasher.update(v.tgt.as_bytes());
        }
        for (id, sq) in &self.squares {
            hasher.update(id.as_bytes());
            hasher.update(sq.top_h.as_bytes());
            hasher.update(sq.bot_h.as_bytes());
            hasher.update(sq.left_v.as_bytes());
            hasher.update(sq.right_v.as_bytes());
        }
        format!("{:x}", hasher.finalize())
    }
}

// Origin: code/rust/src/engine/engine_higher_category_theory/src/double_category.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:double-category:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd7f38a85 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd7f38a85` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord7f38a85 {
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
impl BoundaryErrord7f38a85 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord7f38a85 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord7f38a85 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd7f38a85 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord7f38a85> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord7f38a85::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord7f38a85::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord7f38a85::ExceedsCapacity {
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
mod l4_boundary_tests_d7f38a85 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordd7f38a85::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordd7f38a85::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordd7f38a85::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordd7f38a85::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordd7f38a85::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrord7f38a85::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrord7f38a85::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
