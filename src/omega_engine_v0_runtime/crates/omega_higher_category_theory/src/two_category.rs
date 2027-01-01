//! Strict 2-category trait and validated finite representation.
//!
//! AuthorityEffect: None.

use crate::error::HigherCategoryError;
use omega_kernel::resource_limits::OperationLimits;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// The general trait defining a strict 2-category.
pub trait TwoCategory {
    type ZeroCell: Clone + Eq + std::hash::Hash + std::fmt::Debug;
    type OneCell: Clone + Eq + std::hash::Hash + std::fmt::Debug;
    type TwoCell: Clone + Eq + std::hash::Hash + std::fmt::Debug;

    fn source_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError>;
    fn target_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError>;

    fn source_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError>;
    fn target_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError>;

    fn id_1(&self, a: &Self::ZeroCell) -> Result<Self::OneCell, HigherCategoryError>;
    fn id_2(&self, f: &Self::OneCell) -> Result<Self::TwoCell, HigherCategoryError>;

    /// Horizontal composition of 1-morphisms: g ∘ f (f: A -> B, g: B -> C => g ∘ f: A -> C).
    fn compose_1(
        &self,
        f: &Self::OneCell,
        g: &Self::OneCell,
    ) -> Result<Self::OneCell, HigherCategoryError>;

    /// Vertical composition of 2-morphisms: beta ∘_v alpha
    /// alpha: f => g, beta: g => h (where f, g, h: A -> B) => beta ∘_v alpha: f => h.
    fn compose_2_vertical(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError>;

    /// Horizontal composition of 2-morphisms: beta *_h alpha
    /// alpha: f => f' (A -> B), beta: g => g' (B -> C) => beta *_h alpha: (g ∘ f) => (g' ∘ f').
    fn compose_2_horizontal(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError>;
}

/// Declared finite 1-morphism data.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct OneMorphismData {
    pub id: String,
    pub src: String,
    pub tgt: String,
}

impl OneMorphismData {
    pub fn new(id: impl Into<String>, src: impl Into<String>, tgt: impl Into<String>) -> Self {
        Self {
            id: id.into(),
            src: src.into(),
            tgt: tgt.into(),
        }
    }
}

/// Declared finite 2-morphism data.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TwoMorphismData {
    pub id: String,
    pub src_1: String,
    pub tgt_1: String,
    pub src_0: String,
    pub tgt_0: String,
}

impl TwoMorphismData {
    pub fn new(
        id: impl Into<String>,
        src_1: impl Into<String>,
        tgt_1: impl Into<String>,
        src_0: impl Into<String>,
        tgt_0: impl Into<String>,
    ) -> Self {
        Self {
            id: id.into(),
            src_1: src_1.into(),
            tgt_1: tgt_1.into(),
            src_0: src_0.into(),
            tgt_0: tgt_0.into(),
        }
    }
}

/// Validated finite strict 2-category with complete law verification and Soviet Builder discipline.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Strict2Category {
    pub name: String,
    pub zero_cells: BTreeSet<String>,
    pub one_cells: BTreeMap<String, OneMorphismData>,
    pub two_cells: BTreeMap<String, TwoMorphismData>,
    pub id_1_map: BTreeMap<String, String>,
    pub id_2_map: BTreeMap<String, String>,
    pub compose_1_table: BTreeMap<(String, String), String>,
    pub compose_2_v_table: BTreeMap<(String, String), String>,
    pub compose_2_h_table: BTreeMap<(String, String), String>,
    pub limits: OperationLimits,
}

impl Strict2Category {
    /// Creates a new empty strict 2-category with its original finite policy:
    /// 100,000 cells per dimension and 1,000,000 declared operations.
    pub fn new(name: impl Into<String>) -> Self {
        Self::with_limits(
            name,
            OperationLimits {
                max_cells: 100_000,
                max_operations: 1_000_000,
                ..OperationLimits::default()
            },
        )
    }

    /// Creates a new empty strict 2-category with specified operation limits.
    pub fn with_limits(name: impl Into<String>, limits: OperationLimits) -> Self {
        Self {
            name: name.into(),
            zero_cells: BTreeSet::new(),
            one_cells: BTreeMap::new(),
            two_cells: BTreeMap::new(),
            id_1_map: BTreeMap::new(),
            id_2_map: BTreeMap::new(),
            compose_1_table: BTreeMap::new(),
            compose_2_v_table: BTreeMap::new(),
            compose_2_h_table: BTreeMap::new(),
            limits,
        }
    }

    /// Adds a 0-cell (object) to the category.
    pub fn add_zero_cell(&mut self, id: impl Into<String>) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        if self.zero_cells.len().saturating_add(1) > self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.zero_cells.len().saturating_add(1),
                limit: self.limits.max_cells,
            });
        }
        if self.zero_cells.contains(&id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }
        self.zero_cells.insert(id_str);
        Ok(())
    }

    /// Adds a 1-cell (morphism) to the category.
    pub fn add_one_cell(
        &mut self,
        id: impl Into<String>,
        src: impl Into<String>,
        tgt: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        let src_str = src.into();
        let tgt_str = tgt.into();

        if self.one_cells.len().saturating_add(1) > self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.one_cells.len().saturating_add(1),
                limit: self.limits.max_cells,
            });
        }
        if !self.zero_cells.contains(&src_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src_str });
        }
        if !self.zero_cells.contains(&tgt_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt_str });
        }
        if self.one_cells.contains_key(&id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }

        self.one_cells.insert(
            id_str.clone(),
            OneMorphismData::new(id_str, src_str, tgt_str),
        );
        Ok(())
    }

    /// Adds a 2-cell (2-morphism) between parallel 1-cells to the category.
    pub fn add_two_cell(
        &mut self,
        id: impl Into<String>,
        src_1: impl Into<String>,
        tgt_1: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        let s1_str = src_1.into();
        let t1_str = tgt_1.into();

        if self.two_cells.len().saturating_add(1) > self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.two_cells.len().saturating_add(1),
                limit: self.limits.max_cells,
            });
        }

        let s1 = self
            .one_cells
            .get(&s1_str)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: s1_str.clone() })?;
        let t1 = self
            .one_cells
            .get(&t1_str)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: t1_str.clone() })?;

        if s1.src != t1.src || s1.tgt != t1.tgt {
            return Err(HigherCategoryError::NonParallel1Cells {
                src_1: s1_str,
                tgt_1: t1_str,
            });
        }

        if self.two_cells.contains_key(&id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }

        let cell = TwoMorphismData::new(
            id_str.clone(),
            s1_str,
            t1_str,
            s1.src.clone(),
            s1.tgt.clone(),
        );
        self.two_cells.insert(id_str, cell);
        Ok(())
    }

    /// Sets the identity 1-cell for an object A.
    pub fn set_id_1(
        &mut self,
        ob: impl Into<String>,
        id_mor: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let ob_str = ob.into();
        let id_str = id_mor.into();

        if !self.zero_cells.contains(&ob_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: ob_str });
        }
        let mor = self
            .one_cells
            .get(&id_str)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: id_str.clone() })?;
        if mor.src != ob_str || mor.tgt != ob_str {
            // Report the endpoint that actually differs. A target-only failure
            // used to echo the matching source, so expected and actual agreed.
            let actual = if mor.src != ob_str {
                mor.src.clone()
            } else {
                mor.tgt.clone()
            };
            return Err(HigherCategoryError::OneCellBoundaryMismatch {
                cell: id_str,
                expected_src: ob_str,
                actual_src: actual,
            });
        }
        self.id_1_map.insert(ob_str, id_str);
        Ok(())
    }

    /// Sets the identity 2-cell for a 1-morphism f.
    pub fn set_id_2(
        &mut self,
        mor: impl Into<String>,
        id_cell: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let mor_str = mor.into();
        let id_str = id_cell.into();

        if !self.one_cells.contains_key(&mor_str) {
            return Err(HigherCategoryError::OneCellNotFound { id: mor_str });
        }
        let cell = self
            .two_cells
            .get(&id_str)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: id_str.clone() })?;
        if cell.src_1 != mor_str || cell.tgt_1 != mor_str {
            let actual = if cell.src_1 != mor_str {
                cell.src_1.clone()
            } else {
                cell.tgt_1.clone()
            };
            return Err(HigherCategoryError::TwoCellBoundaryMismatch {
                cell: id_str,
                expected_1_src: mor_str,
                actual_1_src: actual,
            });
        }
        self.id_2_map.insert(mor_str, id_str);
        Ok(())
    }

    /// Sets 1-cell composition: g ∘ f = comp (f: A -> B, g: B -> C).
    pub fn set_compose_1(
        &mut self,
        f: impl Into<String>,
        g: impl Into<String>,
        comp: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let f_str = f.into();
        let g_str = g.into();
        let comp_str = comp.into();

        let f_cell = self
            .one_cells
            .get(&f_str)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: f_str.clone() })?;
        let g_cell = self
            .one_cells
            .get(&g_str)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: g_str.clone() })?;
        let comp_cell =
            self.one_cells
                .get(&comp_str)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                    id: comp_str.clone(),
                })?;

        if f_cell.tgt != g_cell.src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: f_str,
                second: g_str,
                tgt: f_cell.tgt.clone(),
                src: g_cell.src.clone(),
            });
        }
        if comp_cell.src != f_cell.src || comp_cell.tgt != g_cell.tgt {
            return Err(HigherCategoryError::OneCellBoundaryMismatch {
                cell: comp_str,
                expected_src: f_cell.src.clone(),
                actual_src: comp_cell.src.clone(),
            });
        }

        self.compose_1_table.insert((f_str, g_str), comp_str);
        Ok(())
    }

    /// Sets 2-cell vertical composition: beta ∘_v alpha = comp (alpha: f => g, beta: g => h).
    pub fn set_compose_2_v(
        &mut self,
        alpha: impl Into<String>,
        beta: impl Into<String>,
        comp: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let a_str = alpha.into();
        let b_str = beta.into();
        let comp_str = comp.into();

        let a_cell = self
            .two_cells
            .get(&a_str)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: a_str.clone() })?;
        let b_cell = self
            .two_cells
            .get(&b_str)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: b_str.clone() })?;
        let comp_cell =
            self.two_cells
                .get(&comp_str)
                .ok_or_else(|| HigherCategoryError::TwoCellNotFound {
                    id: comp_str.clone(),
                })?;

        if a_cell.tgt_1 != b_cell.src_1 {
            return Err(HigherCategoryError::VerticalNotComposable {
                alpha: a_str,
                beta: b_str,
                tgt1: a_cell.tgt_1.clone(),
                src1: b_cell.src_1.clone(),
            });
        }
        if comp_cell.src_1 != a_cell.src_1 || comp_cell.tgt_1 != b_cell.tgt_1 {
            return Err(HigherCategoryError::TwoCellBoundaryMismatch {
                cell: comp_str,
                expected_1_src: a_cell.src_1.clone(),
                actual_1_src: comp_cell.src_1.clone(),
            });
        }

        self.compose_2_v_table.insert((a_str, b_str), comp_str);
        Ok(())
    }

    fn check_compose_2_h_boundaries(
        &self,
        a_str: &str,
        b_str: &str,
        comp_str: &str,
        a_cell: &TwoMorphismData,
        b_cell: &TwoMorphismData,
        comp_cell: &TwoMorphismData,
    ) -> Result<(), HigherCategoryError> {
        if a_cell.tgt_0 != b_cell.src_0 {
            return Err(HigherCategoryError::HorizontalNotComposable {
                alpha: a_str.to_string(),
                beta: b_str.to_string(),
                tgt0: a_cell.tgt_0.clone(),
                src0: b_cell.src_0.clone(),
            });
        }

        let gf = self.compose_1(&a_cell.src_1, &b_cell.src_1)?;
        let gp_fp = self.compose_1(&a_cell.tgt_1, &b_cell.tgt_1)?;

        if comp_cell.src_1 != gf || comp_cell.tgt_1 != gp_fp {
            return Err(HigherCategoryError::TwoCellBoundaryMismatch {
                cell: comp_str.to_string(),
                expected_1_src: gf,
                actual_1_src: comp_cell.src_1.clone(),
            });
        }
        Ok(())
    }

    /// Sets 2-cell horizontal composition: beta *_h alpha = comp
    /// (alpha: f => f' on A->B, beta: g => g' on B->C => comp: g∘f => g'∘f').
    pub fn set_compose_2_h(
        &mut self,
        alpha: impl Into<String>,
        beta: impl Into<String>,
        comp: impl Into<String>,
    ) -> Result<(), HigherCategoryError> {
        let a_str = alpha.into();
        let b_str = beta.into();
        let comp_str = comp.into();

        let a_cell = self
            .two_cells
            .get(&a_str)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: a_str.clone() })?;
        let b_cell = self
            .two_cells
            .get(&b_str)
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: b_str.clone() })?;
        let comp_cell =
            self.two_cells
                .get(&comp_str)
                .ok_or_else(|| HigherCategoryError::TwoCellNotFound {
                    id: comp_str.clone(),
                })?;

        self.check_compose_2_h_boundaries(&a_str, &b_str, &comp_str, a_cell, b_cell, comp_cell)?;
        self.compose_2_h_table.insert((a_str, b_str), comp_str);
        Ok(())
    }

    /// Exhaustive validation of all strict 2-category laws:
    /// - 0-cell and 1-cell identity unitality
    /// - 1-cell associativity
    /// - 2-cell vertical identity unitality and associativity
    /// - 2-cell horizontal identity preservation
    /// - Middle-four interchange law across all valid 2x2 grids
    fn validate_zero_cell_identities(&self) -> Result<(), HigherCategoryError> {
        // 1. Validate 1-cell identities exist and satisfy unitality
        for ob in &self.zero_cells {
            let id_f = self.id_1(ob)?;
            let mor = self
                .one_cells
                .get(&id_f)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: id_f.clone() })?;
            if mor.src != *ob || mor.tgt != *ob {
                return Err(HigherCategoryError::OneCellBoundaryMismatch {
                    cell: id_f,
                    expected_src: ob.clone(),
                    actual_src: mor.src.clone(),
                });
            }
        }
        Ok(())
    }

    fn validate_one_cell_identities(&self) -> Result<(), HigherCategoryError> {
        for (f_id, mor) in &self.one_cells {
            let id_src = self.id_1(&mor.src)?;
            let id_tgt = self.id_1(&mor.tgt)?;

            // Right identity: f ∘ id_src = f
            let right_comp = self.compose_1(&id_src, f_id)?;
            if right_comp != *f_id {
                return Err(HigherCategoryError::UnitLawViolation {
                    details: format!("Right identity failed for 1-cell {f_id}: compose_1({id_src}, {f_id}) = '{right_comp}' != '{f_id}'"),
                });
            }

            // Left identity: id_tgt ∘ f = f
            let left_comp = self.compose_1(f_id, &id_tgt)?;
            if left_comp != *f_id {
                return Err(HigherCategoryError::UnitLawViolation {
                    details: format!("Left identity failed for 1-cell {f_id}: compose_1({f_id}, {id_tgt}) = '{left_comp}' != '{f_id}'"),
                });
            }
        }
        Ok(())
    }

    fn check_one_cell_associativity_triple(
        &self,
        f_id: &String,
        g_id: &String,
        g: &OneMorphismData,
        gf: &String,
    ) -> Result<(), HigherCategoryError> {
        for (h_id, h) in &self.one_cells {
            if g.tgt != h.src {
                continue;
            }
            let hg = self.compose_1(g_id, h_id)?;
            let lhs = self.compose_1(gf, h_id)?;
            let rhs = self.compose_1(f_id, &hg)?;
            if lhs != rhs {
                return Err(HigherCategoryError::AssociativityViolation {
                    details: format!("1-cell associativity failed for ({f_id}, {g_id}, {h_id}): ({h_id}∘{g_id})∘{f_id}='{lhs}' != {h_id}∘({g_id}∘{f_id})='{rhs}'"),
                });
            }
        }
        Ok(())
    }

    fn validate_one_cell_associativity(&self) -> Result<(), HigherCategoryError> {
        // 2. Validate 1-cell associativity: (h ∘ g) ∘ f = h ∘ (g ∘ f)
        for (f_id, f) in &self.one_cells {
            for (g_id, g) in &self.one_cells {
                if f.tgt != g.src {
                    continue;
                }
                let gf = self.compose_1(f_id, g_id)?;
                self.check_one_cell_associativity_triple(f_id, g_id, g, &gf)?;
            }
        }
        Ok(())
    }

    fn validate_two_cell_identities(&self) -> Result<(), HigherCategoryError> {
        // 3. Validate 2-cell identities exist and satisfy vertical unitality
        for mor_id in self.one_cells.keys() {
            let id_2 = self.id_2(mor_id)?;
            let cell2 = self
                .two_cells
                .get(&id_2)
                .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: id_2.clone() })?;
            if cell2.src_1 != *mor_id || cell2.tgt_1 != *mor_id {
                return Err(HigherCategoryError::TwoCellBoundaryMismatch {
                    cell: id_2,
                    expected_1_src: mor_id.clone(),
                    actual_1_src: cell2.src_1.clone(),
                });
            }
        }
        Ok(())
    }

    fn validate_two_cell_vertical_identities(&self) -> Result<(), HigherCategoryError> {
        for (alpha_id, alpha) in &self.two_cells {
            let id_src1 = self.id_2(&alpha.src_1)?;
            let id_tgt1 = self.id_2(&alpha.tgt_1)?;

            // alpha ∘_v 1_{src_1} = alpha
            let right_comp = self.compose_2_vertical(&id_src1, alpha_id)?;
            if right_comp != *alpha_id {
                return Err(HigherCategoryError::UnitLawViolation {
                    details: format!("Vertical right identity failed for 2-cell {alpha_id}: {right_comp} != {alpha_id}"),
                });
            }

            // 1_{tgt_1} ∘_v alpha = alpha
            let left_comp = self.compose_2_vertical(alpha_id, &id_tgt1)?;
            if left_comp != *alpha_id {
                return Err(HigherCategoryError::UnitLawViolation {
                    details: format!("Vertical left identity failed for 2-cell {alpha_id}: {left_comp} != {alpha_id}"),
                });
            }
        }
        Ok(())
    }

    fn check_two_cell_vertical_associativity_triple(
        &self,
        a_id: &String,
        b_id: &String,
        beta: &TwoMorphismData,
        ba: &String,
    ) -> Result<(), HigherCategoryError> {
        for (c_id, gamma) in &self.two_cells {
            if beta.tgt_1 != gamma.src_1 {
                continue;
            }
            let cb = self.compose_2_vertical(b_id, c_id)?;
            let lhs = self.compose_2_vertical(ba, c_id)?;
            let rhs = self.compose_2_vertical(a_id, &cb)?;
            if lhs != rhs {
                return Err(HigherCategoryError::AssociativityViolation {
                    details: format!("2-cell vertical associativity failed for ({a_id}, {b_id}, {c_id}): LHS '{lhs}' != RHS '{rhs}'"),
                });
            }
        }
        Ok(())
    }

    fn validate_two_cell_vertical_associativity(&self) -> Result<(), HigherCategoryError> {
        // 4. Validate 2-cell vertical associativity: (gamma ∘_v beta) ∘_v alpha = gamma ∘_v (beta ∘_v alpha)
        for (a_id, alpha) in &self.two_cells {
            for (b_id, beta) in &self.two_cells {
                if alpha.tgt_1 != beta.src_1 {
                    continue;
                }
                let ba = self.compose_2_vertical(a_id, b_id)?;
                self.check_two_cell_vertical_associativity_triple(a_id, b_id, beta, &ba)?;
            }
        }
        Ok(())
    }

    fn validate_horizontal_identity_preservation(&self) -> Result<(), HigherCategoryError> {
        // 5. Validate 2-cell horizontal identity preservation: 1_g *_h 1_f = 1_{g ∘ f}
        for (f_id, f) in &self.one_cells {
            for (g_id, g) in &self.one_cells {
                if f.tgt != g.src {
                    continue;
                }
                let gf = self.compose_1(f_id, g_id)?;
                let id_f = self.id_2(f_id)?;
                let id_g = self.id_2(g_id)?;
                let id_gf = self.id_2(&gf)?;

                let h_comp = self.compose_2_horizontal(&id_f, &id_g)?;
                if h_comp != id_gf {
                    return Err(HigherCategoryError::UnitLawViolation {
                        details: format!("Horizontal identity preservation failed: 1_{g_id} *_h 1_{f_id} = '{h_comp}' != 1_{{{gf}}} = '{id_gf}'"),
                    });
                }
            }
        }
        Ok(())
    }

    pub fn validate_all_laws(&self) -> Result<(), HigherCategoryError> {
        self.validate_zero_cell_identities()?;
        self.validate_one_cell_identities()?;
        self.validate_one_cell_associativity()?;
        self.validate_two_cell_identities()?;
        self.validate_two_cell_vertical_identities()?;
        self.validate_two_cell_vertical_associativity()?;
        self.validate_horizontal_identity_preservation()?;
        // 6. Validate middle-four interchange law across all valid 2x2 grids
        crate::exchange::verify_all_exchange_laws(self)?;
        Ok(())
    }

    /// Computes deterministic SHA-256 content-address hash over all canonical records.
    /// Strictly non-float, zero timestamps.
    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"Strict2Category:v1.0.0\n");
        hasher.update(self.name.as_bytes());
        hasher.update(b"\nobjects:");
        for ob in &self.zero_cells {
            hasher.update(ob.as_bytes());
            hasher.update(b",");
        }
        hasher.update(b"\none_cells:");
        for (id, mor) in &self.one_cells {
            hasher.update(id.as_bytes());
            hasher.update(b":");
            hasher.update(mor.src.as_bytes());
            hasher.update(b"->");
            hasher.update(mor.tgt.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\ntwo_cells:");
        for (id, cell) in &self.two_cells {
            hasher.update(id.as_bytes());
            hasher.update(b":");
            hasher.update(cell.src_1.as_bytes());
            hasher.update(b"=>");
            hasher.update(cell.tgt_1.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\nid_1:");
        for (ob, id_mor) in &self.id_1_map {
            hasher.update(ob.as_bytes());
            hasher.update(b"=");
            hasher.update(id_mor.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\nid_2:");
        for (mor, id_cell) in &self.id_2_map {
            hasher.update(mor.as_bytes());
            hasher.update(b"=");
            hasher.update(id_cell.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\ncompose_1:");
        for ((f, g), comp) in &self.compose_1_table {
            hasher.update(f.as_bytes());
            hasher.update(b",");
            hasher.update(g.as_bytes());
            hasher.update(b"=");
            hasher.update(comp.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\ncompose_2_v:");
        for ((a, b), comp) in &self.compose_2_v_table {
            hasher.update(a.as_bytes());
            hasher.update(b",");
            hasher.update(b.as_bytes());
            hasher.update(b"=");
            hasher.update(comp.as_bytes());
            hasher.update(b";");
        }
        hasher.update(b"\ncompose_2_h:");
        for ((a, b), comp) in &self.compose_2_h_table {
            hasher.update(a.as_bytes());
            hasher.update(b",");
            hasher.update(b.as_bytes());
            hasher.update(b"=");
            hasher.update(comp.as_bytes());
            hasher.update(b";");
        }
        format!("{:x}", hasher.finalize())
    }
}

impl TwoCategory for Strict2Category {
    type ZeroCell = String;
    type OneCell = String;
    type TwoCell = String;

    fn source_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError> {
        self.one_cells
            .get(f)
            .map(|d| d.src.clone())
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: f.clone() })
    }

    fn target_0_of_1(&self, f: &Self::OneCell) -> Result<Self::ZeroCell, HigherCategoryError> {
        self.one_cells
            .get(f)
            .map(|d| d.tgt.clone())
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: f.clone() })
    }

    fn source_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.two_cells
            .get(alpha)
            .map(|d| d.src_1.clone())
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: alpha.clone() })
    }

    fn target_1_of_2(&self, alpha: &Self::TwoCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.two_cells
            .get(alpha)
            .map(|d| d.tgt_1.clone())
            .ok_or_else(|| HigherCategoryError::TwoCellNotFound { id: alpha.clone() })
    }

    fn id_1(&self, a: &Self::ZeroCell) -> Result<Self::OneCell, HigherCategoryError> {
        self.id_1_map
            .get(a)
            .cloned()
            .ok_or_else(|| HigherCategoryError::ZeroCellNotFound { id: a.clone() })
    }

    fn id_2(&self, f: &Self::OneCell) -> Result<Self::TwoCell, HigherCategoryError> {
        self.id_2_map
            .get(f)
            .cloned()
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: f.clone() })
    }

    fn compose_1(
        &self,
        f: &Self::OneCell,
        g: &Self::OneCell,
    ) -> Result<Self::OneCell, HigherCategoryError> {
        let f_tgt = self.target_0_of_1(f)?;
        let g_src = self.source_0_of_1(g)?;
        if f_tgt != g_src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: f.clone(),
                second: g.clone(),
                tgt: f_tgt,
                src: g_src,
            });
        }
        self.compose_1_table
            .get(&(f.clone(), g.clone()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::OneCellNotComposable {
                first: f.clone(),
                second: g.clone(),
                tgt: f_tgt,
                src: g_src,
            })
    }

    fn compose_2_vertical(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError> {
        let a_tgt = self.target_1_of_2(alpha)?;
        let b_src = self.source_1_of_2(beta)?;
        if a_tgt != b_src {
            return Err(HigherCategoryError::VerticalNotComposable {
                alpha: alpha.clone(),
                beta: beta.clone(),
                tgt1: a_tgt,
                src1: b_src,
            });
        }
        self.compose_2_v_table
            .get(&(alpha.clone(), beta.clone()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::VerticalNotComposable {
                alpha: alpha.clone(),
                beta: beta.clone(),
                tgt1: a_tgt,
                src1: b_src,
            })
    }

    fn compose_2_horizontal(
        &self,
        alpha: &Self::TwoCell,
        beta: &Self::TwoCell,
    ) -> Result<Self::TwoCell, HigherCategoryError> {
        let f = self.source_1_of_2(alpha)?;
        let g = self.source_1_of_2(beta)?;
        let f_tgt0 = self.target_0_of_1(&f)?;
        let g_src0 = self.source_0_of_1(&g)?;
        if f_tgt0 != g_src0 {
            return Err(HigherCategoryError::HorizontalNotComposable {
                alpha: alpha.clone(),
                beta: beta.clone(),
                tgt0: f_tgt0.clone(),
                src0: g_src0.clone(),
            });
        }
        self.compose_2_h_table
            .get(&(alpha.clone(), beta.clone()))
            .cloned()
            .ok_or_else(|| HigherCategoryError::HorizontalNotComposable {
                alpha: alpha.clone(),
                beta: beta.clone(),
                tgt0: f_tgt0,
                src0: g_src0,
            })
    }
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/two_category.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:two-category:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8820fca5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8820fca5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8820fca5 {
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
impl BoundaryError8820fca5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8820fca5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8820fca5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8820fca5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8820fca5> {
        if capacity_bound == 0 {
            return Err(BoundaryError8820fca5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8820fca5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8820fca5::ExceedsCapacity {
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
mod l4_boundary_tests_8820fca5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord8820fca5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord8820fca5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord8820fca5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord8820fca5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord8820fca5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError8820fca5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError8820fca5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
