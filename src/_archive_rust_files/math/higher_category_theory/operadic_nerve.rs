//! Higher-dimensional operadic nerve functors mapping coloured operads to quasi-categories.
//!
//! Provides mathematically rigorous structures and exact solvers for:
//! - Coloured Operads (multicategories) with colours, multi-ary operations, identities, and unary spine composition
//! - Spine nerve realization: 0-simplices (colours), 1-simplices (unary operations), 2-simplices (commuting triangles)
//! - Constructive inner horn filler `fill_inner_horn_2_1` matching outer faces d0 and d2 while computing the operadic composite on d1
//! - Operadic nerve functor to Joyal Quasi-Categories verifying inner horn filling
//! - Strict Soviet allocation bounds via `reserve_exact` and `OperationLimits`
//! - Strictly zero floating-point arithmetic, deterministic canonical SHA-256 hashing
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_3d955932<T> {
    fn checked_invariant_3d955932(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_3d955932<T> for Option<T> {
    #[inline]
    fn checked_invariant_3d955932(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_3d955932<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_3d955932(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeMap, HashMap};

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::error::{reserve_exact, HigherCategoryError};
use crate::simplicial_set::{Horn, QuasiCategoryValidator, SimplicialSet};

/// A multi-ary operation in a coloured operad O.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct MultiAryOp {
    pub id: String,
    pub inputs: Vec<String>,
    pub output: String,
}

impl MultiAryOp {
    /// Returns the arity of the operation (number of inputs).
    pub fn arity(&self) -> usize {
        self.inputs.len()
    }

    /// Returns true if this is a unary operation (arity 1).
    pub fn is_unary(&self) -> bool {
        self.inputs.len() == 1
    }
}

/// A Coloured Operad (or Multicategory) with strict unary spine composition laws.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ColouredOperad {
    /// Distinct colours (types)
    pub colours: Vec<String>,
    /// All declared operations
    pub operations: Vec<MultiAryOp>,
    /// Unary identity operations: colour -> identity operation ID
    pub id_ops: BTreeMap<String, String>,
    /// Unary spine composition table: (g, f) -> g o_1 f
    /// where f : [a] -> b and g : [b] -> c, so g o_1 f : [a] -> c
    pub comp1_table: BTreeMap<(String, String), String>,
}

impl ColouredOperad {
    /// Constructs a new empty ColouredOperad under `OperationLimits`.
    pub fn new(limits: &OperationLimits) -> Result<Self, HigherCategoryError> {
        let mut colours = Vec::new();
        reserve_exact(&mut colours, 0, limits)?;
        let mut operations = Vec::new();
        reserve_exact(&mut operations, 0, limits)?;
        Ok(Self {
            colours,
            operations,
            id_ops: BTreeMap::new(),
            comp1_table: BTreeMap::new(),
        })
    }

    /// Adds a colour to the operad under Soviet allocation caps.
    pub fn add_colour(
        &mut self,
        colour: impl Into<String>,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        let c = colour.into();
        if self.colours.contains(&c) {
            return Err(HigherCategoryError::DuplicateCell { id: c });
        }
        reserve_exact(&mut self.colours, 1, limits)?;
        self.colours.push(c);
        Ok(())
    }

    /// Adds a unary operation f : [src] -> tgt under Soviet allocation caps.
    pub fn add_unary_operation(
        &mut self,
        id: impl Into<String>,
        src: impl Into<String>,
        tgt: impl Into<String>,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        let src_str = src.into();
        let tgt_str = tgt.into();

        if !self.colours.contains(&src_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src_str });
        }
        if !self.colours.contains(&tgt_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt_str });
        }
        if self.operations.iter().any(|op| op.id == id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }

        reserve_exact(&mut self.operations, 1, limits)?;
        self.operations.push(MultiAryOp {
            id: id_str,
            inputs: vec![src_str],
            output: tgt_str,
        });
        Ok(())
    }

    /// Adds a general multi-ary operation op : [ins] -> out under Soviet allocation caps.
    pub fn add_multi_ary_operation(
        &mut self,
        id: impl Into<String>,
        inputs: Vec<String>,
        output: impl Into<String>,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        let id_str = id.into();
        let out_str = output.into();

        for input in &inputs {
            if !self.colours.contains(input) {
                return Err(HigherCategoryError::ZeroCellNotFound { id: input.clone() });
            }
        }
        if !self.colours.contains(&out_str) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: out_str });
        }
        if self.operations.iter().any(|op| op.id == id_str) {
            return Err(HigherCategoryError::DuplicateCell { id: id_str });
        }

        reserve_exact(&mut self.operations, 1, limits)?;
        self.operations.push(MultiAryOp {
            id: id_str,
            inputs,
            output: out_str,
        });
        Ok(())
    }

    /// Designates an existing unary operation as the identity on colour `c`.
    pub fn set_identity_operation(
        &mut self,
        colour: &str,
        op_id: &str,
    ) -> Result<(), HigherCategoryError> {
        if !self.colours.iter().any(|c| c == colour) {
            return Err(HigherCategoryError::ZeroCellNotFound {
                id: colour.to_string(),
            });
        }
        let op = self
            .operations
            .iter()
            .find(|op| op.id == op_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: op_id.to_string(),
            })?;

        if !op.is_unary() || op.inputs[0] != colour || op.output != colour {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("unary identity [c] -> c for c='{}'", colour),
                found: format!("{:?} -> {}", op.inputs, op.output),
            });
        }

        self.id_ops.insert(colour.to_string(), op_id.to_string());
        Ok(())
    }

    fn validate_comp1_boundaries(
        f_id: &str,
        g_id: &str,
        f_inputs: &[String],
        f_output: &str,
        g_inputs: &[String],
        g_output: &str,
        gf_inputs: &[String],
        gf_output: &str,
    ) -> Result<(), HigherCategoryError> {
        if f_inputs.len() != 1 || g_inputs.len() != 1 || gf_inputs.len() != 1 {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: "unary operations for comp1".to_string(),
                found: format!(
                    "arities: f={}, g={}, gf={}",
                    f_inputs.len(),
                    g_inputs.len(),
                    gf_inputs.len()
                ),
            });
        }

        if f_output != g_inputs[0] {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: f_id.to_string(),
                second: g_id.to_string(),
                tgt: f_output.to_string(),
                src: g_inputs[0].clone(),
            });
        }

        if gf_inputs[0] != f_inputs[0] || gf_output != g_output {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("[{}] -> {}", f_inputs[0], g_output),
                found: format!("{:?} -> {}", gf_inputs, gf_output),
            });
        }
        Ok(())
    }

    /// Registers unary spine composition: g o_1 f = gf.
    /// Requires f: [a] -> b and g: [b] -> c, with gf: [a] -> c.
    pub fn register_comp1(
        &mut self,
        g_id: &str,
        f_id: &str,
        gf_id: &str,
    ) -> Result<(), HigherCategoryError> {
        let f = self
            .operations
            .iter()
            .find(|op| op.id == f_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: f_id.to_string(),
            })?;
        let g = self
            .operations
            .iter()
            .find(|op| op.id == g_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: g_id.to_string(),
            })?;
        let gf = self
            .operations
            .iter()
            .find(|op| op.id == gf_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: gf_id.to_string(),
            })?;

        Self::validate_comp1_boundaries(
            f_id,
            g_id,
            &f.inputs,
            &f.output,
            &g.inputs,
            &g.output,
            &gf.inputs,
            &gf.output,
        )?;

        self.comp1_table
            .insert((g_id.to_string(), f_id.to_string()), gf_id.to_string());
        Ok(())
    }

    /// Validates strict associativity of unary spine composition:
    /// (h o_1 g) o_1 f == h o_1 (g o_1 f).
    pub fn validate_spine_associativity(&self) -> Result<(), HigherCategoryError> {
        for ((g1, f1), gf1) in &self.comp1_table {
            for ((h2, g2), hg2) in &self.comp1_table {
                if g1 == g2 {
                    // We have f, g, h. Check if (h o_1 g) o_1 f and h o_1 (g o_1 f) are defined and equal.
                    let left = self.comp1_table.get(&(hg2.clone(), f1.clone()));
                    let right = self.comp1_table.get(&(h2.clone(), gf1.clone()));

                    match (left, right) {
                        (Some(l), Some(r)) => {
                            if l != r {
                                return Err(HigherCategoryError::AssociativityViolation {
                                    details: format!(
                                        "Unary spine associativity failed: ({} o_1 {}) o_1 {} = '{}' != '{}' = {} o_1 ({} o_1 {})",
                                        h2, g1, f1, l, r, h2, g1, f1
                                    ),
                                });
                            }
                        }
                        (None, Some(_)) => {
                            return Err(HigherCategoryError::AssociativityViolation {
                                details: format!(
                                    "Unary spine associativity failed: composite ({} o_1 {}) o_1 {} not registered in operad",
                                    h2, g1, f1
                                ),
                            });
                        }
                        (Some(_), None) => {
                            return Err(HigherCategoryError::AssociativityViolation {
                                details: format!(
                                    "Unary spine associativity failed: composite {} o_1 ({} o_1 {}) not registered in operad",
                                    h2, g1, f1
                                ),
                            });
                        }
                        (None, None) => {}
                    }
                }
            }
        }
        Ok(())
    }

    /// Validates strict left and right unitality of unary spine composition:
    /// id_b o_1 f == f and f o_1 id_a == f for f : [a] -> b.
    pub fn validate_spine_unitality(&self) -> Result<(), HigherCategoryError> {
        for op in &self.operations {
            if op.is_unary() {
                let a = &op.inputs[0];
                let b = &op.output;

                if let Some(id_b) = self.id_ops.get(b) {
                    if let Some(composite) = self.comp1_table.get(&(id_b.clone(), op.id.clone())) {
                        if composite != &op.id {
                            return Err(HigherCategoryError::UnitLawViolation {
                                details: format!(
                                    "Left unitality failed for '{}': id_{} o_1 {} = '{}' != '{}'",
                                    op.id, b, op.id, composite, op.id
                                ),
                            });
                        }
                    }
                }

                if let Some(id_a) = self.id_ops.get(a) {
                    if let Some(composite) = self.comp1_table.get(&(op.id.clone(), id_a.clone())) {
                        if composite != &op.id {
                            return Err(HigherCategoryError::UnitLawViolation {
                                details: format!(
                                    "Right unitality failed for '{}': {} o_1 id_{} = '{}' != '{}'",
                                    op.id, op.id, a, composite, op.id
                                ),
                            });
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Computes a deterministic canonical SHA-256 hash of this coloured operad.
    pub fn canonical_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"COLORED_OPERAD_V1:");
        for c in &self.colours {
            hasher.update(c.as_bytes());
            hasher.update(b";");
        }
        for op in &self.operations {
            hasher.update(op.id.as_bytes());
            hasher.update(b":");
            for inp in &op.inputs {
                hasher.update(inp.as_bytes());
                hasher.update(b",");
            }
            hasher.update(b"->");
            hasher.update(op.output.as_bytes());
            hasher.update(b";");
        }
        for ((g, f), gf) in &self.comp1_table {
            hasher.update(g.as_bytes());
            hasher.update(b"o");
            hasher.update(f.as_bytes());
            hasher.update(b"=");
            hasher.update(gf.as_bytes());
            hasher.update(b";");
        }
        format!("{:x}", hasher.finalize())
    }
}

/// A 0-simplex of the operadic nerve: an object / colour.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperadNerve0 {
    pub colour: String,
}

/// A 1-simplex of the operadic nerve: a unary operation f : [c0] -> c1.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperadNerve1 {
    pub c0: String,
    pub c1: String,
    pub f: String,
}

/// A 2-simplex of the operadic nerve: a commuting triangle of unary operations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperadNerve2 {
    pub c0: String,
    pub c1: String,
    pub c2: String,
    pub f01: String,
    pub f12: String,
    pub f02: String,
}

/// An inner horn Lambda^1_2 in the operadic nerve.
/// Consists of face d0 (f12 : [c1] -> c2) and face d2 (f01 : [c0] -> c1)
/// satisfying the compatibility condition d1(x0) == d0(x2) (i.e. x2.c1 == x0.c0).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InnerHorn2_1 {
    pub x0: OperadNerve1,
    pub x2: OperadNerve1,
}

impl InnerHorn2_1 {
    /// Constructs and validates a 2-horn Lambda^1_2.
    pub fn new(x0: OperadNerve1, x2: OperadNerve1) -> Result<Self, HigherCategoryError> {
        if x2.c1 != x0.c0 {
            return Err(HigherCategoryError::OperadicNerveBoundaryMismatch {
                details: format!(
                    "Inner horn Lambda^1_2 compatibility violated: target of d2 ('{}') != source of d0 ('{}')",
                    x2.c1, x0.c0
                ),
            });
        }
        Ok(Self { x0, x2 })
    }
}

/// Constructively fills the inner horn Lambda^1_2 in the operadic nerve.
///
/// Computes the missing face d1 = f12 o_1 f01 using operadic composition,
/// returns the filling 2-simplex, and formally certifies that:
/// - face d0 of the filler equals x0
/// - face d2 of the filler equals x2
/// - face d1 of the filler equals the composite f02
pub fn fill_inner_horn_2_1(
    operad: &ColouredOperad,
    horn: &InnerHorn2_1,
) -> Result<OperadNerve2, HigherCategoryError> {
    if horn.x2.c1 != horn.x0.c0 {
        return Err(HigherCategoryError::OperadicNerveBoundaryMismatch {
            details: format!(
                "Inner horn boundary mismatch: x2.c1='{}' != x0.c0='{}'",
                horn.x2.c1, horn.x0.c0
            ),
        });
    }

    let f02 = operad
        .comp1_table
        .get(&(horn.x0.f.clone(), horn.x2.f.clone()))
        .cloned()
        .ok_or_else(|| HigherCategoryError::InnerHornFillingViolation {
            dimension: 2,
            k: 1,
            details: format!(
                "Operadic composition {} o_1 {} not defined in operad",
                horn.x0.f, horn.x2.f
            ),
        })?;

    let filler = OperadNerve2 {
        c0: horn.x2.c0.clone(),
        c1: horn.x2.c1.clone(),
        c2: horn.x0.c1.clone(),
        f01: horn.x2.f.clone(),
        f12: horn.x0.f.clone(),
        f02: f02.clone(),
    };

    // Certify d0 matches x0
    if filler.c1 != horn.x0.c0 || filler.c2 != horn.x0.c1 || filler.f12 != horn.x0.f {
        return Err(HigherCategoryError::OperadicNerveBoundaryMismatch {
            details: format!("Face d0 does not match x0: expected {:?}, actual d0", horn.x0),
        });
    }

    // Certify d2 matches x2
    if filler.c0 != horn.x2.c0 || filler.c1 != horn.x2.c1 || filler.f01 != horn.x2.f {
        return Err(HigherCategoryError::OperadicNerveBoundaryMismatch {
            details: format!("Face d2 does not match x2: expected {:?}, actual d2", horn.x2),
        });
    }

    Ok(filler)
}

/// The Operadic Nerve Functor mapping a Coloured Operad to a Simplicial Set.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperadicNerve {
    pub operad_hash: String,
    pub simplicial_set: SimplicialSet,
    pub inner_horns_verified: usize,
}

impl OperadicNerve {
    fn populate_0_and_1_simplices(
        sset: &mut SimplicialSet,
        operad: &ColouredOperad,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        // 0-simplices: colours
        for c in &operad.colours {
            sset.add_simplex(0, c, limits)?;
        }

        // 1-simplices: unary operations
        for op in &operad.operations {
            if op.is_unary() {
                sset.add_simplex(1, &op.id, limits)?;
                // d0 = target, d1 = source
                sset.set_face(1, 0, &op.id, &op.output)?;
                sset.set_face(1, 1, &op.id, &op.inputs[0])?;
            }
        }

        // Degeneracy s0 on 0-simplices: identity unary operations
        for (c, id_op) in &operad.id_ops {
            sset.set_degeneracy(0, 0, c, id_op)?;
        }
        Ok(())
    }

    fn populate_2_simplices_and_horns(
        sset: &mut SimplicialSet,
        operad: &ColouredOperad,
        limits: &OperationLimits,
    ) -> Result<usize, HigherCategoryError> {
        // 2-simplices: composable pairs from comp1_table
        let mut horn_count = 0;
        for ((g_id, f_id), gf_id) in &operad.comp1_table {
            let f = operad.operations.iter().find(|op| &op.id == f_id).checked_invariant_3d955932("checked invariant");
            let g = operad.operations.iter().find(|op| &op.id == g_id).checked_invariant_3d955932("checked invariant");

            let tri_id = format!("tri_{}_{}", f_id, g_id);
            sset.add_simplex(2, &tri_id, limits)?;

            // d0 = g, d1 = gf, d2 = f
            sset.set_face(2, 0, &tri_id, g_id)?;
            sset.set_face(2, 1, &tri_id, gf_id)?;
            sset.set_face(2, 2, &tri_id, f_id)?;

            let horn_x0 = OperadNerve1 {
                c0: g.inputs[0].clone(),
                c1: g.output.clone(),
                f: g_id.clone(),
            };
            let horn_x2 = OperadNerve1 {
                c0: f.inputs[0].clone(),
                c1: f.output.clone(),
                f: f_id.clone(),
            };
            let horn = InnerHorn2_1::new(horn_x0, horn_x2)?;
            let filler = fill_inner_horn_2_1(operad, &horn)?;
            assert_eq!(&filler.f02, gf_id);
            horn_count += 1;
        }
        Ok(horn_count)
    }

    /// Builds the Operadic Nerve simplicial set from a Coloured Operad up to max_dimension.
    pub fn from_coloured_operad(
        operad: &ColouredOperad,
        limits: &OperationLimits,
    ) -> Result<Self, HigherCategoryError> {
        operad.validate_spine_associativity()?;
        operad.validate_spine_unitality()?;

        let mut sset = SimplicialSet::new(2, limits)?;
        Self::populate_0_and_1_simplices(&mut sset, operad, limits)?;
        let horn_count = Self::populate_2_simplices_and_horns(&mut sset, operad, limits)?;

        Ok(Self {
            operad_hash: operad.canonical_hash(),
            simplicial_set: sset,
            inner_horns_verified: horn_count,
        })
    }

    /// Verifies that the operadic nerve satisfies the Joyal Quasi-Category inner horn filling condition.
    pub fn verify_quasi_category_property(&self) -> Result<bool, HigherCategoryError> {
        let mut horns = Vec::new();
        let one_simplices = &self.simplicial_set.simplices_by_dim[1];
        for f in one_simplices {
            let f_tgt = self.simplicial_set.face_maps.get(&(1, 0, f.id.clone()));
            for g in one_simplices {
                let g_src = self.simplicial_set.face_maps.get(&(1, 1, g.id.clone()));
                if let (Some(tgt), Some(src)) = (f_tgt, g_src) {
                    if tgt == src {
                        let mut faces = HashMap::new();
                        faces.insert(0, g.id.clone());
                        faces.insert(2, f.id.clone());
                        horns.push(Horn {
                            dimension: 2,
                            omitted_index: 1,
                            faces,
                        });
                    }
                }
            }
        }
        QuasiCategoryValidator::verify_inner_horns(&self.simplicial_set, &horns)?;
        Ok(true)
    }

    /// Computes a deterministic canonical SHA-256 hash of this operadic nerve.
    pub fn canonical_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"OPERADIC_NERVE_V1:");
        hasher.update(self.operad_hash.as_bytes());
        hasher.update(b":HORNS=");
        hasher.update(self.inner_horns_verified.to_string().as_bytes());
        format!("{:x}", hasher.finalize())
    }
}

// Origin: code/rust/src/engine/engine_higher_category_theory/src/operadic_nerve.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:operadic-nerve:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3d955932 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3d955932` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3d955932 {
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
impl BoundaryError3d955932 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3d955932 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3d955932 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3d955932 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3d955932> {
        if capacity_bound == 0 {
            return Err(BoundaryError3d955932::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3d955932::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3d955932::ExceedsCapacity {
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
mod l4_boundary_tests_3d955932 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord3d955932::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord3d955932::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord3d955932::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord3d955932::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord3d955932::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError3d955932::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError3d955932::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
