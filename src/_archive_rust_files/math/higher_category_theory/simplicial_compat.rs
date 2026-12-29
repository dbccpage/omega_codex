//! Vertex-list simplicial compatibility layer bridged to [`crate::simplicial_set`].
//!
//! Provides the vertex-list [`Simplex`] and [`SimplicialSet`] types expected by
//! [`crate::quasi_category`], together with combinatorial face/degeneracy maps,
//! simplicial identity verification, horn enumeration, and fail-closed delegation
//! to [`crate::simplicial_set::QuasiCategoryValidator`] and
//! [`crate::simplicial_set::KanComplexValidator`].
//!
//! AuthorityEffect: None.

use std::collections::HashMap;

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};

use crate::error::HigherCategoryError;
use crate::simplicial_set::{Horn, KanComplexValidator, QuasiCategoryValidator};

/// A finite combinatorial simplex represented by its ordered vertex list.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Simplex {
    /// Ordered vertex indices `[v_0, ..., v_n]` of an `n`-simplex.
    pub vertices: Vec<usize>,
    /// Whether this simplex is degenerate.
    pub degenerate: bool,
}

impl Simplex {
    /// Constructs a simplex from its ordered vertex list, marking it degenerate
    /// iff it contains adjacent repeated vertices (`v_i == v_{i+1}`).
    pub fn new(vertices: Vec<usize>) -> Self {
        let degenerate = Self::has_adjacent_duplicate(&vertices);
        Self {
            vertices,
            degenerate,
        }
    }

    /// Constructs a simplex explicitly marked degenerate.
    pub fn new_degenerate(vertices: Vec<usize>) -> Self {
        Self {
            vertices,
            degenerate: true,
        }
    }

    /// Returns `true` if any two adjacent vertices are equal.
    fn has_adjacent_duplicate(vertices: &[usize]) -> bool {
        vertices.windows(2).any(|w| w[0] == w[1])
    }

    /// Returns the combinatorial dimension `vertices.len() - 1`, or `None` if empty.
    pub fn dimension(&self) -> Option<usize> {
        self.vertices.len().checked_sub(1)
    }

    /// Returns a deterministic canonical identifier for bridging to [`crate::simplicial_set`].
    pub fn canonical_id(&self) -> String {
        let verts = self
            .vertices
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",");
        let adj_dup = Self::has_adjacent_duplicate(&self.vertices);
        if self.degenerate != adj_dup {
            format!("v[{verts}]#deg={}", self.degenerate)
        } else {
            format!("v[{verts}]")
        }
    }

    /// Computes the `i`-th face `d_i(self)` by deleting `vertices[i]`.
    pub fn face(&self, i: usize) -> Result<Simplex, HigherCategoryError> {
        let dim = self.dimension().ok_or_else(|| {
            HigherCategoryError::BoundaryMismatch {
                expected: "non-empty simplex of dimension >= 1".to_string(),
                found: "empty simplex".to_string(),
            }
        })?;
        if dim == 0 {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: "simplex dimension >= 1 for face map".to_string(),
                found: "dimension = 0".to_string(),
            });
        }
        if i > dim {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("face index i <= {dim}"),
                found: format!("i = {i}"),
            });
        }

        let mut face_vertices = Vec::with_capacity(self.vertices.len() - 1);
        face_vertices.extend_from_slice(&self.vertices[..i]);
        face_vertices.extend_from_slice(&self.vertices[i + 1..]);
        Ok(Simplex::new(face_vertices))
    }

    /// Computes the `j`-th degeneracy `s_j(self)` by duplicating `vertices[j]`.
    pub fn degeneracy(&self, j: usize) -> Result<Simplex, HigherCategoryError> {
        let dim = self.dimension().ok_or_else(|| {
            HigherCategoryError::BoundaryMismatch {
                expected: "non-empty simplex for degeneracy map".to_string(),
                found: "empty simplex".to_string(),
            }
        })?;
        if j > dim {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("degeneracy index j <= {dim}"),
                found: format!("j = {j}"),
            });
        }

        let mut degen_vertices = Vec::with_capacity(self.vertices.len() + 1);
        degen_vertices.extend_from_slice(&self.vertices[..=j]);
        degen_vertices.push(self.vertices[j]);
        degen_vertices.extend_from_slice(&self.vertices[j + 1..]);
        Ok(Simplex::new_degenerate(degen_vertices))
    }
}

/// A finite simplicial set stored by dimension with vertex-list simplices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SimplicialSet {
    /// Human-readable label for the simplicial set.
    pub name: String,
    /// Maximum dimension among admitted simplices (0 when empty or 0-dimensional).
    pub max_dim: usize,
    simplices_by_dim: Vec<Vec<Simplex>>,
}

impl SimplicialSet {
    /// Constructs an empty simplicial set with the given name.
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            max_dim: 0,
            simplices_by_dim: Vec::new(),
        }
    }

    /// Validates and admits a simplex, returning a typed refusal if `vertices` is empty.
    pub fn try_add_simplex(&mut self, simplex: Simplex) -> Result<(), HigherCategoryError> {
        let dim = simplex.dimension().ok_or_else(|| {
            HigherCategoryError::BoundaryMismatch {
                expected: "non-empty simplex vertices".to_string(),
                found: "empty vertices".to_string(),
            }
        })?;

        if self.simplices_by_dim.len() <= dim {
            self.simplices_by_dim.resize_with(dim + 1, Vec::new);
        }
        if !self.simplices_by_dim[dim].contains(&simplex) {
            self.simplices_by_dim[dim].push(simplex);
            if dim > self.max_dim {
                self.max_dim = dim;
            }
        }
        Ok(())
    }

    /// Admits a non-empty simplex into the simplicial set (deduplicated).
    pub fn add_simplex(&mut self, simplex: Simplex) {
        let _ = self.try_add_simplex(simplex);
    }

    /// Returns all admitted simplices of dimension `dim`.
    pub fn simplices_of_dim(&self, dim: usize) -> &[Simplex] {
        self.simplices_by_dim
            .get(dim)
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    /// Returns `true` if `simplex` is present in its dimension slice.
    pub fn contains(&self, simplex: &Simplex) -> bool {
        match simplex.dimension() {
            Some(dim) => self.simplices_of_dim(dim).contains(simplex),
            None => false,
        }
    }

    /// Computes the Euler characteristic over non-degenerate simplices:
    /// `\sum_d (-1)^d |{ \sigma \in X_d : !degenerate }|`.
    pub fn euler_characteristic(&self) -> i64 {
        self.simplices_by_dim
            .iter()
            .enumerate()
            .map(|(dim, simplices)| {
                let non_deg = simplices.iter().filter(|s| !s.degenerate).count() as i64;
                if dim % 2 == 0 {
                    non_deg
                } else {
                    -non_deg
                }
            })
            .sum()
    }

    /// Verifies that every `d >= 1` simplex has all `d + 1` faces present in `X_{d-1}`.
    pub fn verify_face_closure(&self) -> Result<(), HigherCategoryError> {
        for (dim, simplices) in self.simplices_by_dim.iter().enumerate() {
            for simplex in simplices {
                if simplex.dimension() != Some(dim) {
                    return Err(HigherCategoryError::BoundaryMismatch {
                        expected: format!("simplex of dimension {dim}"),
                        found: format!("vertices len = {}", simplex.vertices.len()),
                    });
                }
                if dim >= 1 {
                    for i in 0..=dim {
                        let face = simplex.face(i)?;
                        if !self.contains(&face) {
                            return Err(HigherCategoryError::ZeroCellNotFound {
                                id: face.canonical_id(),
                            });
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Verifies all five simplicial identities across every admitted simplex:
    /// 1. `d_i(d_j(x)) = d_{j-1}(d_i(x))` for `i < j`
    /// 2. `d_i(s_j(x)) = s_{j-1}(d_i(x))` for `i < j`
    /// 3. `d_j(s_j(x)) = x = d_{j+1}(s_j(x))`
    /// 4. `d_i(s_j(x)) = s_j(d_{i-1}(x))` for `i > j + 1`
    /// 5. `s_i(s_j(x)) = s_{j+1}(s_i(x))` for `i <= j`
    pub fn verify_all_simplicial_identities(&self) -> Result<(), HigherCategoryError> {
        for (dim, simplices) in self.simplices_by_dim.iter().enumerate() {
            for simplex in simplices {
                // Identity 1: d_i d_j = d_{j-1} d_i for i < j
                if dim >= 2 {
                    for j in 1..=dim {
                        for i in 0..j {
                            let lhs = simplex.face(j)?.face(i)?;
                            let rhs = simplex.face(i)?.face(j - 1)?;
                            if lhs != rhs {
                                return Err(HigherCategoryError::SimplicialIdentityViolation {
                                    dimension: dim,
                                    details: format!(
                                        "d_{i}(d_{j}(x)) != d_{}(d_{i}(x)) on {}",
                                        j - 1,
                                        simplex.canonical_id()
                                    ),
                                });
                            }
                        }
                    }
                }

                for j in 0..=dim {
                    let s_j_x = simplex.degeneracy(j)?;

                    // Identity 2: d_i s_j = s_{j-1} d_i for i < j (requires dim >= 1 since j >= 1)
                    if dim >= 1 {
                        for i in 0..j {
                            let lhs = s_j_x.face(i)?;
                            let rhs = simplex.face(i)?.degeneracy(j - 1)?;
                            if lhs != rhs {
                                return Err(HigherCategoryError::SimplicialIdentityViolation {
                                    dimension: dim,
                                    details: format!(
                                        "d_{i}(s_{j}(x)) != s_{}(d_{i}(x)) on {}",
                                        j - 1,
                                        simplex.canonical_id()
                                    ),
                                });
                            }
                        }
                    }

                    // Identity 3: d_j s_j = id = d_{j+1} s_j
                    let d_j_s_j = s_j_x.face(j)?;
                    let d_jp1_s_j = s_j_x.face(j + 1)?;
                    if d_j_s_j != *simplex || d_jp1_s_j != *simplex {
                        return Err(HigherCategoryError::SimplicialIdentityViolation {
                            dimension: dim,
                            details: format!(
                                "d_{j}(s_{j}(x)) or d_{}(s_{j}(x)) != x on {}",
                                j + 1,
                                simplex.canonical_id()
                            ),
                        });
                    }

                    // Identity 4: d_i s_j = s_j d_{i-1} for i > j + 1 (requires dim >= 1)
                    if dim >= 1 {
                        for i in (j + 2)..=(dim + 1) {
                            let lhs = s_j_x.face(i)?;
                            let rhs = simplex.face(i - 1)?.degeneracy(j)?;
                            if lhs != rhs {
                                return Err(HigherCategoryError::SimplicialIdentityViolation {
                                    dimension: dim,
                                    details: format!(
                                        "d_{i}(s_{j}(x)) != s_{j}(d_{}(x)) on {}",
                                        i - 1,
                                        simplex.canonical_id()
                                    ),
                                });
                            }
                        }
                    }

                    // Identity 5: s_i s_j = s_{j+1} s_i for i <= j
                    for i in 0..=j {
                        let lhs = s_j_x.degeneracy(i)?;
                        let rhs = simplex.degeneracy(i)?.degeneracy(j + 1)?;
                        if lhs != rhs {
                            return Err(HigherCategoryError::SimplicialIdentityViolation {
                                dimension: dim,
                                details: format!(
                                    "s_{i}(s_{j}(x)) != s_{}(s_{i}(x)) on {}",
                                    j + 1,
                                    simplex.canonical_id()
                                ),
                            });
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Bridges this vertex-list simplicial set into the canonical [`crate::simplicial_set::SimplicialSet`],
    /// wiring all face maps fail-closed and any present degeneracy maps.
    pub fn to_canonical_simplicial_set(
        &self,
        limits: &OperationLimits,
    ) -> Result<crate::simplicial_set::SimplicialSet, HigherCategoryError> {
        let mut canonical = crate::simplicial_set::SimplicialSet::new(self.max_dim, limits)?;

        for (dim, simplices) in self.simplices_by_dim.iter().enumerate() {
            for simplex in simplices {
                canonical.add_simplex(dim, simplex.canonical_id(), limits)?;
            }
        }

        for (dim, simplices) in self.simplices_by_dim.iter().enumerate() {
            if dim >= 1 {
                for simplex in simplices {
                    let sid = simplex.canonical_id();
                    for i in 0..=dim {
                        let face = simplex.face(i)?;
                        canonical.set_face(dim, i, &sid, &face.canonical_id())?;
                    }
                }
            }

            if dim + 1 <= self.max_dim {
                for simplex in simplices {
                    let sid = simplex.canonical_id();
                    for j in 0..=dim {
                        let degen = simplex.degeneracy(j)?;
                        if self.contains(&degen) {
                            canonical.set_degeneracy(dim, j, &sid, &degen.canonical_id())?;
                        }
                    }
                }
            }
        }

        Ok(canonical)
    }

    /// Enumerates all compatible horns `\Lambda^k_{dim}` present in `X_{dim - 1}`
    /// under `limits.max_operations` and `limits.max_cells`.
    ///
    /// When `inner_only` is `true`, only `0 < k < dim` are enumerated; otherwise `0 <= k <= dim`.
    pub fn compatible_horns(
        &self,
        dim: usize,
        inner_only: bool,
        limits: &OperationLimits,
    ) -> Result<Vec<Horn>, HigherCategoryError> {
        if dim < 2 {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: "horn dimension >= 2".to_string(),
                found: format!("dim = {dim}"),
            });
        }

        let faces_pool = self.simplices_of_dim(dim - 1);
        if faces_pool.is_empty() {
            return Ok(Vec::new());
        }

        let k_start = if inner_only { 1 } else { 0 };
        let k_end = if inner_only { dim } else { dim + 1 };

        let mut horns = Vec::new();
        let mut ops = 0usize;

        for k in k_start..k_end {
            let indices: Vec<usize> = (0..=dim).filter(|&idx| idx != k).collect();
            let mut chosen: Vec<(usize, &Simplex)> = Vec::with_capacity(indices.len());
            collect_horns_recursive(
                dim,
                k,
                &indices,
                0,
                faces_pool,
                &mut chosen,
                &mut horns,
                &mut ops,
                limits,
            )?;
        }

        Ok(horns)
    }

    /// Verifies that this simplicial set is a quasi-category up to horn dimension `max_horn_dim`
    /// by checking face closure, simplicial identities, and delegating inner horn filling to
    /// [`crate::simplicial_set::QuasiCategoryValidator::verify_inner_horns`].
    pub fn verify_quasi_category(
        &self,
        max_horn_dim: usize,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        self.verify_face_closure()?;
        self.verify_all_simplicial_identities()?;
        let canonical = self.to_canonical_simplicial_set(limits)?;
        canonical.verify_face_face_identities()?;

        for dim in 2..=max_horn_dim {
            let inner_horns = self.compatible_horns(dim, true, limits)?;
            QuasiCategoryValidator::verify_inner_horns(&canonical, &inner_horns)?;
        }

        Ok(())
    }

    /// Verifies that this simplicial set is a Kan complex up to horn dimension `max_horn_dim`
    /// by checking face closure, simplicial identities, and delegating all-horn filling to
    /// [`crate::simplicial_set::KanComplexValidator::verify_all_horns`].
    pub fn verify_kan_complex(
        &self,
        max_horn_dim: usize,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        self.verify_face_closure()?;
        self.verify_all_simplicial_identities()?;
        let canonical = self.to_canonical_simplicial_set(limits)?;
        canonical.verify_face_face_identities()?;

        for dim in 2..=max_horn_dim {
            let all_horns = self.compatible_horns(dim, false, limits)?;
            KanComplexValidator::verify_all_horns(&canonical, &all_horns)?;
        }

        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_horns_recursive<'a>(
    dim: usize,
    k: usize,
    indices: &[usize],
    step: usize,
    faces_pool: &'a [Simplex],
    chosen: &mut Vec<(usize, &'a Simplex)>,
    horns: &mut Vec<Horn>,
    ops: &mut usize,
    limits: &OperationLimits,
) -> Result<(), HigherCategoryError> {
    if step == indices.len() {
        if horns.len() >= limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: horns.len().saturating_add(1),
                limit: limits.max_cells,
            });
        }
        let mut faces = HashMap::with_capacity(chosen.len());
        for &(j, simplex) in chosen.iter() {
            faces.insert(j, simplex.canonical_id());
        }
        horns.push(Horn {
            dimension: dim,
            omitted_index: k,
            faces,
        });
        return Ok(());
    }

    let j = indices[step];
    for cand in faces_pool {
        *ops = ops.saturating_add(1);
        if *ops > limits.max_operations {
            return Err(HigherCategoryError::OperationLimitExceeded {
                requested: *ops,
                limit: limits.max_operations,
            });
        }

        let mut compatible = true;
        for &(prev_i, prev_simplex) in chosen.iter() {
            // prev_i < j is guaranteed by strictly increasing `indices`.
            if cand.face(prev_i)? != prev_simplex.face(j - 1)? {
                compatible = false;
                break;
            }
        }
        if compatible {
            chosen.push((j, cand));
            collect_horns_recursive(
                dim,
                k,
                indices,
                step + 1,
                faces_pool,
                chosen,
                horns,
                ops,
                limits,
            )?;
            chosen.pop();
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn delta_2() -> SimplicialSet {
        let mut sset = SimplicialSet::new("Delta[2]");
        for v in 0..=2 {
            sset.add_simplex(Simplex::new(vec![v]));
        }
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));
        sset.add_simplex(Simplex::new(vec![0, 2]));
        sset.add_simplex(Simplex::new(vec![0, 1, 2]));
        sset
    }

    #[test]
    fn simplex_face_and_degeneracy_bounds_refusal() {
        let empty = Simplex::new(vec![]);
        assert_eq!(empty.dimension(), None);
        assert!(matches!(
            empty.face(0),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));
        assert!(matches!(
            empty.degeneracy(0),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));

        let v0 = Simplex::new(vec![0]);
        assert_eq!(v0.dimension(), Some(0));
        assert!(matches!(
            v0.face(0),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));
        assert!(matches!(
            v0.degeneracy(1),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));

        let e01 = Simplex::new(vec![0, 1]);
        assert_eq!(e01.dimension(), Some(1));
        assert!(!e01.degenerate);
        assert_eq!(e01.face(0), Ok(Simplex::new(vec![1])));
        assert_eq!(e01.face(1), Ok(Simplex::new(vec![0])));
        assert!(matches!(
            e01.face(2),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));
        assert_eq!(
            e01.degeneracy(0),
            Ok(Simplex::new_degenerate(vec![0, 0, 1]))
        );
        assert_eq!(
            e01.degeneracy(1),
            Ok(Simplex::new_degenerate(vec![0, 1, 1]))
        );
        assert!(matches!(
            e01.degeneracy(2),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));
    }

    #[test]
    fn all_five_simplicial_identities_hold_through_dim_3() {
        let mut sset = delta_2();
        sset.add_simplex(Simplex::new(vec![3]));
        sset.add_simplex(Simplex::new(vec![0, 3]));
        sset.add_simplex(Simplex::new(vec![1, 3]));
        sset.add_simplex(Simplex::new(vec![2, 3]));
        sset.add_simplex(Simplex::new(vec![0, 1, 3]));
        sset.add_simplex(Simplex::new(vec![0, 2, 3]));
        sset.add_simplex(Simplex::new(vec![1, 2, 3]));
        sset.add_simplex(Simplex::new(vec![0, 1, 2, 3]));
        sset.add_simplex(Simplex::new_degenerate(vec![0, 0]));
        sset.add_simplex(Simplex::new_degenerate(vec![0, 0, 1]));

        assert_eq!(sset.verify_face_closure(), Ok(()));
        assert_eq!(sset.verify_all_simplicial_identities(), Ok(()));
    }

    #[test]
    fn empty_simplex_addition_is_refused() {
        let mut sset = SimplicialSet::new("EmptyTest");
        assert!(matches!(
            sset.try_add_simplex(Simplex::new(vec![])),
            Err(HigherCategoryError::BoundaryMismatch { .. })
        ));
    }

    #[test]
    fn unclosed_face_fails_closure_and_canonical_bridge() {
        let mut sset = SimplicialSet::new("Unclosed");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));
        // Missing d_1([0,1,2]) = [0,2]!
        sset.add_simplex(Simplex::new(vec![0, 1, 2]));

        assert!(matches!(
            sset.verify_face_closure(),
            Err(HigherCategoryError::ZeroCellNotFound { .. })
        ));
        assert!(matches!(
            sset.to_canonical_simplicial_set(&OperationLimits::default()),
            Err(HigherCategoryError::ZeroCellNotFound { .. })
        ));
        assert!(matches!(
            sset.verify_quasi_category(2, &OperationLimits::default()),
            Err(HigherCategoryError::ZeroCellNotFound { .. })
        ));
    }

    #[test]
    fn delta_2_passes_quasi_category_but_fails_kan_on_outer_horns() {
        let sset = delta_2();
        let limits = OperationLimits::default();

        // Delta[2] fills its unique inner horn Lambda^1_2 -> passes quasi-category.
        assert_eq!(sset.verify_quasi_category(2, &limits), Ok(()));
        assert_eq!(sset.euler_characteristic(), 1);

        // Directed Delta[2] has outer horn Lambda^0_2 (x_1=[0,1], x_2=[0,2]) with no filler -> fails Kan check.
        assert!(matches!(
            sset.verify_kan_complex(2, &limits),
            Err(HigherCategoryError::InnerHornFillingViolation {
                dimension: 2,
                k: 0,
                ..
            })
        ));
    }

    #[test]
    fn outer_horn_lambda_0_2_passes_quasi_category_but_fails_kan_complex() {
        // Objects 0, 1, 2 with morphisms 0->1 and 0->2 only (an outer horn Lambda^0_2).
        let mut sset = SimplicialSet::new("OuterHornOnly");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![0, 2]));

        let limits = OperationLimits::default();
        // No inner horn Lambda^1_2 exists -> quasi-category check passes.
        assert_eq!(sset.verify_quasi_category(2, &limits), Ok(()));
        // Outer horn Lambda^0_2 has x_1=[0,2], x_2=[0,1] with no 2-simplex filler -> Kan check fails!
        assert!(matches!(
            sset.verify_kan_complex(2, &limits),
            Err(HigherCategoryError::InnerHornFillingViolation {
                dimension: 2,
                k: 0,
                ..
            })
        ));
    }

    #[test]
    fn hollow_inner_horn_lambda_1_2_fails_quasi_category() {
        let mut sset = SimplicialSet::new("HollowLambda1_2");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new(vec![2]));
        sset.add_simplex(Simplex::new(vec![0, 1]));
        sset.add_simplex(Simplex::new(vec![1, 2]));

        let limits = OperationLimits::default();
        assert!(matches!(
            sset.verify_quasi_category(2, &limits),
            Err(HigherCategoryError::InnerHornFillingViolation {
                dimension: 2,
                k: 1,
                ..
            })
        ));
    }

    #[test]
    fn full_degeneracy_closure_delta_3_passes_identities_and_quasi_category() {
        let mut sset = SimplicialSet::new("Delta[3]_<=3");
        for v0 in 0..=3 {
            sset.add_simplex(Simplex::new(vec![v0]));
            for v1 in v0..=3 {
                sset.add_simplex(Simplex::new(vec![v0, v1]));
                for v2 in v1..=3 {
                    sset.add_simplex(Simplex::new(vec![v0, v1, v2]));
                    for v3 in v2..=3 {
                        sset.add_simplex(Simplex::new(vec![v0, v1, v2, v3]));
                    }
                }
            }
        }

        let limits = OperationLimits::default();
        assert_eq!(sset.verify_face_closure(), Ok(()));
        assert_eq!(sset.verify_all_simplicial_identities(), Ok(()));
        assert_eq!(sset.euler_characteristic(), 1);
        assert_eq!(sset.verify_quasi_category(3, &limits), Ok(()));
    }

    #[test]
    fn explicit_degenerate_flag_without_repeated_vertex_fails_identity_3() {
        let mut sset = SimplicialSet::new("MismatchedDegenerateFlag");
        sset.add_simplex(Simplex::new(vec![0]));
        sset.add_simplex(Simplex::new(vec![1]));
        sset.add_simplex(Simplex::new_degenerate(vec![0, 1]));

        assert!(matches!(
            sset.verify_all_simplicial_identities(),
            Err(HigherCategoryError::SimplicialIdentityViolation { dimension: 1, .. })
        ));
    }
}
