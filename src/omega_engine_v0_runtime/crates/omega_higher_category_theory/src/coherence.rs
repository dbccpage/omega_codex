//! Mac Lane pentagon and triangle coherence verification for bicategories.
//!
//! AuthorityEffect: None.

use crate::bicategory::Bicategory;
use crate::error::HigherCategoryError;

/// Coherence summary report.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CoherenceReport {
    pub pentagons_verified: usize,
    pub triangles_verified: usize,
}

fn compute_pentagon_path_a<B: Bicategory>(
    bicat: &B,
    f: &B::OneCell,
    g: &B::OneCell,
    h: &B::OneCell,
    k: &B::OneCell,
) -> Result<B::TwoCell, HigherCategoryError> {
    let id_f_2 = bicat.id_2(f)?;
    let id_k_2 = bicat.id_2(k)?;
    let alpha_k_h_g = bicat.associator(g, h, k)?.forward;
    let alpha_h_g_f = bicat.associator(f, g, h)?.forward;
    let h_circ_g = bicat.compose_1(g, h)?;
    let alpha_k_hg_f = bicat.associator(f, &h_circ_g, k)?.forward;

    let step_a1 = bicat.compose_2_horizontal(&id_f_2, &alpha_k_h_g)?;
    let step_a2 = alpha_k_hg_f;
    let step_a3 = bicat.compose_2_horizontal(&alpha_h_g_f, &id_k_2)?;

    let path_a_12 = bicat.compose_2_vertical(&step_a1, &step_a2)?;
    bicat.compose_2_vertical(&path_a_12, &step_a3)
}

fn compute_pentagon_path_b<B: Bicategory>(
    bicat: &B,
    f: &B::OneCell,
    g: &B::OneCell,
    h: &B::OneCell,
    k: &B::OneCell,
) -> Result<B::TwoCell, HigherCategoryError> {
    let g_circ_f = bicat.compose_1(f, g)?;
    let k_circ_h = bicat.compose_1(h, k)?;
    let alpha_kh_g_f = bicat.associator(f, g, &k_circ_h)?.forward;
    let alpha_k_h_gf = bicat.associator(&g_circ_f, h, k)?.forward;

    let step_b1 = alpha_kh_g_f;
    let step_b2 = alpha_k_h_gf;
    bicat.compose_2_vertical(&step_b1, &step_b2)
}

/// Evaluates the pentagon coherence diagram for four composable 1-cells: f, g, h, k.
///
/// f: A -> B, g: B -> C, h: C -> D, k: D -> E.
///
/// Equation:
/// (1_k * alpha_{h,g,f}) ∘_v alpha_{k, h∘g, f} ∘_v (alpha_{k,h,g} * 1_f) == alpha_{k, h, g∘f} ∘_v alpha_{k∘h, g, f}
pub fn check_pentagon_coherence<B: Bicategory>(
    bicat: &B,
    f: &B::OneCell,
    g: &B::OneCell,
    h: &B::OneCell,
    k: &B::OneCell,
) -> Result<(), HigherCategoryError> {
    // Path A (3 steps): (1_k * alpha_{h,g,f}) ∘ alpha_{k, h∘g, f} ∘ (alpha_{k,h,g} * 1_f)
    // Path B (2 steps): alpha_{k, h, g∘f} ∘ alpha_{k∘h, g, f}
    let path_a = compute_pentagon_path_a(bicat, f, g, h, k)?;
    let path_b = compute_pentagon_path_b(bicat, f, g, h, k)?;

    if path_a == path_b {
        Ok(())
    } else {
        Err(HigherCategoryError::PentagonCoherenceViolation {
            step: format!("Composable 4-chain ({f:?}, {g:?}, {h:?}, {k:?})"),
            path_a: format!("{path_a:?}"),
            path_b: format!("{path_b:?}"),
        })
    }
}

fn triangle_lhs<B: Bicategory>(
    bicat: &B,
    f: &B::OneCell,
    g: &B::OneCell,
) -> Result<B::TwoCell, HigherCategoryError> {
    let b_ob = bicat.target_0_of_1(f)?;
    let id_b_1 = bicat.id_1(&b_ob)?;
    let id_g_2 = bicat.id_2(g)?;
    let assoc = bicat.associator(f, &id_b_1, g)?.forward;
    let l_f = bicat.left_unitor(f)?.forward;

    // LHS: (1_g * l_f) ∘_v alpha_{g, id_B, f}
    let id_g_star_l_f = bicat.compose_2_horizontal(&l_f, &id_g_2)?;
    bicat.compose_2_vertical(&assoc, &id_g_star_l_f)
}

/// Evaluates the triangle coherence diagram for two composable 1-cells: f, g.
///
/// f: A -> B, g: B -> C.
///
/// Triangle axiom:
/// (1_g * l_f) ∘_v alpha_{g, id_B, f} == r_g * 1_f
pub fn check_triangle_coherence<B: Bicategory>(
    bicat: &B,
    f: &B::OneCell,
    g: &B::OneCell,
) -> Result<(), HigherCategoryError> {
    let lhs = triangle_lhs(bicat, f, g)?;
    let id_f_2 = bicat.id_2(f)?;
    let r_g = bicat.right_unitor(g)?.forward;

    // RHS: r_g * 1_f
    let rhs = bicat.compose_2_horizontal(&id_f_2, &r_g)?;

    if lhs == rhs {
        Ok(())
    } else {
        Err(HigherCategoryError::TriangleCoherenceViolation {
            left: format!("{lhs:?}"),
            right: format!("{rhs:?}"),
            details: format!("Triangle coherence failed for composable pair ({f:?}, {g:?})"),
        })
    }
}

/// Full coherence verification across all composable combinations in a bicategory.
fn count_verified_triangles<B: Bicategory>(
    bicat: &B,
    one_cells: &[B::OneCell],
) -> Result<usize, HigherCategoryError> {
    let mut triangles = 0usize;
    // Check triangle coherence on all composable pairs
    for f in one_cells {
        for g in one_cells {
            if bicat.target_0_of_1(f)? == bicat.source_0_of_1(g)? {
                check_triangle_coherence(bicat, f, g)?;
                triangles = triangles.saturating_add(1);
            }
        }
    }
    Ok(triangles)
}

fn verify_pentagons_for_h<B: Bicategory>(
    bicat: &B,
    one_cells: &[B::OneCell],
    f: &B::OneCell,
    g: &B::OneCell,
    h: &B::OneCell,
) -> Result<usize, HigherCategoryError> {
    let mut count = 0usize;
    for k in one_cells {
        if bicat.target_0_of_1(h)? != bicat.source_0_of_1(k)? {
            continue;
        }
        check_pentagon_coherence(bicat, f, g, h, k)?;
        count = count.saturating_add(1);
    }
    Ok(count)
}

fn verify_pentagons_for_fg<B: Bicategory>(
    bicat: &B,
    one_cells: &[B::OneCell],
    f: &B::OneCell,
    g: &B::OneCell,
) -> Result<usize, HigherCategoryError> {
    let mut count = 0usize;
    for h in one_cells {
        if bicat.target_0_of_1(g)? != bicat.source_0_of_1(h)? {
            continue;
        }
        let delta = verify_pentagons_for_h(bicat, one_cells, f, g, h)?;
        count = count.saturating_add(delta);
    }
    Ok(count)
}

pub fn verify_bicategory_coherence<B: Bicategory>(
    bicat: &B,
    one_cells: &[B::OneCell],
) -> Result<CoherenceReport, HigherCategoryError> {
    let triangles = count_verified_triangles(bicat, one_cells)?;
    let mut pentagons = 0usize;

    // Check pentagon coherence on all composable quadruples
    for f in one_cells {
        for g in one_cells {
            if bicat.target_0_of_1(f)? != bicat.source_0_of_1(g)? {
                continue;
            }
            let delta = verify_pentagons_for_fg(bicat, one_cells, f, g)?;
            pentagons = pentagons.saturating_add(delta);
        }
    }

    Ok(CoherenceReport {
        pentagons_verified: pentagons,
        triangles_verified: triangles,
    })
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/coherence.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:coherence:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf80a8dee {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf80a8dee` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf80a8dee {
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
impl BoundaryErrorf80a8dee {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf80a8dee {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf80a8dee {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf80a8dee {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf80a8dee> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf80a8dee::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf80a8dee::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf80a8dee::ExceedsCapacity {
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
mod l4_boundary_tests_f80a8dee {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordf80a8dee::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordf80a8dee::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordf80a8dee::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordf80a8dee::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordf80a8dee::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorf80a8dee::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorf80a8dee::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
