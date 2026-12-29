//! DER-14500, DER-14501, DER-14502, and DER-14503. Stage 5 finite checks for
//! exact integer graph cohomology `H^0(G; Z)` and `H^1(G; Z)` (`DER-14500`,
//! `DER-13003`), `Z/2` Cech context-cover cohomology and dual parity witnesses
//! (`DER-14501`, `DER-116`, `DER-52`), the unified three-instance
//! `LocalGlobalSystem` obstruction schema separating constructive `OWE-33` from
//! `WLEM`-priced `OWE-28` (`DER-14502`, `DER-13004`, `DER-361`), and exact
//! simplicial cochain complexes with `i128` Bareiss and Smith ranks (`DER-14503`,
//! `DER-55`, `DER-206`, first derived slice toward `IMG-01`).
//!
//! Lean modules mirrored:
//! - `WitnessedDifference.GraphTallyCohomology`
//!   (`fm/lean/Math/WitnessedDifference/GraphTallyCohomology.lean`)
//! - `WitnessedDifference.CechContextCohomology`
//!   (`fm/lean/Math/WitnessedDifference/CechContextCohomology.lean`)
//! - `WitnessedDifference.LocalGlobalObstructionSchema`
//!   (`fm/lean/WitnessedDifference/LocalGlobalObstructionSchema.lean`)
//! - `WitnessedDifference.SimplicialCochainComplexSlice`
//!   (`fm/lean/Math/WitnessedDifference/SimplicialCochainComplexSlice.lean`)
//!
//! Legacy source: none. Integers only; zero floats; 100% checked arithmetic,
//! bounds-checked slice indexing, and `try_from` conversions returning [`Refused`].

use std::collections::{BTreeMap, VecDeque};

use crate::spine::information::higher_categories_stage4::{
    self, coboundary_of_table2, enumerate_bounded_walks, related_closure_checked,
    strict_zero_table3, xyz_table3, BoolTable2, BoolTable3, CarrierTypeTag, DeclaredFamilyArrow,
    FiniteHFamily, FiniteWalk, HeteroFamilyObj, ReadoutTypeTag, WalkEquation,
    WalkStep as Stage4WalkStep,
};
use crate::spine::information::witnessed_identity_stage3::{
    self, stage3_xor_obs, FiniteWPath, Stage3DiffObs,
};

/// Maximum place count accepted by [`DirectedGraph`].
pub const MAX_GRAPH_PLACES: usize = 64;
/// Maximum link count accepted by [`DirectedGraph`].
pub const MAX_GRAPH_LINKS: usize = 256;
/// Maximum variable count accepted by [`Z2CechSystem`].
pub const MAX_CECH_VARS: usize = 64;
/// Maximum context count accepted by [`Z2CechSystem`].
pub const MAX_CECH_CTXS: usize = 64;
/// Maximum vertex count accepted by [`SimplicialComplex`].
pub const MAX_SIMPLICIAL_VERTICES: usize = 12;
/// Maximum simplex dimension accepted by [`SimplicialComplex`].
pub const MAX_SIMPLICIAL_DIM: usize = 8;

/// Typed refusal returned whenever an integer operation overflows, a conversion
/// leaves its target width, a bounded model exceeds its declared cap, a model
/// violates structural invariants, or a non-exact cochain refuses potential
/// integration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
    NonExactCochain {
        chord_index: usize,
        chord_link: usize,
        cycle_tally: i128,
    },
    RankMismatch {
        what: &'static str,
        expected: usize,
        actual: usize,
    },
}

impl From<witnessed_identity_stage3::Refused> for Refused {
    fn from(err: witnessed_identity_stage3::Refused) -> Self {
        match err {
            witnessed_identity_stage3::Refused::Overflow { op } => Refused::Overflow { op },
            witnessed_identity_stage3::Refused::DomainBound { param, given, max } => {
                Refused::DomainBound { param, given, max }
            }
            witnessed_identity_stage3::Refused::InvalidModel { reason } => {
                Refused::InvalidModel { reason }
            }
        }
    }
}

impl From<higher_categories_stage4::Refused> for Refused {
    fn from(err: higher_categories_stage4::Refused) -> Self {
        match err {
            higher_categories_stage4::Refused::Overflow { op } => Refused::Overflow { op },
            higher_categories_stage4::Refused::DomainBound { param, given, max } => {
                Refused::DomainBound { param, given, max }
            }
            higher_categories_stage4::Refused::InvalidModel { reason } => {
                Refused::InvalidModel { reason }
            }
            higher_categories_stage4::Refused::CarrierWitnessMismatch { .. } => {
                Refused::InvalidModel {
                    reason: "carrier witness mismatch in Stage 4 family helper",
                }
            }
            higher_categories_stage4::Refused::ReadoutWitnessMismatch { .. } => {
                Refused::InvalidModel {
                    reason: "readout witness mismatch in Stage 4 family helper",
                }
            }
            higher_categories_stage4::Refused::IncompleteCongruenceSearch { .. } => {
                Refused::InvalidModel {
                    reason: "incomplete congruence search in Stage 4 family helper",
                }
            }
        }
    }
}

/// Checked `usize` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `usize` left shift with explicit refusal tag.
#[inline(always)]
pub fn ck_shl_usize(val: usize, shift: u32, op: &'static str) -> Result<usize, Refused> {
    val.checked_shl(shift).ok_or(Refused::Overflow { op })
}

/// Checked `usize` right shift with explicit refusal tag.
#[inline(always)]
pub fn ck_shr_usize(val: usize, shift: u32, op: &'static str) -> Result<usize, Refused> {
    val.checked_shr(shift).ok_or(Refused::Overflow { op })
}

/// Checked `usize -> u32` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u32(val: usize, op: &'static str) -> Result<u32, Refused> {
    u32::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> u8` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_u8_from_usize(val: usize, op: &'static str) -> Result<u8, Refused> {
    u8::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `u8 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_u8(val: u8, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `usize -> i128` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i128_from_usize(val: usize, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64 -> i128` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_i128_from_i64(val: i64, op: &'static str) -> Result<i128, Refused> {
    i128::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i128 -> usize` conversion with explicit refusal tag.
#[inline(always)]
pub fn ck_usize_from_i128(val: i128, op: &'static str) -> Result<usize, Refused> {
    usize::try_from(val).map_err(|_| Refused::Overflow { op })
}

/// Checked `i64` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul_i64(a: i64, b: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `i64` negation with explicit refusal tag.
#[inline(always)]
pub fn ck_neg_i64(a: i64, op: &'static str) -> Result<i64, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `i128` addition with explicit refusal tag.
#[inline(always)]
pub fn ck_add_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` subtraction with explicit refusal tag.
#[inline(always)]
pub fn ck_sub_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_sub(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` multiplication with explicit refusal tag.
#[inline(always)]
pub fn ck_mul_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_mul(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` division with explicit refusal tag.
#[inline(always)]
pub fn ck_div_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_div(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` remainder with explicit refusal tag.
#[inline(always)]
pub fn ck_rem_i128(a: i128, b: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_rem(b).ok_or(Refused::Overflow { op })
}

/// Checked `i128` negation with explicit refusal tag.
#[inline(always)]
pub fn ck_neg_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_neg().ok_or(Refused::Overflow { op })
}

/// Checked `i128` absolute value with explicit refusal tag.
#[inline(always)]
pub fn ck_abs_i128(a: i128, op: &'static str) -> Result<i128, Refused> {
    a.checked_abs().ok_or(Refused::Overflow { op })
}

#[inline(always)]
fn slice_ref<'a, T>(xs: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    xs.get(idx).ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn slice_copy<T: Copy>(xs: &[T], idx: usize, reason: &'static str) -> Result<T, Refused> {
    xs.get(idx).copied().ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn set_slot<T>(xs: &mut [T], idx: usize, val: T, reason: &'static str) -> Result<(), Refused> {
    let slot = xs.get_mut(idx).ok_or(Refused::InvalidModel { reason })?;
    *slot = val;
    Ok(())
}

#[inline(always)]
fn mat_get<T: Copy>(
    mat: &[Vec<T>],
    row: usize,
    col: usize,
    reason: &'static str,
) -> Result<T, Refused> {
    let r = mat.get(row).ok_or(Refused::InvalidModel { reason })?;
    r.get(col).copied().ok_or(Refused::InvalidModel { reason })
}

#[inline(always)]
fn mat_set<T>(
    mat: &mut [Vec<T>],
    row: usize,
    col: usize,
    val: T,
    reason: &'static str,
) -> Result<(), Refused> {
    let r = mat.get_mut(row).ok_or(Refused::InvalidModel { reason })?;
    let slot = r.get_mut(col).ok_or(Refused::InvalidModel { reason })?;
    *slot = val;
    Ok(())
}

// ============================================================================
// 1. Exact Integer Graph Cohomology H^0(G; Z) & H^1(G; Z) (`DER-14500`)
// ============================================================================

/// One directed link `src -> tgt` carrying an integer tally `tally` (`DER-13003`, `DER-14500`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GraphLink {
    pub src: usize,
    pub tgt: usize,
    pub tally: i64,
}

/// Finite directed graph with `num_places` places (`0..num_places`) and `links.len()` links.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectedGraph {
    pub num_places: usize,
    pub links: Vec<GraphLink>,
}

impl DirectedGraph {
    /// Construct a bounds-checked finite directed graph.
    pub fn new_checked(num_places: usize, links: Vec<GraphLink>) -> Result<Self, Refused> {
        let out = Self { num_places, links };
        out.validate()?;
        Ok(out)
    }

    /// Validate domain caps and endpoint bounds on `self`.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.num_places > MAX_GRAPH_PLACES {
            return Err(Refused::DomainBound {
                param: "num_places",
                given: self.num_places,
                max: MAX_GRAPH_PLACES,
            });
        }
        if self.links.len() > MAX_GRAPH_LINKS {
            return Err(Refused::DomainBound {
                param: "num_links",
                given: self.links.len(),
                max: MAX_GRAPH_LINKS,
            });
        }
        for lnk in &self.links {
            if lnk.src >= self.num_places || lnk.tgt >= self.num_places {
                return Err(Refused::InvalidModel {
                    reason: "DirectedGraph link endpoint out of place range",
                });
            }
        }
        Ok(())
    }

    /// Extract the built-in 1-cochain `w` from link tallies as `Vec<i128>`.
    pub fn default_cochain1(&self) -> Result<Vec<i128>, Refused> {
        self.validate()?;
        let mut out = Vec::with_capacity(self.links.len());
        for lnk in &self.links {
            out.push(ck_i128_from_i64(lnk.tally, "default_cochain1 tally")?);
        }
        Ok(out)
    }
}

/// One oriented walk step along link `link_idx`: `forward = true` adds `w[link_idx]`,
/// `forward = false` subtracts `w[link_idx]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WalkStep {
    pub link_idx: usize,
    pub forward: bool,
}

/// Closed chord-basis walk anchored at a component root `root_place` for non-forest
/// link `chord_link` (`route(src) ; fwd(chord_link) ; reverse(route(tgt))`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChordBasisCycle {
    pub chord_index: usize,
    pub chord_link: usize,
    pub root_place: usize,
    pub steps: Vec<WalkStep>,
    pub chain1_coeffs: Vec<i128>,
}

/// Constructive BFS spanning-forest, component, Betti-rank, and chord-cycle basis
/// package for a [`DirectedGraph`] (`DER-14500`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphCohomologyAnalysis {
    pub num_places: usize,
    pub num_links: usize,
    pub comp_count: usize,
    pub uf_comp_count: usize,
    pub b0: usize,
    pub b1: usize,
    pub rank_d0: usize,
    pub comp_roots: Vec<usize>,
    pub comp_of_place: Vec<usize>,
    pub root_of_place: Vec<usize>,
    pub forest_links: Vec<usize>,
    pub is_forest_link: Vec<bool>,
    pub tree_routes: Vec<Vec<WalkStep>>,
    pub chord_links: Vec<usize>,
    pub chord_cycles: Vec<ChordBasisCycle>,
    pub euler_poincare_lhs: i128,
    pub euler_poincare_rhs: i128,
}

impl GraphCohomologyAnalysis {
    /// Validate internal spanning-forest, Betti-rank, and chord-basis invariants.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.num_places > MAX_GRAPH_PLACES {
            return Err(Refused::DomainBound {
                param: "num_places",
                given: self.num_places,
                max: MAX_GRAPH_PLACES,
            });
        }
        if self.num_links > MAX_GRAPH_LINKS {
            return Err(Refused::DomainBound {
                param: "num_links",
                given: self.num_links,
                max: MAX_GRAPH_LINKS,
            });
        }
        if self.b0 != self.comp_count
            || self.uf_comp_count != self.comp_count
            || self.comp_count > self.num_places
        {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis component count invariant violated",
            });
        }
        let exp_forest = ck_sub(self.num_places, self.comp_count, "GraphCohomologyAnalysis n - c")?;
        if self.rank_d0 != exp_forest || self.forest_links.len() != exp_forest {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis forest rank invariant violated",
            });
        }
        let m_plus_c = ck_add(self.num_links, self.comp_count, "GraphCohomologyAnalysis m + c")?;
        let exp_b1 = ck_sub(m_plus_c, self.num_places, "GraphCohomologyAnalysis m + c - n")?;
        if self.b1 != exp_b1 {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis b1 rank invariant violated",
            });
        }
        if self.comp_roots.len() != self.comp_count
            || self.comp_of_place.len() != self.num_places
            || self.root_of_place.len() != self.num_places
            || self.is_forest_link.len() != self.num_links
            || self.tree_routes.len() != self.num_places
            || self.chord_links.len() != self.b1
            || self.chord_cycles.len() != self.b1
        {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis slice length mismatch",
            });
        }
        for &cid in &self.comp_of_place {
            if cid >= self.comp_count {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis component id out of range",
                });
            }
        }
        for &r in &self.root_of_place {
            if r >= self.num_places
                || slice_copy(&self.root_of_place, r, "GraphCohomologyAnalysis root idemp")? != r
            {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis root_of_place is not idempotent in range",
                });
            }
        }
        for (idx, &fe) in self.forest_links.iter().enumerate() {
            if fe >= self.num_links
                || !slice_copy(&self.is_forest_link, fe, "GraphCohomologyAnalysis forest flag")?
            {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis invalid forest link entry",
                });
            }
            if idx > 0 {
                let prev = slice_copy(
                    &self.forest_links,
                    ck_sub(idx, 1, "GraphCohomologyAnalysis prev forest")?,
                    "GraphCohomologyAnalysis read prev forest",
                )?;
                if prev >= fe {
                    return Err(Refused::InvalidModel {
                        reason: "GraphCohomologyAnalysis forest_links must be strictly increasing",
                    });
                }
            }
        }
        for (idx, &ce) in self.chord_links.iter().enumerate() {
            if ce >= self.num_links
                || slice_copy(&self.is_forest_link, ce, "GraphCohomologyAnalysis chord flag")?
            {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis invalid chord link entry",
                });
            }
            if idx > 0 {
                let prev = slice_copy(
                    &self.chord_links,
                    ck_sub(idx, 1, "GraphCohomologyAnalysis prev chord")?,
                    "GraphCohomologyAnalysis read prev chord",
                )?;
                if prev >= ce {
                    return Err(Refused::InvalidModel {
                        reason: "GraphCohomologyAnalysis chord_links must be strictly increasing",
                    });
                }
            }
        }
        let mut forest_true_count: usize = 0;
        for &flag in &self.is_forest_link {
            if flag {
                forest_true_count =
                    ck_add(forest_true_count, 1, "GraphCohomologyAnalysis forest count")?;
            }
        }
        if forest_true_count != exp_forest {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis is_forest_link count mismatch",
            });
        }
        for (idx, cyc) in self.chord_cycles.iter().enumerate() {
            let expected_chord = slice_copy(
                &self.chord_links,
                idx,
                "GraphCohomologyAnalysis expected chord",
            )?;
            if cyc.chord_index != idx
                || cyc.chord_link != expected_chord
                || cyc.root_place >= self.num_places
                || cyc.chain1_coeffs.len() != self.num_links
            {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis malformed ChordBasisCycle",
                });
            }
            for &other_chord in &self.chord_links {
                let c_val = slice_copy(
                    &cyc.chain1_coeffs,
                    other_chord,
                    "GraphCohomologyAnalysis chord coeff",
                )?;
                let exp_c = if other_chord == expected_chord { 1_i128 } else { 0_i128 };
                if c_val != exp_c {
                    return Err(Refused::InvalidModel {
                        reason: "GraphCohomologyAnalysis chord basis Kronecker delta violated",
                    });
                }
            }
        }
        Ok(())
    }

    /// Validate that `self` is a valid spanning-forest cohomology analysis of `graph`.
    pub fn validate_for(&self, graph: &DirectedGraph) -> Result<(), Refused> {
        graph.validate()?;
        self.validate()?;
        if self.num_places != graph.num_places || self.num_links != graph.links.len() {
            return Err(Refused::InvalidModel {
                reason: "GraphCohomologyAnalysis dimensions do not match DirectedGraph",
            });
        }
        for lnk in &graph.links {
            let rs = slice_copy(&self.root_of_place, lnk.src, "validate_for root src")?;
            let rt = slice_copy(&self.root_of_place, lnk.tgt, "validate_for root tgt")?;
            if rs != rt {
                return Err(Refused::InvalidModel {
                    reason: "GraphCohomologyAnalysis link endpoints do not share component root",
                });
            }
        }
        let zeros = vec![0_i128; self.num_links];
        for v in 0..self.num_places {
            let r = slice_copy(&self.root_of_place, v, "validate_for place root")?;
            let route = slice_ref(&self.tree_routes, v, "validate_for tree route")?;
            for st in route {
                if !slice_copy(&self.is_forest_link, st.link_idx, "validate_for route forest")? {
                    return Err(Refused::InvalidModel {
                        reason: "GraphCohomologyAnalysis tree_route uses non-forest link",
                    });
                }
            }
            let _ = eval_walk_tally(graph, &zeros, route, r, v)?;
        }
        Ok(())
    }
}

/// Evaluate `coboundary0(G, phi)[e] = phi[tgt(e)] - phi[src(e)]` (`DER-14500`).
pub fn graph_coboundary0(graph: &DirectedGraph, phi: &[i128]) -> Result<Vec<i128>, Refused> {
    graph.validate()?;
    if phi.len() != graph.num_places {
        return Err(Refused::InvalidModel {
            reason: "graph_coboundary0 0-cochain length mismatch",
        });
    }
    let mut out = Vec::with_capacity(graph.links.len());
    for lnk in &graph.links {
        let p_tgt = slice_copy(phi, lnk.tgt, "graph_coboundary0 tgt")?;
        let p_src = slice_copy(phi, lnk.src, "graph_coboundary0 src")?;
        out.push(ck_sub_i128(p_tgt, p_src, "graph_coboundary0 diff")?);
    }
    Ok(out)
}

/// Explicit `m x n` integer matrix for `coboundary0 : Z^n -> Z^m`.
pub fn graph_d0_matrix(graph: &DirectedGraph) -> Result<Vec<Vec<i128>>, Refused> {
    graph.validate()?;
    let n = graph.num_places;
    let m = graph.links.len();
    let neg_one = ck_sub_i128(0, 1, "graph_d0_matrix neg_one")?;
    let mut mat = vec![vec![0_i128; n]; m];
    for (row_idx, lnk) in graph.links.iter().enumerate() {
        if lnk.src != lnk.tgt {
            mat_set(&mut mat, row_idx, lnk.src, neg_one, "graph_d0_matrix src")?;
            mat_set(&mut mat, row_idx, lnk.tgt, 1, "graph_d0_matrix tgt")?;
        }
    }
    Ok(mat)
}

/// Check whether `phi` lies in `ker(coboundary0) = H^0(G; Z)` and verify equivalence
/// with constancy on walk-connected components (`h0_ker_iff_walk_constant`).
pub fn check_h0_cocycle_and_component_constancy(
    graph: &DirectedGraph,
    analysis: &GraphCohomologyAnalysis,
    phi: &[i128],
) -> Result<(bool, bool), Refused> {
    analysis.validate_for(graph)?;
    if phi.len() != graph.num_places {
        return Err(Refused::InvalidModel {
            reason: "check_h0_cocycle phi length mismatch",
        });
    }
    let d0_phi = graph_coboundary0(graph, phi)?;
    let in_ker = d0_phi.iter().all(|&v| v == 0);
    let mut comp_const = true;
    for v in 0..graph.num_places {
        let r = slice_copy(&analysis.root_of_place, v, "check_h0 root")?;
        let pv = slice_copy(phi, v, "check_h0 pv")?;
        let pr = slice_copy(phi, r, "check_h0 pr")?;
        if pv != pr {
            comp_const = false;
        }
    }
    Ok((in_ker, comp_const))
}

/// Independent constructive union-find connected-component counter on `0..num_places`.
pub fn union_find_comp_count(graph: &DirectedGraph) -> Result<usize, Refused> {
    graph.validate()?;
    let n = graph.num_places;
    let mut parent = Vec::with_capacity(n);
    for i in 0..n {
        parent.push(i);
    }
    for lnk in &graph.links {
        let ra = uf_find(&mut parent, lnk.src, n)?;
        let rb = uf_find(&mut parent, lnk.tgt, n)?;
        if ra != rb {
            if ra < rb {
                set_slot(&mut parent, rb, ra, "uf union rb->ra")?;
            } else {
                set_slot(&mut parent, ra, rb, "uf union ra->rb")?;
            }
        }
    }
    let mut count: usize = 0;
    for i in 0..n {
        let ri = uf_find(&mut parent, i, n)?;
        if ri == i {
            count = ck_add(count, 1, "uf_comp_count inc")?;
        }
    }
    Ok(count)
}

fn uf_find(parent: &mut [usize], start: usize, bound: usize) -> Result<usize, Refused> {
    let mut cur = start;
    let mut steps: usize = 0;
    while slice_copy(parent, cur, "uf_find read")? != cur {
        if steps > bound {
            return Err(Refused::InvalidModel {
                reason: "uf_find cycle guard exceeded",
            });
        }
        cur = slice_copy(parent, cur, "uf_find advance")?;
        steps = ck_add(steps, 1, "uf_find steps")?;
    }
    let root = cur;
    let mut node = start;
    while node != root {
        let nxt = slice_copy(parent, node, "uf_find compress read")?;
        set_slot(parent, node, root, "uf_find compress write")?;
        node = nxt;
    }
    Ok(root)
}

/// Reverse a sequence of [`WalkStep`]s, flipping step orientation (`Walk.reverse`).
pub fn reverse_walk_steps(steps: &[WalkStep]) -> Result<Vec<WalkStep>, Refused> {
    let mut out = Vec::with_capacity(steps.len());
    let mut rem = steps.len();
    while rem > 0 {
        rem = ck_sub(rem, 1, "reverse_walk_steps dec")?;
        let st = slice_copy(steps, rem, "reverse_walk_steps step")?;
        out.push(WalkStep {
            link_idx: st.link_idx,
            forward: !st.forward,
        });
    }
    Ok(out)
}

/// Evaluate the signed tally of a walk `steps` against an explicit 1-cochain `cochain1`.
pub fn eval_walk_tally(
    graph: &DirectedGraph,
    cochain1: &[i128],
    steps: &[WalkStep],
    start_place: usize,
    end_place: usize,
) -> Result<i128, Refused> {
    graph.validate()?;
    if cochain1.len() != graph.links.len() {
        return Err(Refused::InvalidModel {
            reason: "eval_walk_tally cochain1 length mismatch",
        });
    }
    if start_place >= graph.num_places || end_place >= graph.num_places {
        return Err(Refused::InvalidModel {
            reason: "eval_walk_tally endpoint out of range",
        });
    }
    let mut cur = start_place;
    let mut acc: i128 = 0;
    for st in steps {
        let lnk = slice_copy(&graph.links, st.link_idx, "eval_walk_tally link")?;
        let w = slice_copy(cochain1, st.link_idx, "eval_walk_tally weight")?;
        if st.forward {
            if cur != lnk.src {
                return Err(Refused::InvalidModel {
                    reason: "eval_walk_tally forward step endpoint mismatch",
                });
            }
            acc = ck_add_i128(acc, w, "eval_walk_tally fwd add")?;
            cur = lnk.tgt;
        } else {
            if cur != lnk.tgt {
                return Err(Refused::InvalidModel {
                    reason: "eval_walk_tally backward step endpoint mismatch",
                });
            }
            acc = ck_sub_i128(acc, w, "eval_walk_tally bwd sub")?;
            cur = lnk.src;
        }
    }
    if cur != end_place {
        return Err(Refused::InvalidModel {
            reason: "eval_walk_tally final place mismatch",
        });
    }
    Ok(acc)
}

/// Constructive BFS connected-component counter, spanning-forest extractor,
/// chord-cycle basis extractor, and exact Betti rank verifier (`DER-14500`).
pub fn analyze_graph_cohomology(graph: &DirectedGraph) -> Result<GraphCohomologyAnalysis, Refused> {
    graph.validate()?;
    let n = graph.num_places;
    let m = graph.links.len();

    let mut full_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for lnk in &graph.links {
        let src_list = full_adj.get_mut(lnk.src).ok_or(Refused::InvalidModel {
            reason: "analyze_graph full_adj src",
        })?;
        src_list.push(lnk.tgt);
        if lnk.tgt != lnk.src {
            let tgt_list = full_adj.get_mut(lnk.tgt).ok_or(Refused::InvalidModel {
                reason: "analyze_graph full_adj tgt",
            })?;
            tgt_list.push(lnk.src);
        }
    }

    // 1. Constructive full-graph BFS connected-component count.
    let mut bfs_seen = vec![false; n];
    let mut full_bfs_comp_count: usize = 0;
    for start in 0..n {
        if slice_copy(&bfs_seen, start, "analyze_graph bfs_seen")? {
            continue;
        }
        full_bfs_comp_count = ck_add(full_bfs_comp_count, 1, "analyze_graph full_bfs_comp")?;
        set_slot(&mut bfs_seen, start, true, "analyze_graph mark bfs root")?;
        let mut q = VecDeque::new();
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            let nbrs = slice_ref(&full_adj, u, "analyze_graph full nbrs")?;
            for &nbr in nbrs {
                if !slice_copy(&bfs_seen, nbr, "analyze_graph bfs nbr")? {
                    set_slot(&mut bfs_seen, nbr, true, "analyze_graph mark bfs nbr")?;
                    q.push_back(nbr);
                }
            }
        }
    }

    // 2. Canonical ascending link-order spanning forest via constructive union-find.
    let mut uf_parent = Vec::with_capacity(n);
    for i in 0..n {
        uf_parent.push(i);
    }
    let mut is_forest_link = vec![false; m];
    let mut forest_links = Vec::new();
    let mut forest_adj: Vec<Vec<(usize, usize, bool)>> = vec![Vec::new(); n];
    for (e_idx, lnk) in graph.links.iter().enumerate() {
        let ra = uf_find(&mut uf_parent, lnk.src, n)?;
        let rb = uf_find(&mut uf_parent, lnk.tgt, n)?;
        if ra != rb {
            if ra < rb {
                set_slot(&mut uf_parent, rb, ra, "analyze_graph uf rb->ra")?;
            } else {
                set_slot(&mut uf_parent, ra, rb, "analyze_graph uf ra->rb")?;
            }
            set_slot(&mut is_forest_link, e_idx, true, "analyze_graph mark forest")?;
            forest_links.push(e_idx);
            let src_list = forest_adj.get_mut(lnk.src).ok_or(Refused::InvalidModel {
                reason: "analyze_graph forest_adj src",
            })?;
            src_list.push((lnk.tgt, e_idx, true));
            let tgt_list = forest_adj.get_mut(lnk.tgt).ok_or(Refused::InvalidModel {
                reason: "analyze_graph forest_adj tgt",
            })?;
            tgt_list.push((lnk.src, e_idx, false));
        }
    }

    // 3. Unique forest-only root routes via BFS on `forest_adj`.
    let mut visited = vec![false; n];
    let mut comp_of_place = vec![0_usize; n];
    let mut root_of_place = vec![0_usize; n];
    let mut tree_routes: Vec<Vec<WalkStep>> = vec![Vec::new(); n];
    let mut comp_roots = Vec::new();
    let mut comp_count: usize = 0;

    for start in 0..n {
        if slice_copy(&visited, start, "analyze_graph visited")? {
            continue;
        }
        let cid = comp_count;
        comp_count = ck_add(comp_count, 1, "analyze_graph comp_count")?;
        comp_roots.push(start);
        set_slot(&mut visited, start, true, "analyze_graph mark root")?;
        set_slot(&mut comp_of_place, start, cid, "analyze_graph root cid")?;
        set_slot(&mut root_of_place, start, start, "analyze_graph root self")?;

        let mut queue = VecDeque::new();
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            let u_route = slice_ref(&tree_routes, u, "analyze_graph u_route")?.clone();
            let neighbors = slice_ref(&forest_adj, u, "analyze_graph neighbors")?;
            for &(nbr, e_idx, forward) in neighbors {
                if !slice_copy(&visited, nbr, "analyze_graph nbr visited")? {
                    set_slot(&mut visited, nbr, true, "analyze_graph mark nbr")?;
                    set_slot(&mut comp_of_place, nbr, cid, "analyze_graph nbr cid")?;
                    set_slot(&mut root_of_place, nbr, start, "analyze_graph nbr root")?;
                    let mut nbr_route = u_route.clone();
                    nbr_route.push(WalkStep {
                        link_idx: e_idx,
                        forward,
                    });
                    set_slot(&mut tree_routes, nbr, nbr_route, "analyze_graph write route")?;
                    queue.push_back(nbr);
                }
            }
        }
    }

    let uf_comp_count = union_find_comp_count(graph)?;
    if comp_count != full_bfs_comp_count || comp_count != uf_comp_count {
        return Err(Refused::RankMismatch {
            what: "BFS comp_count vs union-find comp_count",
            expected: full_bfs_comp_count,
            actual: uf_comp_count,
        });
    }

    let expected_forest_len = ck_sub(n, comp_count, "analyze_graph n - c")?;
    if forest_links.len() != expected_forest_len {
        return Err(Refused::RankMismatch {
            what: "spanning forest link count",
            expected: expected_forest_len,
            actual: forest_links.len(),
        });
    }

    let m_plus_c = ck_add(m, comp_count, "analyze_graph m + c")?;
    let b1 = ck_sub(m_plus_c, n, "analyze_graph m + c - n")?;
    let b0 = comp_count;

    let mut chord_links = Vec::with_capacity(b1);
    for e_idx in 0..m {
        if !slice_copy(&is_forest_link, e_idx, "analyze_graph check chord")? {
            chord_links.push(e_idx);
        }
    }
    if chord_links.len() != b1 {
        return Err(Refused::RankMismatch {
            what: "chord link count vs b1",
            expected: b1,
            actual: chord_links.len(),
        });
    }

    let neg_one = ck_sub_i128(0, 1, "analyze_graph neg_one")?;
    let mut chord_cycles = Vec::with_capacity(b1);
    for (chord_index, &chord_link) in chord_links.iter().enumerate() {
        let lnk = slice_copy(&graph.links, chord_link, "analyze_graph chord lnk")?;
        let r_src = slice_copy(&root_of_place, lnk.src, "analyze_graph r_src")?;
        let r_tgt = slice_copy(&root_of_place, lnk.tgt, "analyze_graph r_tgt")?;
        if r_src != r_tgt {
            return Err(Refused::InvalidModel {
                reason: "chord link endpoints lie in distinct components",
            });
        }
        let route_src = slice_ref(&tree_routes, lnk.src, "analyze_graph route_src")?;
        let route_tgt = slice_ref(&tree_routes, lnk.tgt, "analyze_graph route_tgt")?;
        let rev_tgt = reverse_walk_steps(route_tgt)?;

        let mut steps = Vec::with_capacity(ck_add(
            ck_add(route_src.len(), 1, "cycle len +1")?,
            rev_tgt.len(),
            "cycle len +rev",
        )?);
        steps.extend_from_slice(route_src);
        steps.push(WalkStep {
            link_idx: chord_link,
            forward: true,
        });
        steps.extend_from_slice(&rev_tgt);

        let mut coeffs = vec![0_i128; m];
        for st in &steps {
            let cur_c = slice_copy(&coeffs, st.link_idx, "analyze_graph coeff read")?;
            let delta = if st.forward { 1_i128 } else { neg_one };
            let next_c = ck_add_i128(cur_c, delta, "analyze_graph coeff add")?;
            set_slot(&mut coeffs, st.link_idx, next_c, "analyze_graph coeff write")?;
        }

        // Verify closed-cycle boundary d0^T(coeffs) == 0 in C_0(G; Z).
        let mut boundary0 = vec![0_i128; n];
        for (e_idx, e_lnk) in graph.links.iter().enumerate() {
            let c_val = slice_copy(&coeffs, e_idx, "analyze_graph b0 coeff")?;
            if c_val != 0 {
                let b_tgt = slice_copy(&boundary0, e_lnk.tgt, "analyze_graph b_tgt")?;
                set_slot(
                    &mut boundary0,
                    e_lnk.tgt,
                    ck_add_i128(b_tgt, c_val, "analyze_graph b_tgt add")?,
                    "analyze_graph b_tgt set",
                )?;
                let b_src = slice_copy(&boundary0, e_lnk.src, "analyze_graph b_src")?;
                set_slot(
                    &mut boundary0,
                    e_lnk.src,
                    ck_sub_i128(b_src, c_val, "analyze_graph b_src sub")?,
                    "analyze_graph b_src set",
                )?;
            }
        }
        if boundary0.iter().any(|&v| v != 0) {
            return Err(Refused::InvalidModel {
                reason: "chord cycle fails closed 1-cycle boundary condition",
            });
        }

        chord_cycles.push(ChordBasisCycle {
            chord_index,
            chord_link,
            root_place: r_src,
            steps,
            chain1_coeffs: coeffs,
        });
    }

    // Cross-check Betti ranks against exact Bareiss integer matrix rank of d0.
    let d0_mat = graph_d0_matrix(graph)?;
    let rank_d0 = bareiss_rank_i128(&d0_mat, n)?;
    if rank_d0 != expected_forest_len {
        return Err(Refused::RankMismatch {
            what: "Bareiss rank(d0) vs n - c",
            expected: expected_forest_len,
            actual: rank_d0,
        });
    }
    let smith = smith_invariant_factors_i128(&d0_mat, n)?;
    if smith.rank != rank_d0 || !smith.torsion_factors.is_empty() {
        return Err(Refused::InvalidModel {
            reason: "graph d0 Smith rank mismatch or unexpected torsion",
        });
    }

    let n_i128 = ck_i128_from_usize(n, "euler n")?;
    let m_i128 = ck_i128_from_usize(m, "euler m")?;
    let b0_i128 = ck_i128_from_usize(b0, "euler b0")?;
    let b1_i128 = ck_i128_from_usize(b1, "euler b1")?;
    let euler_poincare_lhs = ck_sub_i128(n_i128, m_i128, "euler n - m")?;
    let euler_poincare_rhs = ck_sub_i128(b0_i128, b1_i128, "euler b0 - b1")?;
    if euler_poincare_lhs != euler_poincare_rhs {
        return Err(Refused::InvalidModel {
            reason: "Euler-Poincare balance violated on graph",
        });
    }

    Ok(GraphCohomologyAnalysis {
        num_places: n,
        num_links: m,
        comp_count,
        uf_comp_count,
        b0,
        b1,
        rank_d0,
        comp_roots,
        comp_of_place,
        root_of_place,
        forest_links,
        is_forest_link,
        tree_routes,
        chord_links,
        chord_cycles,
        euler_poincare_lhs,
        euler_poincare_rhs,
    })
}

/// Evaluate the cohomology class `[w] in Z^{b1}` of a 1-cochain `cochain1` on the
/// chord-cycle basis (`h1_chord_basis_bij.fwd`).
pub fn eval_h1_chord_class(
    graph: &DirectedGraph,
    analysis: &GraphCohomologyAnalysis,
    cochain1: &[i128],
) -> Result<Vec<i128>, Refused> {
    analysis.validate_for(graph)?;
    if cochain1.len() != graph.links.len() {
        return Err(Refused::InvalidModel {
            reason: "eval_h1_chord_class cochain1 length mismatch",
        });
    }
    let mut coords = Vec::with_capacity(analysis.b1);
    for cyc in &analysis.chord_cycles {
        let walk_t = eval_walk_tally(
            graph,
            cochain1,
            &cyc.steps,
            cyc.root_place,
            cyc.root_place,
        )?;
        let mut dot_t: i128 = 0;
        for (e_idx, &c_val) in cyc.chain1_coeffs.iter().enumerate() {
            if c_val != 0 {
                let w_val = slice_copy(cochain1, e_idx, "eval_h1 dot weight")?;
                let prod = ck_mul_i128(c_val, w_val, "eval_h1 dot mul")?;
                dot_t = ck_add_i128(dot_t, prod, "eval_h1 dot add")?;
            }
        }
        if walk_t != dot_t {
            return Err(Refused::InvalidModel {
                reason: "walk tally and 1-chain pairing disagree on chord cycle",
            });
        }
        coords.push(walk_t);
    }
    Ok(coords)
}

/// Canonical 1-cochain representative for chord-basis coordinates `class_coords in Z^{b1}`
/// (`0` on forest links, `class_coords[j]` on `chord_links[j]`; `h1_chord_basis_bij.bwd`).
pub fn cochain1_from_chord_class(
    analysis: &GraphCohomologyAnalysis,
    class_coords: &[i128],
) -> Result<Vec<i128>, Refused> {
    analysis.validate()?;
    if class_coords.len() != analysis.b1 {
        return Err(Refused::InvalidModel {
            reason: "cochain1_from_chord_class coordinate length mismatch",
        });
    }
    let mut out = vec![0_i128; analysis.num_links];
    for (j, &e_idx) in analysis.chord_links.iter().enumerate() {
        let val = slice_copy(class_coords, j, "cochain1_from_chord_class coord")?;
        set_slot(&mut out, e_idx, val, "cochain1_from_chord_class write")?;
    }
    Ok(out)
}

/// Solve `coboundary0(G, phi) = cochain1` for a component-rooted potential `phi in Z^n`
/// when `[cochain1] == 0`, or return [`Refused::NonExactCochain`] naming the first
/// obstructed chord cycle (`DER-14500`).
pub fn solve_exact_potential(
    graph: &DirectedGraph,
    analysis: &GraphCohomologyAnalysis,
    cochain1: &[i128],
) -> Result<Vec<i128>, Refused> {
    let class_coords = eval_h1_chord_class(graph, analysis, cochain1)?;
    for (j, &val) in class_coords.iter().enumerate() {
        if val != 0 {
            let chord_link = slice_copy(&analysis.chord_links, j, "solve_exact chord_link")?;
            return Err(Refused::NonExactCochain {
                chord_index: j,
                chord_link,
                cycle_tally: val,
            });
        }
    }
    let mut phi = Vec::with_capacity(graph.num_places);
    for v in 0..graph.num_places {
        let r = slice_copy(&analysis.root_of_place, v, "solve_exact root")?;
        let route = slice_ref(&analysis.tree_routes, v, "solve_exact route")?;
        let pot_v = eval_walk_tally(graph, cochain1, route, r, v)?;
        phi.push(pot_v);
    }
    let check_d0 = graph_coboundary0(graph, &phi)?;
    if check_d0 != cochain1 {
        return Err(Refused::InvalidModel {
            reason: "reconstructed tree potential failed coboundary0 verification",
        });
    }
    Ok(phi)
}

/// Decompose any `cochain1 in Z^m` uniquely into `d0(tree_potential) + canonical_chord_rep`
/// verifying the two-sided spanning-forest cohomology bijection (`DER-14500`).
pub fn verify_chord_basis_decomposition(
    graph: &DirectedGraph,
    analysis: &GraphCohomologyAnalysis,
    cochain1: &[i128],
) -> Result<(Vec<i128>, Vec<i128>), Refused> {
    let class_coords = eval_h1_chord_class(graph, analysis, cochain1)?;
    let chord_rep = cochain1_from_chord_class(analysis, &class_coords)?;
    let roundtrip = eval_h1_chord_class(graph, analysis, &chord_rep)?;
    if roundtrip != class_coords {
        return Err(Refused::InvalidModel {
            reason: "chord class roundtrip mismatch",
        });
    }
    let mut diff = Vec::with_capacity(cochain1.len());
    for (i, &w_i) in cochain1.iter().enumerate() {
        let r_i = slice_copy(&chord_rep, i, "decomp chord_rep")?;
        diff.push(ck_sub_i128(w_i, r_i, "decomp w - rep")?);
    }
    let phi = solve_exact_potential(graph, analysis, &diff)?;
    Ok((phi, class_coords))
}

/// Fixture 1 (`DER-13003` / `DER-14500`): `reunion` (`n=3, m=3, c=1, b0=1, b1=1`, class `[38]`).
pub fn graph_fixture_reunion() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        3,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 1 },
            GraphLink { src: 1, tgt: 2, tally: 1 },
            GraphLink { src: 0, tgt: 2, tally: 40 },
        ],
    )
}

/// Fixture 2 (`DER-13003` / `DER-14500`): `chain` (`n=3, m=2, c=1, b0=1, b1=0`, exact).
pub fn graph_fixture_chain() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        3,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 1 },
            GraphLink { src: 1, tgt: 2, tally: 1 },
        ],
    )
}

/// Fixture 3 (`DER-14500`): `tetrahedron_skeleton` (`K_4`, `n=4, m=6, c=1, b0=1, b1=3`).
pub fn graph_fixture_tetrahedron_skeleton() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        4,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 2 },
            GraphLink { src: 0, tgt: 2, tally: 5 },
            GraphLink { src: 0, tgt: 3, tally: 9 },
            GraphLink { src: 1, tgt: 2, tally: 4 },
            GraphLink { src: 1, tgt: 3, tally: 8 },
            GraphLink { src: 2, tgt: 3, tally: 6 },
        ],
    )
}

/// Fixture 4 (`DER-14500`): `cube_skeleton` (`Q_3`, `n=8, m=12, c=1, b0=1, b1=5`).
pub fn graph_fixture_cube_skeleton() -> Result<DirectedGraph, Refused> {
    let mut links = Vec::with_capacity(12);
    for u in 0..8_usize {
        for bit in 0..3_u32 {
            let mask = ck_shl_usize(1, bit, "cube mask")?;
            if (u & mask) == 0 {
                let v = u | mask;
                let tally_u = ck_i128_from_usize(ck_add(u, 1, "cube u+1")?, "cube tally u")?;
                let tally_b = ck_i128_from_usize(ck_add( usize::try_from(bit).map_err(|_| Refused::Overflow { op: "cube bit" })?, 1, "cube bit+1")?, "cube tally b")?;
                let t128 = ck_add_i128(tally_u, tally_b, "cube tally sum")?;
                let tally = i64::try_from(t128).map_err(|_| Refused::Overflow { op: "cube tally i64" })?;
                links.push(GraphLink { src: u, tgt: v, tally });
            }
        }
    }
    DirectedGraph::new_checked(8, links)
}

/// Fixture 5 (`DER-14500`): Disconnected 2-component graph (`n=5, m=5, c=2, b0=2, b1=2`).
/// Component 0 is a 3-cycle on `{0,1,2}` (chord tally `7`), component 1 is a 2-link digon
/// on `{3,4}` (chord tally `11`).
pub fn graph_fixture_disconnected_5_5() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        5,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 2 },
            GraphLink { src: 1, tgt: 2, tally: 3 },
            GraphLink { src: 0, tgt: 2, tally: 12 },
            GraphLink { src: 3, tgt: 4, tally: 4 },
            GraphLink { src: 3, tgt: 4, tally: 15 },
        ],
    )
}

/// Fixture 6 (`DER-14500` Lean `twoCompGraph` exact mirror): Disconnected 2-component graph
/// (`n=4, m=3, c=2, b0=2, b1=1`), component `{0,1}` with parallel links `3` and `10` (chord
/// tally `7`), component `{2,3}` with link `5`.
pub fn graph_fixture_two_comp_lean() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        4,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 3 },
            GraphLink { src: 0, tgt: 1, tally: 10 },
            GraphLink { src: 2, tgt: 3, tally: 5 },
        ],
    )
}

/// Fixture 7 (`DER-14500` isolated-place variant): Disconnected 2-component graph (`n=4, m=3, c=2, b0=2, b1=1`),
/// `reunion` on `{0,1,2}` plus isolated place `3`.
pub fn graph_fixture_disconnected_4_3() -> Result<DirectedGraph, Refused> {
    DirectedGraph::new_checked(
        4,
        vec![
            GraphLink { src: 0, tgt: 1, tally: 1 },
            GraphLink { src: 1, tgt: 2, tally: 1 },
            GraphLink { src: 0, tgt: 2, tally: 40 },
        ],
    )
}

/// Fixture 7 (`DER-14500` census): Petersen 1-skeleton (`n=10, m=15, c=1, b0=1, b1=6`).
pub fn graph_fixture_petersen() -> Result<DirectedGraph, Refused> {
    let pairs: [(usize, usize, i64); 15] = [
        (0, 1, 1),
        (1, 2, 2),
        (2, 3, 3),
        (3, 4, 4),
        (4, 0, 5),
        (0, 5, 1),
        (1, 6, 1),
        (2, 7, 1),
        (3, 8, 1),
        (4, 9, 1),
        (5, 7, 2),
        (7, 9, 2),
        (9, 6, 2),
        (6, 8, 2),
        (8, 5, 2),
    ];
    let mut links = Vec::with_capacity(15);
    for (src, tgt, tally) in pairs {
        links.push(GraphLink { src, tgt, tally });
    }
    DirectedGraph::new_checked(10, links)
}

// ============================================================================
// 2. Z/2 Cech Context-Cover Cohomology & Rank Solver (`DER-14501`)
// ============================================================================

/// Finite `Z/2` (`F_2`) context-cover cochain system with `num_vars` variables,
/// `num_ctxs` contexts, raw incidence lists `contexts`, and mod-2 coboundary matrix
/// `d0_rows : F_2^{num_ctxs x num_vars}` (`DER-14501`, `DER-116`, `DER-52`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z2CechSystem {
    pub num_vars: usize,
    pub num_ctxs: usize,
    pub contexts: Vec<Vec<usize>>,
    pub d0_rows: Vec<Vec<u8>>,
    pub var_degrees: Vec<usize>,
    pub all_even_degrees: bool,
}

impl Z2CechSystem {
    /// Construct a `Z/2` context-cover system from explicit variable lists per context.
    /// Repeated occurrences of a variable inside one context fold modulo 2 in `d0_rows`
    /// while contributing to `var_degrees` (`ContextParityCertificates.degree`).
    pub fn from_contexts_checked(
        num_vars: usize,
        contexts: Vec<Vec<usize>>,
    ) -> Result<Self, Refused> {
        if num_vars > MAX_CECH_VARS {
            return Err(Refused::DomainBound {
                param: "num_vars",
                given: num_vars,
                max: MAX_CECH_VARS,
            });
        }
        let num_ctxs = contexts.len();
        if num_ctxs > MAX_CECH_CTXS {
            return Err(Refused::DomainBound {
                param: "num_ctxs",
                given: num_ctxs,
                max: MAX_CECH_CTXS,
            });
        }
        let mut d0_rows = vec![vec![0_u8; num_vars]; num_ctxs];
        let mut var_degrees = vec![0_usize; num_vars];
        for (c_idx, ctx) in contexts.iter().enumerate() {
            for &v in ctx {
                if v >= num_vars {
                    return Err(Refused::InvalidModel {
                        reason: "Z2CechSystem context variable out of range",
                    });
                }
                let cur = mat_get(&d0_rows, c_idx, v, "Z2CechSystem read d0")?;
                mat_set(&mut d0_rows, c_idx, v, cur ^ 1, "Z2CechSystem xor d0")?;
                let deg = slice_copy(&var_degrees, v, "Z2CechSystem read deg")?;
                set_slot(
                    &mut var_degrees,
                    v,
                    ck_add(deg, 1, "Z2CechSystem inc deg")?,
                    "Z2CechSystem write deg",
                )?;
            }
        }
        let mut all_even_degrees = true;
        for &deg in &var_degrees {
            if ck_rem(deg, 2, "Z2CechSystem deg mod 2")? != 0 {
                all_even_degrees = false;
            }
        }
        Ok(Self {
            num_vars,
            num_ctxs,
            contexts,
            d0_rows,
            var_degrees,
            all_even_degrees,
        })
    }

    /// Validate domain caps and internal consistency of `contexts`, `d0_rows`,
    /// `var_degrees`, and `all_even_degrees`.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.num_ctxs != self.contexts.len() {
            return Err(Refused::InvalidModel {
                reason: "Z2CechSystem num_ctxs does not match contexts.len()",
            });
        }
        let expected = Self::from_contexts_checked(self.num_vars, self.contexts.clone())?;
        if self.d0_rows != expected.d0_rows
            || self.var_degrees != expected.var_degrees
            || self.all_even_degrees != expected.all_even_degrees
        {
            return Err(Refused::InvalidModel {
                reason: "Z2CechSystem derived fields do not match contexts incidence",
            });
        }
        Ok(())
    }

    /// Evaluate `d0(x) in F_2^{num_ctxs}` on a variable valuation `x in F_2^{num_vars}`.
    pub fn eval_d0(&self, x: &[u8]) -> Result<Vec<u8>, Refused> {
        self.validate()?;
        if x.len() != self.num_vars {
            return Err(Refused::InvalidModel {
                reason: "Z2CechSystem::eval_d0 valuation length mismatch",
            });
        }
        for &b in x {
            if b > 1 {
                return Err(Refused::InvalidModel {
                    reason: "Z2CechSystem::eval_d0 non-bit entry",
                });
            }
        }
        let mut out = Vec::with_capacity(self.num_ctxs);
        for c_idx in 0..self.num_ctxs {
            let mut acc: u8 = 0;
            for v_idx in 0..self.num_vars {
                let a = mat_get(&self.d0_rows, c_idx, v_idx, "eval_d0 mat")?;
                let xv = slice_copy(x, v_idx, "eval_d0 x")?;
                acc ^= a & xv;
            }
            out.push(acc);
        }
        Ok(out)
    }

    /// Evaluate `d0^T(y) in F_2^{num_vars}` on a context mask `y in F_2^{num_ctxs}`.
    pub fn eval_d0_transpose(&self, y: &[u8]) -> Result<Vec<u8>, Refused> {
        self.validate()?;
        if y.len() != self.num_ctxs {
            return Err(Refused::InvalidModel {
                reason: "Z2CechSystem::eval_d0_transpose mask length mismatch",
            });
        }
        for &b in y {
            if b > 1 {
                return Err(Refused::InvalidModel {
                    reason: "Z2CechSystem::eval_d0_transpose non-bit entry",
                });
            }
        }
        let mut out = Vec::with_capacity(self.num_vars);
        for v_idx in 0..self.num_vars {
            let mut acc: u8 = 0;
            for c_idx in 0..self.num_ctxs {
                let a = mat_get(&self.d0_rows, c_idx, v_idx, "eval_d0_t mat")?;
                let yc = slice_copy(y, c_idx, "eval_d0_t y")?;
                acc ^= a & yc;
            }
            out.push(acc);
        }
        Ok(out)
    }
}

/// Exact `F_2` Gaussian elimination rank, kernel basis, and dual parity basis package
/// for a [`Z2CechSystem`] (`DER-14501`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Z2RankAnalysis {
    pub num_vars: usize,
    pub num_ctxs: usize,
    pub rank_d0: usize,
    pub dim_ker_d0: usize,
    pub dim_im_d0: usize,
    pub dim_h1: usize,
    pub pivot_cols: Vec<usize>,
    pub rref_d0: Vec<Vec<u8>>,
    pub transform_ctxs: Vec<Vec<u8>>,
    pub ker_d0_basis: Vec<Vec<u8>>,
    pub dual_parity_basis: Vec<Vec<u8>>,
}

/// Decision for whether a target parity 1-cochain glues globally (`im d0`) or carries
/// a nonzero `[target] in H^1(S; Z/2)` witnessed by a dual parity functional `y`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Z2TargetDecision {
    Exact {
        global_witness: Vec<u8>,
        cohomology_coords: Vec<u8>,
    },
    Obstructed {
        dual_certificate: Vec<u8>,
        cohomology_coords: Vec<u8>,
    },
}

impl Z2RankAnalysis {
    /// Validate that `self` equals the canonical `F_2` Gaussian elimination analysis of `sys`.
    pub fn validate_for(&self, sys: &Z2CechSystem) -> Result<(), Refused> {
        let expected = analyze_z2_cech(sys)?;
        if *self != expected {
            return Err(Refused::InvalidModel {
                reason: "Z2RankAnalysis does not match canonical F_2 RREF of Z2CechSystem",
            });
        }
        Ok(())
    }
}

/// Compute exact `F_2` row-reduction of `[d0 | I_{num_ctxs}]`, extracting `rank(d0)`,
/// `dim ker(d0)`, `dim im(d0)`, `dim H^1`, a verified basis of `ker(d0)`, and a verified
/// basis of `ker(d0^T) = (im d0)^perp` (`DER-14501`).
pub fn analyze_z2_cech(sys: &Z2CechSystem) -> Result<Z2RankAnalysis, Refused> {
    sys.validate()?;
    let r_count = sys.num_ctxs;
    let c_count = sys.num_vars;
    let mut rref = sys.d0_rows.clone();
    let mut trans = vec![vec![0_u8; r_count]; r_count];
    for i in 0..r_count {
        mat_set(&mut trans, i, i, 1, "analyze_z2 init trans")?;
    }

    let mut pivot_cols = Vec::new();
    let mut row: usize = 0;
    for col in 0..c_count {
        if row >= r_count {
            break;
        }
        let mut found = None;
        for cand in row..r_count {
            if mat_get(&rref, cand, col, "analyze_z2 find pivot")? == 1 {
                found = Some(cand);
                break;
            }
        }
        if let Some(piv) = found {
            if piv != row {
                rref.swap(row, piv);
                trans.swap(row, piv);
            }
            for other in 0..r_count {
                if other != row && mat_get(&rref, other, col, "analyze_z2 elim check")? == 1 {
                    for j in 0..c_count {
                        let a = mat_get(&rref, other, j, "analyze_z2 rref other")?;
                        let b = mat_get(&rref, row, j, "analyze_z2 rref row")?;
                        mat_set(&mut rref, other, j, a ^ b, "analyze_z2 rref xor")?;
                    }
                    for j in 0..r_count {
                        let a = mat_get(&trans, other, j, "analyze_z2 trans other")?;
                        let b = mat_get(&trans, row, j, "analyze_z2 trans row")?;
                        mat_set(&mut trans, other, j, a ^ b, "analyze_z2 trans xor")?;
                    }
                }
            }
            pivot_cols.push(col);
            row = ck_add(row, 1, "analyze_z2 row inc")?;
        }
    }

    let rank_d0 = pivot_cols.len();
    let dim_ker_d0 = ck_sub(c_count, rank_d0, "analyze_z2 dim_ker_d0")?;
    let dim_im_d0 = rank_d0;
    let dim_h1 = ck_sub(r_count, rank_d0, "analyze_z2 dim_h1")?;

    // Build explicit basis of ker(d0).
    let mut is_pivot = vec![false; c_count];
    for &pcol in &pivot_cols {
        set_slot(&mut is_pivot, pcol, true, "analyze_z2 mark pivot")?;
    }
    let mut ker_d0_basis = Vec::with_capacity(dim_ker_d0);
    for free_col in 0..c_count {
        if slice_copy(&is_pivot, free_col, "analyze_z2 check free")? {
            continue;
        }
        let mut vec_k = vec![0_u8; c_count];
        set_slot(&mut vec_k, free_col, 1, "analyze_z2 set free")?;
        for (piv_row, &piv_col) in pivot_cols.iter().enumerate() {
            let bit = mat_get(&rref, piv_row, free_col, "analyze_z2 rref free")?;
            set_slot(&mut vec_k, piv_col, bit, "analyze_z2 set piv")?;
        }
        let img = sys.eval_d0(&vec_k)?;
        if img.iter().any(|&b| b != 0) {
            return Err(Refused::InvalidModel {
                reason: "constructed ker(d0) basis vector is nonzero under d0",
            });
        }
        ker_d0_basis.push(vec_k);
    }
    if ker_d0_basis.len() != dim_ker_d0 {
        return Err(Refused::RankMismatch {
            what: "ker_d0_basis len vs dim_ker_d0",
            expected: dim_ker_d0,
            actual: ker_d0_basis.len(),
        });
    }

    // Bottom `dim_h1` rows of `trans` form a verified basis of `ker(d0^T)`.
    let mut dual_parity_basis = Vec::with_capacity(dim_h1);
    for r_idx in rank_d0..r_count {
        let rref_row = slice_ref(&rref, r_idx, "analyze_z2 zero row")?;
        if rref_row.iter().any(|&b| b != 0) {
            return Err(Refused::InvalidModel {
                reason: "non-pivot RREF row is unexpectedly nonzero",
            });
        }
        let y = slice_ref(&trans, r_idx, "analyze_z2 dual row")?.clone();
        let dt_y = sys.eval_d0_transpose(&y)?;
        if dt_y.iter().any(|&b| b != 0) {
            return Err(Refused::InvalidModel {
                reason: "dual parity basis vector fails d0^T y == 0",
            });
        }
        dual_parity_basis.push(y);
    }

    Ok(Z2RankAnalysis {
        num_vars: c_count,
        num_ctxs: r_count,
        rank_d0,
        dim_ker_d0,
        dim_im_d0,
        dim_h1,
        pivot_cols,
        rref_d0: rref,
        transform_ctxs: trans,
        ker_d0_basis,
        dual_parity_basis,
    })
}

/// Evaluate `<y, target> mod 2` on equal-length bit slices.
pub fn z2_dot(y: &[u8], target: &[u8]) -> Result<u8, Refused> {
    if y.len() != target.len() {
        return Err(Refused::InvalidModel {
            reason: "z2_dot slice length mismatch",
        });
    }
    let mut acc: u8 = 0;
    for (i, &yi) in y.iter().enumerate() {
        let ti = slice_copy(target, i, "z2_dot target")?;
        if yi > 1 || ti > 1 {
            return Err(Refused::InvalidModel {
                reason: "z2_dot non-bit entry",
            });
        }
        acc ^= yi & ti;
    }
    Ok(acc)
}

/// Decide whether `target in F_2^{num_ctxs}` lies in `im(d0)` (returning a verified
/// global valuation `x`) or represents a nonzero class in `H^1(S; Z/2)` (returning a
/// verified dual parity certificate `y` with `d0^T y == 0` and `<y, target> == 1`).
pub fn solve_z2_target(
    sys: &Z2CechSystem,
    analysis: &Z2RankAnalysis,
    target: &[u8],
) -> Result<Z2TargetDecision, Refused> {
    analysis.validate_for(sys)?;
    if target.len() != sys.num_ctxs {
        return Err(Refused::InvalidModel {
            reason: "solve_z2_target target length mismatch",
        });
    }
    for &b in target {
        if b > 1 {
            return Err(Refused::InvalidModel {
                reason: "solve_z2_target non-bit entry",
            });
        }
    }

    let mut cohomology_coords = Vec::with_capacity(analysis.dim_h1);
    let mut first_obstruction: Option<Vec<u8>> = None;
    for y in &analysis.dual_parity_basis {
        let pair_bit = z2_dot(y, target)?;
        if pair_bit == 1 && first_obstruction.is_none() {
            first_obstruction = Some(y.clone());
        }
        cohomology_coords.push(pair_bit);
    }

    if let Some(y_cert) = first_obstruction {
        let dt_y = sys.eval_d0_transpose(&y_cert)?;
        if dt_y.iter().any(|&b| b != 0) || z2_dot(&y_cert, target)? != 1 {
            return Err(Refused::InvalidModel {
                reason: "dual parity certificate failed verification",
            });
        }
        return Ok(Z2TargetDecision::Obstructed {
            dual_certificate: y_cert,
            cohomology_coords,
        });
    }

    // Exact case: read pivot assignment from transformed RHS `T * target`.
    let mut x = vec![0_u8; sys.num_vars];
    for (piv_row, &piv_col) in analysis.pivot_cols.iter().enumerate() {
        let t_row = slice_ref(&analysis.transform_ctxs, piv_row, "solve_z2 t_row")?;
        let rhs_bit = z2_dot(t_row, target)?;
        set_slot(&mut x, piv_col, rhs_bit, "solve_z2 write x")?;
    }
    let check_img = sys.eval_d0(&x)?;
    if check_img != target {
        return Err(Refused::InvalidModel {
            reason: "global witness failed d0(x) == target verification",
        });
    }
    Ok(Z2TargetDecision::Exact {
        global_witness: x,
        cohomology_coords,
    })
}

/// Count local bit assignments on each context `c_j` matching `target[j]` modulo 2.
pub fn count_local_context_sections(
    sys: &Z2CechSystem,
    target: &[u8],
) -> Result<Vec<usize>, Refused> {
    sys.validate()?;
    if target.len() != sys.num_ctxs {
        return Err(Refused::InvalidModel {
            reason: "count_local_context_sections target length mismatch",
        });
    }
    let mut counts = Vec::with_capacity(sys.num_ctxs);
    for (c_idx, ctx) in sys.contexts.iter().enumerate() {
        let t_bit = slice_copy(target, c_idx, "count_local target")?;
        if t_bit > 1 {
            return Err(Refused::InvalidModel {
                reason: "count_local_context_sections non-bit target",
            });
        }
        let mut distinct_vars = Vec::new();
        for &v in ctx {
            if !distinct_vars.contains(&v) {
                distinct_vars.push(v);
            }
        }
        if distinct_vars.len() > 16 {
            return Err(Refused::DomainBound {
                param: "context_distinct_vars",
                given: distinct_vars.len(),
                max: 16,
            });
        }
        let total_assign = ck_shl_usize(
            1,
            ck_u32(distinct_vars.len(), "count_local shift")?,
            "count_local 2^k",
        )?;
        let mut valid: usize = 0;
        for mask in 0..total_assign {
            let mut parity: u8 = 0;
            for &v in ctx {
                let mut pos: usize = 0;
                for (idx, &dv) in distinct_vars.iter().enumerate() {
                    if dv == v {
                        pos = idx;
                        break;
                    }
                }
                let shifted = ck_shr_usize(mask, ck_u32(pos, "count_local pos")?, "count_local shr")?;
                let bit = ck_u8_from_usize(shifted & 1, "count_local bit")?;
                parity ^= bit;
            }
            if parity == t_bit {
                valid = ck_add(valid, 1, "count_local valid inc")?;
            }
        }
        counts.push(valid);
    }
    Ok(counts)
}

/// Verify the `DER-116` Part A bridge: if every variable has even degree across `sys`
/// and `sys.num_ctxs` is odd, then the all-ones target `[1; num_ctxs]` is obstructed
/// by the all-ones dual parity mask `y = [1; num_ctxs]`.
pub fn verify_all_even_odd_contexts_obstruction(
    sys: &Z2CechSystem,
) -> Result<(Vec<u8>, Z2TargetDecision), Refused> {
    sys.validate()?;
    if !sys.all_even_degrees || ck_rem(sys.num_ctxs, 2, "all_even odd ctxs")? != 1 {
        return Err(Refused::InvalidModel {
            reason: "system does not satisfy AllEven + odd num_ctxs hypotheses",
        });
    }
    let all_ones = vec![1_u8; sys.num_ctxs];
    let dt_ones = sys.eval_d0_transpose(&all_ones)?;
    if dt_ones.iter().any(|&b| b != 0) || z2_dot(&all_ones, &all_ones)? != 1 {
        return Err(Refused::InvalidModel {
            reason: "all-ones dual parity mask failed verification",
        });
    }
    let analysis = analyze_z2_cech(sys)?;
    let dec = solve_z2_target(sys, &analysis, &all_ones)?;
    Ok((all_ones, dec))
}

/// Mermin-Peres `3 x 3` parity square (`9` vars, `6` contexts) with contextual target
/// `[0, 0, 0, 0, 0, 1]` and positive even control `[0, 0, 0, 0, 0, 0]` (`DER-14501`, `DER-116`).
pub fn z2_fixture_mermin_peres() -> Result<(Z2CechSystem, Vec<u8>, Vec<u8>), Refused> {
    let sys = Z2CechSystem::from_contexts_checked(
        9,
        vec![
            vec![0, 1, 2],
            vec![3, 4, 5],
            vec![6, 7, 8],
            vec![0, 3, 6],
            vec![1, 4, 7],
            vec![2, 5, 8],
        ],
    )?;
    Ok((sys, vec![0, 0, 0, 0, 0, 1], vec![0, 0, 0, 0, 0, 0]))
}

/// GHZ-Mermin 3-qubit parity table (`6` vars, `4` contexts) with contextual target
/// `[0, 1, 1, 1]` (`+1, -1, -1, -1`) and flipped control `[1, 1, 1, 1]` (`DER-14501`, `DER-116`).
pub fn z2_fixture_ghz() -> Result<(Z2CechSystem, Vec<u8>, Vec<u8>), Refused> {
    let sys = Z2CechSystem::from_contexts_checked(
        6,
        vec![
            vec![0, 2, 4],
            vec![0, 3, 5],
            vec![1, 2, 5],
            vec![1, 3, 4],
        ],
    )?;
    Ok((sys, vec![0, 1, 1, 1], vec![1, 1, 1, 1]))
}

/// 3-window Specker / `DER-52` parity triangle (`3` vars, `3` contexts) with frustrated
/// `DER-52` target `[0, 0, 1]` and anti-correlated `DER-116` target `[1, 1, 1]`.
pub fn z2_fixture_specker_triangle() -> Result<(Z2CechSystem, Vec<u8>, Vec<u8>), Refused> {
    let sys = Z2CechSystem::from_contexts_checked(3, vec![vec![0, 1], vec![1, 2], vec![2, 0]])?;
    Ok((sys, vec![0, 0, 1], vec![1, 1, 1]))
}

/// 4-context even-degree cycle control (`cycleCtx` from `DER-116`: `4` vars, `4` contexts)
/// with exact all-ones target `[1, 1, 1, 1]` vs obstructed odd-sum target `[1, 1, 1, 0]`.
pub fn z2_fixture_four_context_even_control() -> Result<(Z2CechSystem, Vec<u8>, Vec<u8>), Refused> {
    let sys = Z2CechSystem::from_contexts_checked(
        4,
        vec![vec![0, 1], vec![1, 2], vec![2, 3], vec![3, 0]],
    )?;
    Ok((sys, vec![1, 1, 1, 1], vec![1, 1, 1, 0]))
}

/// 3-context odd-degree open path control (`pathCtx` from `DER-116`: `4` vars, `3` contexts).
pub fn z2_fixture_three_context_path_control() -> Result<(Z2CechSystem, Vec<u8>), Refused> {
    let sys = Z2CechSystem::from_contexts_checked(4, vec![vec![0, 1], vec![1, 2], vec![2, 3]])?;
    Ok((sys, vec![1, 1, 1]))
}

// ============================================================================
// 3. Unified Three-Instance LocalGlobalSystem Schema & OWE-33 vs OWE-28 (`DER-14502`)
// ============================================================================

/// Domain tag for the unified three-instance `LocalGlobalSystem` schema (`DER-14502`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalGlobalDomain {
    ReasoningReportClosure,
    Z2Contextuality,
    GaugeHolonomy,
}

/// Shared finite audit record for any instance of `LocalGlobalSystem` (`DER-14502`),
/// verifying `local_fine` and `global_exists == !obstruction_inhabited`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalGlobalAudit {
    pub label: &'static str,
    pub domain: LocalGlobalDomain,
    pub num_indices: usize,
    pub local_section_counts: Vec<usize>,
    pub local_fine: bool,
    pub global_section_count: usize,
    pub global_exists: bool,
    pub obstruction_witness_count: usize,
    pub obstruction_inhabited: bool,
    pub sound_and_complete: bool,
}

impl LocalGlobalAudit {
    fn from_counts(
        label: &'static str,
        domain: LocalGlobalDomain,
        local_section_counts: Vec<usize>,
        global_section_count: usize,
        obstruction_witness_count: usize,
    ) -> Self {
        let num_indices = local_section_counts.len();
        let local_fine = !local_section_counts.is_empty()
            && local_section_counts.iter().all(|&c| c > 0);
        let global_exists = global_section_count > 0;
        let obstruction_inhabited = obstruction_witness_count > 0;
        let sound_and_complete = global_exists != obstruction_inhabited;
        Self {
            label,
            domain,
            num_indices,
            local_section_counts,
            local_fine,
            global_section_count,
            global_exists,
            obstruction_witness_count,
            obstruction_inhabited,
            sound_and_complete,
        }
    }
}

/// Evaluate `LocalGlobalSystem` Instance 1 (`DER-13004` `ReportClosure`):
/// finite report family `reports : [num_reports][num_records]` into `0..alphabet_size`
/// and readout `readout : [num_records] -> i64`.
/// - Local sections: at each record `x in 0..num_records`, the single-record observation
///   `(F(. , x), readout[x])` is inhabited (`1`).
/// - Global sections: deterministic decoders on the realized joint-report image matching
///   `readout[x]` for every `x` (`1` if well-defined on realized fibers, `0` otherwise).
/// - Obstruction witnesses: ordered residue pairs `(x, y)` with `Same F x y` and
///   `readout[x] != readout[y]`.
pub fn audit_report_closure_instance(
    label: &'static str,
    num_records: usize,
    alphabet_size: usize,
    reports: &[Vec<usize>],
    readout: &[i64],
) -> Result<(LocalGlobalAudit, Vec<(usize, usize)>), Refused> {
    if num_records == 0 || alphabet_size == 0 || readout.len() != num_records {
        return Err(Refused::InvalidModel {
            reason: "audit_report_closure_instance invalid dimensions",
        });
    }
    for rep in reports {
        if rep.len() != num_records {
            return Err(Refused::InvalidModel {
                reason: "audit_report_closure_instance report length mismatch",
            });
        }
        for &sym in rep {
            if sym >= alphabet_size {
                return Err(Refused::InvalidModel {
                    reason: "audit_report_closure_instance report symbol out of range",
                });
            }
        }
    }

    let local_section_counts = vec![1_usize; num_records];
    let mut residue_pairs = Vec::new();
    for x in 0..num_records {
        let ax = slice_copy(readout, x, "report_closure ax")?;
        for y in 0..num_records {
            let ay = slice_copy(readout, y, "report_closure ay")?;
            let mut same = true;
            for rep in reports {
                let rx = slice_copy(rep, x, "report_closure rx")?;
                let ry = slice_copy(rep, y, "report_closure ry")?;
                if rx != ry {
                    same = false;
                    break;
                }
            }
            if same && ax != ay {
                residue_pairs.push((x, y));
            }
        }
    }

    // Constructively build decoder table on realized joint-report fibers.
    let mut decoder_map: BTreeMap<Vec<usize>, i64> = BTreeMap::new();
    let mut conflict = false;
    for x in 0..num_records {
        let mut joint = Vec::with_capacity(reports.len());
        for rep in reports {
            joint.push(slice_copy(rep, x, "report_closure joint")?);
        }
        let ax = slice_copy(readout, x, "report_closure dec ax")?;
        if let Some(&prev) = decoder_map.get(&joint) {
            if prev != ax {
                conflict = true;
            }
        } else {
            decoder_map.insert(joint, ax);
        }
    }

    let global_section_count = if conflict { 0_usize } else { 1_usize };
    let audit = LocalGlobalAudit::from_counts(
        label,
        LocalGlobalDomain::ReasoningReportClosure,
        local_section_counts,
        global_section_count,
        residue_pairs.len(),
    );
    if !audit.sound_and_complete {
        return Err(Refused::InvalidModel {
            reason: "report closure instance violated sound_and_complete",
        });
    }
    Ok((audit, residue_pairs))
}

/// Evaluate `LocalGlobalSystem` Instance 2 (`DER-116` / `DER-14501` `CechContextCohomology`):
/// - Local sections: per-context satisfying bit tuples.
/// - Global sections: global valuations `x in F_2^{num_vars}` with `d0(x) == target`
///   (`2^{dim ker d0}` when exact, `0` when obstructed).
/// - Obstruction witnesses: dual parity masks `y in F_2^{num_ctxs}` with `d0^T y == 0`
///   and `<y, target> == 1` (`2^{dim H^1 - 1}` when obstructed, `0` when exact).
pub fn audit_contextuality_instance(
    label: &'static str,
    sys: &Z2CechSystem,
    target: &[u8],
) -> Result<LocalGlobalAudit, Refused> {
    let local_counts = count_local_context_sections(sys, target)?;
    let rank_info = analyze_z2_cech(sys)?;
    let decision = solve_z2_target(sys, &rank_info, target)?;

    let (global_count, obstruction_count) = match decision {
        Z2TargetDecision::Exact { .. } => {
            let g = ck_shl_usize(
                1,
                ck_u32(rank_info.dim_ker_d0, "ctx ker shift")?,
                "ctx 2^ker",
            )?;
            (g, 0_usize)
        }
        Z2TargetDecision::Obstructed { .. } => {
            let exp = ck_sub(rank_info.dim_h1, 1, "ctx h1 - 1")?;
            let obs = ck_shl_usize(1, ck_u32(exp, "ctx h1 shift")?, "ctx 2^(h1-1)")?;
            (0_usize, obs)
        }
    };

    let audit = LocalGlobalAudit::from_counts(
        label,
        LocalGlobalDomain::Z2Contextuality,
        local_counts,
        global_count,
        obstruction_count,
    );
    if !audit.sound_and_complete {
        return Err(Refused::InvalidModel {
            reason: "contextuality instance violated sound_and_complete",
        });
    }
    Ok(audit)
}

/// Evaluate `LocalGlobalSystem` Instance 3 (`DER-361` `ComponentHolonomy`):
/// finite presentation family `D` where each object carries admissible `NonZeroPair`s
/// `(u, v)` with `obs(u, v) != z` and arrows transport pairs invertibly.
/// - Local sections: admissible `NonZeroPair`s at each object `a`.
/// - Global sections: arrow-natural sections `s : HSec D` (`HIsNatural D s`).
/// - Obstruction witnesses: `1` canonical bounded closed-walk / generator mismatch
///   certificate when `0` natural sections exist (verified on bounded walks up to `max_len`),
///   `0` when a natural section exists.
pub fn audit_gauge_holonomy_instance(
    label: &'static str,
    fam: &FiniteHFamily,
    max_walk_len: usize,
) -> Result<LocalGlobalAudit, Refused> {
    let n_obj = fam.objects.len();
    if n_obj == 0 || n_obj > 6 {
        return Err(Refused::DomainBound {
            param: "holonomy_num_objects",
            given: n_obj,
            max: 6,
        });
    }
    for obj in &fam.objects {
        if !obj.obs.is_lawful()? {
            return Err(Refused::InvalidModel {
                reason: "audit_gauge_holonomy_instance object observer is not lawful",
            });
        }
    }
    for arr in &fam.arrows {
        arr.iso.validate_checked()?;
        let src_obj = slice_ref(&fam.objects, arr.src, "holonomy validate arrow src")?;
        let tgt_obj = slice_ref(&fam.objects, arr.tgt, "holonomy validate arrow tgt")?;
        if *arr.iso.src() != src_obj.obs || *arr.iso.tgt() != tgt_obj.obs {
            return Err(Refused::InvalidModel {
                reason: "audit_gauge_holonomy_instance arrow endpoints do not match objects",
            });
        }
    }

    let mut pairs_per_obj: Vec<Vec<(usize, usize)>> = Vec::with_capacity(n_obj);
    let mut local_counts = Vec::with_capacity(n_obj);
    for obj_idx in 0..n_obj {
        let pairs = fam.nonzero_pairs(obj_idx)?;
        local_counts.push(pairs.len());
        pairs_per_obj.push(pairs);
    }

    // Enumerate all sections in `Prod_a NonZeroPair(D.obs a)` and count `HIsNatural`.
    let mut indices = vec![0_usize; n_obj];
    let mut total_candidates: usize = 1;
    for &cnt in &local_counts {
        total_candidates = ck_mul(total_candidates, cnt, "holonomy prod local_counts")?;
    }

    let mut natural_count: usize = 0;
    for _step in 0..total_candidates {
        let mut is_nat = true;
        for arr in &fam.arrows {
            let src_pairs = slice_ref(&pairs_per_obj, arr.src, "holonomy src_pairs")?;
            let tgt_pairs = slice_ref(&pairs_per_obj, arr.tgt, "holonomy tgt_pairs")?;
            let src_idx = slice_copy(&indices, arr.src, "holonomy src_idx")?;
            let tgt_idx = slice_copy(&indices, arr.tgt, "holonomy tgt_idx")?;
            let (u, v) = slice_copy(src_pairs, src_idx, "holonomy src pair")?;
            let (tu, tv) = slice_copy(tgt_pairs, tgt_idx, "holonomy tgt pair")?;
            let mu = slice_copy(arr.iso.car().fwd(), u, "holonomy car fwd u")?;
            let mv = slice_copy(arr.iso.car().fwd(), v, "holonomy car fwd v")?;
            if mu != tu || mv != tv {
                is_nat = false;
                break;
            }
        }
        if is_nat {
            natural_count = ck_add(natural_count, 1, "holonomy natural inc")?;
        }

        // Advance mixed-radix counter `indices`.
        let mut carry_pos = n_obj;
        while carry_pos > 0 {
            carry_pos = ck_sub(carry_pos, 1, "holonomy carry dec")?;
            let next_val = ck_add(
                slice_copy(&indices, carry_pos, "holonomy idx read")?,
                1,
                "holonomy idx inc",
            )?;
            let bound = slice_copy(&local_counts, carry_pos, "holonomy bound read")?;
            if next_val < bound {
                set_slot(&mut indices, carry_pos, next_val, "holonomy idx set")?;
                break;
            } else {
                set_slot(&mut indices, carry_pos, 0, "holonomy idx wrap")?;
            }
        }
    }

    // Check bounded closed-walk fixed points at object 0 as an explicit holonomy check.
    let walks = enumerate_bounded_walks(fam, max_walk_len)?;
    let obj0_pairs = slice_ref(&pairs_per_obj, 0, "holonomy obj0_pairs")?;
    let mut obj0_unfixed_pair_witnesses: usize = 0;
    for &(u, v) in obj0_pairs {
        let mut moved = false;
        for w in &walks {
            if w.src == 0 && w.tgt == 0 {
                let iso = w.walk_iso(fam)?;
                let mu = slice_copy(iso.car().fwd(), u, "holonomy walk fwd u")?;
                let mv = slice_copy(iso.car().fwd(), v, "holonomy walk fwd v")?;
                if mu != u || mv != v {
                    moved = true;
                    break;
                }
            }
        }
        if moved {
            obj0_unfixed_pair_witnesses =
                ck_add(obj0_unfixed_pair_witnesses, 1, "holonomy moved inc")?;
        }
    }

    let obstruction_count = if natural_count == 0 {
        if obj0_unfixed_pair_witnesses > 0 {
            obj0_unfixed_pair_witnesses
        } else {
            1_usize
        }
    } else {
        0_usize
    };

    let audit = LocalGlobalAudit::from_counts(
        label,
        LocalGlobalDomain::GaugeHolonomy,
        local_counts,
        natural_count,
        obstruction_count,
    );
    if !audit.sound_and_complete {
        return Err(Refused::InvalidModel {
            reason: "gauge holonomy instance violated sound_and_complete",
        });
    }
    Ok(audit)
}

/// Summary of the `DER-14502` three-instance schema, `OWE-33` closure-invariance check,
/// and `OWE-28` Kripke/Heyting `WLEM` equivalence check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalGlobalSchemaSummary {
    pub r12_left_only: LocalGlobalAudit,
    pub r12_right_only: LocalGlobalAudit,
    pub r12_joint: LocalGlobalAudit,
    pub indicator_omitted_audit: LocalGlobalAudit,
    pub indicator_full_audit: LocalGlobalAudit,
    pub bounded_report_systems_checked: usize,
    pub bounded_report_obstructed_count: usize,
    pub bounded_report_exact_count: usize,
    pub mermin_peres_audit: LocalGlobalAudit,
    pub mermin_peres_even_audit: LocalGlobalAudit,
    pub ghz_audit: LocalGlobalAudit,
    pub ghz_flipped_audit: LocalGlobalAudit,
    pub specker_audit: LocalGlobalAudit,
    pub holonomy_double_flip_audit: LocalGlobalAudit,
    pub holonomy_diamond_audit: LocalGlobalAudit,
    pub holonomy_three_cycle_audit: LocalGlobalAudit,
    pub holonomy_klein4_audit: LocalGlobalAudit,
    pub holonomy_klein4_each_single_loop_fixes_pair: bool,
    pub owe33_closure_equivalence_verified: bool,
    pub owe28_chain3_propositions: usize,
    pub owe28_chain3_wlem_holds: usize,
    pub owe28_chain3_lem_holds: usize,
    pub owe28_chain3_sign_glues: usize,
    pub owe28_chain4_propositions: usize,
    pub owe28_chain4_wlem_holds: usize,
    pub owe28_chain4_sign_glues: usize,
    pub owe28_diamond4_propositions: usize,
    pub owe28_diamond4_wlem_holds: usize,
    pub owe28_diamond4_sign_glues: usize,
    pub owe28_branch5_propositions: usize,
    pub owe28_branch5_wlem_holds: usize,
    pub owe28_branch5_sign_glues: usize,
    pub owe28_sign_glues_iff_wlem_verified: bool,
}

/// Replay all three `LocalGlobalSystem` instances (`DER-13004`, `DER-116`, `DER-361`),
/// verify `OWE-33` closure invariance across `D`, `freeClosure(D)`, and
/// `relatedClosure(D, E, sound)`, and verify `OWE-28` (`SignPropFamily` gluing `<-> WLEM`)
/// across the 3-element linear Heyting algebra and the 5-element branching Kripke
/// Heyting algebra (`DER-14502`).
pub fn replay_local_global_obstruction_schema() -> Result<LocalGlobalSchemaSummary, Refused> {
    // 1. Instance 1: DER-13004 ReportClosure (`r12` singletons vs joint, `indicator_sharp`,
    //    and exhaustive 512-system census on n=3, f=2, r=2, readout in {0,1}^3).
    let r1 = vec![0_usize, 0, 1];
    let r2 = vec![0_usize, 1, 1];
    let a3 = vec![0_i64, 1, 0];
    let (r12_left_only, _) =
        audit_report_closure_instance("r12_left_only", 3, 2, &[r1.clone()], &a3)?;
    let (r12_right_only, _) =
        audit_report_closure_instance("r12_right_only", 3, 2, &[r2.clone()], &a3)?;
    let (r12_joint, _) =
        audit_report_closure_instance("r12_joint", 3, 2, &[r1, r2], &a3)?;

    let ind1 = vec![0_usize, 1, 0, 0];
    let ind2 = vec![0_usize, 0, 1, 0];
    let ind3 = vec![0_usize, 0, 0, 1];
    let ind_readout = vec![0_i64, 1, 1, 1];
    let (indicator_omitted_audit, _) = audit_report_closure_instance(
        "indicator_n4_omit_3",
        4,
        2,
        &[ind1.clone(), ind2.clone()],
        &ind_readout,
    )?;
    let (indicator_full_audit, _) = audit_report_closure_instance(
        "indicator_n4_full",
        4,
        2,
        &[ind1, ind2, ind3],
        &ind_readout,
    )?;

    let mut bounded_report_systems_checked: usize = 0;
    let mut bounded_report_obstructed_count: usize = 0;
    let mut bounded_report_exact_count: usize = 0;
    for f_mask in 0..64_usize {
        let mut rep0 = Vec::with_capacity(3);
        let mut rep1 = Vec::with_capacity(3);
        for x in 0..3_usize {
            let s0 = ck_shr_usize(f_mask, ck_u32(x, "rep0 sh")?, "rep0 shr")? & 1;
            let s1 = ck_shr_usize(
                f_mask,
                ck_u32(ck_add(x, 3, "rep1 bit")?, "rep1 sh")?,
                "rep1 shr",
            )? & 1;
            rep0.push(s0);
            rep1.push(s1);
        }
        for a_mask in 0..8_usize {
            let mut ro = Vec::with_capacity(3);
            for x in 0..3_usize {
                let bit = ck_shr_usize(a_mask, ck_u32(x, "ro sh")?, "ro shr")? & 1;
                ro.push(i64::try_from(bit).map_err(|_| Refused::Overflow { op: "ro i64" })?);
            }
            let (aud, _) = audit_report_closure_instance(
                "bounded_n3_f2_r2",
                3,
                2,
                &[rep0.clone(), rep1.clone()],
                &ro,
            )?;
            bounded_report_systems_checked =
                ck_add(bounded_report_systems_checked, 1, "bounded_report inc")?;
            if aud.global_exists {
                bounded_report_exact_count =
                    ck_add(bounded_report_exact_count, 1, "bounded_report exact")?;
            } else {
                bounded_report_obstructed_count =
                    ck_add(bounded_report_obstructed_count, 1, "bounded_report obs")?;
            }
        }
    }

    // 2. Instance 2: DER-116 / DER-14501 Z/2 Contextuality.
    let (mp_sys, mp_target, mp_even) = z2_fixture_mermin_peres()?;
    let mermin_peres_audit = audit_contextuality_instance("mermin_peres", &mp_sys, &mp_target)?;
    let mermin_peres_even_audit =
        audit_contextuality_instance("mermin_peres_even_control", &mp_sys, &mp_even)?;

    let (ghz_sys, ghz_target, ghz_flip) = z2_fixture_ghz()?;
    let ghz_audit = audit_contextuality_instance("ghz", &ghz_sys, &ghz_target)?;
    let ghz_flipped_audit =
        audit_contextuality_instance("ghz_flipped_control", &ghz_sys, &ghz_flip)?;

    let (sp_sys, sp_target, _) = z2_fixture_specker_triangle()?;
    let specker_audit = audit_contextuality_instance("specker_3window", &sp_sys, &sp_target)?;

    // 3. Instance 3: DER-361 Gauge Holonomy + OWE-33 Closure Invariance.
    let xor_obs = stage3_xor_obs();
    let neg_wpath = FiniteWPath::new_checked(
        xor_obs.clone(),
        xor_obs.clone(),
        vec![1, 0],
        vec![0, 1],
    )?;
    let refl_wpath = FiniteWPath::id_path(&xor_obs)?;

    let double_flip_fam = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::BoolType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: xor_obs.clone(),
        }],
        vec![DeclaredFamilyArrow {
            src: 0,
            tgt: 0,
            iso: neg_wpath.clone(),
        }],
    )?;
    let holonomy_double_flip_audit =
        audit_gauge_holonomy_instance("xor_double_flip_loop", &double_flip_fam, 3)?;

    let diamond_fam = FiniteHFamily::new_checked(
        vec![
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor_obs.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor_obs.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::FinType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor_obs.clone(),
            },
            HeteroFamilyObj {
                car_tag: CarrierTypeTag::BoolType,
                res_tag: ReadoutTypeTag::BoolReadout,
                obs: xor_obs,
            },
        ],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 1, iso: neg_wpath.clone() },
            DeclaredFamilyArrow { src: 1, tgt: 3, iso: neg_wpath },
            DeclaredFamilyArrow { src: 0, tgt: 2, iso: refl_wpath.clone() },
            DeclaredFamilyArrow { src: 2, tgt: 3, iso: refl_wpath },
        ],
    )?;
    let holonomy_diamond_audit =
        audit_gauge_holonomy_instance("diamond_consistent", &diamond_fam, 3)?;

    // Even 3-cycle on Fin 3 equality observation (`zero = 1` bitmask for symbol `0`):
    // 6 NonZeroPairs, 0 fixed points.
    let mut eq3_table = Vec::with_capacity(9);
    for u in 0..3_usize {
        for v in 0..3_usize {
            eq3_table.push(if u == v { 0_usize } else { 1_usize });
        }
    }
    let eq3_obs = Stage3DiffObs::new_checked(3, 2, eq3_table, 1)?;
    let cyc3_wpath = FiniteWPath::new_checked(
        eq3_obs.clone(),
        eq3_obs.clone(),
        vec![1, 2, 0],
        vec![0, 1],
    )?;
    let three_cycle_fam = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::FinType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: eq3_obs,
        }],
        vec![DeclaredFamilyArrow {
            src: 0,
            tgt: 0,
            iso: cyc3_wpath,
        }],
    )?;
    let holonomy_three_cycle_audit =
        audit_gauge_holonomy_instance("fin3_even_3cycle_loop", &three_cycle_fam, 3)?;

    // Guard B Klein-4 6-point fixture: two commuting involutions g1 = [1,0,2,3,5,4] and
    // g2 = [1,0,3,2,4,5] on Fin 6 equality observation (`30` NonZeroPairs). Every single
    // closed walk fixes >= 2 NonZeroPairs, yet 0 NonZeroPairs are fixed simultaneously!
    let mut eq6_table = Vec::with_capacity(36);
    for u in 0..6_usize {
        for v in 0..6_usize {
            eq6_table.push(if u == v { 0_usize } else { 1_usize });
        }
    }
    let eq6_obs = Stage3DiffObs::new_checked(6, 2, eq6_table, 1)?;
    let k4_g1 = FiniteWPath::new_checked(
        eq6_obs.clone(),
        eq6_obs.clone(),
        vec![1, 0, 2, 3, 5, 4],
        vec![0, 1],
    )?;
    let k4_g2 = FiniteWPath::new_checked(
        eq6_obs.clone(),
        eq6_obs.clone(),
        vec![1, 0, 3, 2, 4, 5],
        vec![0, 1],
    )?;
    let klein4_fam = FiniteHFamily::new_checked(
        vec![HeteroFamilyObj {
            car_tag: CarrierTypeTag::FinType,
            res_tag: ReadoutTypeTag::BoolReadout,
            obs: eq6_obs,
        }],
        vec![
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: k4_g1 },
            DeclaredFamilyArrow { src: 0, tgt: 0, iso: k4_g2 },
        ],
    )?;
    let holonomy_klein4_audit =
        audit_gauge_holonomy_instance("fin6_klein4_commuting_loops", &klein4_fam, 2)?;
    let klein4_walks = enumerate_bounded_walks(&klein4_fam, 2)?;
    let klein4_pairs = klein4_fam.nonzero_pairs(0)?;
    let mut holonomy_klein4_each_single_loop_fixes_pair = true;
    for w in &klein4_walks {
        let iso = w.walk_iso(&klein4_fam)?;
        let mut has_fixed = false;
        for &(u, v) in &klein4_pairs {
            let mu = slice_copy(iso.car().fwd(), u, "klein4 u")?;
            let mv = slice_copy(iso.car().fwd(), v, "klein4 v")?;
            if mu == u && mv == v {
                has_fixed = true;
                break;
            }
        }
        if !has_fixed {
            holonomy_klein4_each_single_loop_fixes_pair = false;
        }
    }

    // OWE-33 check: verify closure obstruction & natural-section equivalence across D,
    // freeClosure(D), and sound relatedClosure(D, E, sound) on both obstructed & consistent families.
    let diamond_eq = [WalkEquation {
        left: FiniteWalk {
            src: 0,
            tgt: 3,
            steps: vec![Stage4WalkStep::Fwd(0), Stage4WalkStep::Fwd(1)],
        },
        right: FiniteWalk {
            src: 0,
            tgt: 3,
            steps: vec![Stage4WalkStep::Fwd(2), Stage4WalkStep::Fwd(3)],
        },
    }];
    let diamond_rel = related_closure_checked(&diamond_fam, &diamond_eq, 3)?;
    let flip_eq = [WalkEquation {
        left: FiniteWalk {
            src: 0,
            tgt: 0,
            steps: vec![Stage4WalkStep::Fwd(0), Stage4WalkStep::Fwd(0)],
        },
        right: FiniteWalk {
            src: 0,
            tgt: 0,
            steps: Vec::new(),
        },
    }];
    let flip_rel = related_closure_checked(&double_flip_fam, &flip_eq, 3)?;
    let owe33_closure_equivalence_verified = diamond_rel.sections_match_across_all_three
        && diamond_rel.loop_actions_match_across_all_three
        && diamond_rel.natural_sections_declared == holonomy_diamond_audit.global_section_count
        && flip_rel.sections_match_across_all_three
        && flip_rel.loop_actions_match_across_all_three
        && flip_rel.natural_sections_declared == holonomy_double_flip_audit.global_section_count;

    // 4. OWE-28 (`WLEM`) finite Heyting / Kripke-presheaf evaluation across all size <= 4
    //    controls (`3`-chain, `4`-chain, `4`-diamond `Bool x Bool` where `WLEM == top`
    //    everywhere) and the sharp `5`-element `Fork5` countermodel (`0 <= 1, 0 <= 2` where
    //    `WLEM` and `SignPropFamily` Kripke-natural gluing both hold on `3/5` upsets and
    //    both fail on `{1}` and `{2}`)!
    let chain3_le: [[bool; 2]; 2] = [[true, true], [false, true]];
    let (c3_props, c3_wlem, c3_lem, c3_glues, c3_iff) =
        audit_kripke_sign_prop_wlem_2worlds(&chain3_le)?;

    let diamond4_le: [[bool; 2]; 2] = [[true, false], [false, true]];
    let (d4_props, d4_wlem, _d4_lem, d4_glues, d4_iff) =
        audit_kripke_sign_prop_wlem_2worlds(&diamond4_le)?;

    let chain4_le: [[bool; 3]; 3] = [
        [true, true, true],
        [false, true, true],
        [false, false, true],
    ];
    let (c4_props, c4_wlem, c4_glues, c4_iff) =
        audit_kripke_sign_prop_wlem_3worlds(&chain4_le)?;

    let branch5_le: [[bool; 3]; 3] = [
        [true, true, true],
        [false, true, false],
        [false, false, true],
    ];
    let (b5_props, b5_wlem, b5_glues, b5_iff) =
        audit_kripke_sign_prop_wlem_3worlds(&branch5_le)?;

    Ok(LocalGlobalSchemaSummary {
        r12_left_only,
        r12_right_only,
        r12_joint,
        indicator_omitted_audit,
        indicator_full_audit,
        bounded_report_systems_checked,
        bounded_report_obstructed_count,
        bounded_report_exact_count,
        mermin_peres_audit,
        mermin_peres_even_audit,
        ghz_audit,
        ghz_flipped_audit,
        specker_audit,
        holonomy_double_flip_audit,
        holonomy_diamond_audit,
        holonomy_three_cycle_audit,
        holonomy_klein4_audit,
        holonomy_klein4_each_single_loop_fixes_pair,
        owe33_closure_equivalence_verified,
        owe28_chain3_propositions: c3_props,
        owe28_chain3_wlem_holds: c3_wlem,
        owe28_chain3_lem_holds: c3_lem,
        owe28_chain3_sign_glues: c3_glues,
        owe28_chain4_propositions: c4_props,
        owe28_chain4_wlem_holds: c4_wlem,
        owe28_chain4_sign_glues: c4_glues,
        owe28_diamond4_propositions: d4_props,
        owe28_diamond4_wlem_holds: d4_wlem,
        owe28_diamond4_sign_glues: d4_glues,
        owe28_branch5_propositions: b5_props,
        owe28_branch5_wlem_holds: b5_wlem,
        owe28_branch5_sign_glues: b5_glues,
        owe28_sign_glues_iff_wlem_verified: c3_iff && d4_iff && c4_iff && b5_iff,
    })
}

fn audit_kripke_sign_prop_wlem_2worlds(
    le: &[[bool; 2]; 2],
) -> Result<(usize, usize, usize, usize, bool), Refused> {
    let mut props: usize = 0;
    let mut wlem_ok: usize = 0;
    let mut lem_ok: usize = 0;
    let mut glues_ok: usize = 0;
    let mut all_iff = true;

    for mask in 0..4_usize {
        let u = [
            (mask & 1) != 0,
            (ck_shr_usize(mask, 1, "k2 u1")? & 1) != 0,
        ];
        if !is_upset_2(le, &u)? {
            continue;
        }
        props = ck_add(props, 1, "k2 props")?;
        let not_u = heyting_neg_2(le, &u)?;
        let not_not_u = heyting_neg_2(le, &not_u)?;
        let mut lem_holds = true;
        let mut wlem_holds = true;
        for w in 0..2_usize {
            let uw = slice_copy(&u, w, "k2 lem u")?;
            let nw = slice_copy(&not_u, w, "k2 lem nu")?;
            let nnw = slice_copy(&not_not_u, w, "k2 wlem nnu")?;
            if !uw && !nw {
                lem_holds = false;
            }
            if !nw && !nnw {
                wlem_holds = false;
            }
        }
        let sign_glues = kripke_sign_family_has_global_section_2(le, &u, &not_u)?;
        if lem_holds {
            lem_ok = ck_add(lem_ok, 1, "k2 lem")?;
        }
        if wlem_holds {
            wlem_ok = ck_add(wlem_ok, 1, "k2 wlem")?;
        }
        if sign_glues {
            glues_ok = ck_add(glues_ok, 1, "k2 glues")?;
        }
        if wlem_holds != sign_glues {
            all_iff = false;
        }
    }
    Ok((props, wlem_ok, lem_ok, glues_ok, all_iff))
}

fn is_upset_2(le: &[[bool; 2]; 2], u: &[bool; 2]) -> Result<bool, Refused> {
    for i in 0..2_usize {
        for j in 0..2_usize {
            let row = slice_ref(le, i, "is_upset_2 row")?;
            if slice_copy(row, j, "is_upset_2 le")?
                && slice_copy(u, i, "is_upset_2 ui")?
                && !slice_copy(u, j, "is_upset_2 uj")?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn heyting_neg_2(le: &[[bool; 2]; 2], u: &[bool; 2]) -> Result<[bool; 2], Refused> {
    let mut out = [false; 2];
    for w in 0..2_usize {
        let row = slice_ref(le, w, "heyting_neg_2 row")?;
        let mut none_above = true;
        for w2 in 0..2_usize {
            if slice_copy(row, w2, "heyting_neg_2 le")? && slice_copy(u, w2, "heyting_neg_2 u")? {
                none_above = false;
            }
        }
        set_slot(&mut out, w, none_above, "heyting_neg_2 set")?;
    }
    Ok(out)
}

fn kripke_sign_family_has_global_section_2(
    le: &[[bool; 2]; 2],
    u: &[bool; 2],
    not_u: &[bool; 2],
) -> Result<bool, Refused> {
    for s0f in 0..2_u8 {
        for s0t in 0..2_u8 {
            for s1f in 0..2_u8 {
                for s1t in 0..2_u8 {
                    let sf = [s0f, s1f];
                    let st = [s0t, s1t];
                    let mut ok = true;
                    for i in 0..2_usize {
                        let row = slice_ref(le, i, "k2 mono row")?;
                        for j in 0..2_usize {
                            if slice_copy(row, j, "k2 mono le")?
                                && (slice_copy(&sf, i, "k2 sfi")? != slice_copy(&sf, j, "k2 sfj")?
                                    || slice_copy(&st, i, "k2 sti")? != slice_copy(&st, j, "k2 stj")?)
                            {
                                ok = false;
                            }
                        }
                        if slice_copy(u, i, "k2 u")?
                            && slice_copy(&sf, i, "k2 sf")? != slice_copy(&st, i, "k2 st")?
                        {
                            ok = false;
                        }
                        if slice_copy(not_u, i, "k2 nu")?
                            && (slice_copy(&sf, i, "k2 sf2")? ^ 1) != slice_copy(&st, i, "k2 st2")?
                        {
                            ok = false;
                        }
                    }
                    if ok {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

fn audit_kripke_sign_prop_wlem_3worlds(
    le: &[[bool; 3]; 3],
) -> Result<(usize, usize, usize, bool), Refused> {
    let mut props: usize = 0;
    let mut wlem_ok: usize = 0;
    let mut glues_ok: usize = 0;
    let mut all_iff = true;

    for mask in 0..8_usize {
        let u = [
            (mask & 1) != 0,
            (ck_shr_usize(mask, 1, "k3 u1")? & 1) != 0,
            (ck_shr_usize(mask, 2, "k3 u2")? & 1) != 0,
        ];
        if !is_upset_3(le, &u)? {
            continue;
        }
        props = ck_add(props, 1, "k3 props")?;
        let not_u = heyting_neg_3(le, &u)?;
        let not_not_u = heyting_neg_3(le, &not_u)?;

        let mut wlem_holds = true;
        for w in 0..3_usize {
            if !slice_copy(&not_u, w, "k3 nw")? && !slice_copy(&not_not_u, w, "k3 nnw")? {
                wlem_holds = false;
            }
        }

        // Global Kripke-natural section from root 0 (`0 <= 1` and `0 <= 2`):
        // constant pair choice `(s_f, s_t)` across reachable worlds `0, 1, 2`.
        let mut sign_glues = false;
        for s_false in 0..2_u8 {
            for s_true in 0..2_u8 {
                let mut ok = true;
                for w in 0..3_usize {
                    if slice_copy(&u, w, "k3 sec u")? && s_false != s_true {
                        ok = false;
                    }
                    if slice_copy(&not_u, w, "k3 sec nu")? && (s_false ^ 1) != s_true {
                        ok = false;
                    }
                }
                if ok {
                    sign_glues = true;
                }
            }
        }

        if wlem_holds {
            wlem_ok = ck_add(wlem_ok, 1, "k3 wlem")?;
        }
        if sign_glues {
            glues_ok = ck_add(glues_ok, 1, "k3 glues")?;
        }
        if wlem_holds != sign_glues {
            all_iff = false;
        }
    }
    Ok((props, wlem_ok, glues_ok, all_iff))
}

fn is_upset_3(le: &[[bool; 3]; 3], u: &[bool; 3]) -> Result<bool, Refused> {
    for i in 0..3_usize {
        for j in 0..3_usize {
            let row = slice_ref(le, i, "is_upset_3 row")?;
            if slice_copy(row, j, "is_upset_3 le")?
                && slice_copy(u, i, "is_upset_3 ui")?
                && !slice_copy(u, j, "is_upset_3 uj")?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn heyting_neg_3(le: &[[bool; 3]; 3], u: &[bool; 3]) -> Result<[bool; 3], Refused> {
    let mut out = [false; 3];
    for w in 0..3_usize {
        let row = slice_ref(le, w, "heyting_neg_3 row")?;
        let mut none_above = true;
        for w2 in 0..3_usize {
            if slice_copy(row, w2, "heyting_neg_3 le")? && slice_copy(u, w2, "heyting_neg_3 u")? {
                none_above = false;
            }
        }
        set_slot(&mut out, w, none_above, "heyting_neg_3 set")?;
    }
    Ok(out)
}

// ============================================================================
// 4. Higher Simplicial Cochain Complexes & Exact i128 Ranks (`DER-14503`, `IMG-01`)
// ============================================================================

/// Delete slot `slot` (`0 <= slot < tuple.len()`) from a simplex vertex tuple
/// (`SimplicialCochainComplexSlice.deleteSlot`).
pub fn delete_slot(tuple: &[usize], slot: usize) -> Result<Vec<usize>, Refused> {
    if tuple.is_empty() || slot >= tuple.len() {
        return Err(Refused::InvalidModel {
            reason: "delete_slot index out of range",
        });
    }
    let out_len = ck_sub(tuple.len(), 1, "delete_slot len - 1")?;
    let mut out = Vec::with_capacity(out_len);
    for (idx, &v) in tuple.iter().enumerate() {
        if idx != slot {
            out.push(v);
        }
    }
    Ok(out)
}

/// Alternating sign `(-1)^slot` as `i128` via checked remainder.
#[inline(always)]
pub fn alt_sign_i128(slot: usize) -> Result<i128, Refused> {
    if ck_rem(slot, 2, "alt_sign_i128 rem")? == 0 {
        Ok(1_i128)
    } else {
        ck_sub_i128(0, 1, "alt_sign_i128 neg_one")
    }
}

/// Verify the simplicial face identity `delete_slot(delete_slot(sigma, i), j) ==
/// delete_slot(delete_slot(sigma, j), i - 1)` for `j < i` on `sigma` (`DER-14503`).
pub fn verify_delete_slot_comm(sigma: &[usize]) -> Result<usize, Refused> {
    if sigma.len() < 2 {
        return Err(Refused::InvalidModel {
            reason: "verify_delete_slot_comm requires length >= 2",
        });
    }
    let mut pairs_checked: usize = 0;
    for i in 1..sigma.len() {
        let del_i = delete_slot(sigma, i)?;
        let i_minus_1 = ck_sub(i, 1, "delete_slot_comm i - 1")?;
        for j in 0..i {
            let lhs = delete_slot(&del_i, j)?;
            let del_j = delete_slot(sigma, j)?;
            let rhs = delete_slot(&del_j, i_minus_1)?;
            if lhs != rhs {
                return Err(Refused::InvalidModel {
                    reason: "delete_slot_comm face identity failed",
                });
            }
            pairs_checked = ck_add(pairs_checked, 1, "delete_slot_comm pairs")?;
        }
    }
    Ok(pairs_checked)
}

/// Finite downward-closed abstract simplicial complex with sorted vertex-tuple bases
/// per dimension `0..=max_dim` (`DER-14503`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimplicialComplex {
    pub name: &'static str,
    pub num_vertices: usize,
    pub simplices_by_dim: Vec<Vec<Vec<usize>>>,
}

impl SimplicialComplex {
    /// Construct and validate a downward-closed simplicial complex.
    pub fn new_checked(
        name: &'static str,
        num_vertices: usize,
        mut simplices_by_dim: Vec<Vec<Vec<usize>>>,
    ) -> Result<Self, Refused> {
        for list in &mut simplices_by_dim {
            list.sort();
            list.dedup();
        }
        let out = Self {
            name,
            num_vertices,
            simplices_by_dim,
        };
        out.validate()?;
        Ok(out)
    }

    /// Validate domain caps, sorted deduplicated simplex bases, vertex bounds, and
    /// downward face closure on `self`.
    pub fn validate(&self) -> Result<(), Refused> {
        if self.num_vertices > MAX_SIMPLICIAL_VERTICES {
            return Err(Refused::DomainBound {
                param: "simplicial_num_vertices",
                given: self.num_vertices,
                max: MAX_SIMPLICIAL_VERTICES,
            });
        }
        if self.simplices_by_dim.is_empty()
            || ck_sub(self.simplices_by_dim.len(), 1, "simplicial max_dim")? > MAX_SIMPLICIAL_DIM
        {
            return Err(Refused::DomainBound {
                param: "simplicial_dim_levels",
                given: self.simplices_by_dim.len(),
                max: MAX_SIMPLICIAL_DIM,
            });
        }

        for (dim, list) in self.simplices_by_dim.iter().enumerate() {
            let expected_len = ck_add(dim, 1, "simplex tuple len")?;
            for (s_idx, simp) in list.iter().enumerate() {
                if s_idx > 0 {
                    let prev_simp = slice_ref(
                        list,
                        ck_sub(s_idx, 1, "simplex prev idx")?,
                        "simplex prev tuple",
                    )?;
                    if prev_simp >= simp {
                        return Err(Refused::InvalidModel {
                            reason: "SimplicialComplex simplices_by_dim must be strictly sorted",
                        });
                    }
                }
                if simp.len() != expected_len {
                    return Err(Refused::InvalidModel {
                        reason: "simplex tuple length does not match dimension + 1",
                    });
                }
                for (pos, &v) in simp.iter().enumerate() {
                    if v >= self.num_vertices {
                        return Err(Refused::InvalidModel {
                            reason: "simplex vertex index out of range",
                        });
                    }
                    if pos > 0 {
                        let prev_v = slice_copy(
                            simp,
                            ck_sub(pos, 1, "simplex prev pos")?,
                            "simplex prev vertex",
                        )?;
                        if prev_v >= v {
                            return Err(Refused::InvalidModel {
                                reason: "simplex vertices are not strictly increasing",
                            });
                        }
                    }
                }
            }
        }

        // Verify downward face closure.
        for dim in 1..self.simplices_by_dim.len() {
            let prev_dim = ck_sub(dim, 1, "face closure prev_dim")?;
            let cur_list = slice_ref(&self.simplices_by_dim, dim, "face closure cur")?;
            let prev_list = slice_ref(&self.simplices_by_dim, prev_dim, "face closure prev")?;
            for simp in cur_list {
                for slot in 0..simp.len() {
                    let face = delete_slot(simp, slot)?;
                    if prev_list.binary_search(&face).is_err() {
                        return Err(Refused::InvalidModel {
                            reason: "SimplicialComplex is missing a boundary face",
                        });
                    }
                }
            }
        }

        Ok(())
    }

    /// Build the full `dim_n`-simplex `Delta^{dim_n}` on `dim_n + 1` vertices.
    pub fn solid_simplex(name: &'static str, dim_n: usize) -> Result<Self, Refused> {
        build_standard_simplex_skeleton(name, dim_n, dim_n)
    }

    /// Build the hollow boundary sphere `dDelta^{dim_n} ~= S^{dim_n - 1}` (`dim_n >= 1`).
    pub fn hollow_simplex_boundary(name: &'static str, dim_n: usize) -> Result<Self, Refused> {
        if dim_n == 0 {
            return Err(Refused::InvalidModel {
                reason: "hollow_simplex_boundary requires dim_n >= 1",
            });
        }
        let max_dim = ck_sub(dim_n, 1, "hollow_simplex max_dim")?;
        build_standard_simplex_skeleton(name, dim_n, max_dim)
    }

    /// Build the explicit integer coboundary matrix `d_k : C^k(K; Z) -> C^{k+1}(K; Z)`.
    pub fn coboundary_matrix(&self, k: usize) -> Result<(Vec<Vec<i128>>, usize), Refused> {
        self.validate()?;
        let kp1 = ck_add(k, 1, "coboundary_matrix k + 1")?;
        let ck_list = slice_ref(&self.simplices_by_dim, k, "coboundary_matrix ck")?;
        let num_cols = ck_list.len();
        if kp1 >= self.simplices_by_dim.len() {
            return Ok((Vec::new(), num_cols));
        }
        let ckp1_list = slice_ref(&self.simplices_by_dim, kp1, "coboundary_matrix ckp1")?;
        let num_rows = ckp1_list.len();
        let mut mat = vec![vec![0_i128; num_cols]; num_rows];

        for (row_idx, tau) in ckp1_list.iter().enumerate() {
            for slot in 0..tau.len() {
                let face = delete_slot(tau, slot)?;
                let col_idx = ck_list.binary_search(&face).map_err(|_| Refused::InvalidModel {
                    reason: "coboundary_matrix missing face in C^k",
                })?;
                let sign = alt_sign_i128(slot)?;
                let cur = mat_get(&mat, row_idx, col_idx, "coboundary_matrix cur")?;
                mat_set(
                    &mut mat,
                    row_idx,
                    col_idx,
                    ck_add_i128(cur, sign, "coboundary_matrix add")?,
                    "coboundary_matrix set",
                )?;
            }
        }
        Ok((mat, num_cols))
    }
}

fn build_standard_simplex_skeleton(
    name: &'static str,
    ambient_dim: usize,
    max_dim: usize,
) -> Result<SimplicialComplex, Refused> {
    if ambient_dim > MAX_SIMPLICIAL_DIM || max_dim > ambient_dim {
        return Err(Refused::DomainBound {
            param: "ambient_dim",
            given: ambient_dim,
            max: MAX_SIMPLICIAL_DIM,
        });
    }
    let num_vertices = ck_add(ambient_dim, 1, "simplex num_vertices")?;
    let total_masks = ck_shl_usize(
        1,
        ck_u32(num_vertices, "simplex shift")?,
        "simplex 2^(n+1)",
    )?;
    let num_levels = ck_add(max_dim, 1, "simplex num_levels")?;
    let mut by_dim: Vec<Vec<Vec<usize>>> = vec![Vec::new(); num_levels];

    for mask in 1..total_masks {
        let mut verts = Vec::new();
        for v in 0..num_vertices {
            let bit = ck_shr_usize(mask, ck_u32(v, "simplex v sh")?, "simplex mask shr")? & 1;
            if bit == 1 {
                verts.push(v);
            }
        }
        let dim = ck_sub(verts.len(), 1, "simplex verts dim")?;
        if dim <= max_dim {
            let bucket = by_dim.get_mut(dim).ok_or(Refused::InvalidModel {
                reason: "simplex bucket out of range",
            })?;
            bucket.push(verts);
        }
    }

    SimplicialComplex::new_checked(name, num_vertices, by_dim)
}

/// Checked integer matrix multiplication `A * B` (`r x m` by `m x c` -> `r x c`).
pub fn checked_mat_mul_i128(
    a: &[Vec<i128>],
    a_cols: usize,
    b: &[Vec<i128>],
    b_cols: usize,
) -> Result<Vec<Vec<i128>>, Refused> {
    if a_cols != b.len() {
        return Err(Refused::InvalidModel {
            reason: "checked_mat_mul_i128 inner dimension mismatch",
        });
    }
    for a_row in a {
        if a_row.len() != a_cols {
            return Err(Refused::InvalidModel {
                reason: "checked_mat_mul_i128 malformed row in A",
            });
        }
    }
    for b_row in b {
        if b_row.len() != b_cols {
            return Err(Refused::InvalidModel {
                reason: "checked_mat_mul_i128 malformed row in B",
            });
        }
    }
    let r_count = a.len();
    let mut out = vec![vec![0_i128; b_cols]; r_count];
    for i in 0..r_count {
        let a_row = slice_ref(a, i, "mat_mul a_row")?;
        for k in 0..a_cols {
            let aik = slice_copy(a_row, k, "mat_mul aik")?;
            if aik == 0 {
                continue;
            }
            let b_row = slice_ref(b, k, "mat_mul b_row")?;
            for j in 0..b_cols {
                let bkj = slice_copy(b_row, j, "mat_mul bkj")?;
                if bkj != 0 {
                    let prod = ck_mul_i128(aik, bkj, "mat_mul prod")?;
                    let cur = mat_get(&out, i, j, "mat_mul cur")?;
                    mat_set(
                        &mut out,
                        i,
                        j,
                        ck_add_i128(cur, prod, "mat_mul sum")?,
                        "mat_mul set",
                    )?;
                }
            }
        }
    }
    Ok(out)
}

/// Exact integer rank via fraction-free Bareiss elimination over `i128` with
/// `checked_*` overflow guards and exact divisibility verification (`DER-14503`).
pub fn bareiss_rank_i128(mat_in: &[Vec<i128>], num_cols: usize) -> Result<usize, Refused> {
    let num_rows = mat_in.len();
    for r in mat_in {
        if r.len() != num_cols {
            return Err(Refused::InvalidModel {
                reason: "bareiss_rank_i128 row width mismatch",
            });
        }
    }
    if num_rows == 0 || num_cols == 0 {
        return Ok(0);
    }

    let mut mat = mat_in.to_vec();
    let mut prev_pivot: i128 = 1;
    let mut row: usize = 0;

    for col in 0..num_cols {
        if row >= num_rows {
            break;
        }
        // Choose nonzero pivot row with minimal |entry| to minimize intermediate growth.
        let mut best_row: Option<(usize, i128)> = None;
        for cand in row..num_rows {
            let val = mat_get(&mat, cand, col, "bareiss cand")?;
            if val != 0 {
                let abs_val = ck_abs_i128(val, "bareiss cand abs")?;
                match best_row {
                    None => best_row = Some((cand, abs_val)),
                    Some((_, best_abs)) => {
                        if abs_val < best_abs {
                            best_row = Some((cand, abs_val));
                        }
                    }
                }
                if abs_val == 1 {
                    break;
                }
            }
        }

        let Some((piv_idx, _)) = best_row else {
            continue;
        };
        if piv_idx != row {
            mat.swap(row, piv_idx);
        }

        let pivot = mat_get(&mat, row, col, "bareiss pivot")?;
        let next_row = ck_add(row, 1, "bareiss row + 1")?;
        let next_col = ck_add(col, 1, "bareiss col + 1")?;

        for i in next_row..num_rows {
            let factor = mat_get(&mat, i, col, "bareiss factor")?;
            for j in next_col..num_cols {
                let mij = mat_get(&mat, i, j, "bareiss mij")?;
                let mrj = mat_get(&mat, row, j, "bareiss mrj")?;
                let left = ck_mul_i128(pivot, mij, "bareiss pivot * mij")?;
                let right = ck_mul_i128(factor, mrj, "bareiss factor * mrj")?;
                let numer = ck_sub_i128(left, right, "bareiss numer")?;
                if ck_rem_i128(numer, prev_pivot, "bareiss exact rem")? != 0 {
                    return Err(Refused::InvalidModel {
                        reason: "Bareiss fraction-free division remainder was nonzero",
                    });
                }
                let quot = ck_div_i128(numer, prev_pivot, "bareiss exact div")?;
                mat_set(&mut mat, i, j, quot, "bareiss set mij")?;
            }
            mat_set(&mut mat, i, col, 0, "bareiss zero col")?;
        }

        prev_pivot = pivot;
        row = next_row;
    }

    Ok(row)
}

/// Smith Normal Form rank and torsion invariant factors (`d_i > 1`) over `Z` (`i128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SmithRankInfo {
    pub rank: usize,
    pub invariant_factors: Vec<i128>,
    pub torsion_factors: Vec<i128>,
}

/// Compute integer rank and positive diagonal invariant factors via unimodular row/column
/// Euclidean elimination over `i128` (`DER-14503`).
pub fn smith_invariant_factors_i128(
    mat_in: &[Vec<i128>],
    num_cols: usize,
) -> Result<SmithRankInfo, Refused> {
    let num_rows = mat_in.len();
    for r in mat_in {
        if r.len() != num_cols {
            return Err(Refused::InvalidModel {
                reason: "smith_invariant_factors_i128 row width mismatch",
            });
        }
    }
    let mut mat = mat_in.to_vec();
    let bound = if num_rows < num_cols { num_rows } else { num_cols };
    let mut diag_factors = Vec::new();
    let mut k: usize = 0;

    while k < bound {
        // Find minimum nonzero |mat[i][j]| in submatrix k..num_rows x k..num_cols.
        let mut min_pos: Option<(usize, usize, i128)> = None;
        for i in k..num_rows {
            for j in k..num_cols {
                let v = mat_get(&mat, i, j, "smith scan")?;
                if v != 0 {
                    let av = ck_abs_i128(v, "smith scan abs")?;
                    match min_pos {
                        None => min_pos = Some((i, j, av)),
                        Some((_, _, best)) => {
                            if av < best {
                                min_pos = Some((i, j, av));
                            }
                        }
                    }
                }
            }
        }

        let Some((mut piv_r, mut piv_c, _)) = min_pos else {
            break;
        };

        let mut guard: usize = 0;
        loop {
            guard = ck_add(guard, 1, "smith inner guard")?;
            if guard > 4096 {
                return Err(Refused::InvalidModel {
                    reason: "smith_invariant_factors_i128 iteration cap exceeded",
                });
            }

            if piv_r != k {
                mat.swap(k, piv_r);
            }
            if piv_c != k {
                for r in 0..num_rows {
                    let a = mat_get(&mat, r, k, "smith swap col a")?;
                    let b = mat_get(&mat, r, piv_c, "smith swap col b")?;
                    mat_set(&mut mat, r, k, b, "smith swap col set a")?;
                    mat_set(&mut mat, r, piv_c, a, "smith swap col set b")?;
                }
            }
            if mat_get(&mat, k, k, "smith sign check")? < 0 {
                for c in k..num_cols {
                    let v = mat_get(&mat, k, c, "smith neg row read")?;
                    mat_set(
                        &mut mat,
                        k,
                        c,
                        ck_neg_i128(v, "smith neg row")?,
                        "smith neg row set",
                    )?;
                }
            }

            let piv_val = mat_get(&mat, k, k, "smith piv_val")?;
            let kp1 = ck_add(k, 1, "smith k + 1")?;

            // Eliminate column `k` below `k` and row `k` right of `k`.
            let mut reduced_step = false;
            for i in kp1..num_rows {
                let mik = mat_get(&mat, i, k, "smith mik")?;
                if mik != 0 {
                    let q = ck_div_i128(mik, piv_val, "smith row q")?;
                    for c in k..num_cols {
                        let mic = mat_get(&mat, i, c, "smith mic")?;
                        let mkc = mat_get(&mat, k, c, "smith mkc")?;
                        let prod = ck_mul_i128(q, mkc, "smith q * mkc")?;
                        mat_set(
                            &mut mat,
                            i,
                            c,
                            ck_sub_i128(mic, prod, "smith mic - prod")?,
                            "smith set mic",
                        )?;
                    }
                    if mat_get(&mat, i, k, "smith rem row")? != 0 {
                        piv_r = i;
                        piv_c = k;
                        reduced_step = true;
                        break;
                    }
                }
            }
            if reduced_step {
                continue;
            }

            for j in kp1..num_cols {
                let mkj = mat_get(&mat, k, j, "smith mkj")?;
                if mkj != 0 {
                    let q = ck_div_i128(mkj, piv_val, "smith col q")?;
                    for r in k..num_rows {
                        let mrj = mat_get(&mat, r, j, "smith mrj")?;
                        let mrk = mat_get(&mat, r, k, "smith mrk")?;
                        let prod = ck_mul_i128(q, mrk, "smith q * mrk")?;
                        mat_set(
                            &mut mat,
                            r,
                            j,
                            ck_sub_i128(mrj, prod, "smith mrj - prod")?,
                            "smith set mrj",
                        )?;
                    }
                    if mat_get(&mat, k, j, "smith rem col")? != 0 {
                        piv_r = k;
                        piv_c = j;
                        reduced_step = true;
                        break;
                    }
                }
            }
            if reduced_step {
                continue;
            }

            // Ensure `piv_val` divides the entire remaining submatrix so invariant factors divide.
            let mut non_divisible: Option<(usize, usize)> = None;
            for i in kp1..num_rows {
                for j in kp1..num_cols {
                    let mij = mat_get(&mat, i, j, "smith div check")?;
                    if ck_rem_i128(mij, piv_val, "smith div rem")? != 0 {
                        non_divisible = Some((i, j));
                        break;
                    }
                }
                if non_divisible.is_some() {
                    break;
                }
            }
            if let Some((bad_i, bad_j)) = non_divisible {
                for c in k..num_cols {
                    let mkc = mat_get(&mat, k, c, "smith add row mkc")?;
                    let mbc = mat_get(&mat, bad_i, c, "smith add row mbc")?;
                    mat_set(
                        &mut mat,
                        k,
                        c,
                        ck_add_i128(mkc, mbc, "smith add bad row")?,
                        "smith set add row",
                    )?;
                }
                piv_r = k;
                piv_c = bad_j;
                continue;
            }

            diag_factors.push(piv_val);
            break;
        }

        k = ck_add(k, 1, "smith next k")?;
    }

    let mut torsion_factors = Vec::new();
    for &d in &diag_factors {
        if d > 1 {
            torsion_factors.push(d);
        }
    }
    Ok(SmithRankInfo {
        rank: diag_factors.len(),
        invariant_factors: diag_factors,
        torsion_factors,
    })
}

/// Degree-by-degree cochain rank and Betti record for a [`SimplicialComplex`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimplicialDegreeStats {
    pub degree: usize,
    pub dim_ck: usize,
    pub rank_dk: usize,
    pub dim_zk: usize,
    pub dim_bk: usize,
    pub beta_k: usize,
    pub torsion_factors: Vec<i128>,
}

/// Full cochain complex verification and Betti summary for a [`SimplicialComplex`] (`DER-14503`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimplicialCohomologyReport {
    pub name: &'static str,
    pub max_dim: usize,
    pub f_vector: Vec<usize>,
    pub degrees: Vec<SimplicialDegreeStats>,
    pub betti_numbers: Vec<usize>,
    pub d_squared_zero_pairs_checked: usize,
    pub euler_simplex_alt_sum: i128,
    pub euler_betti_alt_sum: i128,
}

/// Verify `d_{k+1} o d_k == 0` for all degrees and compute exact integer `rank d_k`,
/// `dim Z^k`, `dim B^k`, and `beta_k` via both fraction-free Bareiss and Smith Normal
/// Form over `i128` (`DER-14503`).
pub fn analyze_simplicial_cohomology(
    complex: &SimplicialComplex,
) -> Result<SimplicialCohomologyReport, Refused> {
    complex.validate()?;
    let num_levels = complex.simplices_by_dim.len();
    let max_dim = ck_sub(num_levels, 1, "simplicial report max_dim")?;

    let mut coboundaries = Vec::with_capacity(num_levels);
    let mut f_vector = Vec::with_capacity(num_levels);
    for k in 0..num_levels {
        let (mat, cols) = complex.coboundary_matrix(k)?;
        f_vector.push(cols);
        coboundaries.push((mat, cols));
    }

    // Verify d_{k+1} * d_k == 0 for every 0 <= k < max_dim.
    let mut d_squared_zero_pairs_checked: usize = 0;
    for k in 0..max_dim {
        let kp1 = ck_add(k, 1, "d_sq kp1")?;
        let (dk, dk_cols) = slice_ref(&coboundaries, k, "d_sq dk")?;
        let (dkp1, dkp1_cols) = slice_ref(&coboundaries, kp1, "d_sq dkp1")?;
        if !dkp1.is_empty() {
            let prod = checked_mat_mul_i128(dkp1, *dkp1_cols, dk, *dk_cols)?;
            for row in &prod {
                if row.iter().any(|&v| v != 0) {
                    return Err(Refused::InvalidModel {
                        reason: "simplicial d_{k+1} o d_k is nonzero",
                    });
                }
            }
        }
        d_squared_zero_pairs_checked =
            ck_add(d_squared_zero_pairs_checked, 1, "d_sq pairs inc")?;
    }

    let mut ranks = Vec::with_capacity(num_levels);
    let mut torsions = Vec::with_capacity(num_levels);
    for (mat, cols) in &coboundaries {
        let b_rank = bareiss_rank_i128(mat, *cols)?;
        let s_info = smith_invariant_factors_i128(mat, *cols)?;
        if b_rank != s_info.rank {
            return Err(Refused::RankMismatch {
                what: "simplicial Bareiss rank vs Smith rank",
                expected: b_rank,
                actual: s_info.rank,
            });
        }
        ranks.push(b_rank);
        torsions.push(s_info.torsion_factors);
    }

    let mut degrees = Vec::with_capacity(num_levels);
    let mut betti_numbers = Vec::with_capacity(num_levels);
    let mut euler_simplex_alt_sum: i128 = 0;
    let mut euler_betti_alt_sum: i128 = 0;

    for k in 0..num_levels {
        let dim_ck = slice_copy(&f_vector, k, "deg dim_ck")?;
        let rank_dk = slice_copy(&ranks, k, "deg rank_dk")?;
        let dim_zk = ck_sub(dim_ck, rank_dk, "deg dim_zk")?;
        let dim_bk = if k == 0 {
            0_usize
        } else {
            let km1 = ck_sub(k, 1, "deg k - 1")?;
            slice_copy(&ranks, km1, "deg rank_{k-1}")?
        };
        let beta_k = ck_sub(dim_zk, dim_bk, "deg beta_k")?;
        let torsion_k = if k == 0 {
            Vec::new()
        } else {
            let km1 = ck_sub(k, 1, "deg tor k - 1")?;
            slice_ref(&torsions, km1, "deg torsion")?.clone()
        };

        let sign = alt_sign_i128(k)?;
        let ck_i128 = ck_i128_from_usize(dim_ck, "euler ck")?;
        let bk_i128 = ck_i128_from_usize(beta_k, "euler beta")?;
        euler_simplex_alt_sum = ck_add_i128(
            euler_simplex_alt_sum,
            ck_mul_i128(sign, ck_i128, "euler sign*ck")?,
            "euler simplex sum",
        )?;
        euler_betti_alt_sum = ck_add_i128(
            euler_betti_alt_sum,
            ck_mul_i128(sign, bk_i128, "euler sign*bk")?,
            "euler betti sum",
        )?;

        betti_numbers.push(beta_k);
        degrees.push(SimplicialDegreeStats {
            degree: k,
            dim_ck,
            rank_dk,
            dim_zk,
            dim_bk,
            beta_k,
            torsion_factors: torsion_k,
        });
    }

    if euler_simplex_alt_sum != euler_betti_alt_sum {
        return Err(Refused::InvalidModel {
            reason: "Euler-Poincare alternating sum mismatch on simplicial complex",
        });
    }

    Ok(SimplicialCohomologyReport {
        name: complex.name,
        max_dim,
        f_vector,
        degrees,
        betti_numbers,
        d_squared_zero_pairs_checked,
        euler_simplex_alt_sum,
        euler_betti_alt_sum,
    })
}

/// Verify the rooted cone contracting homotopy `(s_0 c)(v_0, ..., v_{k-1}) = c(0, v_0, ..., v_{k-1})`
/// (`d_{k-1} s_0 + s_0 d_k == id_{C^k}` for all `1 <= k <= dim_n`) on solid `Delta^{dim_n}`.
pub fn verify_solid_simplex_cone_homotopy(dim_n: usize) -> Result<usize, Refused> {
    if dim_n == 0 {
        return Err(Refused::InvalidModel {
            reason: "verify_solid_simplex_cone_homotopy requires dim_n >= 1",
        });
    }
    let complex = SimplicialComplex::solid_simplex("delta_cone", dim_n)?;
    let num_levels = complex.simplices_by_dim.len();

    // Build cone operator matrices `s_k : C^k -> C^{k-1}` (`k >= 1`).
    let mut cones: Vec<Vec<Vec<i128>>> = Vec::with_capacity(num_levels);
    cones.push(Vec::new());
    for k in 1..num_levels {
        let km1 = ck_sub(k, 1, "cone k - 1")?;
        let ck_list = slice_ref(&complex.simplices_by_dim, k, "cone ck")?;
        let ckm1_list = slice_ref(&complex.simplices_by_dim, km1, "cone ckm1")?;
        let mut s_mat = vec![vec![0_i128; ck_list.len()]; ckm1_list.len()];
        for (row_idx, tau) in ckm1_list.iter().enumerate() {
            if slice_copy(tau, 0, "cone tau0")? != 0 {
                let mut prepended = Vec::with_capacity(ck_add(tau.len(), 1, "cone len+1")?);
                prepended.push(0_usize);
                prepended.extend_from_slice(tau);
                let col_idx = ck_list.binary_search(&prepended).map_err(|_| {
                    Refused::InvalidModel {
                        reason: "cone simplex [0, tau] missing in solid simplex",
                    }
                })?;
                mat_set(&mut s_mat, row_idx, col_idx, 1, "cone set 1")?;
            }
        }
        cones.push(s_mat);
    }

    let mut degrees_verified: usize = 0;
    for k in 1..num_levels {
        let km1 = ck_sub(k, 1, "cone id k - 1")?;
        let kp1 = ck_add(k, 1, "cone id k + 1")?;
        let (dkm1, dkm1_cols) = complex.coboundary_matrix(km1)?;
        let (dk, dk_cols) = complex.coboundary_matrix(k)?;
        let sk = slice_ref(&cones, k, "cone sk")?;
        let mut lhs = checked_mat_mul_i128(&dkm1, dkm1_cols, sk, dk_cols)?;

        if kp1 < num_levels {
            let skp1 = slice_ref(&cones, kp1, "cone skp1")?;
            let right_term = checked_mat_mul_i128(skp1, dk.len(), &dk, dk_cols)?;
            for i in 0..dk_cols {
                for j in 0..dk_cols {
                    let a = mat_get(&lhs, i, j, "cone sum a")?;
                    let b = mat_get(&right_term, i, j, "cone sum b")?;
                    mat_set(
                        &mut lhs,
                        i,
                        j,
                        ck_add_i128(a, b, "cone lhs + rhs")?,
                        "cone set sum",
                    )?;
                }
            }
        }

        for i in 0..dk_cols {
            for j in 0..dk_cols {
                let expected = if i == j { 1_i128 } else { 0_i128 };
                if mat_get(&lhs, i, j, "cone check id")? != expected {
                    return Err(Refused::InvalidModel {
                        reason: "cone homotopy failed d_{k-1} s_k + s_{k+1} d_k == id",
                    });
                }
            }
        }
        degrees_verified = ck_add(degrees_verified, 1, "cone degrees inc")?;
    }
    Ok(degrees_verified)
}

/// Verify the `DER-55` hollow-tetrahedron Bianchi monopole (`[1, 0, 0, 0]` on `dDelta^3`)
/// and `DER-206` mod-2 group bar 3-cocycle (`xyz` on `Z/2`) adapters (`DER-14503`).
pub fn verify_der55_and_der206_adapters() -> Result<(i128, usize, usize, bool), Refused> {
    // 1. DER-55 adapter on dDelta^3: faces in lexicographic order
    //    `f0 = [0,1,2], f1 = [0,1,3], f2 = [0,2,3], f3 = [1,2,3]`.
    //    Bianchi charge `f0 - f1 + f2 - f3` annihilates `im(d_1)` and evaluates to `1`
    //    on the monopole `[1, 0, 0, 0]`.
    let hollow_tet = SimplicialComplex::hollow_simplex_boundary("hollow_tet", 3)?;
    let (d1, d1_cols) = hollow_tet.coboundary_matrix(1)?;
    let neg_one = ck_sub_i128(0, 1, "adapter neg_one")?;
    let bianchi = [1_i128, neg_one, 1_i128, neg_one];
    for col in 0..d1_cols {
        let mut acc: i128 = 0;
        for row in 0..4_usize {
            let b_r = slice_copy(&bianchi, row, "adapter bianchi")?;
            let m_rc = mat_get(&d1, row, col, "adapter d1")?;
            acc = ck_add_i128(
                acc,
                ck_mul_i128(b_r, m_rc, "adapter b*m")?,
                "adapter sum",
            )?;
        }
        if acc != 0 {
            return Err(Refused::InvalidModel {
                reason: "Bianchi orientation functional failed to vanish on im(d1)",
            });
        }
    }
    let monopole = [1_i128, 0, 0, 0];
    let mut monopole_charge: i128 = 0;
    for row in 0..4_usize {
        monopole_charge = ck_add_i128(
            monopole_charge,
            ck_mul_i128(
                slice_copy(&bianchi, row, "monopole b")?,
                slice_copy(&monopole, row, "monopole f")?,
                "monopole mul",
            )?,
            "monopole sum",
        )?;
    }

    // 2. DER-206 adapter: inhomogeneous bar coboundary `d2 : C^2(Z/2; F_2) -> C^3(Z/2; F_2)`
    //    and `d3 : C^3(Z/2; F_2) -> C^4(Z/2; F_2)` via Stage 4 `BoolTable2`/`BoolTable3`:
    //    `(d3 alpha)(w, x, y, z) = alpha(x, y, z) ^ alpha(w^x, y, z) ^ alpha(w, x^y, z)
    //                              ^ alpha(w, x, y^z) ^ alpha(w, x, y)`.
    let mut bar_d2_images = Vec::new();
    for m2 in 0..16_usize {
        let cob = coboundary_of_table2(BoolTable2::new_checked(m2)?)?;
        if !check_bar_d3_zero(cob)? {
            return Err(Refused::InvalidModel {
                reason: "bar d3(d2(b)) != 0 on Z/2 2-cochain",
            });
        }
        if !bar_d2_images.contains(&cob.mask) {
            bar_d2_images.push(cob.mask);
        }
    }
    let mut bar_z3_count: usize = 0;
    for m3 in 0..256_usize {
        let tab = BoolTable3::new_checked(m3)?;
        if check_bar_d3_zero(tab)? {
            bar_z3_count = ck_add(bar_z3_count, 1, "bar_z3_count inc")?;
        }
    }
    let xyz = xyz_table3()?;
    let zero3 = strict_zero_table3();
    let xyz_nonexact_cocycle = check_bar_d3_zero(xyz)?
        && check_bar_d3_zero(zero3)?
        && !bar_d2_images.contains(&xyz.mask)
        && bar_d2_images.contains(&zero3.mask);

    Ok((
        monopole_charge,
        bar_z3_count,
        bar_d2_images.len(),
        xyz_nonexact_cocycle,
    ))
}

fn check_bar_d3_zero(alpha: BoolTable3) -> Result<bool, Refused> {
    for w in [false, true] {
        for x in [false, true] {
            for y in [false, true] {
                for z in [false, true] {
                    let t0 = alpha.eval(x, y, z)?;
                    let t1 = alpha.eval(w ^ x, y, z)?;
                    let t2 = alpha.eval(w, x ^ y, z)?;
                    let t3 = alpha.eval(w, x, y ^ z)?;
                    let t4 = alpha.eval(w, x, y)?;
                    if t0 ^ t1 ^ t2 ^ t3 ^ t4 {
                        return Ok(false);
                    }
                }
            }
        }
    }
    Ok(true)
}
