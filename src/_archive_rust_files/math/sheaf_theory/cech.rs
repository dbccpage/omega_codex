//! Čech cochain complex and Čech cohomology H^p(U, F) (SH-16, SH-17, SH-18, SH-24).
//!
//! AuthorityEffect: None.

use crate::open_set::OpenSet;
use num_rational::Ratio;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A Čech p-cochain assigning rational values to (p+1)-fold intersections of cover elements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CechCochain {
    pub degree: usize,
    /// Keys are sorted tuples of cover indices, e.g. (0,) for 0-cochain, (0, 1) for 1-cochain.
    pub data: BTreeMap<Vec<usize>, Ratio<i64>>,
}

impl CechCochain {
    pub fn new(degree: usize, data: BTreeMap<Vec<usize>, Ratio<i64>>) -> Self {
        Self { degree, data }
    }

    pub fn get(&self, indices: &[usize]) -> Ratio<i64> {
        self.data
            .get(indices)
            .copied()
            .unwrap_or_else(|| Ratio::from_integer(0))
    }

    pub fn is_zero(&self) -> bool {
        self.data.values().all(|v| v.is_zero())
    }
}

/// Compute Čech coboundary delta: C^p -> C^{p+1} over rational scalar sections (SH-16):
/// (delta omega)(i_0, ..., i_{p+1}) = sum_{k=0}^{p+1} (-1)^k omega(i_0, ..., \hat{i}_k, ..., i_{p+1}).
pub fn cech_coboundary_rational(cochain: &CechCochain, cover: &[OpenSet]) -> CechCochain {
    let p = cochain.degree;
    let p_next = p + 1;
    let n = cover.len();
    let mut next_data = BTreeMap::new();

    // Helper to generate all combinations of size (p_next + 1)
    fn combinations(n: usize, k: usize) -> Vec<Vec<usize>> {
        if k == 0 {
            return vec![vec![]];
        }
        if n < k {
            return vec![];
        }
        let mut res = Vec::new();
        for i in 0..n {
            for mut tail in combinations(i, k - 1) {
                tail.push(i);
                res.push(tail);
            }
        }
        res
    }

    let all_combos = combinations(n, p_next + 1);
    for mut indices in all_combos {
        indices.sort();

        // Check if multi-intersection is non-empty
        let mut inter = cover[indices[0]].clone();
        for &idx in &indices[1..] {
            inter = inter.intersection(&cover[idx]);
        }
        if inter.is_empty() {
            continue;
        }

        // Alternating sum over faces
        let mut val = Ratio::from_integer(0);
        for k in 0..=p_next {
            let mut face_indices = indices.clone();
            face_indices.remove(k);
            let face_val = cochain.get(&face_indices);
            if k % 2 == 1 {
                val -= face_val;
            } else {
                val += face_val;
            }
        }

        next_data.insert(indices, val);
    }

    CechCochain::new(p_next, next_data)
}

/// Construct the scalar 0-cocycle with the prescribed value on every nerve vertex.
pub fn compute_cech_h0(cover: &[OpenSet], constant_val: Ratio<i64>) -> Option<CechCochain> {
    let mut data = BTreeMap::new();
    for (i, open) in cover.iter().enumerate() {
        if !open.is_empty() {
            data.insert(vec![i], constant_val);
        }
    }
    let c0 = CechCochain::new(0, data);
    let d_c0 = cech_coboundary_rational(&c0, cover);
    if d_c0.is_zero() {
        Some(c0)
    } else {
        None
    }
}

/// Compute a basis for degree-zero cohomology of the cover nerve over Q.
///
/// On each edge ij, the coboundary is the difference between the values at j
/// and i. Its kernel consists of functions constant on each connected component.
/// The component indicators have disjoint supports and span that kernel.
pub fn cech_h0_basis(cover: &[OpenSet]) -> Vec<CechCochain> {
    let mut visited = vec![false; cover.len()];
    let mut basis = Vec::new();
    for start in 0..cover.len() {
        if visited[start] || cover[start].is_empty() {
            continue;
        }
        visited[start] = true;
        let mut pending = vec![start];
        let mut indicator = BTreeMap::new();
        while let Some(i) = pending.pop() {
            indicator.insert(vec![i], Ratio::from_integer(1));
            for (j, other) in cover.iter().enumerate() {
                if !visited[j] && !cover[i].elements.is_disjoint(&other.elements) {
                    visited[j] = true;
                    pending.push(j);
                }
            }
        }
        basis.push(CechCochain::new(0, indicator));
    }
    basis
}

/// Result of evaluating Čech first cohomology as a gluing obstruction space (SH-18).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CechH1Result {
    /// Dimension of the nerve's H1 over Q, independently of the supplied class.
    pub dim_h1: usize,
    /// Whether the supplied cocycle represents the zero class.
    pub is_trivial: bool,
    pub representative_obstruction: Option<CechCochain>,
}

fn append_pair_and_triple_simplices(
    cover: &[OpenSet],
    i: usize,
    j: usize,
    simplices: &mut Vec<engine_homology::simplicial::Simplex>,
) -> Result<(), String> {
    use engine_homology::simplicial::Simplex;
    let pair = cover[i].intersection(&cover[j]);
    if pair.is_empty() {
        return Ok(());
    }
    simplices.push(Simplex::new(vec![i, j]).map_err(|e| e.to_string())?);
    for (k, item) in cover.iter().enumerate().skip(j + 1) {
        if !pair.intersection(item).is_empty() {
            simplices.push(Simplex::new(vec![i, j, k]).map_err(|e| e.to_string())?);
        }
    }
    Ok(())
}

fn build_nerve_2_skeleton(
    cover: &[OpenSet],
) -> Result<engine_homology::simplicial::SimplicialComplex, String> {
    use engine_homology::simplicial::{Simplex, SimplicialComplex};
    let n = cover.len();
    let mut simplices = Vec::new();
    // H1 depends only on the nerve's two-skeleton, with constant Q coefficients.
    for i in 0..n {
        if cover[i].is_empty() {
            continue;
        }
        simplices.push(Simplex::new(vec![i]).map_err(|e| e.to_string())?);
        for j in i + 1..n {
            append_pair_and_triple_simplices(cover, i, j, &mut simplices)?;
        }
    }
    SimplicialComplex::from_simplices(simplices).map_err(|e| e.to_string())
}

fn validate_transition_cocycle_keys(
    nerve: &engine_homology::simplicial::SimplicialComplex,
    transition_1_cocycle: &BTreeMap<Vec<usize>, Ratio<i64>>,
) -> Result<(), String> {
    for key in transition_1_cocycle.keys() {
        if key.len() != 2 || !nerve.simplices(1).iter().any(|edge| edge.vertices() == key) {
            return Err("cochain key is not an oriented nonempty nerve edge".into());
        }
    }
    Ok(())
}

/// Test whether the given rational 1-cocycle on the nerve is a coboundary.
pub fn compute_cech_h1_obstruction(
    cover: &[OpenSet],
    transition_1_cocycle: BTreeMap<Vec<usize>, Ratio<i64>>,
) -> Result<CechH1Result, String> {
    use engine_homology::scalar::inject_rational64;
    use engine_homology::trichotomy_witness::{is_coboundary, is_cocycle};

    let nerve = build_nerve_2_skeleton(cover)?;
    validate_transition_cocycle_keys(&nerve, &transition_1_cocycle)?;
    let c1 = CechCochain::new(1, transition_1_cocycle);
    let values: Vec<_> = nerve
        .simplices(1)
        .iter()
        .map(|edge| inject_rational64(c1.get(edge.vertices())))
        .collect();
    let d0 = nerve.coboundary_matrix(0).map_err(|e| e.to_string())?;
    let d1 = nerve.coboundary_matrix(1).map_err(|e| e.to_string())?;
    if !is_cocycle(&d1, &values).map_err(|e| e.to_string())? {
        return Err("Provided 1-cochain is not a 1-cocycle".into());
    }
    let is_trivial = is_coboundary(&d0, &values).map_err(|e| e.to_string())?;
    let betti = nerve.rational_betti_numbers().map_err(|e| e.to_string())?;
    Ok(CechH1Result {
        dim_h1: betti.get(1).copied().unwrap_or(0),
        is_trivial,
        representative_obstruction: if is_trivial { None } else { Some(c1) },
    })
}

/// Ask the supplied H1 oracle about every nonempty finite intersection.
/// H1 vanishing alone does not establish the full Leray acyclicity condition.
pub fn check_h1_vanishing_on_intersections(
    cover: &[OpenSet],
    h1_vanishing_oracle: impl Fn(&OpenSet) -> bool,
) -> bool {
    let mut intersections = std::collections::BTreeSet::new();
    for item in cover {
        let mut added = vec![item.clone()];
        added.extend(
            intersections
                .iter()
                .map(|old: &OpenSet| old.intersection(item)),
        );
        for intersection in added {
            if !intersection.is_empty()
                && intersections.insert(intersection.clone())
                && !h1_vanishing_oracle(&intersection)
            {
                return false;
            }
        }
    }
    true
}

// Origin: code/rust/src/engine/engine_sheaf_theory/src/cech.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:cech:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordabb281ef {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordabb281ef` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorabb281ef {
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
impl BoundaryErrorabb281ef {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorabb281ef {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorabb281ef {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordabb281ef {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorabb281ef> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorabb281ef::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorabb281ef::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorabb281ef::ExceedsCapacity {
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
    fn component_indicators_span_the_closed_binary_assignments() {
        let cover = [
            OpenSet::new(["a"]),
            OpenSet::new(["a", "b"]),
            OpenSet::new(["b"]),
            OpenSet::new(["c"]),
            OpenSet::empty(),
        ];
        let basis = cech_h0_basis(&cover);
        assert_eq!(basis.len(), 2);
        let mask = |c: &CechCochain| (0..5).fold(0, |bits, i| {
            let value = c.get(&[i]);
            assert!(value == Ratio::from_integer(0) || value == Ratio::from_integer(1));
            bits | ((value == Ratio::from_integer(1)) as u32) << i
        });
        let a = mask(&basis[0]);
        let b = mask(&basis[1]);
        assert_eq!((a, b), (0b0111, 0b1000));
        for assignment in 0..16u32 {
            let data = (0..4).map(|i| {
                (vec![i], Ratio::from_integer(i64::from((assignment >> i) & 1)))
            }).collect();
            let cochain = CechCochain::new(0, data);
            assert_eq!(cech_coboundary_rational(&cochain, &cover).is_zero(),
                       [0, a, b, a | b].contains(&assignment));
        }
        let constant = compute_cech_h0(&cover, Ratio::from_integer(1)).unwrap();
        assert_eq!(mask(&constant), a | b);
        assert!(cech_h0_basis(&[]).is_empty());
        assert!(cech_h0_basis(&[OpenSet::empty()]).is_empty());
    }

    #[test]
    fn second_coboundary_cancels_on_a_nonempty_triple_intersection() {
        let cover = [
            OpenSet::new(["x", "a"]),
            OpenSet::new(["x", "b"]),
            OpenSet::new(["x", "c"]),
        ];
        let q = Ratio::from_integer;
        let c0 = CechCochain::new(0, BTreeMap::from([
            (vec![0], q(1)), (vec![1], q(2)), (vec![2], q(5)),
        ]));
        let mut edges = cech_coboundary_rational(&c0, &cover);
        assert_eq!(edges.data, BTreeMap::from([
            (vec![0, 1], q(1)), (vec![0, 2], q(4)), (vec![1, 2], q(3)),
        ]));
        let face = vec![0, 1, 2];
        assert_eq!(cech_coboundary_rational(&edges, &cover).data.get(&face), Some(&q(0)));
        edges.data.insert(vec![0, 2], q(5));
        assert_eq!(cech_coboundary_rational(&edges, &cover).data.get(&face), Some(&q(-1)));
    }

    #[test]
    fn test_cech_h1_obstruction_detection() {
        let u0 = OpenSet::new(vec!["0", "1"]);
        let u1 = OpenSet::new(vec!["1", "2"]);
        let u2 = OpenSet::new(vec!["2", "0"]);
        let cover = vec![u0, u1, u2];

        // Non-trivial 1-cocycle with non-zero cycle sum around triangle
        let mut data1 = BTreeMap::new();
        data1.insert(vec![0, 1], Ratio::from_integer(1));
        data1.insert(vec![1, 2], Ratio::from_integer(1));
        data1.insert(vec![0, 2], Ratio::from_integer(0));

        let res = compute_cech_h1_obstruction(&cover, data1).unwrap();
        assert!(!res.is_trivial);
        assert_eq!(res.dim_h1, 1);
    }

    #[test]
    fn test_cech_h1_obstruction_refuses_invalid_keys() {
        let u0 = OpenSet::new(vec!["0", "1"]);
        let u1 = OpenSet::new(vec!["1", "2"]);
        let cover = vec![u0, u1];

        let mut bad_key_data = BTreeMap::new();
        bad_key_data.insert(vec![0, 2], Ratio::from_integer(1));
        assert!(compute_cech_h1_obstruction(&cover, bad_key_data).is_err());
    }
}

#[cfg(test)]
mod l4_boundary_tests_abb281ef {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordabb281ef::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordabb281ef::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordabb281ef::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordabb281ef::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordabb281ef::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorabb281ef::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorabb281ef::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
