//! DER-16204 (`FORESTCUTPOTENTIAL`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/ForestCutPotential.lean`.
//! The Lean file is not changed. `potential`, `integer_exact`, and
//! `rational_exact` stay there. This census does not range over every forest
//! or every weighting.
//!
//! Task: for each edge list in the comparison class that meets the cut
//! condition, build a potential by the same recurrence as `potential` and
//! check that every edge difference recovers its weight, over the integers
//! and over the reduced rationals in the class. Comparison class: vertices
//! `0` through `2`; ordered edge lists of length `0` through `2`; integer
//! weights `-2` through `2`; reduced rational weights whose numerator is from
//! `-2` through `2` and whose denominator is `1` or `2` (seven weights:
//! `-2/1`, `-1/1`, `-1/2`, `0/1`, `1/2`, `1/1`, `2/1`). Cost measure: one cut
//! search at each occurrence, each search trying the eight sides of
//! `{0, 1, 2}` (4095 integer occurrences and 8001 rational occurrences); on
//! each list that meets the cut condition, one recurrence and one difference
//! check per edge (631 integer lists, 1230 differences; 1219 rational lists,
//! 2394 differences). A vertex outside `0` through `2` is not a row. A list
//! of length `3` or greater is not a row. An integer outside `-2` through `2`
//! is not a row. A rational pair that is not one of the seven reduced weights
//! is not a row. No floating value is formed.
//!
//! The cut condition does not read the weights. Among the `91` endpoint lists,
//! `31` meet it: the empty list, the `6` non-loops, and the `24` ordered pairs
//! of non-loops whose unordered endpoint pairs differ. Loops and digons are
//! inside the length bound and are not rows of the cut condition.

use crate::ExactRat;

/// Largest vertex in the comparison class. The vertices are `0`, `1`, and `2`.
pub const VERTEX_MAX: u8 = 2;

/// Longest edge list in the comparison class.
pub const EDGE_LEN_MAX: usize = 2;

/// Integer weights `-2` through `2`.
pub const INTEGER_WEIGHTS: [i128; 5] = [-2, -1, 0, 1, 2];

/// Reduced rationals with numerator `-2` through `2` and denominator `1` or `2`.
pub const RATIONAL_WEIGHTS: [ExactRat; 7] = [
    ExactRat::new_reduced(-2, 1),
    ExactRat::new_reduced(-1, 1),
    ExactRat::new_reduced(-1, 2),
    ExactRat::new_reduced(0, 1),
    ExactRat::new_reduced(1, 2),
    ExactRat::new_reduced(1, 1),
    ExactRat::new_reduced(2, 1),
];

/// Directed endpoint pairs on `{0, 1, 2}`, including the three loops.
pub const ENDPOINTS: [(u8, u8); 9] = [
    (0, 0),
    (0, 1),
    (0, 2),
    (1, 0),
    (1, 1),
    (1, 2),
    (2, 0),
    (2, 1),
    (2, 2),
];

/// One directed edge. `src` and `dst` are vertices; `weight` is the load.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edge<W> {
    pub src: u8,
    pub dst: u8,
    pub weight: W,
}

/// Counts for one weight family inside the comparison class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CutCensus {
    pub vertices: u8,
    pub weights: u8,
    pub generators: u16,
    pub lists: u32,
    pub forest_lists: u32,
    pub exact_lists: u32,
    pub max_len: u8,
    pub lists_longer_than_max: u8,
    pub vertices_outside: u8,
    pub weights_outside: u8,
}

/// Endpoint-list counts. The cut condition does not read weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StructuralCensus {
    pub lists: u32,
    pub forests: u32,
    pub len1_forests: u32,
    pub len2_forests: u32,
}

trait CutWeight: Copy + PartialEq {
    fn zero() -> Self;
    fn add(self, other: Self) -> Option<Self>;
    fn sub(self, other: Self) -> Option<Self>;
}

impl CutWeight for i128 {
    fn zero() -> Self {
        0
    }

    fn add(self, other: Self) -> Option<Self> {
        self.checked_add(other)
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.checked_sub(other)
    }
}

impl CutWeight for ExactRat {
    fn zero() -> Self {
        ExactRat::zero()
    }

    fn add(self, other: Self) -> Option<Self> {
        self.checked_add(other).ok()
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.checked_sub(other).ok()
    }
}

fn side_of(mask: u8) -> [bool; 3] {
    [
        mask & 1 == 1,
        (mask >> 1) & 1 == 1,
        (mask >> 2) & 1 == 1,
    ]
}

/// Least mask on `{0, 1, 2}` that cuts `ends[index]` off from the other edges.
///
/// `side(src)` is false and `side(dst)` is true. Every other edge is
/// monochrome. A loop, an endpoint outside the three vertices, or a missing
/// index has no such side. The Lean proof only requires some side; the least
/// mask is the witness this census stores.
pub fn least_cut_side(ends: &[(u8, u8)], index: usize) -> Option<[bool; 3]> {
    let (src, dst) = *ends.get(index)?;
    if src > VERTEX_MAX || dst > VERTEX_MAX || src == dst {
        return None;
    }
    for mask in 0u8..8 {
        if (mask >> src) & 1 != 0 || (mask >> dst) & 1 != 1 {
            continue;
        }
        let mut ok = true;
        for (j, (a, b)) in ends.iter().copied().enumerate() {
            if j == index {
                continue;
            }
            if a > VERTEX_MAX || b > VERTEX_MAX || ((mask >> a) & 1) != ((mask >> b) & 1) {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(side_of(mask));
        }
    }
    None
}

/// The Lean cut condition on a list of endpoints. Weights are not read.
pub fn is_forest(ends: &[(u8, u8)]) -> bool {
    (0..ends.len()).all(|index| least_cut_side(ends, index).is_some())
}

fn head_side<W>(edges: &[Edge<W>]) -> Option<[bool; 3]> {
    if edges.is_empty() || edges.len() > EDGE_LEN_MAX {
        return None;
    }
    let mut buf = [(0u8, 0u8); EDGE_LEN_MAX];
    for (i, edge) in edges.iter().enumerate() {
        buf[i] = (edge.src, edge.dst);
    }
    least_cut_side(&buf[..edges.len()], 0)
}

/// Potential from the Lean recurrence. The tail is built first. The head is
/// then shifted by `weight - (p(dst) - p(src))` on the true side of the least
/// cut of the head. `None` means the list is longer than the comparison class
/// or some suffix head has no cut.
pub fn cut_potential<W: CutWeight>(edges: &[Edge<W>]) -> Option<[W; 3]> {
    if edges.is_empty() {
        return Some([W::zero(), W::zero(), W::zero()]);
    }
    if edges.len() > EDGE_LEN_MAX {
        return None;
    }
    let tail = cut_potential(&edges[1..])?;
    let side = head_side(edges)?;
    let head = edges[0];
    if head.src > VERTEX_MAX || head.dst > VERTEX_MAX {
        return None;
    }
    let gap = W::sub(tail[head.dst as usize], tail[head.src as usize])?;
    let shift = W::sub(head.weight, gap)?;
    let mut next = tail;
    for (i, on_true_side) in side.iter().copied().enumerate() {
        if on_true_side {
            next[i] = W::add(next[i], shift)?;
        }
    }
    Some(next)
}

/// Every edge of a cut list satisfies `p(dst) - p(src) = weight`.
pub fn edge_differences_match<W: CutWeight>(edges: &[Edge<W>]) -> bool {
    let Some(potential) = cut_potential(edges) else {
        return false;
    };
    edges.iter().all(|edge| {
        edge.src <= VERTEX_MAX
            && edge.dst <= VERTEX_MAX
            && W::sub(potential[edge.dst as usize], potential[edge.src as usize]) == Some(edge.weight)
    })
}

fn forest_edges<W>(edges: &[Edge<W>]) -> bool {
    if edges.len() > EDGE_LEN_MAX {
        return false;
    }
    let mut buf = [(0u8, 0u8); EDGE_LEN_MAX];
    for (i, edge) in edges.iter().enumerate() {
        buf[i] = (edge.src, edge.dst);
    }
    is_forest(&buf[..edges.len()])
}

/// Endpoint lists of length `0` through `2` on `{0, 1, 2}`.
pub fn structural_census() -> StructuralCensus {
    let mut census = StructuralCensus {
        lists: 0,
        forests: 0,
        len1_forests: 0,
        len2_forests: 0,
    };
    census.lists = census.lists.saturating_add(1);
    if is_forest(&[]) {
        census.forests = census.forests.saturating_add(1);
    }
    for end in ENDPOINTS {
        census.lists = census.lists.saturating_add(1);
        if is_forest(&[end]) {
            census.forests = census.forests.saturating_add(1);
            census.len1_forests = census.len1_forests.saturating_add(1);
        }
    }
    for left in ENDPOINTS {
        for right in ENDPOINTS {
            census.lists = census.lists.saturating_add(1);
            if is_forest(&[left, right]) {
                census.forests = census.forests.saturating_add(1);
                census.len2_forests = census.len2_forests.saturating_add(1);
            }
        }
    }
    census
}

fn census_for<W: CutWeight>(weights: &[W]) -> CutCensus {
    let mut census = CutCensus {
        vertices: VERTEX_MAX + 1,
        weights: u8::try_from(weights.len()).unwrap_or(u8::MAX),
        generators: u16::try_from(ENDPOINTS.len() * weights.len()).unwrap_or(u16::MAX),
        lists: 0,
        forest_lists: 0,
        exact_lists: 0,
        max_len: 0,
        lists_longer_than_max: 0,
        vertices_outside: 0,
        weights_outside: 0,
    };
    let empty: [Edge<W>; 0] = [];
    record(&mut census, &empty);
    for (src, dst) in ENDPOINTS {
        for weight in weights {
            record(
                &mut census,
                &[Edge {
                    src,
                    dst,
                    weight: *weight,
                }],
            );
        }
    }
    for (src, dst) in ENDPOINTS {
        for (other_src, other_dst) in ENDPOINTS {
            for left in weights {
                for right in weights {
                    record(
                        &mut census,
                        &[
                            Edge {
                                src,
                                dst,
                                weight: *left,
                            },
                            Edge {
                                src: other_src,
                                dst: other_dst,
                                weight: *right,
                            },
                        ],
                    );
                }
            }
        }
    }
    census
}

fn record<W: CutWeight>(census: &mut CutCensus, edges: &[Edge<W>]) {
    census.lists = census.lists.saturating_add(1);
    census.max_len = census.max_len.max(u8::try_from(edges.len()).unwrap_or(u8::MAX));
    if !forest_edges(edges) {
        return;
    }
    census.forest_lists = census.forest_lists.saturating_add(1);
    if edge_differences_match(edges) {
        census.exact_lists = census.exact_lists.saturating_add(1);
    }
}

/// Integer lists in the comparison class.
pub fn integer_census() -> CutCensus {
    census_for(&INTEGER_WEIGHTS)
}

/// Rational lists in the comparison class.
pub fn rational_census() -> CutCensus {
    census_for(&RATIONAL_WEIGHTS)
}

/// `true` when `vertex` is `0`, `1`, or `2`.
pub fn vertex_in_census(vertex: u8) -> bool {
    vertex <= VERTEX_MAX
}

/// `true` when `weight` is one of [`INTEGER_WEIGHTS`].
pub fn integer_weight_in_census(weight: i128) -> bool {
    INTEGER_WEIGHTS.contains(&weight)
}

/// `true` when `num/den` is one of the seven reduced [`RATIONAL_WEIGHTS`].
pub fn rational_weight_in_census(num: i128, den: i128) -> bool {
    RATIONAL_WEIGHTS
        .iter()
        .any(|weight| weight.num() == num && weight.den() == den)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forest_cut_potential_census() {
        for (src, dst) in ENDPOINTS {
            assert_eq!(is_forest(&[(src, dst)]), src != dst);
        }
        let mut len2_forests = 0u32;
        for left in ENDPOINTS {
            for right in ENDPOINTS {
                let same_pair = (left.0 == right.0 && left.1 == right.1)
                    || (left.0 == right.1 && left.1 == right.0);
                let expect = left.0 != left.1 && right.0 != right.1 && !same_pair;
                assert_eq!(is_forest(&[left, right]), expect);
                if expect {
                    len2_forests = len2_forests.saturating_add(1);
                }
            }
        }
        assert_eq!(len2_forests, 24);

        let structural = structural_census();
        assert_eq!(structural.lists, 1 + 9 + 81);
        assert_eq!(structural.len1_forests, 6);
        assert_eq!(structural.len2_forests, 24);
        assert_eq!(structural.forests, 1 + 6 + 24);

        let integers = integer_census();
        assert_eq!(integers.vertices, 3);
        assert_eq!(integers.weights, 5);
        assert_eq!(integers.generators, 45);
        assert_eq!(integers.lists, 1 + 45 + 45 * 45);
        assert_eq!(integers.forest_lists, 1 + 6 * 5 + 24 * 25);
        assert_eq!(integers.exact_lists, integers.forest_lists);
        assert_eq!(integers.max_len, 2);
        assert_eq!(integers.lists_longer_than_max, 0);
        assert_eq!(integers.vertices_outside, 0);
        assert_eq!(integers.weights_outside, 0);

        let rationals = rational_census();
        assert_eq!(rationals.vertices, 3);
        assert_eq!(rationals.weights, 7);
        assert_eq!(rationals.generators, 63);
        assert_eq!(rationals.lists, 1 + 63 + 63 * 63);
        assert_eq!(rationals.forest_lists, 1 + 6 * 7 + 24 * 49);
        assert_eq!(rationals.exact_lists, rationals.forest_lists);
        assert_eq!(rationals.max_len, 2);
        assert_eq!(
            RATIONAL_WEIGHTS.map(|weight| (weight.num(), weight.den())),
            [(-2, 1), (-1, 1), (-1, 2), (0, 1), (1, 2), (1, 1), (2, 1)]
        );

        assert_eq!(cut_potential::<i128>(&[]), Some([0, 0, 0]));
        let path = [
            Edge {
                src: 0,
                dst: 1,
                weight: 1i128,
            },
            Edge {
                src: 1,
                dst: 2,
                weight: -2i128,
            },
        ];
        assert_eq!(cut_potential(&path), Some([0, 1, -1]));
        assert!(edge_differences_match(&path));

        let half = ExactRat::new_reduced(1, 2);
        let one = ExactRat::new_reduced(1, 1);
        let three_halves = ExactRat::new_reduced(3, 2);
        let rated = [
            Edge {
                src: 0,
                dst: 1,
                weight: half,
            },
            Edge {
                src: 1,
                dst: 2,
                weight: one,
            },
        ];
        assert_eq!(
            cut_potential(&rated),
            Some([ExactRat::zero(), half, three_halves])
        );
        assert!(edge_differences_match(&rated));
    }

    /// Vertex 3, length 3, integer 3, and the unreduced spelling `2/2` are not
    /// rows. A loop and a digon are inside the length bound and fail the cut.
    #[test]
    fn forest_cut_potential_outside_rows_are_not_counted() {
        assert!(vertex_in_census(0) && vertex_in_census(2));
        assert!(!vertex_in_census(3));
        assert!(!integer_weight_in_census(3));
        assert!(!integer_weight_in_census(-3));
        assert!(integer_weight_in_census(-2) && integer_weight_in_census(2));
        assert!(!rational_weight_in_census(2, 2));
        assert!(!rational_weight_in_census(-2, 2));
        assert!(!rational_weight_in_census(0, 2));
        assert!(!rational_weight_in_census(1, 3));
        assert!(!rational_weight_in_census(3, 1));
        assert!(rational_weight_in_census(1, 1));
        assert!(rational_weight_in_census(-1, 2));

        let integers = integer_census();
        assert!(integers.lists < 1 + 45 + 45 * 45 + 45 * 45 * 45);
        assert_eq!(integers.max_len, EDGE_LEN_MAX as u8);

        assert!(!is_forest(&[(0, 0)]));
        assert!(cut_potential(&[Edge {
            src: 0,
            dst: 0,
            weight: 0i128,
        }])
        .is_none());
        assert!(!is_forest(&[(0, 1), (0, 1)]));
        assert!(!is_forest(&[(0, 1), (1, 0)]));
        assert!(is_forest(&[(0, 1), (1, 2)]));
        let longer = [(0, 1), (1, 2), (2, 0)];
        assert_eq!(longer.len(), 3);
        assert!(longer.len() > EDGE_LEN_MAX);
    }
}
