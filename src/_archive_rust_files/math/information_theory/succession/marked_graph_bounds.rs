//! DER-16041 (`MARKED-GRAPH-BOUNDS`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/MarkedGraphBounds.lean`.
//! The Lean file is not changed. `within_bound`, `variety_envelope`,
//! `asymmetric_iff_told_apart`, `component_iso_extends`,
//! `maximum_every_large_order`, and `graph_every_large_order` stay there.
//! This census does not list every finite simple graph, and it does not
//! show that rigidity is equivalent to being told apart on every such graph.
//!
//! Task: read the triangle-tail induced and traversed-edge charts.
//! Comparison class: `triangleTail` on vertices 0 and 3, radii 0, 1, and 2,
//! for `markedDecision` and both `edgePolicyDecision` flags. Cost measure:
//! one assignment scan per chart. A source ball of size `a` and a target
//! ball of size `b` contribute `b^(a-1)` maps. No other graph is read, and
//! a radius above 2 is not a row.
//!
//! Task: read the three-vertex path at the power named by
//! `path_first_variety`. Comparison class: `path3`, the six ordered pairs
//! of distinct vertices, and the one entry `view path3 2 1 1`. Cost measure:
//! one squared row distance per ordered pair, plus that entry. A power
//! above 2 is not read.
//!
//! Task: read the six-vertex maximizer score named by `six_maximum`.
//! Comparison class: the graph `six`, the constant radius-one vector, and
//! the six radius-one degree signatures. Cost measure: one reciprocal
//! addition per vertex, and one signature comparison per unordered pair.
//! No other graph on six vertices is scanned. The score `(6, 1)` is this
//! witness. The claim that it maximizes every connected graph stays in Lean.

/// Undirected simple graph on `N` vertices. The diagonal stays false.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph<const N: usize> {
    adj: [[bool; N]; N],
}

/// Radii `two_edge_readings` maps. Radius 3 is not a row.
pub const TAIL_RADII: [usize; 3] = [0, 1, 2];

/// Triangle vertex and tail vertex compared by `two_edge_readings`.
pub const TAIL_ROOT: usize = 0;
pub const TAIL_TIP: usize = 3;

/// Lean `markedDecision` row, then induced edges, then traversed edges.
pub const TAIL_INDUCED: [bool; 3] = [true, false, false];
pub const TAIL_INDUCED_EDGES: [bool; 3] = [true, false, false];
pub const TAIL_TRAVERSED: [bool; 3] = [true, true, false];

/// First false chart: induced at radius one, traversed at radius two.
pub const INDUCED_FIRST_SPLIT: usize = 1;
pub const TRAVERSED_FIRST_SPLIT: usize = 2;

/// `path_first_variety`: squared row distances at power one, in pair order.
pub const PATH_TERMS: [i64; 6] = [3, 0, 3, 3, 0, 3];

/// Lean `view path3 2 1 1`.
pub const PATH_RETURN: u32 = 2;

/// Vertices of `six`, and the score `six_maximum` names, `(6, 1)`.
pub const SIX_ORDER: usize = 6;
pub const SIX_SCORE: (u32, u32) = (6, 1);

/// Radius used by `six_distinguished` and by the constant indifference vector.
pub const SIX_RADIUS: usize = 1;

/// Unordered signature comparisons on six vertices. `C(6, 2)`.
pub const SIX_PAIRS: usize = 15;

impl<const N: usize> Graph<N> {
    /// Symmetric closure of an irreflexive edge list. A loop is ignored.
    pub fn from_edges(edges: &[(usize, usize)]) -> Self {
        let mut adj = [[false; N]; N];
        for &(a, b) in edges {
            if a < N && b < N && a != b {
                adj[a][b] = true;
                adj[b][a] = true;
            }
        }
        Self { adj }
    }
}

/// Lean `triangleTail`. Edges `(0,1),(0,2),(1,2),(2,3),(3,4)`.
pub fn triangle_tail() -> Graph<5> {
    Graph::from_edges(&[(0, 1), (0, 2), (1, 2), (2, 3), (3, 4)])
}

/// Lean `path3`. The path `0-1-2`.
pub fn path3() -> Graph<3> {
    Graph::from_edges(&[(0, 1), (1, 2)])
}

/// Lean `six`. The nine edges named by `sixEdges`.
pub fn six() -> Graph<6> {
    Graph::from_edges(&[
        (0, 1),
        (0, 3),
        (0, 4),
        (0, 5),
        (1, 2),
        (1, 3),
        (1, 5),
        (2, 3),
        (2, 4),
    ])
}

/// Lean `Within`. `m = 0` is the root alone. Each later step adds neighbours.
pub fn within<const N: usize>(g: &Graph<N>, m: usize, i: usize, v: usize) -> bool {
    if i >= N || v >= N {
        return false;
    }
    let mut reach = [false; N];
    reach[i] = true;
    for _ in 0..m {
        let mut next = reach;
        for u in 0..N {
            if !reach[u] {
                continue;
            }
            for w in 0..N {
                if g.adj[u][w] {
                    next[w] = true;
                }
            }
        }
        reach = next;
    }
    reach[v]
}

/// Lean `ball`: vertices in `0..N` order that `Within` accepts.
pub fn ball<const N: usize>(g: &Graph<N>, m: usize, i: usize) -> Vec<usize> {
    (0..N).filter(|&v| within(g, m, i, v)).collect()
}

/// On this graph, a pair reached by step `N + 2` is already within `N - 1`.
/// This is `within_bound` for the named order only, not for every graph.
pub fn reaches_match_bound<const N: usize>(g: &Graph<N>) -> bool {
    if N == 0 {
        return true;
    }
    (0..N).all(|i| {
        (0..N).all(|v| within(g, N - 1, i, v) == within(g, N + 2, i, v))
    })
}

fn inverse_on<const N: usize>(xs: &[usize], f: &[usize; N], i: usize, y: usize) -> usize {
    xs.iter().copied().find(|&u| f[u] == y).unwrap_or(i)
}

fn assignment_count(target: usize, domain: usize) -> u32 {
    if domain == 0 {
        return 1;
    }
    let mut power = 1u32;
    for _ in 0..domain {
        power = power.saturating_mul(u32::try_from(target).unwrap_or(u32::MAX));
    }
    power
}

fn any_map<const N: usize>(
    j: usize,
    ys: &[usize],
    domain: &[usize],
    mut accept: impl FnMut(&[usize; N]) -> bool,
) -> (bool, u32) {
    let mut image = [0usize; N];
    for slot in &mut image {
        *slot = j;
    }
    if domain.is_empty() {
        return (accept(&image), 1);
    }
    if ys.is_empty() {
        return (false, 0);
    }
    let mut idx = vec![0usize; domain.len()];
    let mut tried = 0u32;
    let mut found = false;
    loop {
        for (k, &x) in domain.iter().enumerate() {
            image[x] = ys[idx[k]];
        }
        tried = tried.saturating_add(1);
        if accept(&image) {
            found = true;
        }
        let mut cursor = domain.len();
        let mut carry = true;
        while carry {
            if cursor == 0 {
                return (found, tried);
            }
            cursor -= 1;
            idx[cursor] += 1;
            if idx[cursor] == ys.len() {
                idx[cursor] = 0;
            } else {
                carry = false;
            }
        }
    }
}

/// Lean `edgeTable`. Traversed edges keep only steps that meet radius `m - 1`.
pub fn edge_table<const N: usize>(
    g: &Graph<N>,
    traversed: bool,
    m: usize,
    i: usize,
    a: usize,
    b: usize,
) -> bool {
    if a >= N || b >= N || !g.adj[a][b] {
        return false;
    }
    if !traversed {
        return true;
    }
    m != 0 && (within(g, m - 1, i, a) || within(g, m - 1, i, b))
}

fn marked_match<const N: usize>(
    g: &Graph<N>,
    m: usize,
    i: usize,
    j: usize,
    image: &[usize; N],
    xs: &[usize],
    ys: &[usize],
) -> bool {
    if image[i] != j {
        return false;
    }
    let inv = |y| inverse_on::<N>(xs, image, i, y);
    xs.iter().all(|&v| ys.contains(&image[v]) && inv(image[v]) == v)
        && ys.iter().all(|&w| xs.contains(&inv(w)) && image[inv(w)] == w)
        && xs.iter().all(|&v| {
            xs.iter()
                .all(|&w| g.adj[image[v]][image[w]] == g.adj[v][w])
        })
}

fn policy_match<const N: usize>(
    g: &Graph<N>,
    traversed: bool,
    m: usize,
    i: usize,
    j: usize,
    image: &[usize; N],
    xs: &[usize],
    ys: &[usize],
) -> bool {
    let inv = |y| inverse_on::<N>(xs, image, i, y);
    xs.iter().all(|&x| ys.contains(&image[x]) && inv(image[x]) == x)
        && ys.iter().all(|&y| xs.contains(&inv(y)) && image[inv(y)] == y)
        && xs.iter().all(|&a| {
            xs.iter().all(|&b| {
                edge_table(g, traversed, m, i, a, b)
                    == edge_table(g, traversed, m, j, image[a], image[b])
            })
        })
}

fn search_charts<const N: usize>(
    g: &Graph<N>,
    m: usize,
    i: usize,
    j: usize,
    traversed: Option<bool>,
) -> (bool, u32) {
    let xs = ball(g, m, i);
    let ys = ball(g, m, j);
    let domain: Vec<usize> = xs.iter().copied().filter(|&x| x != i).collect();
    let expected = assignment_count(ys.len(), domain.len());
    let (found, tried) = any_map(j, &ys, &domain, |image| match traversed {
        None => marked_match(g, m, i, j, image, &xs, &ys),
        Some(flag) => policy_match(g, flag, m, i, j, image, &xs, &ys),
    });
    debug_assert_eq!(tried, expected);
    (found, tried)
}

/// Lean `markedDecision` on one radius. The count is `b^(a-1)`.
pub fn marked_decision<const N: usize>(g: &Graph<N>, m: usize, i: usize, j: usize) -> (bool, u32) {
    search_charts(g, m, i, j, None)
}

/// Lean `edgePolicyDecision`. `traversed = false` keeps every ball edge.
pub fn edge_policy_decision<const N: usize>(
    g: &Graph<N>,
    traversed: bool,
    m: usize,
    i: usize,
    j: usize,
) -> (bool, u32) {
    search_charts(g, m, i, j, Some(traversed))
}

/// The three rows of `two_edge_readings`, and the maps those rows scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TailCensus {
    pub induced: [bool; 3],
    pub induced_edges: [bool; 3],
    pub traversed: [bool; 3],
    pub maps: u32,
}

/// Charts of `triangleTail` at vertices 0 and 3. No other graph is read.
pub fn tail_census() -> TailCensus {
    let g = triangle_tail();
    let mut induced = [false; 3];
    let mut induced_edges = [false; 3];
    let mut traversed = [false; 3];
    let mut maps = 0u32;
    for (k, &m) in TAIL_RADII.iter().enumerate() {
        let (bit, cost) = marked_decision(&g, m, TAIL_ROOT, TAIL_TIP);
        induced[k] = bit;
        maps = maps.saturating_add(cost);
        let (bit, cost) = edge_policy_decision(&g, false, m, TAIL_ROOT, TAIL_TIP);
        induced_edges[k] = bit;
        maps = maps.saturating_add(cost);
        let (bit, cost) = edge_policy_decision(&g, true, m, TAIL_ROOT, TAIL_TIP);
        traversed[k] = bit;
        maps = maps.saturating_add(cost);
    }
    TailCensus {
        induced,
        induced_edges,
        traversed,
        maps,
    }
}

/// First radius whose chart is false. `None` when every named radius agrees.
pub fn first_split(row: &[bool]) -> Option<usize> {
    row.iter().position(|bit| !bit)
}

/// Lean `view`. Power 0 is the identity table. Later powers multiply by adjacency.
pub fn view<const N: usize>(g: &Graph<N>, k: usize, i: usize, j: usize) -> u32 {
    if i >= N || j >= N {
        return 0;
    }
    if k == 0 {
        return if i == j { 1 } else { 0 };
    }
    let mut sum = 0u32;
    for t in 0..N {
        if g.adj[t][j] {
            sum = sum.saturating_add(view(g, k - 1, i, t));
        }
    }
    sum
}

/// Lean `squaredDistance`: sum of squares of integer row gaps. Not a float.
pub fn squared_distance<const N: usize>(g: &Graph<N>, k: usize, i: usize, j: usize) -> i64 {
    let mut sum = 0i64;
    for t in 0..N {
        let gap = i64::from(view(g, k, i, t)) - i64::from(view(g, k, j, t));
        sum += gap * gap;
    }
    sum
}

/// Lean `firstVarietyTerms`: one radicand per ordered pair of distinct vertices.
pub fn first_variety_terms<const N: usize>(g: &Graph<N>, k: usize) -> Vec<i64> {
    let mut terms = Vec::new();
    for i in 0..N {
        for j in 0..N {
            if i != j {
                terms.push(squared_distance(g, k, i, j));
            }
        }
    }
    terms
}

/// Lean `harm`. Adding `1/r` to `a/b` yields `(a*r + b, b*r)`, unreduced.
pub fn harm(radii: &[u32]) -> (u32, u32) {
    let mut acc = (0u32, 1u32);
    for &r in radii.iter().rev() {
        acc = (acc.0.saturating_mul(r).saturating_add(acc.1), acc.1.saturating_mul(r));
    }
    acc
}

/// Lean `scoreLE`: `a/b ≤ c/d` by cross multiplication. No division.
pub fn score_le(left: (u32, u32), right: (u32, u32)) -> bool {
    u64::from(left.0) * u64::from(right.1) <= u64::from(right.0) * u64::from(left.1)
}

/// The two inequalities of `variety_envelope` on one score of order `n`.
pub fn envelope_holds(n: u32, score: (u32, u32)) -> bool {
    n > 0
        && score.1 > 0
        && u64::from(n) * u64::from(score.1) <= u64::from(n - 1) * u64::from(score.0)
        && score.0 <= n.saturating_mul(score.1)
}

/// Lean `signature`: histogram of induced degrees inside the radius-one ball.
/// Bins run from 0 through `N`.
pub fn signature<const N: usize>(g: &Graph<N>, i: usize) -> Vec<usize> {
    let xs = ball(g, SIX_RADIUS, i);
    let mut hist = vec![0usize; N + 1];
    for &x in &xs {
        let degree = xs.iter().filter(|&&y| g.adj[x][y]).count();
        if degree < hist.len() {
            hist[degree] += 1;
        }
    }
    hist
}

/// The witness score of `six_maximum`, plus the radius-one signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SixCensus {
    pub score: (u32, u32),
    pub signatures: Vec<Vec<usize>>,
    pub distinct_pairs: usize,
    pub additions: usize,
}

/// Constant radius one on `six`. No other six-vertex graph is scanned.
pub fn six_census() -> SixCensus {
    let g = six();
    let radii = [1u32; SIX_ORDER];
    let signatures: Vec<Vec<usize>> = (0..SIX_ORDER).map(|i| signature(&g, i)).collect();
    let mut distinct_pairs = 0usize;
    for i in 0..SIX_ORDER {
        for j in (i + 1)..SIX_ORDER {
            if signatures[i] != signatures[j] {
                distinct_pairs += 1;
            }
        }
    }
    SixCensus {
        score: harm(&radii),
        signatures,
        distinct_pairs,
        additions: radii.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn marked_graph_triangle_tail_readings() {
        let g = triangle_tail();
        assert!(reaches_match_bound(&g));
        assert!(!within(&g, 2, TAIL_ROOT, 4));
        assert!(within(&g, 3, TAIL_ROOT, 4));
        assert!(within(&g, 4, TAIL_ROOT, 4));
        let census = tail_census();
        assert_eq!(census.induced, TAIL_INDUCED);
        assert_eq!(census.induced_edges, TAIL_INDUCED_EDGES);
        assert_eq!(census.traversed, TAIL_TRAVERSED);
        assert_eq!(first_split(&census.induced), Some(INDUCED_FIRST_SPLIT));
        assert_eq!(first_split(&census.induced_edges), Some(INDUCED_FIRST_SPLIT));
        assert_eq!(first_split(&census.traversed), Some(TRAVERSED_FIRST_SPLIT));
        assert_eq!(census.maps, 405);
        assert!(within(&g, 5, 0, 0));
        assert!(!within(&g, 0, TAIL_ROOT, TAIL_TIP));
    }

    #[test]
    fn marked_graph_path_first_variety() {
        let g = path3();
        assert!(reaches_match_bound(&g));
        assert!(!within(&g, 1, 0, 2));
        assert!(within(&g, 2, 0, 2));
        assert_eq!(first_variety_terms(&g, 1), PATH_TERMS.to_vec());
        assert_eq!(view(&g, 2, 1, 1), PATH_RETURN);
        assert_eq!(PATH_TERMS.iter().filter(|term| **term == 3).count(), 4);
        assert_eq!(PATH_TERMS.iter().filter(|term| **term == 0).count(), 2);
    }

    #[test]
    fn marked_graph_six_maximum_score() {
        let g = six();
        assert!(reaches_match_bound(&g));
        for i in 0..SIX_ORDER {
            for j in 0..SIX_ORDER {
                assert!(within(&g, 3, i, j));
                assert!(within(&g, SIX_ORDER - 1, i, j));
                let (at_zero, _) = marked_decision(&g, 0, i, j);
                assert!(at_zero);
                if i != j {
                    let (apart, _) = marked_decision(&g, SIX_RADIUS, i, j);
                    assert!(!apart);
                }
            }
        }
        let census = six_census();
        assert_eq!(census.score, SIX_SCORE);
        assert_eq!(census.additions, SIX_ORDER);
        assert_eq!(census.distinct_pairs, SIX_PAIRS);
        assert!(envelope_holds(SIX_ORDER as u32, census.score));
        assert!(score_le(census.score, (SIX_ORDER as u32, 1)));
        assert!(score_le((SIX_ORDER as u32, (SIX_ORDER as u32) - 1), census.score));
        assert_eq!(
            census.signatures,
            vec![
                vec![0, 1, 2, 1, 1, 0, 0],
                vec![0, 0, 2, 2, 1, 0, 0],
                vec![0, 1, 2, 1, 0, 0, 0],
                vec![0, 0, 2, 2, 0, 0, 0],
                vec![0, 2, 1, 0, 0, 0, 0],
                vec![0, 0, 3, 0, 0, 0, 0],
            ]
        );
    }
}
