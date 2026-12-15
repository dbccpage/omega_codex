//! Signed graphs over GF(2), the sign syndrome, and the square lift grid.
//!
//! A vertex gauge flips the two ends of each incident edge and leaves every
//! cycle sum unchanged. A lift flips one edge of an odd unprotected cycle and
//! therefore changes that syndrome bit. The protected cycle's sum is a
//! declared distinction. Φ's integer part is the number of odd unprotected
//! basis cycles. Epsilon is a representative separation on one level. Neither
//! number is H¹(G; ℤ₂).

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refuse {
    BadGraph(&'static str),
    ErasedDistinction,
    IncreasesPhi,
    /// The sign class is the zero class and the cycle space is still nonzero.
    /// That pair is not the statement H¹ = 0.
    VanishedClassIsNotH1Zero,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedGraph {
    n: usize,
    edges: Vec<(usize, usize, u8)>,
}

impl SignedGraph {
    pub fn try_new(n: usize, edges: &[(usize, usize, u8)]) -> Result<Self, Refuse> {
        if n == 0 {
            return Err(Refuse::BadGraph("empty vertex set"));
        }
        let mut index = BTreeMap::new();
        for &(u, v, sign) in edges {
            if u >= n || v >= n {
                return Err(Refuse::BadGraph("vertex out of range"));
            }
            if u == v {
                return Err(Refuse::BadGraph("self-loop"));
            }
            if sign > 1 {
                return Err(Refuse::BadGraph("sign outside {0,1}"));
            }
            let key = if u < v { (u, v) } else { (v, u) };
            if index.insert(key, sign).is_some() {
                return Err(Refuse::BadGraph("duplicate edge"));
            }
        }
        let edges = index.iter().map(|(&(u, v), &sign)| (u, v, sign)).collect();
        Ok(SignedGraph { n, edges })
    }

    pub fn vertex_count(&self) -> usize {
        self.n
    }

    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    pub fn signs(&self) -> Vec<u8> {
        self.edges.iter().map(|e| e.2).collect()
    }

    fn flip_edge(&self, edge: usize) -> Result<Self, Refuse> {
        if edge >= self.edges.len() {
            return Err(Refuse::BadGraph("edge out of range"));
        }
        let mut edges = self.edges.clone();
        edges[edge].2 ^= 1;
        Ok(SignedGraph {
            n: self.n,
            edges,
        })
    }

    pub fn edge_index(&self, u: usize, v: usize) -> Result<usize, Refuse> {
        let key = if u < v { (u, v) } else { (v, u) };
        self.edges
            .iter()
            .position(|&(a, b, _)| (a, b) == key)
            .ok_or(Refuse::BadGraph("missing edge"))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Basis {
    cycles: Vec<Vec<usize>>,
    syndrome: Vec<u8>,
    components: usize,
    ops: u64,
}

fn adjacency(graph: &SignedGraph) -> Vec<Vec<(usize, usize)>> {
    let mut adj = vec![Vec::new(); graph.n];
    for (i, &(u, v, _)) in graph.edges.iter().enumerate() {
        adj[u].push((v, i));
        adj[v].push((u, i));
    }
    for row in &mut adj {
        row.sort_by_key(|&(v, e)| (v, e));
    }
    adj
}

fn fundamental_basis(graph: &SignedGraph) -> Basis {
    let adj = adjacency(graph);
    let mut seen = vec![false; graph.n];
    let mut parent_v = vec![None; graph.n];
    let mut parent_e = vec![None; graph.n];
    let mut depth = vec![0usize; graph.n];
    let mut cycles = Vec::new();
    let mut ops = 0u64;

    fn walk(
        u: usize,
        adj: &[Vec<(usize, usize)>],
        seen: &mut [bool],
        parent_v: &mut [Option<usize>],
        parent_e: &mut [Option<usize>],
        depth: &mut [usize],
        cycles: &mut Vec<Vec<usize>>,
        ops: &mut u64,
    ) {
        seen[u] = true;
        for &(v, e) in &adj[u] {
            *ops += 1;
            if !seen[v] {
                parent_v[v] = Some(u);
                parent_e[v] = Some(e);
                depth[v] = depth[u] + 1;
                walk(v, adj, seen, parent_v, parent_e, depth, cycles, ops);
            } else if parent_v[u] != Some(v) && depth[v] < depth[u] {
                let mut cycle = vec![e];
                let mut x = u;
                while x != v {
                    let pe = parent_e[x].expect("tree edge");
                    let pv = parent_v[x].expect("tree parent");
                    cycle.push(pe);
                    x = pv;
                    *ops += 1;
                }
                cycle.sort_unstable();
                cycles.push(cycle);
            }
        }
    }

    let mut components = 0usize;
    for s in 0..graph.n {
        if !seen[s] {
            components += 1;
            walk(
                s,
                &adj,
                &mut seen,
                &mut parent_v,
                &mut parent_e,
                &mut depth,
                &mut cycles,
                &mut ops,
            );
        }
    }
    let syndrome = cycles
        .iter()
        .map(|cycle| {
            cycle.iter().fold(0u8, |acc, &e| {
                ops += 1;
                acc ^ graph.edges[e].2
            })
        })
        .collect();
    Basis {
        cycles,
        syndrome,
        components,
        ops,
    }
}

/// Parity of a vertex cycle. This is the declared distinction when the cycle
/// is the protected one. A missing edge is a refusal, not parity 0.
pub fn cycle_sign(graph: &SignedGraph, vertices: &[usize]) -> Result<u8, Refuse> {
    if vertices.len() < 3 {
        return Err(Refuse::BadGraph("cycle shorter than 3"));
    }
    let mut sign = 0u8;
    for i in 0..vertices.len() {
        let u = vertices[i];
        let v = vertices[(i + 1) % vertices.len()];
        let e = graph.edge_index(u, v)?;
        sign ^= graph.edges[e].2;
    }
    Ok(sign)
}

fn protected_edges(graph: &SignedGraph, vertices: &[usize]) -> Result<BTreeSet<usize>, Refuse> {
    if vertices.len() < 3 {
        return Err(Refuse::BadGraph("cycle shorter than 3"));
    }
    let mut set = BTreeSet::new();
    for i in 0..vertices.len() {
        let u = vertices[i];
        let v = vertices[(i + 1) % vertices.len()];
        set.insert(graph.edge_index(u, v)?);
    }
    Ok(set)
}

/// Integer defect plus a residual flag. Not a cohomology group.
///
/// `residual` is 1 on every successful report. Dropping the protected cycle is
/// `Refuse::ErasedDistinction`, not a zero stored here. The Hamming separation
/// between two lambdas on one level is `Separation.epsilon`, a different number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Phi {
    /// Odd basis cycles that are not the protected cycle.
    pub floor: u32,
    /// 1 when `identify` still returns the protected sign. Never used as H¹.
    pub residual: u32,
}

impl Phi {
    pub fn increases_over(self, earlier: Phi) -> bool {
        self.floor > earlier.floor || self.residual > earlier.residual
    }

    /// `floor+residual`. This string is not `Separation`'s `0+ε` label.
    pub fn label(self) -> String {
        format!("{}+{}", self.floor, self.residual)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    pub h1_dimension: usize,
    pub syndrome: Vec<u8>,
    pub protected_sign: u8,
    pub phi: Phi,
    pub euler: usize,
    pub ops: u64,
}

impl Identity {
    pub fn sign_class_zero(&self) -> bool {
        self.syndrome.iter().all(|&b| b == 0)
    }

    pub fn obstruction_id(&self) -> String {
        let bits: String = self.syndrome.iter().map(|b| char::from(b'0' + b)).collect();
        format!("h1={};class={bits}", self.h1_dimension)
    }
}

fn identity_from_basis(
    graph: &SignedGraph,
    protected: &[usize],
    basis: &Basis,
) -> Result<Identity, Refuse> {
    let euler = graph.edge_count() + basis.components - graph.vertex_count();
    if euler != basis.cycles.len() {
        return Err(Refuse::BadGraph("basis rank disagrees with euler"));
    }
    let protected_sign = cycle_sign(graph, protected)?;
    let p_edges = protected_edges(graph, protected)?;
    let mut floor = 0u32;
    for (cycle, &bit) in basis.cycles.iter().zip(basis.syndrome.iter()) {
        if bit == 0 {
            continue;
        }
        let is_protected = cycle.len() == p_edges.len() && cycle.iter().all(|e| p_edges.contains(e));
        if !is_protected {
            floor += 1;
        }
    }
    Ok(Identity {
        h1_dimension: basis.cycles.len(),
        syndrome: basis.syndrome.clone(),
        protected_sign,
        phi: Phi { floor, residual: 1 },
        euler,
        ops: basis.ops,
    })
}

pub fn identify(graph: &SignedGraph, protected: &[usize]) -> Result<Identity, Refuse> {
    identity_from_basis(graph, protected, &fundamental_basis(graph))
}

/// Flip the least edge of each odd fundamental cycle that is not the protected
/// cycle. The cost is that one basis plus one confirming `identify`.
pub fn clear_unprotected_odd_cycles(
    graph: &SignedGraph,
    protected: &[usize],
) -> Result<Heal, Refuse> {
    let basis = fundamental_basis(graph);
    let before = identity_from_basis(graph, protected, &basis)?;
    let keep = protected_edges(graph, protected)?;
    let mut ops = before.ops;
    let mut current = graph.clone();
    let mut chosen = BTreeSet::new();
    for (cycle, &bit) in basis.cycles.iter().zip(basis.syndrome.iter()) {
        if bit == 0 {
            continue;
        }
        let is_protected = cycle.len() == keep.len() && cycle.iter().all(|e| keep.contains(e));
        if is_protected {
            continue;
        }
        let edge = *cycle.iter().min().ok_or(Refuse::BadGraph("empty cycle"))?;
        if keep.contains(&edge) {
            return Err(Refuse::ErasedDistinction);
        }
        chosen.insert(edge);
    }
    let flipped_edge = chosen.iter().copied().next().unwrap_or(0);
    for edge in chosen {
        ops += 1;
        current = current.flip_edge(edge)?;
    }
    let after = identify(&current, protected)?;
    ops += after.ops;
    if after.protected_sign != before.protected_sign || after.h1_dimension != before.h1_dimension {
        return Err(Refuse::ErasedDistinction);
    }
    if after.phi.increases_over(before.phi) {
        return Err(Refuse::IncreasesPhi);
    }
    if after.phi.floor != 0 {
        return Err(Refuse::BadGraph("generator did not clear the floor"));
    }
    Ok(Heal {
        graph: current,
        before,
        after,
        flipped_edge,
        ops,
    })
}

/// Honest cohomology report. A zero sign class with positive cycle-space
/// dimension is returned as two fields. It is not rewritten as H¹ = 0.
pub fn cohomology_report(graph: &SignedGraph, protected: &[usize]) -> Result<Identity, Refuse> {
    identify(graph, protected)
}

/// The refused compression: a vanished sign class reported as H¹ = 0.
///
/// When the sign class is zero and the cycle rank is positive, this returns
/// `VanishedClassIsNotH1Zero` and no rank-zero substitute. Otherwise it returns
/// the ordinary identity.
pub fn vanished_class_as_h1_zero(graph: &SignedGraph, protected: &[usize]) -> Result<Identity, Refuse> {
    let id = identify(graph, protected)?;
    if id.sign_class_zero() && id.h1_dimension > 0 {
        return Err(Refuse::VanishedClassIsNotH1Zero);
    }
    Ok(id)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Heal {
    pub graph: SignedGraph,
    pub before: Identity,
    pub after: Identity,
    pub flipped_edge: usize,
    pub ops: u64,
}

/// Flip one edge that lowers the unprotected floor and leaves the protected
/// sign and the cycle-space dimension unchanged.
pub fn heal_once(graph: &SignedGraph, protected: &[usize]) -> Result<Heal, Refuse> {
    let before = identify(graph, protected)?;
    let keep = protected_edges(graph, protected)?;
    let mut ops = before.ops;
    let mut lowering_hits_protected = false;
    let mut saw_unprotected_increase = false;
    let mut saw_sign_change = false;
    for edge in 0..graph.edge_count() {
        let trial = graph.flip_edge(edge)?;
        let after = identify(&trial, protected)?;
        ops += after.ops;
        let lowers = after.phi.floor < before.phi.floor;
        let sign_changed = after.protected_sign != before.protected_sign
            || after.h1_dimension != before.h1_dimension;
        if sign_changed {
            saw_sign_change = true;
        }
        if keep.contains(&edge) || sign_changed {
            if lowers {
                lowering_hits_protected = true;
            }
            continue;
        }
        if after.phi.increases_over(before.phi) {
            saw_unprotected_increase = true;
            continue;
        }
        if lowers {
            return Ok(Heal {
                graph: trial,
                before,
                after,
                flipped_edge: edge,
                ops,
            });
        }
    }
    if lowering_hits_protected || (saw_sign_change && !saw_unprotected_increase) {
        Err(Refuse::ErasedDistinction)
    } else if saw_unprotected_increase {
        Err(Refuse::IncreasesPhi)
    } else {
        Err(Refuse::BadGraph("no move lowers the floor"))
    }
}

/// A move that raises Φ is not admitted onto the grid.
pub fn admit_lambda(
    graph: &SignedGraph,
    protected: &[usize],
    edge: usize,
) -> Result<SignedGraph, Refuse> {
    let before = identify(graph, protected)?;
    let trial = graph.flip_edge(edge)?;
    let after = identify(&trial, protected)?;
    if after.protected_sign != before.protected_sign {
        return Err(Refuse::ErasedDistinction);
    }
    if after.phi.increases_over(before.phi) {
        return Err(Refuse::IncreasesPhi);
    }
    Ok(trial)
}

pub fn gauge_vertex(graph: &SignedGraph, vertex: usize) -> Result<SignedGraph, Refuse> {
    if vertex >= graph.vertex_count() {
        return Err(Refuse::BadGraph("vertex out of range"));
    }
    let mut edges = graph.edges.clone();
    for edge in &mut edges {
        if edge.0 == vertex || edge.1 == vertex {
            edge.2 ^= 1;
        }
    }
    Ok(SignedGraph {
        n: graph.n,
        edges,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Separation {
    /// Hamming weight of the syndrome difference. Zero on one level.
    pub class_delta: u32,
    /// Hamming weight of the sign vectors. Positive between distinct lambdas.
    pub epsilon: u32,
}

impl Separation {
    /// Same-level separation is written `0+ε`. A nonzero class delta is not that label.
    pub fn label(&self) -> Result<String, Refuse> {
        if self.class_delta != 0 {
            return Err(Refuse::BadGraph("level separation is not 0+epsilon"));
        }
        if self.epsilon == 0 {
            return Err(Refuse::BadGraph("lambdas on a level are not separated"));
        }
        Ok(format!("0+{}", self.epsilon))
    }
}

pub fn separate(left: &SignedGraph, right: &SignedGraph, protected: &[usize]) -> Result<Separation, Refuse> {
    if left.edge_count() != right.edge_count() || left.vertex_count() != right.vertex_count() {
        return Err(Refuse::BadGraph("graphs differ in size"));
    }
    let a = identify(left, protected)?;
    let b = identify(right, protected)?;
    if a.syndrome.len() != b.syndrome.len() {
        return Err(Refuse::BadGraph("syndrome length"));
    }
    let class_delta = a
        .syndrome
        .iter()
        .zip(b.syndrome.iter())
        .filter(|(x, y)| x != y)
        .count() as u32;
    let epsilon = left
        .signs()
        .iter()
        .zip(right.signs().iter())
        .filter(|(x, y)| x != y)
        .count() as u32;
    Ok(Separation {
        class_delta,
        epsilon,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub graph: SignedGraph,
    pub identity: Identity,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Level {
    pub cells: Vec<Cell>,
    pub separation: Separation,
    pub phi: Phi,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lift {
    pub floor_before: u32,
    pub floor_after: u32,
    pub obstruction_before: String,
    pub obstruction_after: String,
    pub distinction_before: u8,
    pub distinction_after: u8,
    pub h1_before: usize,
    pub h1_after: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SquareGrid {
    pub levels: Vec<Level>,
    pub lift: Lift,
}

fn sibling_gauge(graph: &SignedGraph, protected: &[usize]) -> Result<SignedGraph, Refuse> {
    let original = identify(graph, protected)?;
    for v in 0..graph.vertex_count() {
        let gauged = gauge_vertex(graph, v)?;
        if gauged.signs() == graph.signs() {
            continue;
        }
        let after = identify(&gauged, protected)?;
        if after.syndrome == original.syndrome
            && after.protected_sign == original.protected_sign
            && after.h1_dimension == original.h1_dimension
            && !after.phi.increases_over(original.phi)
        {
            return Ok(gauged);
        }
    }
    Err(Refuse::BadGraph("no gauge separates this level"))
}

/// Two levels, two lambdas on each. The lift is the only vertical step.
/// The four stored cells do not raise Φ relative to the first cell on their
/// level. This function does not try every edge of every cell.
pub fn square_grid(graph: &SignedGraph, protected: &[usize]) -> Result<SquareGrid, Refuse> {
    let top_id = identify(graph, protected)?;
    let top_sibling = sibling_gauge(graph, protected)?;
    let top_sep = separate(graph, &top_sibling, protected)?;
    if top_sep.class_delta != 0 || top_sep.epsilon == 0 {
        return Err(Refuse::BadGraph("top level is not separated by 0+epsilon"));
    }
    let healed = heal_once(graph, protected)?;
    if healed.after.phi.increases_over(healed.before.phi) {
        return Err(Refuse::IncreasesPhi);
    }
    if healed.after.protected_sign != healed.before.protected_sign {
        return Err(Refuse::ErasedDistinction);
    }
    if healed.after.h1_dimension != healed.before.h1_dimension {
        return Err(Refuse::ErasedDistinction);
    }
    if healed.after.obstruction_id() == healed.before.obstruction_id() {
        return Err(Refuse::BadGraph("lift did not change the obstruction"));
    }
    let bot = &healed.graph;
    let bot_id = identify(bot, protected)?;
    let bot_sibling = sibling_gauge(bot, protected)?;
    let bot_sep = separate(bot, &bot_sibling, protected)?;
    if bot_sep.class_delta != 0 || bot_sep.epsilon == 0 {
        return Err(Refuse::BadGraph("bottom level is not separated by 0+epsilon"));
    }
    if bot_id.phi.floor > top_id.phi.floor {
        return Err(Refuse::IncreasesPhi);
    }
    let levels = vec![
        Level {
            cells: vec![
                Cell {
                    graph: graph.clone(),
                    identity: top_id,
                },
                Cell {
                    graph: top_sibling.clone(),
                    identity: identify(&top_sibling, protected)?,
                },
            ],
            separation: top_sep,
            phi: healed.before.phi,
        },
        Level {
            cells: vec![
                Cell {
                    graph: bot.clone(),
                    identity: bot_id.clone(),
                },
                Cell {
                    graph: bot_sibling.clone(),
                    identity: identify(&bot_sibling, protected)?,
                },
            ],
            separation: bot_sep,
            phi: bot_id.phi,
        },
    ];
    for level in &levels {
        let floor = level.cells[0].identity.phi.floor;
        for cell in &level.cells {
            if cell.identity.phi.increases_over(level.cells[0].identity.phi) {
                return Err(Refuse::IncreasesPhi);
            }
            if cell.identity.phi.floor != floor {
                return Err(Refuse::IncreasesPhi);
            }
        }
    }
    Ok(SquareGrid {
        levels,
        lift: Lift {
            floor_before: healed.before.phi.floor,
            floor_after: healed.after.phi.floor,
            obstruction_before: healed.before.obstruction_id(),
            obstruction_after: healed.after.obstruction_id(),
            distinction_before: healed.before.protected_sign,
            distinction_after: healed.after.protected_sign,
            h1_before: healed.before.h1_dimension,
            h1_after: healed.after.h1_dimension,
        },
    })
}

fn bit_on(mask: &[u64], vertex: usize) -> bool {
    mask[vertex / 64] & (1u64 << (vertex % 64)) != 0
}

fn bit_set(mask: &[u64], vertex: usize) -> Vec<u64> {
    let mut next = mask.to_vec();
    next[vertex / 64] |= 1u64 << (vertex % 64);
    next
}

/// Every simple cycle parity. Cost is the number of edge steps in the search.
/// The visited set is a word vector, so a vertex index past 63 does not panic.
pub fn simple_cycle_signs(graph: &SignedGraph) -> (Vec<u8>, u64) {
    let adj = adjacency(graph);
    let words = graph.n.div_ceil(64);
    let mut found = Vec::new();
    let mut ops = 0u64;
    for start in 0..graph.n {
        let mut stack = vec![(start, 0usize, 0u8, bit_set(&vec![0u64; words], start), Vec::<usize>::new())];
        while let Some((u, via, sign, mask, path)) = stack.pop() {
            for &(v, e) in &adj[u] {
                ops += 1;
                if !path.is_empty() && e == via {
                    continue;
                }
                let next_sign = sign ^ graph.edges[e].2;
                if v == start && path.len() >= 2 {
                    let closes = path.iter().all(|x| *x > start) && path[0] < *path.last().unwrap();
                    if closes {
                        found.push(next_sign);
                    }
                    continue;
                }
                if bit_on(&mask, v) {
                    continue;
                }
                let mut next_path = path.clone();
                next_path.push(v);
                stack.push((v, e, next_sign, bit_set(&mask, v), next_path));
            }
        }
    }
    (found, ops)
}

/// Search cost of the fundamental basis, not the sum of cycle lengths.
pub fn basis_cycle_cost(graph: &SignedGraph) -> (bool, usize, u64) {
    let basis = fundamental_basis(graph);
    let odd = basis.syndrome.iter().any(|&b| b == 1);
    (odd, basis.cycles.len(), basis.ops)
}

pub fn naive_cycle_cost(graph: &SignedGraph) -> (bool, u64) {
    let (signs, search_ops) = simple_cycle_signs(graph);
    let odd = signs.iter().any(|&b| b == 1);
    (odd, search_ops)
}

pub fn h1_dimension(graph: &SignedGraph) -> usize {
    fundamental_basis(graph).cycles.len()
}

/// Cycle rank from the component count. This does not build a cycle basis.
pub fn euler_cycle_rank(graph: &SignedGraph) -> usize {
    let mut parent: Vec<usize> = (0..graph.vertex_count()).collect();
    fn find(parent: &mut [usize], x: usize) -> usize {
        let mut x = x;
        while parent[x] != x {
            parent[x] = parent[parent[x]];
            x = parent[x];
        }
        x
    }
    let mut components = graph.vertex_count();
    for u in 0..graph.vertex_count() {
        for v in (u + 1)..graph.vertex_count() {
            if graph.edge_index(u, v).is_ok() {
                let a = find(&mut parent, u);
                let b = find(&mut parent, v);
                if a != b {
                    parent[b] = a;
                    components -= 1;
                }
            }
        }
    }
    graph.edge_count() + components - graph.vertex_count()
}
