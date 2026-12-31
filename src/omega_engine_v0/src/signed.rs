//! Signed graphs over GF(2), the sign syndrome, and the square lift grid.
//!
//! A vertex gauge flips the two ends of each incident edge and leaves every
//! cycle sum unchanged. A repair adds an edge vector x. Φ is the unprotected
//! obstruction magnitude, epsilon is a remaining distinction between inputs,
//! and operation counts are cost. None of the three is H¹(G; ℤ₂).

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refuse {
    BadGraph(&'static str),
    ErasedDistinction,
    IncreasesPhi,
    /// The sign class is the zero class and the cycle space is still nonzero.
    /// That pair is not the statement H¹ = 0.
    VanishedClassIsNotH1Zero,
    /// `(B; P) x = (b_target + B s; 0)` has no solution over GF(2).
    Infeasible,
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

    /// Edges as `(smaller vertex, larger vertex, sign)`, in sorted order.
    pub fn edges(&self) -> &[(usize, usize, u8)] {
        &self.edges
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

/// Declared obstruction magnitude. Not a cohomology group and not epsilon.
///
/// `floor` is the weight of the syndrome after protected-cycle coordinates are
/// eliminated. `residual` is 1 on every successful report, because the protected
/// cycle is still in the report. It is not a Hamming weight. Dropping the
/// protected cycle is `Refuse::ErasedDistinction`, not a zero stored here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Phi {
    /// Unprotected obstruction magnitude after eliminating protected coordinates.
    pub floor: u32,
    /// 1 when `identify` still returns the protected sign. Not a norm.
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

fn edge_rows(cycles: &[Vec<usize>], edges: usize) -> Vec<Vec<u8>> {
    cycles
        .iter()
        .map(|cycle| {
            let mut row = vec![0u8; edges];
            for &edge in cycle {
                if edge < edges {
                    row[edge] ^= 1;
                }
            }
            row
        })
        .collect()
}

pub(crate) fn fundamental_cycle_rows(graph: &SignedGraph) -> Vec<Vec<u8>> {
    let basis = fundamental_basis(graph);
    edge_rows(&basis.cycles, graph.edge_count())
}

/// One particular solution of `matrix x = target` over GF(2). Free variables are 0.
/// An empty matrix solves only the empty target and returns no variables.
pub(crate) fn gf2_solve(matrix: &[Vec<u8>], target: &[u8], ops: &mut u64) -> Option<Vec<u8>> {
    if matrix.len() != target.len() {
        return None;
    }
    let n = matrix.first().map(|row| row.len()).unwrap_or(0);
    if matrix.iter().any(|row| row.len() != n) {
        return None;
    }
    if matrix.is_empty() {
        return Some(Vec::new());
    }
    let mut rows: Vec<Vec<u8>> = matrix
        .iter()
        .zip(target.iter())
        .map(|(row, &bit)| {
            let mut augmented = row.clone();
            augmented.push(bit & 1);
            augmented
        })
        .collect();
    let mut pivot_of_row = vec![None; rows.len()];
    let mut next = 0usize;
    for col in 0..n {
        *ops += 1;
        if next >= rows.len() {
            break;
        }
        let mut chosen = None;
        for i in next..rows.len() {
            *ops += 1;
            if rows[i][col] == 1 {
                chosen = Some(i);
                break;
            }
        }
        let Some(chosen) = chosen else {
            continue;
        };
        rows.swap(next, chosen);
        for i in 0..rows.len() {
            if i != next && rows[i][col] == 1 {
                *ops += 1;
                for j in col..=n {
                    rows[i][j] ^= rows[next][j];
                }
            }
        }
        pivot_of_row[next] = Some(col);
        next += 1;
    }
    for row in &rows {
        *ops += 1;
        if row[..n].iter().all(|&bit| bit == 0) && row[n] == 1 {
            return None;
        }
    }
    let mut solution = vec![0u8; n];
    for (row_index, pivot) in pivot_of_row.iter().enumerate() {
        if let Some(col) = pivot {
            solution[*col] = rows[row_index][n];
        }
    }
    Some(solution)
}

fn dot(left: &[u8], right: &[u8]) -> u8 {
    left.iter()
        .zip(right.iter())
        .fold(0u8, |acc, (a, b)| acc ^ (a & b))
}

fn supports_in_span(rows: &[Vec<u8>], span: &[Vec<u8>], ops: &mut u64) -> bool {
    if rows.is_empty() {
        return true;
    }
    let width = rows[0].len();
    if rows.iter().any(|row| row.len() != width) {
        return false;
    }
    if span.is_empty() {
        return rows.iter().all(|row| row.iter().all(|&bit| bit == 0));
    }
    if span.iter().any(|row| row.len() != width) {
        return false;
    }
    let columns = span.len();
    let matrix: Vec<Vec<u8>> = (0..width)
        .map(|entry| (0..columns).map(|col| span[col][entry]).collect())
        .collect();
    rows.iter()
        .all(|row| gf2_solve(&matrix, row, ops).is_some())
}

pub(crate) fn same_cycle_span(left: &[Vec<u8>], right: &[Vec<u8>]) -> bool {
    let mut ops = 0u64;
    supports_in_span(left, right, &mut ops) && supports_in_span(right, left, &mut ops)
}

/// Coordinates of each protected support in the fundamental cycle basis.
/// A support outside that span is not a cycle.
fn protected_coordinates(
    cycle_rows: &[Vec<u8>],
    supports: &[Vec<usize>],
    edge_count: usize,
    ops: &mut u64,
) -> Result<Vec<Vec<u8>>, Refuse> {
    let rank = cycle_rows.len();
    let mut matrix = vec![vec![0u8; rank]; edge_count];
    for (cycle, row) in cycle_rows.iter().enumerate() {
        for (edge, &bit) in row.iter().enumerate() {
            matrix[edge][cycle] = bit;
        }
    }
    let mut coords = Vec::new();
    for support in supports {
        let mut indicator = vec![0u8; edge_count];
        for &edge in support {
            if edge >= edge_count {
                return Err(Refuse::BadGraph("edge out of range"));
            }
            indicator[edge] ^= 1;
        }
        match gf2_solve(&matrix, &indicator, ops) {
            Some(coordinate) => coords.push(coordinate),
            None => return Err(Refuse::BadGraph("protected cycle is not in the cycle space")),
        }
    }
    Ok(coords)
}

fn quotient_weight(syndrome: &[u8], coords: &[Vec<u8>], ops: &mut u64) -> u32 {
    let mut rows = coords.to_vec();
    let mut reduced = syndrome.to_vec();
    let rank = syndrome.len();
    let mut pivot_row = 0usize;
    for col in 0..rank {
        *ops += 1;
        if pivot_row >= rows.len() {
            break;
        }
        let mut chosen = None;
        for i in pivot_row..rows.len() {
            if rows[i].get(col).copied().unwrap_or(0) == 1 {
                chosen = Some(i);
                break;
            }
        }
        let Some(chosen) = chosen else {
            continue;
        };
        rows.swap(pivot_row, chosen);
        if reduced[col] == 1 {
            *ops += 1;
            for j in 0..rank {
                reduced[j] ^= rows[pivot_row][j];
            }
        }
        for i in 0..rows.len() {
            if i != pivot_row && rows[i][col] == 1 {
                *ops += 1;
                for j in 0..rank {
                    rows[i][j] ^= rows[pivot_row][j];
                }
            }
        }
        pivot_row += 1;
    }
    reduced.iter().filter(|&&bit| bit == 1).count() as u32
}

fn target_in_span(coords: &[Vec<u8>], syndrome: &[u8], ops: &mut u64) -> Result<Vec<u8>, Refuse> {
    let rank = syndrome.len();
    if coords.is_empty() {
        return Ok(vec![0u8; rank]);
    }
    let k = coords.len();
    let mut parity = vec![0u8; k];
    let mut gram = vec![vec![0u8; k]; k];
    for i in 0..k {
        parity[i] = dot(&coords[i], syndrome);
        for j in 0..k {
            gram[i][j] = dot(&coords[i], &coords[j]);
        }
    }
    let Some(coefficients) = gf2_solve(&gram, &parity, ops) else {
        return Err(Refuse::Infeasible);
    };
    let mut target = vec![0u8; rank];
    for (index, &bit) in coefficients.iter().enumerate() {
        if bit == 1 {
            for coord in 0..rank {
                target[coord] ^= coords[index][coord];
            }
        }
    }
    for (index, &bit) in parity.iter().enumerate() {
        if dot(&coords[index], &target) != bit {
            return Err(Refuse::Infeasible);
        }
    }
    Ok(target)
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
    let support: Vec<usize> = protected_edges(graph, protected)?.into_iter().collect();
    let rows = edge_rows(&basis.cycles, graph.edge_count());
    let mut ops = basis.ops;
    let coords = protected_coordinates(&rows, &[support], graph.edge_count(), &mut ops)?;
    let floor = quotient_weight(&basis.syndrome, &coords, &mut ops);
    Ok(Identity {
        h1_dimension: basis.cycles.len(),
        syndrome: basis.syndrome.clone(),
        protected_sign,
        phi: Phi { floor, residual: 1 },
        euler,
        ops,
    })
}

pub fn identify(graph: &SignedGraph, protected: &[usize]) -> Result<Identity, Refuse> {
    identity_from_basis(graph, protected, &fundamental_basis(graph))
}

fn with_signs(graph: &SignedGraph, signs: &[u8]) -> Result<SignedGraph, Refuse> {
    if signs.len() != graph.edge_count() {
        return Err(Refuse::BadGraph("sign vector length"));
    }
    let edges: Vec<(usize, usize, u8)> = graph
        .edges
        .iter()
        .zip(signs.iter())
        .map(|(&(u, v, _), &sign)| (u, v, sign))
        .collect();
    SignedGraph::try_new(graph.n, &edges)
}

/// Certificate that `x` meets the stacked system. The evaluation and the
/// protected image are recomputed from the graph; they are not the solver row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairCertificate {
    pub solution: Vec<u8>,
    pub target: Vec<u8>,
    pub evaluated: Vec<u8>,
    pub protected_image: Vec<u8>,
    pub target_met: bool,
    pub protected_clear: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackedRepair {
    pub graph: SignedGraph,
    pub before: Identity,
    pub after: Identity,
    pub certificate: RepairCertificate,
    pub ops: u64,
}

fn support_image(support: &[usize], solution: &[u8]) -> u8 {
    support.iter().fold(0u8, |acc, &edge| {
        acc ^ solution.get(edge).copied().unwrap_or(0)
    })
}

/// Recompute `B(s+x)` from a fresh fundamental basis and `Px` from the supports.
pub fn audit_stacked_certificate(
    graph: &SignedGraph,
    protected: &[usize],
    certificate: &RepairCertificate,
) -> Result<bool, Refuse> {
    let repaired = with_signs(graph, &{
        let mut signs = graph.signs();
        if certificate.solution.len() != signs.len() {
            return Err(Refuse::BadGraph("solution length"));
        }
        for (sign, &bit) in signs.iter_mut().zip(&certificate.solution) {
            *sign ^= bit;
        }
        signs
    })?;
    let evaluated = fundamental_basis(&repaired).syndrome;
    let support: Vec<usize> = protected_edges(graph, protected)?.into_iter().collect();
    let protected_image = vec![support_image(&support, &certificate.solution)];
    let target_met = evaluated == certificate.target;
    let protected_clear = protected_image.iter().all(|&bit| bit == 0);
    let reported = cycle_sign(&repaired, protected)?
        == cycle_sign(graph, protected)? ^ protected_image[0];
    Ok(target_met
        && protected_clear
        && reported
        && certificate.evaluated == evaluated
        && certificate.protected_image == protected_image
        && certificate.target_met
        && certificate.protected_clear)
}

fn solve_stacked(
    cycle_rows: &[Vec<u8>],
    syndrome: &[u8],
    target: &[u8],
    supports: &[Vec<usize>],
    frozen_edges: &[usize],
    edge_count: usize,
    ops: &mut u64,
) -> Result<Vec<u8>, Refuse> {
    let mut matrix = cycle_rows.to_vec();
    let mut rhs: Vec<u8> = syndrome
        .iter()
        .zip(target.iter())
        .map(|(current, goal)| current ^ goal)
        .collect();
    for support in supports {
        let mut row = vec![0u8; edge_count];
        for &edge in support {
            row[edge] ^= 1;
        }
        matrix.push(row);
        rhs.push(0);
    }
    for &edge in frozen_edges {
        if edge >= edge_count {
            return Err(Refuse::BadGraph("edge out of range"));
        }
        let mut row = vec![0u8; edge_count];
        row[edge] = 1;
        matrix.push(row);
        rhs.push(0);
    }
    gf2_solve(&matrix, &rhs, ops).ok_or(Refuse::Infeasible)
}

/// Solve `(B; P) x = (b_target + B s; 0)`. `b_target` lies in the span of the
/// protected-cycle coordinates and preserves their parities. One feasible `x`
/// is returned. Frozen edges are extra rows forcing those coordinates of `x` to 0.
pub fn stacked_cycle_repair_edges(
    graph: &SignedGraph,
    protected: &[usize],
    frozen_edges: &[usize],
) -> Result<StackedRepair, Refuse> {
    let basis = fundamental_basis(graph);
    let before = identity_from_basis(graph, protected, &basis)?;
    let mut ops = before.ops;
    let rows = edge_rows(&basis.cycles, graph.edge_count());
    let support: Vec<usize> = protected_edges(graph, protected)?.into_iter().collect();
    let coords = protected_coordinates(&rows, &[support.clone()], graph.edge_count(), &mut ops)?;
    let target = target_in_span(&coords, &basis.syndrome, &mut ops)?;
    let solution = solve_stacked(
        &rows,
        &basis.syndrome,
        &target,
        &[support.clone()],
        frozen_edges,
        graph.edge_count(),
        &mut ops,
    )?;
    let mut signs = graph.signs();
    for (sign, &bit) in signs.iter_mut().zip(&solution) {
        *sign ^= bit;
    }
    let repaired = with_signs(graph, &signs)?;
    let rebuilt = fundamental_basis(&repaired);
    ops += rebuilt.ops;
    let evaluated = rebuilt.syndrome;
    let protected_image = vec![support_image(&support, &solution)];
    let fresh_protected = cycle_sign(&repaired, protected)?;
    let target_met = evaluated == target;
    let protected_clear = protected_image.iter().all(|&bit| bit == 0)
        && fresh_protected == before.protected_sign;
    if !target_met || !protected_clear {
        return Err(Refuse::BadGraph("independent check disagreed"));
    }
    let certificate = RepairCertificate {
        solution,
        target,
        evaluated,
        protected_image,
        target_met,
        protected_clear,
    };
    if !audit_stacked_certificate(graph, protected, &certificate)? {
        return Err(Refuse::BadGraph("independent check disagreed"));
    }
    let after = identify(&repaired, protected)?;
    ops += after.ops;
    if after.protected_sign != before.protected_sign || after.h1_dimension != before.h1_dimension {
        return Err(Refuse::ErasedDistinction);
    }
    if after.phi.floor != 0 {
        return Err(Refuse::BadGraph("repair did not clear the floor"));
    }
    Ok(StackedRepair {
        graph: repaired,
        before,
        after,
        certificate,
        ops,
    })
}

pub fn stacked_cycle_repair(
    graph: &SignedGraph,
    protected: &[usize],
) -> Result<StackedRepair, Refuse> {
    stacked_cycle_repair_edges(graph, protected, &[])
}

/// Old regression: flip the least edge of each odd fundamental cycle whose
/// edge set is not literally the protected set. This is not the stacked repair.
/// The confirming floor is the quotient weight, so a swap that keeps an odd
/// class does not report a clear.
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
    /// Syndrome disagreement. Zero when the two signings lie on one level.
    pub class_delta: u32,
    /// A remaining distinction between the two inputs. On a vertex gauge this
    /// is the number of edges whose signs differ. That count is one example of
    /// epsilon, not a norm that defines it.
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

fn same_incidence(left: &SignedGraph, right: &SignedGraph) -> bool {
    left.n == right.n
        && left.edges.len() == right.edges.len()
        && left
            .edges
            .iter()
            .zip(right.edges.iter())
            .all(|(a, b)| a.0 == b.0 && a.1 == b.1)
}

pub fn separate(left: &SignedGraph, right: &SignedGraph, protected: &[usize]) -> Result<Separation, Refuse> {
    if !same_incidence(left, right) {
        return Err(Refuse::BadGraph("incidence differs"));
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

/// `vertex_image[v]` is the vertex of `right` corresponding to vertex `v` of `left`.
/// Signs are pulled back onto `left`'s ordered endpoints before the comparison.
pub fn separate_transported(
    left: &SignedGraph,
    right: &SignedGraph,
    protected: &[usize],
    vertex_image: &[usize],
) -> Result<Separation, Refuse> {
    if vertex_image.len() != left.vertex_count() || right.vertex_count() != left.vertex_count() {
        return Err(Refuse::BadGraph("transport does not cover the vertices"));
    }
    let mut seen = vec![false; vertex_image.len()];
    for &image in vertex_image {
        if image >= right.vertex_count() || seen[image] {
            return Err(Refuse::BadGraph("transport is not a vertex bijection"));
        }
        seen[image] = true;
    }
    let mut signs = Vec::with_capacity(left.edge_count());
    for &(u, v, _) in &left.edges {
        let edge = right.edge_index(vertex_image[u], vertex_image[v])?;
        signs.push(right.edges[edge].2);
    }
    let pulled = with_signs(left, &signs)?;
    separate(left, &pulled, protected)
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

/// Parities and edge supports of simple cycles. Cost is the number of edge steps.
/// The visited set is a word vector, so a vertex index past 63 does not panic.
fn simple_cycle_search(graph: &SignedGraph) -> (Vec<u8>, Vec<Vec<usize>>, u64) {
    let adj = adjacency(graph);
    let words = graph.n.div_ceil(64);
    let mut found = Vec::new();
    let mut cycles = Vec::new();
    let mut ops = 0u64;
    for start in 0..graph.n {
        let mut stack = vec![(
            start,
            0usize,
            0u8,
            bit_set(&vec![0u64; words], start),
            Vec::<usize>::new(),
            Vec::<usize>::new(),
        )];
        while let Some((u, via, sign, mask, path, path_edges)) = stack.pop() {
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
                        let mut cycle = path_edges.clone();
                        cycle.push(e);
                        cycles.push(cycle);
                    }
                    continue;
                }
                if bit_on(&mask, v) {
                    continue;
                }
                let mut next_path = path.clone();
                next_path.push(v);
                let mut next_edges = path_edges.clone();
                next_edges.push(e);
                stack.push((v, e, next_sign, bit_set(&mask, v), next_path, next_edges));
            }
        }
    }
    (found, cycles, ops)
}

/// Every simple cycle parity. Cost is the number of edge steps in the search.
/// The visited set is a word vector, so a vertex index past 63 does not panic.
pub fn simple_cycle_signs(graph: &SignedGraph) -> (Vec<u8>, u64) {
    let (found, _, ops) = simple_cycle_search(graph);
    (found, ops)
}

pub(crate) fn simple_cycle_edge_rows(graph: &SignedGraph) -> Vec<Vec<u8>> {
    let (_, cycles, _) = simple_cycle_search(graph);
    edge_rows(&cycles, graph.edge_count())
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
