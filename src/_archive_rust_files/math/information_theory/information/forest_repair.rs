//! Unit-weight repair on a finite directed multigraph. See the proof for OWE-9030.
use super::repair_pieces::Graph;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

fn valid_graph(g: &Graph) -> bool {
    g.edges.iter().all(|&(a, b)| a < g.n && b < g.n)
}

/// Forest paths use edge occurrence indices, including for parallel edges.
fn path(tree: &[Vec<(usize, usize)>], start: usize, end: usize) -> Option<Vec<usize>> {
    let mut parent = vec![None; tree.len()];
    parent[start] = Some((start, 0));
    let mut stack = vec![start];
    while let Some(v) = stack.pop() {
        if v == end {
            let mut route = Vec::new();
            let mut at = end;
            while at != start {
                let (prev, edge) = parent[at]?;
                route.push(edge);
                at = prev;
            }
            return Some(route);
        }
        for &(next, edge) in &tree[v] {
            if parent[next].is_none() {
                parent[next] = Some((v, edge));
                stack.push(next);
            }
        }
    }
    None
}

/// The balanced (least-squares) residual minimizes L1 for every load iff the
/// fundamental cycles of any spanning forest have disjoint edge supports.
pub fn balanced_is_universally_optimal(g: &Graph) -> Option<bool> {
    if !valid_graph(g) {
        return None;
    }
    let mut tree = vec![Vec::new(); g.n];
    let mut used = vec![false; g.edges.len()];
    for (i, &(u, v)) in g.edges.iter().enumerate() {
        match path(&tree, u, v) {
            Some(route) => {
                for edge in route {
                    if used[edge] {
                        return Some(false);
                    }
                    used[edge] = true;
                }
            }
            None => {
                tree[u].push((v, i));
                tree[v].push((u, i));
            }
        }
    }
    Some(true)
}

#[derive(Debug)]
pub struct Repair {
    pub cost: BigInt,
    pub potential: Vec<BigInt>,
    pub forest: Vec<usize>,
}

/// Enumerate spanning forests, integrating the integer load along each
/// selected edge. The returned potential is optimal even among real gauges.
/// The search is exponential in the number of edges.
pub fn minimum_on_forest(g: &Graph, load: &[BigInt]) -> Option<Repair> {
    if load.len() != g.edges.len() || !valid_graph(g) {
        return None;
    }
    fn search(
        g: &Graph,
        load: &[BigInt],
        i: usize,
        component: &[usize],
        potential: &[BigInt],
        forest: &mut Vec<usize>,
        best: &mut Option<Repair>,
    ) {
        if i == g.edges.len() {
            if !g.edges.iter().all(|&(u, v)| component[u] == component[v]) {
                return;
            }
            let cost = g
                .edges
                .iter()
                .zip(load)
                .map(|(&(u, v), w)| (w - &potential[v] + &potential[u]).abs())
                .sum::<BigInt>();
            if best.as_ref().is_none_or(|p| cost < p.cost) {
                *best = Some(Repair {
                    cost,
                    potential: potential.to_vec(),
                    forest: forest.clone(),
                });
            }
            return;
        }
        let (u, v) = g.edges[i];
        if component[u] != component[v] {
            let mut merged = component.to_vec();
            let mut shifted = potential.to_vec();
            let delta = &load[i] + &potential[u] - &potential[v];
            for j in 0..g.n {
                if component[j] == component[v] {
                    merged[j] = component[u];
                    shifted[j] += &delta;
                }
            }
            forest.push(i);
            search(g, load, i + 1, &merged, &shifted, forest, best);
            forest.pop();
        }
        search(g, load, i + 1, component, potential, forest, best);
    }
    let mut best = None;
    search(
        g,
        load,
        0,
        &(0..g.n).collect::<Vec<_>>(),
        &vec![BigInt::zero(); g.n],
        &mut Vec::new(),
        &mut best,
    );
    best
}
