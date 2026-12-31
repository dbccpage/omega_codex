//! Contradictions between claims.
//!
//! Two different questions need two different tests.
//!
//! - Yes/no claims: "contradict" means opposite truth values, so two
//!   contradictions make an agreement. The claims split into two camps exactly
//!   when every cycle has an even number of contradictions.
//! - Open answers: Tbilisi, Atlanta and Batumi contradict each other pairwise
//!   and nothing is wrong. That triangle has an odd sign and is still
//!   consistent. The fault to find is a contradiction inside a chain of
//!   agreements, a cycle with exactly one contradiction.

use std::collections::VecDeque;

use super::QuipRefusal;
use crate::signed::SignedGraph;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairVerdict {
    Agree,
    Contradict,
    /// Neither. Adds no edge, so it can never create a cycle.
    Unrelated,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TwoCamps {
    /// Camp 0 or 1 for each claim. The label swap within a component is free.
    Consistent(Vec<u8>),
    /// Claims around a cycle with an odd number of contradictions.
    OddCycle(Vec<usize>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimGroups {
    /// Group number for each claim, joined through agreements only.
    pub group: Vec<usize>,
    /// Each entry is a chain of agreements whose two ends contradict.
    pub broken_chains: Vec<Vec<usize>>,
}

/// Signed graph of the verdicts: 1 for contradict, 0 for agree.
fn graph(n: usize, pairs: &[(usize, usize, PairVerdict)]) -> Result<SignedGraph, QuipRefusal> {
    let edges: Vec<(usize, usize, u8)> = pairs
        .iter()
        .filter_map(|&(a, b, v)| match v {
            PairVerdict::Agree => Some((a, b, 0)),
            PairVerdict::Contradict => Some((a, b, 1)),
            PairVerdict::Unrelated => None,
        })
        .collect();
    if pairs.iter().any(|&(a, b, _)| a == b || a >= n || b >= n) {
        return Err(QuipRefusal::BadPair("claim index out of range or paired with itself"));
    }
    SignedGraph::try_new(n, &edges).map_err(|_| QuipRefusal::BadPair("no claims or a repeated pair"))
}

fn neighbours(g: &SignedGraph) -> Vec<Vec<(usize, u8)>> {
    let mut adj = vec![Vec::new(); g.vertex_count()];
    for &(u, v, s) in g.edges() {
        adj[u].push((v, s));
        adj[v].push((u, s));
    }
    adj
}

fn path_up(parent: &[Option<usize>], mut x: usize) -> Vec<usize> {
    let mut out = vec![x];
    while let Some(p) = parent[x] {
        out.push(p);
        x = p;
    }
    out
}

/// Tree path from `u` to `v` when both hang off the same breadth-first tree.
fn tree_path(parent: &[Option<usize>], u: usize, v: usize) -> Vec<usize> {
    let mut a = path_up(parent, u);
    let mut b = path_up(parent, v);
    while a.len() > 1 && b.len() > 1 && a[a.len() - 2] == b[b.len() - 2] {
        a.pop();
        b.pop();
    }
    b.pop();
    b.reverse();
    a.extend(b);
    a
}

/// Consistency test for yes/no claims.
pub fn two_camps(n: usize, pairs: &[(usize, usize, PairVerdict)]) -> Result<TwoCamps, QuipRefusal> {
    let adj = neighbours(&graph(n, pairs)?);
    let mut camp: Vec<Option<u8>> = vec![None; n];
    let mut parent = vec![None; n];
    for root in 0..n {
        if camp[root].is_some() {
            continue;
        }
        camp[root] = Some(0);
        let mut queue = VecDeque::from([(root, 0u8)]);
        while let Some((u, cu)) = queue.pop_front() {
            for &(v, s) in &adj[u] {
                match camp[v] {
                    None => {
                        camp[v] = Some(cu ^ s);
                        parent[v] = Some(u);
                        queue.push_back((v, cu ^ s));
                    }
                    Some(cv) if cv != cu ^ s => return Ok(TwoCamps::OddCycle(tree_path(&parent, u, v))),
                    Some(_) => {}
                }
            }
        }
    }
    Ok(TwoCamps::Consistent(camp.into_iter().flatten().collect()))
}

/// Consistency test for open answers, where many exclusive answers may exist.
pub fn group_claims(n: usize, pairs: &[(usize, usize, PairVerdict)]) -> Result<ClaimGroups, QuipRefusal> {
    let g = graph(n, pairs)?;
    let adj = neighbours(&g);
    let mut group = vec![usize::MAX; n];
    let mut parent = vec![None; n];
    let mut next = 0;
    for root in 0..n {
        if group[root] != usize::MAX {
            continue;
        }
        group[root] = next;
        let mut queue = VecDeque::from([root]);
        while let Some(u) = queue.pop_front() {
            for &(v, s) in &adj[u] {
                if s == 0 && group[v] == usize::MAX {
                    group[v] = next;
                    parent[v] = Some(u);
                    queue.push_back(v);
                }
            }
        }
        next += 1;
    }
    let broken_chains = g
        .edges()
        .iter()
        .filter(|&&(u, v, s)| s == 1 && group[u] == group[v])
        .map(|&(u, v, _)| tree_path(&parent, u, v))
        .collect();
    Ok(ClaimGroups { group, broken_chains })
}
