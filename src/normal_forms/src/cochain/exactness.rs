//! Finite exactness checker for integer 1-cochains on a directed multigraph (`NF-12`).
//!
//! Consolidates `code/rust/checks/checks_g03/bqnf_exactness.rs` with a typed
//! `ExactnessError` enum instead of `String` errors.
//!
//! AuthorityEffect: None.

use std::collections::VecDeque;
use std::error::Error;
use std::fmt;

/// Typed refusal errors for multigraph exactness checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExactnessError {
    EndpointOutOfRange,
    Overflow,
    PotentialLengthMismatch,
    PotentialMismatch { arrow: usize },
    UnknownArrow,
    DisconnectedCycle,
    EmptyOrOpenCycle,
    ZeroCirculationConflict,
    MissingParentStep,
    DifferentRoots,
}

impl fmt::Display for ExactnessError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EndpointOutOfRange => write!(f, "arrow endpoint is outside the vertex set"),
            Self::Overflow => write!(f, "checked i64 overflow"),
            Self::PotentialLengthMismatch => {
                write!(f, "potential length does not match the vertex set")
            }
            Self::PotentialMismatch { arrow } => {
                write!(f, "potential difference does not match arrow {arrow}")
            }
            Self::UnknownArrow => write!(f, "unknown cycle arrow"),
            Self::DisconnectedCycle => write!(f, "cycle arrows must chain head to tail"),
            Self::EmptyOrOpenCycle => write!(f, "a cycle must be nonempty and closed"),
            Self::ZeroCirculationConflict => {
                write!(f, "potential conflict closed with circulation zero")
            }
            Self::MissingParentStep => write!(f, "missing parent step"),
            Self::DifferentRoots => write!(f, "conflict vertices do not share a root"),
        }
    }
}

impl Error for ExactnessError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub arrow: usize,
    pub reversed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightedArrow {
    pub src: usize,
    pub tgt: usize,
    pub weight: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub vertex_count: usize,
    pub arrows: Vec<WeightedArrow>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    Potential(Vec<i64>),
    Cycle { steps: Vec<Step>, circulation: i64 },
}

pub fn graph(n: usize, arrows: &[(usize, usize, i64)]) -> Graph {
    Graph {
        vertex_count: n,
        arrows: arrows
            .iter()
            .map(|&(src, tgt, weight)| WeightedArrow { src, tgt, weight })
            .collect(),
    }
}

/// Returns either a verified vertex potential or a closed walk with nonzero circulation.
pub fn check(g: &Graph) -> Result<Witness, ExactnessError> {
    let n = g.vertex_count;
    let mut potential = vec![0_i64; n];
    let mut seen = vec![false; n];
    let mut adj: Vec<Vec<(usize, i64, Step)>> = vec![Vec::new(); n];

    for (index, arrow) in g.arrows.iter().enumerate() {
        if arrow.src >= n || arrow.tgt >= n {
            return Err(ExactnessError::EndpointOutOfRange);
        }
        let backward = arrow.weight.checked_neg().ok_or(ExactnessError::Overflow)?;
        adj[arrow.src].push((
            arrow.tgt,
            arrow.weight,
            Step {
                arrow: index,
                reversed: false,
            },
        ));
        adj[arrow.tgt].push((
            arrow.src,
            backward,
            Step {
                arrow: index,
                reversed: true,
            },
        ));
    }

    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        potential[root] = 0;
        let mut parent: Vec<Option<(usize, Step)>> = vec![None; n];
        let mut queue = VecDeque::new();
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            for &(v, weight, step) in &adj[u] {
                let expected = potential[u]
                    .checked_add(weight)
                    .ok_or(ExactnessError::Overflow)?;
                if !seen[v] {
                    seen[v] = true;
                    potential[v] = expected;
                    parent[v] = Some((u, step));
                    queue.push_back(v);
                } else if potential[v] != expected {
                    let mut steps = close_cycle(u, v, &parent)?;
                    steps.push(Step {
                        arrow: step.arrow,
                        reversed: !step.reversed,
                    });
                    let circulation = circulation_of(g, &steps)?;
                    if circulation == 0 {
                        return Err(ExactnessError::ZeroCirculationConflict);
                    }
                    return Ok(Witness::Cycle { steps, circulation });
                }
            }
        }
    }

    verify_potential(g, &potential)?;
    Ok(Witness::Potential(potential))
}

pub fn verify_potential(g: &Graph, potential: &[i64]) -> Result<(), ExactnessError> {
    if potential.len() != g.vertex_count {
        return Err(ExactnessError::PotentialLengthMismatch);
    }
    for (idx, arrow) in g.arrows.iter().enumerate() {
        let src = *potential
            .get(arrow.src)
            .ok_or(ExactnessError::EndpointOutOfRange)?;
        let tgt = *potential
            .get(arrow.tgt)
            .ok_or(ExactnessError::EndpointOutOfRange)?;
        let diff = tgt.checked_sub(src).ok_or(ExactnessError::Overflow)?;
        if diff != arrow.weight {
            return Err(ExactnessError::PotentialMismatch { arrow: idx });
        }
    }
    Ok(())
}

pub fn circulation_of(g: &Graph, steps: &[Step]) -> Result<i64, ExactnessError> {
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    let mut sum = 0_i64;
    for step in steps {
        let arrow = g.arrows.get(step.arrow).ok_or(ExactnessError::UnknownArrow)?;
        if arrow.src >= g.vertex_count || arrow.tgt >= g.vertex_count {
            return Err(ExactnessError::EndpointOutOfRange);
        }
        let (src, tgt, weight) = if step.reversed {
            let weight = arrow.weight.checked_neg().ok_or(ExactnessError::Overflow)?;
            (arrow.tgt, arrow.src, weight)
        } else {
            (arrow.src, arrow.tgt, arrow.weight)
        };
        if first.is_none() {
            first = Some(src);
        }
        if let Some(previous) = last {
            if previous != src {
                return Err(ExactnessError::DisconnectedCycle);
            }
        }
        last = Some(tgt);
        sum = sum.checked_add(weight).ok_or(ExactnessError::Overflow)?;
    }
    if first.is_none() || first != last {
        return Err(ExactnessError::EmptyOrOpenCycle);
    }
    Ok(sum)
}

fn path_to_root(start: usize, parent: &[Option<(usize, Step)>]) -> Vec<usize> {
    let mut path = vec![start];
    let mut current = start;
    while let Some((next, _)) = parent[current] {
        path.push(next);
        current = next;
    }
    path
}

fn close_cycle(
    u: usize,
    v: usize,
    parent: &[Option<(usize, Step)>],
) -> Result<Vec<Step>, ExactnessError> {
    let path_u = path_to_root(u, parent);
    let path_v = path_to_root(v, parent);
    let mut i = path_u.len();
    let mut j = path_v.len();
    while i > 0 && j > 0 && path_u[i - 1] == path_v[j - 1] {
        i -= 1;
        j -= 1;
    }
    if i == path_u.len() || j == path_v.len() {
        return Err(ExactnessError::DifferentRoots);
    }
    let mut steps = Vec::new();
    for vertex in &path_u[..i] {
        let step = parent[*vertex]
            .ok_or(ExactnessError::MissingParentStep)?
            .1;
        steps.push(Step {
            arrow: step.arrow,
            reversed: !step.reversed,
        });
    }
    let mut down = Vec::new();
    for vertex in &path_v[..j] {
        down.push(
            parent[*vertex]
                .ok_or(ExactnessError::MissingParentStep)?
                .1,
        );
    }
    down.reverse();
    steps.extend(down);
    Ok(steps)
}

