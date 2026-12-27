//! Bounded native-rational graph equations using canonical exact holonomy.

use engine_holonomy::gauge_fixing::{tree_gauge_indexed, EdgeConnection, PureGaugeVerdict};
use engine_holonomy::{CellComplex, HolonomyError};
use engine_kernel::resource_limits::OperationLimits;
use engine_number_theory::checked_rational_i128::CheckedRationalI128;
use num_rational::BigRational;
use num_traits::ToPrimitive;
use std::collections::BTreeMap;

pub const MAX_GRAPH_NODES: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum GraphPotentialError {
    #[error("graph requires between one and 32 nodes")]
    NodeCount,
    #[error("edge endpoint lies outside the graph")]
    Endpoint,
    #[error("edge numerator and denominator must both be positive")]
    NonpositiveRate,
    #[error("canonical potential or native component product exceeds i128")]
    NativeOverflow,
    #[error("edge equations have no positive rational potential")]
    Inconsistent,
    #[error("exact transport computation refused: {0}")]
    Backend(#[from] HolonomyError),
}

/// Solve `p[to] = p[from] * numerator / denominator` with positive parts.
///
/// Each weak component's minimum numeric node has potential one. Endpoints
/// and positive parts are validated in input order before solving. Equal
/// parallel quotes are accepted; antiparallel edges and loops remain distinct.
/// Canonical holonomy owns forest transport and exact cycle consistency.
///
/// Returned canonical parts must fit i128. Every original edge is replayed
/// using the native checked carrier, so a product that only fits after
/// cancellation still refuses. Such refusal does not rule out other scalings.
/// At most 32 nodes and 1024 unique directed pairs enter the exact backend;
/// the original input length has no additional bound. Container limits are
/// not a byte-accurate meter for the backend's BigInt temporaries.
pub fn positive_rational_potentials(
    nodes: usize,
    edges: &[(usize, usize, i128, i128)],
) -> Result<Vec<(i128, i128)>, GraphPotentialError> {
    if nodes == 0 || nodes > MAX_GRAPH_NODES {
        return Err(GraphPotentialError::NodeCount);
    }
    for &(from, to, numer, denom) in edges {
        if from >= nodes || to >= nodes {
            return Err(GraphPotentialError::Endpoint);
        }
        if numer <= 0 || denom <= 0 {
            return Err(GraphPotentialError::NonpositiveRate);
        }
    }

    let mut rates = BTreeMap::new();
    for &(from, to, numer, denom) in edges {
        let (n, d) = native_rate(numer, denom)?.into_parts();
        let scalar = BigRational::new(n.into(), d.into());
        match rates.entry((from, to)) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(scalar);
            }
            std::collections::btree_map::Entry::Occupied(entry) => {
                if entry.get() != &scalar {
                    return Err(GraphPotentialError::Inconsistent);
                }
            }
        }
    }

    let mut complex = CellComplex::new(OperationLimits {
        max_vertices: MAX_GRAPH_NODES,
        max_edges: MAX_GRAPH_NODES * MAX_GRAPH_NODES,
        max_faces: 0,
        max_dimension: 1,
        ..OperationLimits::holonomy()
    });
    let labels: Vec<_> = (0..nodes).map(|node| node.to_string()).collect();
    for label in &labels {
        complex.add_vertex(label.clone())?;
    }
    let mut scalars = Vec::with_capacity(rates.len());
    for ((from, to), scalar) in rates {
        complex.add_edge(&labels[from], &labels[to])?;
        scalars.push(scalar);
    }
    let connection = EdgeConnection::from_scalars(&complex, scalars)?;
    let tree = tree_gauge_indexed(&complex, &connection)?;
    let exact = match tree.pure_gauge_verdict()? {
        PureGaugeVerdict::PureGauge { potentials } => potentials,
        PureGaugeVerdict::NotPureGauge { .. } => return Err(GraphPotentialError::Inconsistent),
    };
    let mut potentials = Vec::with_capacity(nodes);
    for matrix in exact {
        let value = matrix.get(0, 0)?;
        let n = value
            .numer()
            .to_i128()
            .ok_or(GraphPotentialError::NativeOverflow)?;
        let d = value
            .denom()
            .to_i128()
            .ok_or(GraphPotentialError::NativeOverflow)?;
        potentials.push(native_rate(n, d)?);
    }
    for &(from, to, numer, denom) in edges {
        let predicted = potentials[from]
            .checked_mul(native_rate(numer, denom)?)
            .map_err(|_| GraphPotentialError::NativeOverflow)?;
        if predicted != potentials[to] {
            return Err(GraphPotentialError::Inconsistent);
        }
    }
    Ok(potentials
        .into_iter()
        .map(CheckedRationalI128::into_parts)
        .collect())
}

fn native_rate(numer: i128, denom: i128) -> Result<CheckedRationalI128, GraphPotentialError> {
    CheckedRationalI128::try_new(numer, denom).map_err(|_| GraphPotentialError::NativeOverflow)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Independent bounded witnesses use only literal parts and cross products.
    fn equations_hold(parts: &[(i128, i128)], edges: &[(usize, usize, i128, i128)]) -> bool {
        assert!(parts
            .iter()
            .all(|&(n, d)| n > 0 && d > 0 && n <= 64 && d <= 64));
        assert!(edges.iter().all(|&(u, v, n, d)| u < parts.len()
            && v < parts.len()
            && n > 0
            && d > 0
            && n <= 64
            && d <= 64));
        edges
            .iter()
            .all(|&(u, v, n, d)| parts[u].0 * n * parts[v].1 == parts[v].0 * parts[u].1 * d)
    }

    #[test]
    fn reverse_edges_disconnected_nodes_and_numeric_roots() {
        let parts = positive_rational_potentials(3, &[(1, 0, 2, 1)]).unwrap();
        assert_eq!(parts, vec![(1, 1), (1, 2), (1, 1)]);
        assert!(equations_hold(&parts, &[(1, 0, 2, 1)]));
        let parts = positive_rational_potentials(32, &[(10, 2, 2, 1)]).unwrap();
        assert_eq!(parts[2], (1, 1));
        assert_eq!(parts[10], (1, 2));
        assert_eq!(parts[31], (1, 1));
        assert!(equations_hold(&parts, &[(10, 2, 2, 1)]));
        let chain: Vec<_> = (1..32).map(|v| (v, v - 1, 2, 1)).collect();
        let parts = positive_rational_potentials(32, &chain).unwrap();
        assert_eq!(parts[31], (1, 1i128 << 31));
    }

    #[test]
    fn parallel_antiparallel_and_self_loop_equations() {
        let edges = [(0, 1, 2, 1), (0, 1, 4, 2), (1, 0, 1, 2), (1, 1, 7, 7)];
        let parts = positive_rational_potentials(2, &edges).unwrap();
        assert_eq!(parts, vec![(1, 1), (2, 1)]);
        assert!(equations_hold(&parts, &edges));
        for edges in [
            vec![(0, 1, 2, 1), (0, 1, 3, 1)],
            vec![(0, 1, 2, 1), (1, 0, 1, 3)],
            vec![(1, 1, 2, 1)],
        ] {
            assert_eq!(
                positive_rational_potentials(2, &edges),
                Err(GraphPotentialError::Inconsistent)
            );
        }
    }

    #[test]
    fn validation_precedes_consistency_and_endpoint_precedes_rate() {
        for nodes in [0, 33, usize::MAX] {
            assert_eq!(
                positive_rational_potentials(nodes, &[(0, 0, 0, 0)]),
                Err(GraphPotentialError::NodeCount)
            );
        }
        assert_eq!(
            positive_rational_potentials(2, &[(2, 0, 0, 0)]),
            Err(GraphPotentialError::Endpoint)
        );
        assert_eq!(
            positive_rational_potentials(2, &[(0, 0, 2, 1), (2, 0, 1, 1)]),
            Err(GraphPotentialError::Endpoint)
        );
        for (n, d) in [
            (0, 1),
            (1, 0),
            (-1, 1),
            (1, -1),
            (i128::MIN, 1),
            (1, i128::MIN),
        ] {
            assert_eq!(
                positive_rational_potentials(2, &[(0, 1, n, d)]),
                Err(GraphPotentialError::NonpositiveRate)
            );
        }
    }

    #[test]
    fn native_limits_normalization_and_uncancelled_products() {
        let max = i128::MAX;
        assert_eq!(
            positive_rational_potentials(3, &[(0, 1, max, 1), (1, 2, 2, 2)]).unwrap(),
            vec![(1, 1), (max, 1), (max, 1)]
        );
        for edges in [
            vec![(0, 1, max, 1), (1, 2, max, 1)],
            vec![(0, 1, max, 2), (1, 2, 2, max)],
            vec![(0, 1, 2, max), (1, 2, max, 2)],
        ] {
            assert_eq!(
                positive_rational_potentials(3, &edges),
                Err(GraphPotentialError::NativeOverflow)
            );
        }
        let wide = 1i128 << 100;
        assert_eq!(
            positive_rational_potentials(2, &[(0, 1, wide * 3, wide * 5)]).unwrap(),
            vec![(1, 1), (3, 5)]
        );
    }

    #[test]
    fn exhaustive_three_node_graphs_match_independent_witness_search() {
        let pairs = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
        let quotes = [(1, 1), (2, 1), (1, 2)];
        let candidates = [(1, 4), (1, 2), (1, 1), (2, 1), (4, 1)];
        // A consistent path has at most two independent edges, hence exponents
        // -2..2 suffice after choosing each component root's exponent zero.
        for code in 0..4096 {
            let mut state = code;
            let mut edges = Vec::new();
            for (u, v) in pairs {
                let choice = state % 4;
                state /= 4;
                if choice != 0 {
                    let (n, d) = quotes[choice - 1];
                    edges.push((u, v, n, d));
                }
            }
            let exists = candidates.iter().any(|&a| {
                candidates.iter().any(|&b| {
                    candidates
                        .iter()
                        .any(|&c| equations_hold(&[a, b, c], &edges))
                })
            });
            let result = positive_rational_potentials(3, &edges);
            assert_eq!(result.is_ok(), exists, "graph {code}: {edges:?}");
            match result {
                Ok(parts) => assert!(equations_hold(&parts, &edges)),
                Err(error) => assert_eq!(error, GraphPotentialError::Inconsistent),
            }
        }
    }

    #[test]
    fn edge_order_keeps_the_component_normalized_witness() {
        let mut edges = [(2, 1, 3, 1), (0, 2, 2, 1), (1, 3, 5, 1), (3, 0, 1, 30)];
        for _ in 0..4 {
            for reverse in [false, true] {
                let mut input = edges;
                if reverse {
                    input.reverse();
                }
                let parts = positive_rational_potentials(4, &input).unwrap();
                assert_eq!(parts, vec![(1, 1), (6, 1), (2, 1), (30, 1)]);
                assert!(equations_hold(&parts, &input));
            }
            edges.rotate_left(1);
        }
    }
}
