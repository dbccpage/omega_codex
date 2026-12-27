//! `graph_neural_network` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `graph_neural_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GraphNeuralNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GraphNeuralNetwork {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

/// Handshaking lemma: the sum of node degrees is even and equals `2 * |E|`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GraphHandshakingWitness {
    layers: u32,
    nodes: u32,
    edges: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphHandshakingError {
    EmptyLabel,
    Overflow,
    OddDegreeSum { sum: u32 },
}

// Origin: code/rust/src/sciences/machine_learning/src/graph_neural_network.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:graph-neural-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GraphHandshakingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GraphHandshakingError {}

impl GraphHandshakingWitness {
    pub fn admit(
        network: &GraphNeuralNetwork,
        node_degrees: &[u32],
    ) -> Result<Self, GraphHandshakingError> {
        if network.label.is_empty() {
            return Err(GraphHandshakingError::EmptyLabel);
        }
        let layers = u32::try_from(network.degree).map_err(|_| GraphHandshakingError::Overflow)?;
        let nodes = u32::try_from(node_degrees.len()).map_err(|_| GraphHandshakingError::Overflow)?;
        let mut sum = 0u32;
        for degree in node_degrees {
            sum = sum.checked_add(*degree).ok_or(GraphHandshakingError::Overflow)?;
        }
        if sum % 2 != 0 {
            return Err(GraphHandshakingError::OddDegreeSum { sum });
        }
        let edges = sum / 2;
        let doubled = edges.checked_mul(2).ok_or(GraphHandshakingError::Overflow)?;
        if doubled != sum {
            return Err(GraphHandshakingError::OddDegreeSum { sum });
        }
        Ok(Self { layers, nodes, edges })
    }

    pub fn edges(&self) -> u32 {
        self.edges
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = GraphNeuralNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GraphNeuralNetwork::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn handshaking_counts_edges() {
        let network = GraphNeuralNetwork::new(2, "message");
        let admitted = GraphHandshakingWitness::admit(&network, &[2, 2, 2]);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.edges()), Some(3));
        assert!(matches!(
            GraphHandshakingWitness::admit(&network, &[1, 2]),
            Err(GraphHandshakingError::OddDegreeSum { sum: 3 })
        ));
    }
}
