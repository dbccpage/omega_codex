//! `gene_regulatory_network` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_7e0ca749;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_7e0ca749<T> = std::result::Result<T, BoundaryError_7e0ca749>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `gene_regulatory_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GeneRegulatoryNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GeneRegulatoryNetwork {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = GeneRegulatoryNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GeneRegulatoryNetwork::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Sign of a feedback cycle: the product of edge signs ±1 along a closed walk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FeedbackError {
    EmptyCycle,
    NotClosed,
    MissingEdge { from: u32, to: u32 },
    BadSign { sign: i8 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/gene_regulatory_network.rs
// Claim: urn:omega:crates_rs:omega-biology:gene-regulatory-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FeedbackError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FeedbackError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FeedbackWitness {
    edge_count: u32,
    cycle_sign: i8,
}

fn validate_edge_signs(edges: &[(u32, u32, i8)]) -> Result<u32, FeedbackError> {
    let edge_count = u32::try_from(edges.len()).map_err(|_| FeedbackError::Overflow)?;
    for &(_, _, sign) in edges {
        if sign != -1 && sign != 1 {
            return Err(FeedbackError::BadSign { sign });
        }
    }
    Ok(edge_count)
}

impl FeedbackWitness {
    /// `edges` are `(source, target, sign)` with sign in {−1, +1}.
    /// `cycle` is a closed vertex walk of length at least 2.
    pub fn try_cycle(edges: &[(u32, u32, i8)], cycle: &[u32]) -> Result<Self, FeedbackError> {
        if cycle.len() < 2 {
            return Err(FeedbackError::EmptyCycle);
        }
        if cycle.first() != cycle.last() {
            return Err(FeedbackError::NotClosed);
        }
        let edge_count = validate_edge_signs(edges)?;
        let mut product: i8 = 1;
        for window in cycle.windows(2) {
            let (from, to) = (window[0], window[1]);
            let sign = edges
                .iter()
                .find(|edge| edge.0 == from && edge.1 == to)
                .map(|edge| edge.2)
                .ok_or(FeedbackError::MissingEdge { from, to })?;
            product = product.checked_mul(sign).ok_or(FeedbackError::Overflow)?;
        }
        Ok(Self {
            edge_count,
            cycle_sign: product,
        })
    }

    pub fn cycle_sign(&self) -> i8 {
        self.cycle_sign
    }

    pub fn edge_count(&self) -> u32 {
        self.edge_count
    }
}

#[cfg(test)]
mod feedback_tests {
    use super::*;

    #[test]
    fn negative_feedback_is_the_sign_product() {
        let witness = FeedbackWitness::try_cycle(&[(0, 1, 1), (1, 0, -1)], &[0, 1, 0]);
        assert!(matches!(witness, Ok(ref w) if w.cycle_sign() == -1 && w.edge_count() == 2));
    }

    #[test]
    fn an_open_walk_is_refused() {
        assert!(matches!(
            FeedbackWitness::try_cycle(&[(0, 1, 1)], &[0, 1]),
            Err(FeedbackError::NotClosed)
        ));
    }
}
