//! Legacy no-input search entrypoint. AuthorityEffect: None.

use thiserror::Error;

/// Refusal vocabulary for unavailable execution and exact-solver boundaries.
/// These error values do not themselves validate a solver witness.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum SearchRefusal {
    #[error("execution unavailable: no seed state, coordinator, or receipt store supplied")]
    ExecutionUnavailable,
    #[error("search configuration uncalibrated or refused: {0}")]
    Uncalibrated(String),
    #[error("positive epsilon gap ({epsilon}) rejected: exact duality gap required")]
    PositiveEpsilonGapRejected { epsilon: String },
    #[error("engine context missing required exact solver witness")]
    MissingExactSolverWitness,
}

/// No seed state, coordinator, or receipt store can be supplied through this
/// signature. The uninhabited success type prevents it from fabricating a
/// successful search receipt. Use the separately configured search engines
/// for actual execution.
pub fn run_unsat_mcts() -> Result<std::convert::Infallible, SearchRefusal> {
    Err(SearchRefusal::ExecutionUnavailable)
}

// Origin: omega_engine/crates_rs/omega_search/src/search_mcts_unsat_ucb1_adapter.rs
// Claim: urn:omega:crates_rs:omega-search:search-mcts-unsat-ucb1-adapter:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_input_adapter_explicitly_refuses_execution() {
        assert_eq!(run_unsat_mcts(), Err(SearchRefusal::ExecutionUnavailable));
    }

    #[test]
    fn search_refusal_reports_positive_epsilon() {
        let refusal = SearchRefusal::PositiveEpsilonGapRejected {
            epsilon: "1e-6".to_string(),
        };
        assert_eq!(
            refusal.to_string(),
            "positive epsilon gap (1e-6) rejected: exact duality gap required"
        );
    }
}
