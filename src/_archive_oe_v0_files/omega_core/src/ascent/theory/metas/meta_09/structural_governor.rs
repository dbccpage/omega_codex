//! --- yaml
//! title: Structural Governor
//! file_name: structural_governor.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! Meta-9 Structural Governor
//! The constitutional layer between the Builder and the Ascent Tower.
//! Enforces structural, resource, and evolution invariants to prevent
//! destabilization and topological tears.

use std::collections::HashSet;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GovernorResult {
    Approve,
    Reject(String),
}

/// A proposal for a new or modified Lambda to enter the tower.
#[derive(Debug, Clone)]
pub struct LambdaProposal {
    pub lambda_id: String,
    pub target_layer: String,
    pub dependencies: Vec<String>,
    pub projected_memory_mb: usize,
    pub complexity_score: usize,
}

pub struct StructuralGovernor {
    pub mem_limit_mb: usize,
    pub max_growth_rate: usize,
    pub max_dependencies: usize,
    /// Track existing lambdas in the tower for acyclic checks
    pub registered_lambdas: HashSet<String>,
    /// Track lambdas added this cycle
    pub lambdas_added_this_cycle: usize,
}

impl StructuralGovernor {
    pub fn new(mem_limit_mb: usize, max_growth_rate: usize, max_dependencies: usize) -> Self {
        Self {
            mem_limit_mb,
            max_growth_rate,
            max_dependencies,
            registered_lambdas: HashSet::new(),
            lambdas_added_this_cycle: 0,
        }
    }

    /// Reset the cycle counters for the Governor
    pub fn new_cycle(&mut self) {
        self.lambdas_added_this_cycle = 0;
    }

    /// Main entry point for the Builder. Validates the proposal before integration.
    pub fn validate(&self, proposal: &LambdaProposal) -> GovernorResult {
        // 1. Structural Invariants
        if self.touches_kernel(proposal) {
            return GovernorResult::Reject(
                "Proposal rejected: Kernel (K01-K20) and Meta layers are immutable.".to_string(),
            );
        }

        if !self.graph_is_acyclic(proposal) {
            return GovernorResult::Reject(
                "Proposal rejected: Routing cycle detected in lambda dependencies.".to_string(),
            );
        }

        if proposal.dependencies.len() > self.max_dependencies {
            return GovernorResult::Reject(format!(
                "Proposal rejected: Maximum structural complexity constraint exceeded. \
                Dependencies: {}, Limit: {}",
                proposal.dependencies.len(),
                self.max_dependencies
            ));
        }

        // 2. Resource Invariants
        if proposal.projected_memory_mb > self.mem_limit_mb {
            return GovernorResult::Reject(format!(
                "Proposal rejected: Memory overflow risk. Projected: {}MB, Limit: {}MB",
                proposal.projected_memory_mb, self.mem_limit_mb
            ));
        }

        // 3. Evolution Invariants
        if self.lambda_growth_rate() >= self.max_growth_rate {
            return GovernorResult::Reject(format!(
                "Proposal rejected: Evolution throttle active. Lambda explosion prevented. \
                 Added this cycle: {}",
                self.lambdas_added_this_cycle
            ));
        }

        GovernorResult::Approve
    }

    /// True if the proposal attempts to modify locked core logic.
    fn touches_kernel(&self, proposal: &LambdaProposal) -> bool {
        let is_kernel =
            proposal.target_layer.starts_with("K") || proposal.lambda_id.starts_with("K");
        let is_meta =
            proposal.target_layer.starts_with("Meta-") || proposal.lambda_id.starts_with("Meta-");

        // Only layer 1 to 8 lambdas are explicitly allowed to be mutated generally

        is_kernel || is_meta
    }

    /// Recursively checks if adding this lambda with its dependencies would create a cycle.
    /// A robust implementation would walk the full DAG. We perform a local check here
    /// preventing self-reference as a basic proof of concept.
    fn graph_is_acyclic(&self, proposal: &LambdaProposal) -> bool {
        // 1. Cannot depend on self
        if proposal.dependencies.contains(&proposal.lambda_id) {
            return false;
        }

        // TODO: Integrate with full `LambdaRegistry` dag to check transitivity
        true
    }

    /// Growth rate logic
    fn lambda_growth_rate(&self) -> usize {
        self.lambdas_added_this_cycle
    }

    /// Records an approved lambda into the governor's local ledger
    pub fn commit(&mut self, proposal: LambdaProposal) {
        if let GovernorResult::Approve = self.validate(&proposal) {
            self.registered_lambdas.insert(proposal.lambda_id);
            self.lambdas_added_this_cycle += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_governor_rejects_kernel_modifications() {
        let governor = StructuralGovernor::new(256, 1, 12);
        let proposal = LambdaProposal {
            lambda_id: "K01_core".to_string(),
            target_layer: "K01".to_string(),
            dependencies: vec![],
            projected_memory_mb: 10,
            complexity_score: 1,
        };

        if let GovernorResult::Reject(msg) = governor.validate(&proposal) {
            assert!(msg.contains("Kernel"));
        } else {
            panic!("Expected rejection for Kernel modification");
        }
    }

    #[test]
    fn test_governor_rejects_too_many_dependencies() {
        let governor = StructuralGovernor::new(256, 5, 2);
        let proposal = LambdaProposal {
            lambda_id: "L151_compress".to_string(),
            target_layer: "L08".to_string(),
            dependencies: vec!["L01".to_string(), "L02".to_string(), "L03".to_string()],
            projected_memory_mb: 10,
            complexity_score: 5,
        };

        if let GovernorResult::Reject(msg) = governor.validate(&proposal) {
            assert!(msg.contains("Maximum structural complexity"));
        } else {
            panic!("Expected rejection for structural complexity");
        }
    }

    #[test]
    fn test_governor_throttles_evolution() {
        let mut governor = StructuralGovernor::new(256, 1, 10);
        let proposal1 = LambdaProposal {
            lambda_id: "L101".to_string(),
            target_layer: "L05".to_string(),
            dependencies: vec![],
            projected_memory_mb: 50,
            complexity_score: 1,
        };

        let result1 = governor.validate(&proposal1);
        assert_eq!(result1, GovernorResult::Approve);
        governor.commit(proposal1);

        let proposal2 = LambdaProposal {
            lambda_id: "L102".to_string(),
            target_layer: "L05".to_string(),
            dependencies: vec![],
            projected_memory_mb: 50,
            complexity_score: 1,
        };

        let result2 = governor.validate(&proposal2);
        match result2 {
            GovernorResult::Reject(msg) => assert!(msg.contains("active")),
            _ => panic!("Expected rejection due to throttle"),
        }
    }
}
