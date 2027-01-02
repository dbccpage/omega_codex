//! --- yaml
//! title: Trace Integrity
//! file_name: trace_integrity.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L152 — Trace Integrity Verifier
//!
//! **Operator:** Verifies that a reasoning trace forms a valid DAG
//! (no cycles) and is complete (all goals have derivations).
//!
//! ```text
//! verify: ReasoningTrace → TraceVerdict
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// A step in a reasoning trace.
#[derive(Debug, Clone)]
pub struct TraceStep {
    pub id: u32,
    pub rule: String,
    /// IDs of premises (earlier steps this depends on).
    pub depends_on: Vec<u32>,
    pub conclusion: String,
}

/// Result of trace integrity verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceVerdict {
    pub is_dag: bool,
    pub is_complete: bool,
    pub cycle_nodes: Vec<u32>,
    pub dangling_refs: Vec<u32>,
    pub total_steps: usize,
}

/// Verify trace integrity.
pub fn verify_trace(steps: &[TraceStep]) -> TraceVerdict {
    let ids: HashSet<u32> = steps.iter().map(|s| s.id).collect();
    let mut adj: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut dangling = Vec::new();

    {
        let mut __iter = (steps).into_iter();
        loop {
            match __iter.next() {
                Some(step) => {
                    adj.entry(step.id).or_default();
                    {
                        let mut __iter = (&step.depends_on).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&dep) => {
                                    if !ids.contains(&dep) {
                                        dangling.push(dep);
                                    }
                                    adj.entry(step.id).or_default().push(dep);
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Topological sort to detect cycles
    let mut visited: HashSet<u32> = HashSet::new();
    let mut in_stack: HashSet<u32> = HashSet::new();
    let mut cycle_nodes = Vec::new();

    fn dfs(
        node: u32,
        adj: &HashMap<u32, Vec<u32>>,
        visited: &mut HashSet<u32>,
        in_stack: &mut HashSet<u32>,
        cycle_nodes: &mut Vec<u32>,
    ) {
        if in_stack.contains(&node) {
            cycle_nodes.push(node);
            return;
        }
        if visited.contains(&node) {
            return;
        }
        visited.insert(node);
        in_stack.insert(node);
        if let Some(deps) = adj.get(&node) {
            {
                let mut __iter = (deps).into_iter();
                loop {
                    match __iter.next() {
                        Some(&dep) => {
                            dfs(dep, adj, visited, in_stack, cycle_nodes);
                        }
                        None => break,
                    }
                }
            }
        }
        in_stack.remove(&node);
    }

    {
        let mut __iter = (&ids).into_iter();
        loop {
            match __iter.next() {
                Some(&id) => {
                    dfs(id, &adj, &mut visited, &mut in_stack, &mut cycle_nodes);
                }
                None => break,
            }
        }
    }

    dangling.sort_unstable();
    dangling.dedup();

    TraceVerdict {
        is_dag: cycle_nodes.is_empty(),
        is_complete: dangling.is_empty(),
        cycle_nodes,
        dangling_refs: dangling,
        total_steps: steps.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_dag() {
        let steps = vec![
            TraceStep {
                id: 1,
                rule: "axiom".into(),
                depends_on: vec![],
                conclusion: "P".into(),
            },
            TraceStep {
                id: 2,
                rule: "mp".into(),
                depends_on: vec![1],
                conclusion: "Q".into(),
            },
        ];
        let v = verify_trace(&steps);
        assert!(v.is_dag);
        assert!(v.is_complete);
    }

    #[test]
    fn test_dangling_reference() {
        let steps = vec![TraceStep {
            id: 2,
            rule: "mp".into(),
            depends_on: vec![999],
            conclusion: "Q".into(),
        }];
        let v = verify_trace(&steps);
        assert!(!v.is_complete);
        assert!(v.dangling_refs.contains(&999));
    }
}
