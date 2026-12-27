//! Bounded finite domain checks related to
//! `python/normal_forms/domain/{asrf,quantum_forms,reconciliation,topology,tower_forms}.py`.
//!
//! These are compact finite predicates (ASRF guard, exact integer weight
//! normalization, ledger key reconciliation, finite topology closure, and
//! monotone level index check), not full ports of those Python modules.
//!
//! AuthorityEffect: None.

use crate::rop::Refusal;
use std::collections::{BTreeMap, BTreeSet};

/// ASRF guard record (`asrf.py`): a recursive step is admitted on terms only
/// when producer and evaluator differ, the caller hash differs from the
/// target content hash, no directed cycle is present, and depth is bounded.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsrfStep {
    pub producer: String,
    pub evaluator: String,
    pub caller_hash: String,
    pub target_content_hash: String,
    pub depth: u32,
    pub max_depth: u32,
    pub edges: Vec<(String, String)>,
}

/// Returns `true` when a directed cycle exists in the edge list.
pub fn has_directed_cycle(edges: &[(String, String)]) -> bool {
    let mut graph: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut nodes = BTreeSet::new();
    for (a, b) in edges {
        graph.entry(a.clone()).or_default().push(b.clone());
        nodes.insert(a.clone());
        nodes.insert(b.clone());
    }
    fn visit(
        node: &str,
        graph: &BTreeMap<String, Vec<String>>,
        state: &mut BTreeMap<String, u8>,
    ) -> bool {
        state.insert(node.to_string(), 1);
        if let Some(nexts) = graph.get(node) {
            for next in nexts {
                match state.get(next).copied().unwrap_or(0) {
                    1 => return true,
                    0 if visit(next, graph, state) => return true,
                    _ => {}
                }
            }
        }
        state.insert(node.to_string(), 2);
        false
    }
    let mut state = BTreeMap::new();
    nodes
        .iter()
        .any(|n| state.get(n).copied().unwrap_or(0) == 0 && visit(n, &graph, &mut state))
}

/// Evaluates the ASRF guard; every failed term yields a refusal.
pub fn evaluate_asrf_guard(step: &AsrfStep) -> Result<(), Refusal> {
    if step.producer == step.evaluator {
        return Err(Refusal::simple(
            "ASRF_SELF_EVALUATION",
            "producer and evaluator must differ",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    if step.caller_hash == step.target_content_hash {
        return Err(Refusal::simple(
            "ASRF_SELF_REFERENCE",
            "caller hash must differ from target content hash",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    if step.depth > step.max_depth {
        return Err(Refusal::simple(
            "ASRF_DEPTH_OVERFLOW",
            "recursion depth exceeds the bound on terms",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    if has_directed_cycle(&step.edges) {
        return Err(Refusal::simple(
            "ASRF_CYCLE",
            "directed cycle in recursion edges",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    Ok(())
}

/// Exact integer weight normalization check: weights must sum to `total > 0`
/// using checked `u64` arithmetic.
pub fn quantum_weights_normalized(weights: &[u64], total: u64) -> Result<bool, Refusal> {
    let mut sum: u64 = 0;
    for w in weights {
        sum = sum
            .checked_add(*w)
            .ok_or_else(|| Refusal::overflow("domain::forms::quantum"))?;
    }
    Ok(sum == total && total > 0)
}

/// Finite ledger key reconciliation: returns keys whose integer totals differ
/// between `left` and `right`.
pub fn ledgers_reconcile(
    left: &BTreeMap<String, i64>,
    right: &BTreeMap<String, i64>,
) -> Vec<String> {
    let mut keys: BTreeSet<String> = left.keys().cloned().collect();
    keys.extend(right.keys().cloned());
    keys.into_iter()
        .filter(|k| left.get(k) != right.get(k))
        .collect()
}

/// Finite point-set topology closure check on a carrier set: contains empty
/// set and carrier, closed under pairwise intersection and union.
pub fn is_finite_topology(carrier: &BTreeSet<String>, family: &[BTreeSet<String>]) -> bool {
    let fam: BTreeSet<&BTreeSet<String>> = family.iter().collect();
    if !fam.contains(&BTreeSet::new()) || !fam.contains(carrier) {
        return false;
    }
    for a in family {
        for b in family {
            let inter: BTreeSet<String> = a.intersection(b).cloned().collect();
            let union: BTreeSet<String> = a.union(b).cloned().collect();
            if !fam.contains(&inter) || !fam.contains(&union) {
                return false;
            }
        }
    }
    true
}

/// Monotone level-index check: sorted levels must start at `0`, increment
/// strictly by `1` (checked arithmetic; `u32::MAX` never overflows), and have
/// non-decreasing refinement counts.
pub fn tower_levels_ok(levels: &[(u32, u64)]) -> bool {
    let mut sorted: Vec<(u32, u64)> = levels.to_vec();
    sorted.sort();
    if sorted.is_empty() || sorted[0].0 != 0 {
        return false;
    }
    for pair in sorted.windows(2) {
        if pair[0].0.checked_add(1) != Some(pair[1].0) {
            return false;
        }
        if pair[1].1 < pair[0].1 {
            return false;
        }
    }
    true
}
