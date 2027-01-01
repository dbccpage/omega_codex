//! CODEX-4: Temporal / Information Flow (Analyst Role)
//!
//! Analyzes information flow through an ATP module — tracing how types
//! propagate from source to target across morphisms/operators. Detects
//! flow chains, sinks, sources, and information bottlenecks.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// Information flow analysis from the Analyst perspective.
#[derive(Debug, Clone, Default)]
pub struct TemporalFlowAnalysis {
    /// Source types: appear only in source position of arrows.
    pub source_only_types: Vec<String>,
    /// Sink types: appear only in target position of arrows.
    pub sink_only_types: Vec<String>,
    /// Bridging types: appear in both source and target positions.
    pub bridging_types: Vec<String>,
    /// Maximum flow chain length (longest A→B→C→... path).
    pub max_chain_length: usize,
    /// Total number of directed edges (arrow declarations).
    pub directed_edge_count: usize,
    /// Information flow density: edges / unique types.
    pub flow_density: f64,
}

/// Analyze temporal / information flow in an ATP module.
///
/// CODEX-4 (Analyst): temporal / information flow.
/// Traces type propagation across morphisms and operators.
pub fn analyze_temporal_flow(module: &AtpModule) -> TemporalFlowAnalysis {
    let mut tfa = TemporalFlowAnalysis::default();
    let mut sources = HashSet::new();
    let mut targets = HashSet::new();
    let mut adjacency: HashMap<String, Vec<String>> = HashMap::new();

    // Collect directed edges from arrows.
    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Morphism(m) => {
            sources.insert(m.source.base_name().to_string());
            targets.insert(m.target.base_name().to_string());
            adjacency
                .entry(m.source.base_name().to_string())
                .or_default()
                .push(m.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Operator(op) => {
            sources.insert(op.source.base_name().to_string());
            targets.insert(op.target.base_name().to_string());
            adjacency
                .entry(op.source.base_name().to_string())
                .or_default()
                .push(op.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Orbit(o) => {
            sources.insert(o.source.base_name().to_string());
            targets.insert(o.target.base_name().to_string());
            adjacency
                .entry(o.source.base_name().to_string())
                .or_default()
                .push(o.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Cohomology(ch) => {
            sources.insert(ch.source.base_name().to_string());
            targets.insert(ch.target.base_name().to_string());
            adjacency
                .entry(ch.source.base_name().to_string())
                .or_default()
                .push(ch.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        _ => {}
    });

    // Source-only: in sources but not targets.
    tfa.source_only_types = sources.difference(&targets).cloned().collect();
    tfa.source_only_types.sort();

    // Sink-only: in targets but not sources.
    tfa.sink_only_types = targets.difference(&sources).cloned().collect();
    tfa.sink_only_types.sort();

    // Bridging: in both.
    tfa.bridging_types = sources.intersection(&targets).cloned().collect();
    tfa.bridging_types.sort();

    // Max chain length via DFS.
    let all_types: HashSet<_> = sources.union(&targets).cloned().collect();
    let max_chain = all_types.iter().fold(0, |acc, start| {
        let mut visited = HashSet::new();
        let depth = dfs_chain_length(start, &adjacency, &mut visited);
        acc.max(depth)
    });
    tfa.max_chain_length = max_chain;

    tfa.flow_density = if all_types.is_empty() {
        0.0
    } else {
        tfa.directed_edge_count as f64 / all_types.len() as f64
    };

    tfa
}

fn dfs_chain_length(
    node: &str,
    adj: &HashMap<String, Vec<String>>,
    visited: &mut HashSet<String>,
) -> usize {
    if !visited.insert(node.to_string()) {
        return 0;
    }
    let max_child = adj
        .get(node)
        .map(|neighbors| {
            neighbors
                .iter()
                .map(|n| dfs_chain_length(n, adj, visited))
                .max()
                .unwrap_or(0)
        })
        .unwrap_or(0);
    visited.remove(node);
    1 + max_child
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let tfa = analyze_temporal_flow(&module);
        assert_eq!(tfa.directed_edge_count, 0);
    }

    #[test]
    fn test_chain_detection() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tfa = analyze_temporal_flow(&module);
        assert_eq!(tfa.directed_edge_count, 2);
        assert_eq!(tfa.max_chain_length, 3); // A→B→C = 3 nodes
        assert!(tfa.source_only_types.contains(&"A".to_string()));
        assert!(tfa.sink_only_types.contains(&"C".to_string()));
        assert!(tfa.bridging_types.contains(&"B".to_string()));
    }
}
