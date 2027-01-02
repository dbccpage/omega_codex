//! Empirical stress tests for Milestone 1 by challenger_m1_2.
//! Stress-testing boundary conditions, topology loops, 10-hop cutoffs, and memory stability.

use omega_prompt_civilization::genealogy::{
    inheritance_witness_digest, InheritanceEdgeV1, InheritanceRelationship, LineageGraphV1,
};
use omega_prompt_civilization::immunity::ImmunityEngineV1;
use omega_prompt_workbench::topology::{self, betti, frustration, same_class, vertex_flip, Graph};
use serde_json::Value;

fn witness(parent: &str, child: &str) -> String {
    inheritance_witness_digest(parent, child, &InheritanceRelationship::DirectMutation)
}

fn clauses(texts: &[&str]) -> Vec<(String, String)> {
    texts
        .iter()
        .enumerate()
        .map(|(i, t)| (format!("c{i}"), (*t).to_owned()))
        .collect()
}

fn slots(names: &[&str]) -> Vec<String> {
    names.iter().map(|s| (*s).to_owned()).collect()
}

// =========================================================================
// 1. Cycle Detection & Graph Topology Invariants in LineageGraphV1
// =========================================================================

#[test]
fn test_stress_immunity_cycle_rejection() {
    let mut g = LineageGraphV1::new();

    // 1a. Self-edge must be immediately refused
    let err_self = g.add_inheritance_edge(
        "NodeA",
        "NodeA",
        InheritanceRelationship::DirectMutation,
        &witness("NodeA", "NodeA"),
    );
    assert!(err_self.is_err(), "Self-edge must be refused");
    assert_eq!(
        err_self.unwrap_err(),
        "LINEAGE_CYCLE_REFUSED: self-edge forbidden"
    );

    // 1b. Direct 2-cycle: A -> B then B -> A
    let res1 = g.add_inheritance_edge(
        "A",
        "B",
        InheritanceRelationship::DirectMutation,
        &witness("A", "B"),
    );
    assert!(res1.is_ok(), "A -> B should succeed");

    let err_2cycle = g.add_inheritance_edge(
        "B",
        "A",
        InheritanceRelationship::DirectMutation,
        &witness("B", "A"),
    );
    assert!(err_2cycle.is_err(), "B -> A must be refused due to cycle");
    assert!(
        err_2cycle
            .unwrap_err()
            .contains("LINEAGE_CYCLE_REFUSED: Cycle detected"),
        "Must specify LINEAGE_CYCLE_REFUSED"
    );

    // 1c. 3-cycle: A -> B (done), B -> C, then C -> A
    let res2 = g.add_inheritance_edge(
        "B",
        "C",
        InheritanceRelationship::DirectMutation,
        &witness("B", "C"),
    );
    assert!(res2.is_ok(), "B -> C should succeed");

    let err_3cycle = g.add_inheritance_edge(
        "C",
        "A",
        InheritanceRelationship::DirectMutation,
        &witness("C", "A"),
    );
    assert!(err_3cycle.is_err(), "C -> A must be refused due to 3-cycle");
    assert!(err_3cycle.unwrap_err().contains("LINEAGE_CYCLE_REFUSED"));

    // 1d. Long cycle: N0 -> N1 -> ... -> N30 then N30 -> N0
    let mut g_long = LineageGraphV1::new();
    for i in 0..30 {
        let p = format!("N{i}");
        let c = format!("N{}", i + 1);
        g_long
            .add_inheritance_edge(
                &p,
                &c,
                InheritanceRelationship::DirectMutation,
                &witness(&p, &c),
            )
            .unwrap();
    }
    let err_long = g_long.add_inheritance_edge(
        "N30",
        "N0",
        InheritanceRelationship::DirectMutation,
        &witness("N30", "N0"),
    );
    assert!(err_long.is_err(), "N30 -> N0 must be refused due to cycle");
    assert!(err_long.unwrap_err().contains("LINEAGE_CYCLE_REFUSED"));

    // 1e. Diamond DAG (valid confluent DAG, NOT a cycle)
    // Root -> Left, Root -> Right, Left -> Child, Right -> Child
    let mut g_diamond = LineageGraphV1::new();
    assert!(g_diamond
        .add_inheritance_edge(
            "Root",
            "Left",
            InheritanceRelationship::DirectMutation,
            &witness("Root", "Left")
        )
        .is_ok());
    assert!(g_diamond
        .add_inheritance_edge(
            "Root",
            "Right",
            InheritanceRelationship::DirectMutation,
            &witness("Root", "Right")
        )
        .is_ok());
    assert!(g_diamond
        .add_inheritance_edge(
            "Left",
            "Child",
            InheritanceRelationship::DirectMutation,
            &witness("Left", "Child")
        )
        .is_ok());
    assert!(g_diamond
        .add_inheritance_edge(
            "Right",
            "Child",
            InheritanceRelationship::DirectMutation,
            &witness("Right", "Child")
        )
        .is_ok());
    assert_eq!(g_diamond.get_parents("Child").len(), 2);
}

// =========================================================================
// 2. Corrupted / Cyclic Graph Termination in Backward Propagation
// =========================================================================

#[test]
fn test_stress_immunity_corrupted_cyclic_backward_propagation_terminates() {
    let mut g = LineageGraphV1::new();
    // Bypassing add_inheritance_edge to simulate a corrupted cyclic backward graph:
    // N0 <- N1 <- N2 <- N0 (parents in backward_edges form a cycle)
    let edge01 = InheritanceEdgeV1 {
        parent_id: "N1".to_string(),
        child_id: "N0".to_string(),
        relationship: InheritanceRelationship::DirectMutation,
        witness_receipt_digest: witness("N1", "N0"),
    };
    let edge12 = InheritanceEdgeV1 {
        parent_id: "N2".to_string(),
        child_id: "N1".to_string(),
        relationship: InheritanceRelationship::DirectMutation,
        witness_receipt_digest: witness("N2", "N1"),
    };
    let edge20 = InheritanceEdgeV1 {
        parent_id: "N0".to_string(),
        child_id: "N2".to_string(),
        relationship: InheritanceRelationship::DirectMutation,
        witness_receipt_digest: witness("N0", "N2"),
    };

    g.backward_edges.insert("N0".to_string(), vec![edge01]);
    g.backward_edges.insert("N1".to_string(), vec![edge12]);
    g.backward_edges.insert("N2".to_string(), vec![edge20]);

    // Backward propagation from N0 must terminate because BFS limits depth to max_hops = 10
    let props = ImmunityEngineV1::compute_backward_propagation(&g, "N0", 10);
    assert_eq!(props.get("N0").unwrap().0, 0);
    assert_eq!(props.get("N1").unwrap().0, 1);
    assert_eq!(props.get("N2").unwrap().0, 2);
    // All 3 nodes are present with exact shortest distances
    assert_eq!(props.len(), 3);
}

// =========================================================================
// 3. 10-Hop Cutoff Boundary & Exact Rational Weighting
// =========================================================================

#[test]
fn test_stress_immunity_10_hop_cutoff_and_weights() {
    let mut g = LineageGraphV1::new();
    // Chain of 25 nodes: N0 -> N1 -> ... -> N24 (24 hops)
    for i in 0..24 {
        let p = format!("N{i}");
        let c = format!("N{}", i + 1);
        g.add_inheritance_edge(
            &p,
            &c,
            InheritanceRelationship::DirectMutation,
            &witness(&p, &c),
        )
        .unwrap();
    }

    // Propagate backward from N24 with max_hops = 10
    let props = ImmunityEngineV1::compute_backward_propagation(&g, "N24", 10);

    // Hop 0 (origin)
    let (d0, w0) = props.get("N24").expect("N24 must be present at hop 0");
    assert_eq!(*d0, 0);
    assert_eq!(w0.to_string(), "1");

    // Hop 1
    let (d1, w1) = props.get("N23").expect("N23 must be present at hop 1");
    assert_eq!(*d1, 1);
    assert_eq!(w1.to_string(), "1/2");

    // Hop 10 (N14) - EXACT boundary
    let (d10, w10) = props.get("N14").expect("N14 must be present at hop 10");
    assert_eq!(*d10, 10);
    assert_eq!(w10.to_string(), "1/1024");

    // Hop 11 (N13) - MUST be excluded
    assert!(
        !props.contains_key("N13"),
        "Hop 11 must be strictly excluded"
    );
    // Hop 24 (N0) - MUST be excluded
    assert!(
        !props.contains_key("N0"),
        "Hop 24 must be strictly excluded"
    );

    // Exactly 11 nodes (hops 0 through 10) in the result
    assert_eq!(props.len(), 11);

    // Test boundary: max_hops = 0 -> only origin returned
    let props_zero = ImmunityEngineV1::compute_backward_propagation(&g, "N24", 0);
    assert_eq!(props_zero.len(), 1);
    assert_eq!(props_zero.get("N24").unwrap().0, 0);

    // Test deep propagation with max_hops = 20
    let props_20 = ImmunityEngineV1::compute_backward_propagation(&g, "N24", 20);
    assert_eq!(props_20.len(), 21);
    let (d20, w20) = props_20.get("N4").unwrap();
    assert_eq!(*d20, 20);
    assert_eq!(w20.to_string(), "1/1048576"); // 2^20 = 1048576
}

// =========================================================================
// 4. Shortest Path in Diamond / Confluent Lineage
// =========================================================================

#[test]
fn test_stress_immunity_shortest_path_in_diamond() {
    let mut g = LineageGraphV1::new();
    // Path 1 (Short): Target -> S1 -> Ancestor (2 hops)
    // Path 2 (Long):  Target -> L1 -> L2 -> L3 -> L4 -> L5 -> Ancestor (6 hops)
    g.add_inheritance_edge(
        "Ancestor",
        "S1",
        InheritanceRelationship::DirectMutation,
        &witness("Ancestor", "S1"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "S1",
        "Target",
        InheritanceRelationship::DirectMutation,
        &witness("S1", "Target"),
    )
    .unwrap();

    g.add_inheritance_edge(
        "Ancestor",
        "L5",
        InheritanceRelationship::DirectMutation,
        &witness("Ancestor", "L5"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "L5",
        "L4",
        InheritanceRelationship::DirectMutation,
        &witness("L5", "L4"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "L4",
        "L3",
        InheritanceRelationship::DirectMutation,
        &witness("L4", "L3"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "L3",
        "L2",
        InheritanceRelationship::DirectMutation,
        &witness("L3", "L2"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "L2",
        "L1",
        InheritanceRelationship::DirectMutation,
        &witness("L2", "L1"),
    )
    .unwrap();
    g.add_inheritance_edge(
        "L1",
        "Target",
        InheritanceRelationship::DirectMutation,
        &witness("L1", "Target"),
    )
    .unwrap();

    let props = ImmunityEngineV1::compute_backward_propagation(&g, "Target", 10);
    let (dist, weight) = props.get("Ancestor").expect("Ancestor must be reached");
    // Shortest path is 2 hops, NOT 6 hops!
    assert_eq!(*dist, 2, "Must choose shortest path distance (2 hops)");
    assert_eq!(
        weight.to_string(),
        "1/4",
        "Weight must correspond to shortest path (1/4)"
    );
}

// =========================================================================
// 5. Memory & Process Stability: Wide and Deep Lineage Graphs
// =========================================================================

#[test]
fn test_stress_immunity_wide_and_deep_stability() {
    let mut g = LineageGraphV1::new();

    // 1 root with 500 direct mutant children
    let root = "RootGenesis";
    for i in 0..500 {
        let child = format!("Child_{i}");
        g.add_inheritance_edge(
            root,
            &child,
            InheritanceRelationship::DirectMutation,
            &witness(root, &child),
        )
        .unwrap();
    }

    // Forward inheritance from RootGenesis should reach all 500 children + root = 501
    let forward = ImmunityEngineV1::compute_forward_inheritance(&g, root);
    assert_eq!(forward.len(), 501);

    // Backward propagation from Child_42 to RootGenesis
    let backward = ImmunityEngineV1::compute_backward_propagation(&g, "Child_42", 10);
    assert_eq!(backward.len(), 2);
    assert_eq!(backward.get("Child_42").unwrap().0, 0);
    assert_eq!(backward.get(root).unwrap().0, 1);
}

// =========================================================================
// 6. Topology Boundary Limits: Clause Max (40) and Triangle Max (600)
// =========================================================================

#[test]
fn test_stress_topology_clause_and_triangle_limits() {
    let req = slots(&["alpha"]);

    // 6a. Boundary at CLAUSE_MAX (40 clauses):
    let cl_40: Vec<(String, String)> = (0..topology::CLAUSE_MAX)
        .map(|i| (format!("c{i}"), "alpha is required".to_string()))
        .collect();
    let r_40 = topology::read(&cl_40, &req);
    // 40 clauses all sharing 1 slot:
    // C(40, 3) = 40 * 39 * 38 / 6 = 9880 triangles!
    // Since 9880 > TRIANGLE_MAX (600), this will be WITHHELD due to triangles!
    assert_eq!(r_40["status"], "WITHHELD");

    // 6b. 40 disjoint clauses (no common slot, each mentions a different dummy slot)
    let cl_40_disjoint: Vec<(String, String)> = (0..topology::CLAUSE_MAX)
        .map(|i| (format!("c{i}"), format!("clause_{i} alone")))
        .collect();
    let r_40_disjoint = topology::read(&cl_40_disjoint, &req);
    assert_eq!(r_40_disjoint["status"], "OBSERVED");
    assert_eq!(r_40_disjoint["clause_count"], 40);
    assert_eq!(r_40_disjoint["betti"]["b0"], 40);
    assert_eq!(r_40_disjoint["betti"]["b1"], 0);

    // 6c. CLAUSE_MAX + 1 (41 clauses disjoint):
    let cl_41_disjoint: Vec<(String, String)> = (0..=topology::CLAUSE_MAX)
        .map(|i| (format!("c{i}"), format!("clause_{i} alone")))
        .collect();
    let r_41 = topology::read(&cl_41_disjoint, &req);
    assert_eq!(r_41["status"], "WITHHELD");

    // 6d. Triangle boundary:
    // 12 clauses sharing 1 slot: C(12, 3) = 12 * 11 * 10 / 6 = 220 triangles (< 600)
    let cl_12: Vec<(String, String)> = (0..12)
        .map(|i| (format!("c{i}"), "alpha is mandatory".to_string()))
        .collect();
    let r_12 = topology::read(&cl_12, &req);
    assert_eq!(r_12["status"], "OBSERVED");
    assert_eq!(r_12["triangles"], 220);
    assert_eq!(r_12["betti"]["b0"], 1);
    assert_eq!(r_12["betti"]["b1"], 0); // Contractible clique

    // 17 clauses sharing 1 slot: C(17, 3) = 17 * 16 * 15 / 6 = 680 triangles (> 600)
    let cl_17: Vec<(String, String)> = (0..17)
        .map(|i| (format!("c{i}"), "alpha is mandatory".to_string()))
        .collect();
    let r_17 = topology::read(&cl_17, &req);
    assert_eq!(r_17["status"], "WITHHELD");
}

// =========================================================================
// 7. Multi-Loop Topology, Disjoint Components & Odd Loop Detection
// =========================================================================

#[test]
fn test_stress_topology_multi_loop_and_odd_loop_detection() {
    // 7a. 5-cycle loop with 1 negation -> frustrated, odd loop of length 5
    let cl_5cycle = clauses(&[
        "Always mention alpha and beta.",
        "Always mention beta and gamma.",
        "Always mention gamma and delta.",
        "Always mention delta and epsilon.",
        "Mention epsilon but do not mention alpha.", // 1 negation on alpha
    ]);
    let req_5 = slots(&["alpha", "beta", "gamma", "delta", "epsilon"]);
    let r_5 = topology::read(&cl_5cycle, &req_5);

    assert_eq!(r_5["status"], "OBSERVED");
    assert_eq!(r_5["betti"]["b0"], 1);
    assert_eq!(r_5["betti"]["b1"], 1);
    assert_eq!(r_5["triangles"], 0);
    let s = &r_5["signed"];
    assert_eq!(s["class"], "nonzero");
    assert_eq!(s["frustrated"], true);
    assert_eq!(s["minus_edges"], 1);

    let loop_clauses: Vec<&str> = s["loop"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(
        loop_clauses.len(),
        5,
        "Odd loop must identify all 5 vertices"
    );

    // 7b. Even 4-cycle with 2 opposite negations -> NOT frustrated (class is zero)
    let cl_4cycle_even = clauses(&[
        "Mention alpha and beta.",
        "Mention beta and gamma.",
        "Mention gamma but avoid delta.", // negation on delta
        "Mention delta but avoid alpha.", // negation on alpha
    ]);
    let req_4 = slots(&["alpha", "beta", "gamma", "delta"]);
    let r_4 = topology::read(&cl_4cycle_even, &req_4);
    assert_eq!(r_4["status"], "OBSERVED");
    assert_eq!(r_4["betti"]["b0"], 1);
    assert_eq!(r_4["betti"]["b1"], 1);
    assert_eq!(r_4["signed"]["class"], "zero");
    assert_eq!(r_4["signed"]["frustrated"], false);
    assert_eq!(r_4["signed"]["minus_edges"], 2);
    assert_eq!(r_4["signed"]["loop"], Value::Null);

    // 7c. Two disjoint independent loops (two separate 3-cycles)
    // Component 1: clauses 0, 1, 2 sharing slots A, B, C
    // Component 2: clauses 3, 4, 5 sharing slots X, Y, Z
    let cl_two_loops = clauses(&["A B", "B C", "C A", "X Y", "Y Z", "Z X"]);
    let req_disjoint = slots(&["A", "B", "C", "X", "Y", "Z"]);
    let r_two_loops = topology::read(&cl_two_loops, &req_disjoint);
    assert_eq!(r_two_loops["status"], "OBSERVED");
    assert_eq!(
        r_two_loops["betti"]["b0"], 2,
        "Must have 2 connected components"
    );
    assert_eq!(
        r_two_loops["betti"]["b1"], 2,
        "Must have 2 independent 1-cycles (beta1 = 2)"
    );
}

// =========================================================================
// 8. Gauge Invariance under Vertex Flips
// =========================================================================

#[test]
fn test_stress_topology_gauge_invariance_under_all_vertex_flips() {
    // 4-cycle loop with 1 triangle
    let g = Graph::from_slots(
        4,
        &[vec![0, 1], vec![1, 2], vec![2, 3], vec![3, 0], vec![0, 2]],
    );
    let b = betti(&g).unwrap();
    assert_eq!(b.b0, 1);
    assert_eq!(b.b1, 2);

    let edge_count = g.edges.len();
    // Test multiple edge sign configurations
    for sign_bits in 0..(1 << edge_count) {
        let labels: Vec<bool> = (0..edge_count).map(|i| (sign_bits >> i) & 1 == 1).collect();
        let base_frust = frustration(&g, &labels).unwrap();

        // Apply every possible vertex flip combination (2^4 = 16)
        for flip_bits in 0..(1 << g.n) {
            let mut flipped = labels.clone();
            for v in 0..g.n {
                if (flip_bits >> v) & 1 == 1 {
                    flipped = vertex_flip(&g, &flipped, v);
                }
            }
            let flipped_frust = frustration(&g, &flipped).unwrap();
            assert_eq!(
                flipped_frust.class_is_nonzero(),
                base_frust.class_is_nonzero(),
                "Vertex flip must NEVER alter the cohomology class"
            );
            assert_eq!(flipped_frust.h1_dimension, base_frust.h1_dimension);
            assert!(same_class(&g, &labels, &flipped).unwrap());
        }
    }
}

// =========================================================================
// 9. Adversarial Word Boundaries, Punctuation and String Sizes
// =========================================================================

#[test]
fn test_stress_topology_adversarial_word_heuristics() {
    // Punctuation stops negation cue
    assert!(!topology::negated_near(
        "Do not rush. Alpha is fine",
        "alpha"
    ));
    assert!(!topology::negated_near(
        "Never ignore; alpha is good",
        "alpha"
    ));
    assert!(!topology::negated_near(
        "Avoid this: alpha is good",
        "alpha"
    ));
    assert!(!topology::negated_near("No! Alpha is fine", "alpha"));
    assert!(!topology::negated_near("Why not? Alpha is fine", "alpha"));
    assert!(!topology::negated_near(
        "Don't worry\nalpha is here",
        "alpha"
    ));

    // Unicode quotes
    assert!(topology::negated_near(
        "Please don\u{2019}t use alpha",
        "alpha"
    ));
    assert!(topology::negated_near(
        "Please don\u{2018}t use alpha",
        "alpha"
    ));

    // Sub-word boundary
    assert!(!topology::negated_near("Do not mention alphabet", "alpha"));
    assert!(!topology::negated_near("Do not mention betalpha", "alpha"));

    // Empty slot
    assert!(!topology::negated_near("Any text", ""));

    // Stress test: large clause (50,000 chars) with slot repeated
    let big_text = format!(
        "{} and never use alpha at the end",
        "some filler text ".repeat(3000)
    );
    assert!(topology::negated_near(&big_text, "alpha"));
}
