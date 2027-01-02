//! Slice S3: clause-slot topology. Exact integers; no float token or literal.

mod common;
use common::*;
use omega_prompt_workbench::topology::{
    self, betti, edge_labels, frustration, negated_near, odd_loop, same_class, vertex_flip, Graph,
};
use omega_prompt_workbench::{prepare::Run, receipt, trajectory};
use serde_json::{json, Value};
use std::collections::BTreeMap;

/// Hand-built 3-clause fixture, slots {x, y}: clauses 1-2 share x, 2-3 share y,
/// 3-1 share nothing. Vertices are 0, 1, 2.
fn path3() -> Graph {
    Graph::from_slots(3, &[vec![0, 1], vec![1, 2]])
}

/// The same plus a slot z shared by clauses 3 and 1, with no triangle (the three
/// pairs share three different slots).
fn loop3() -> Graph {
    Graph::from_slots(3, &[vec![0, 1], vec![1, 2], vec![0, 2]])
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

// ------------------------------------------------------------------ S3 (a)-(e)

#[test]
fn s3a_two_slots_on_three_clauses_give_b0_1_and_b1_0() {
    let g = path3();
    assert_eq!(g.edges, vec![(0, 1), (1, 2)]);
    assert!(g.triangles.is_empty());
    let b = betti(&g).unwrap();
    assert_eq!((b.b0, b.b1, b.b2_terminal), (1, 0, 0));
    assert!(!b.has_torsion);
    assert_eq!(g.components(), vec![vec![0, 1, 2]]);
    // Clauses 3 and 1 share nothing: no edge between vertices 0 and 2.
    assert!(!g.edges.contains(&(0, 2)));
}

#[test]
fn s3b_a_third_shared_slot_without_a_triangle_gives_b1_1() {
    let g = loop3();
    assert_eq!(g.edges, vec![(0, 1), (0, 2), (1, 2)]);
    assert!(
        g.triangles.is_empty(),
        "three different slots are not a common slot"
    );
    let b = betti(&g).unwrap();
    assert_eq!((b.b0, b.b1, b.b2_terminal), (1, 1, 0));
    // Three clauses that all mention ONE slot are filled, and the loop closes.
    let filled = Graph::from_slots(3, &[vec![0, 1, 2]]);
    assert_eq!(filled.triangles, vec![(0, 1, 2)]);
    let b = betti(&filled).unwrap();
    assert_eq!((b.b0, b.b1, b.b2_terminal), (1, 0, 0));
    // Clauses that share nothing are separate components.
    let apart = Graph::from_slots(3, &[vec![0, 1]]);
    let b = betti(&apart).unwrap();
    assert_eq!((b.b0, b.b1), (2, 0));
    assert_eq!(apart.components(), vec![vec![0, 1], vec![2]]);
}

#[test]
fn s3c_signed_loop_plus_plus_minus_is_a_nonzero_class_and_plus_minus_minus_is_zero() {
    let g = loop3();
    // Edge order is (0,1), (0,2), (1,2). Around the loop 0-1, 1-2, 2-0.
    let pmm = [false, true, true]; // 0-1 +, 1-2 -, 2-0 -
    let ppm = [false, true, false]; // 0-1 +, 1-2 +, 2-0 -
    let f = frustration(&g, &ppm).unwrap();
    assert!(f.class_is_nonzero());
    assert!(
        f.is_cocycle,
        "no triangle is filled, so every 1-cochain is a cocycle"
    );
    assert!(!f.is_coboundary);
    assert_eq!(f.h1_dimension, 1);
    let loop_ids = odd_loop(&g, &ppm).expect("a frustrated loop is shown");
    assert_eq!(loop_ids.len(), 3);
    let mut sorted = loop_ids.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, vec![0, 1, 2]);

    let f = frustration(&g, &pmm).unwrap();
    assert!(!f.class_is_nonzero());
    assert!(f.is_coboundary && f.is_cocycle);
    assert_eq!(odd_loop(&g, &pmm), None);
    // All plus is zero too; all minus (three) is odd.
    assert!(!frustration(&g, &[false, false, false])
        .unwrap()
        .class_is_nonzero());
    assert!(frustration(&g, &[true, true, true])
        .unwrap()
        .class_is_nonzero());
}

#[test]
fn s3d_a_vertex_flip_never_changes_the_class_and_an_edge_flip_does() {
    // A graph with a loop, a filled triangle and a pendant clause.
    let g = Graph::from_slots(5, &[vec![0, 1, 2], vec![2, 3], vec![3, 0], vec![3, 4]]);
    assert_eq!(g.triangles, vec![(0, 1, 2)]);
    let b = betti(&g).unwrap();
    assert_eq!((b.b0, b.b1), (1, 1));
    let n = g.edges.len();
    // Every sign pattern of the loop edges, every set of vertex flips.
    for bits in 0u32..(1 << n) {
        let labels: Vec<bool> = (0..n).map(|i| bits >> i & 1 == 1).collect();
        let base = frustration(&g, &labels).unwrap();
        for flips in 0u32..(1 << g.n) {
            let mut flipped = labels.clone();
            for v in 0..g.n {
                if flips >> v & 1 == 1 {
                    flipped = vertex_flip(&g, &flipped, v);
                }
            }
            let f = frustration(&g, &flipped).unwrap();
            assert_eq!(
                f.is_coboundary, base.is_coboundary,
                "labels {labels:?} flips {flips}"
            );
            assert_eq!(f.is_cocycle, base.is_cocycle);
            assert_eq!(f.h1_dimension, base.h1_dimension);
            assert!(same_class(&g, &labels, &flipped).unwrap());
            assert_eq!(odd_loop(&g, &flipped).is_some(), base.class_is_nonzero());
        }
    }
    // The flip really changes the labels (so the test is not vacuous) ...
    let l = [false, true, false];
    let g3 = loop3();
    let flipped = vertex_flip(&g3, &l, 0);
    assert_ne!(flipped, l);
    assert_eq!(flipped, vec![true, false, false]);
    // ... while an edge flip moves the class.
    let mut edge = l.to_vec();
    edge[0] = !edge[0];
    assert_ne!(
        frustration(&g3, &edge).unwrap().class_is_nonzero(),
        frustration(&g3, &l).unwrap().class_is_nonzero()
    );
    assert!(!same_class(&g3, &l, &edge).unwrap());
}

#[test]
fn s3e_no_float_token_or_literal_in_the_new_code() {
    let f6 = concat!("f", "64");
    let f3 = concat!("f", "32");
    for (name, src) in [
        (
            "src/topology.rs",
            include_str!("../../omega_prompt_workbench/src/topology.rs"),
        ),
        (
            "../tests/omega_prompt_workbench/topology.rs",
            include_str!("topology.rs"),
        ),
    ] {
        assert!(!src.contains(f6), "{name} has a 64-bit float token");
        assert!(!src.contains(f3), "{name} has a 32-bit float token");
    }
    // No float literal in the module: a digit run, a dot, a digit run.
    let re = regex::Regex::new(r"\b[0-9]+\.[0-9]+\b").unwrap();
    assert!(!re.is_match(include_str!("../../omega_prompt_workbench/src/topology.rs")));
    // The numbers in the reading are JSON integers.
    let r = topology::read(&clauses(&["alpha beta", "beta"]), &slots(&["beta"]));
    assert!(r["betti"]["b0"].is_u64() && r["betti"]["b1"].is_u64());
    assert_eq!(r["numeric_kind"], topology::NUMERIC_KIND);
}

// ------------------------------------------------------------------ reading texts

#[test]
fn s3_negation_is_a_word_heuristic_near_the_slot() {
    assert!(!negated_near("Mention alpha and beta.", "alpha"));
    assert!(negated_near("Do not mention alpha.", "alpha"));
    assert!(negated_near("Never use alpha here", "alpha"));
    assert!(negated_near("Please don't quote alpha", "alpha"));
    assert!(negated_near("Please don\u{2019}t quote alpha", "alpha"));
    // A comma ends the piece; a cue further than the window does not count.
    assert!(!negated_near("Do not rush, alpha is fine", "alpha"));
    assert!(!negated_near("not one two three four alpha", "alpha"));
    // A sub-word is not the slot.
    assert!(!negated_near("Do not use alphabet", "alpha"));
    assert!(!negated_near("anything", ""));
}

#[test]
fn s3_a_text_loop_with_one_negation_is_frustrated_and_the_loop_is_shown() {
    let cl = clauses(&[
        "Always mention alpha and beta.",
        "Always mention beta and gamma.",
        "Mention gamma but do not mention alpha.",
    ]);
    let r = topology::read(&cl, &slots(&["alpha", "beta", "gamma"]));
    assert_eq!(r["status"], "OBSERVED");
    assert_eq!(r["betti"]["b0"], 1);
    assert_eq!(r["betti"]["b1"], 1);
    assert_eq!(r["triangles"], 0);
    assert_eq!(r["components"], json!([["c0", "c1", "c2"]]));
    assert_eq!(r["components_agree_with_b0"], true);
    let s = &r["signed"];
    assert_eq!(s["class"], "nonzero");
    assert_eq!(s["frustrated"], true);
    assert_eq!(s["minus_edges"], 1);
    assert_eq!(s["evidence_status"], "prompt_only");
    assert_eq!(s["arithmetic_status"], "host_checked");
    let l: Vec<&str> = s["loop"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    assert_eq!(l.len(), 3);
    let signs: Vec<&str> = r["edges"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| e["sign"].as_str().unwrap())
        .collect();
    assert_eq!(signs, ["+", "-", "+"]); // c0-c1 beta, c0-c2 alpha, c1-c2 gamma

    // Negating gamma in the third clause as well: two minus edges, consistent.
    let cl = clauses(&[
        "Always mention alpha and beta.",
        "Always mention beta and gamma.",
        "Do not mention gamma or alpha.",
    ]);
    let r = topology::read(&cl, &slots(&["alpha", "beta", "gamma"]));
    assert_eq!(r["signed"]["class"], "zero");
    assert_eq!(r["signed"]["minus_edges"], 2);
    assert_eq!(r["signed"]["loop"], Value::Null);
}

#[test]
fn s3_a_pair_that_disagrees_on_one_of_two_shared_slots_has_a_minus_edge() {
    let g = Graph::from_slots(2, &[vec![0, 1], vec![0, 1]]);
    assert_eq!(g.edges, vec![(0, 1)]);
    let neg = |a: bool, b: bool| -> Vec<BTreeMap<usize, bool>> {
        vec![
            BTreeMap::from([(0, false), (1, a)]),
            BTreeMap::from([(0, false), (1, b)]),
        ]
    };
    assert_eq!(edge_labels(&g, &neg(false, false)), vec![false]);
    assert_eq!(edge_labels(&g, &neg(true, true)), vec![false]);
    assert_eq!(edge_labels(&g, &neg(true, false)), vec![true]);
}

#[test]
fn s3_no_clauses_and_too_many_clauses_are_said_not_read_as_zero() {
    let r = topology::read(&[], &slots(&["a"]));
    assert_eq!(r["status"], "NO_CLAUSES");
    assert_eq!(r["display"], "no clauses");
    assert!(r.get("betti").is_none());
    let many: Vec<(String, String)> = (0..topology::CLAUSE_MAX + 1)
        .map(|i| (format!("c{i}"), "alpha".to_owned()))
        .collect();
    let r = topology::read(&many, &slots(&["alpha"]));
    assert_eq!(r["status"], "WITHHELD");
    assert!(r.get("betti").is_none());
    // Clauses that mention no slot are isolated vertices: b0 is their number.
    let r = topology::read(&clauses(&["one", "two"]), &slots(&["zzz"]));
    assert_eq!(
        (r["betti"]["b0"].as_u64(), r["betti"]["b1"].as_u64()),
        (Some(2), Some(0))
    );
    assert_eq!(r["components"], json!([["c0"], ["c1"]]));
    // No required slots at all: same.
    let r = topology::read(&clauses(&["one", "two", "three"]), &[]);
    assert_eq!(r["betti"]["b0"], 3);
}

// ------------------------------------------------------------------ the recorded seed

#[test]
fn s3_the_reading_on_the_recorded_seed() {
    let t = trajectory::of_run(&supplier());
    let top = &t["points"][0]["topology"];
    assert_eq!(top["schema"], topology::SCHEMA);
    assert_eq!(top["status"], "OBSERVED");
    assert_eq!(top["clause_count"], 5);
    // Every required slot of the seed is mentioned by exactly one clause.
    assert_eq!(top["edges"], json!([]));
    assert_eq!(top["triangles"], 0);
    assert_eq!(top["betti"]["b0"], 5);
    assert_eq!(top["betti"]["b1"], 0);
    assert_eq!(top["betti"]["b2_terminal"], 0);
    assert_eq!(top["betti"]["source"], "omega_homology::exact_betti");
    assert_eq!(
        top["components"],
        json!([["c0"], ["c1"], ["c2"], ["c3"], ["c4"]])
    );
    assert_eq!(top["components_agree_with_b0"], true);
    assert_eq!(top["signed"]["class"], "zero");
    assert_eq!(top["signed"]["frustrated"], false);
    assert_eq!(top["signed"]["f2_h1_dimension"], 0);
    assert_eq!(top["signed"]["loop"], Value::Null);
    let by_slot: BTreeMap<&str, Vec<&str>> = top["slots"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            (
                s["slot"].as_str().unwrap(),
                s["clauses"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|c| c.as_str().unwrap())
                    .collect(),
            )
        })
        .collect();
    assert_eq!(by_slot["100 laptops"], ["c0"]);
    assert_eq!(by_slot["A"], ["c1"]);
    assert_eq!(by_slot["B"], ["c2"]);
    assert_eq!(by_slot["14 days"], ["c3"]);
    assert!(top["no_verdict"].as_str().unwrap().contains("no verdict"));
    // The template point is read too (its lines, not the leaves).
    let tp = &t["points"][1]["topology"];
    assert_eq!(tp["status"], "OBSERVED");
    assert_eq!(tp["betti"]["b0"], 21);
    assert_eq!(tp["betti"]["b1"], 0);
    assert_eq!(tp["betti"]["b2_terminal"], 1);
    assert_eq!(tp["triangles"], 4);
}

#[test]
fn s3_a_big_clique_is_read_exactly_and_over_the_cap_is_withheld() {
    let text = vec![SUPPLIER_SEED; 16].join("\n");
    let cl: Vec<(String, String)> = text
        .split('\n')
        .enumerate()
        .map(|(i, t)| (format!("c{i}"), t.to_owned()))
        .collect();
    let req: Vec<String> = supplier()
        .family
        .facts
        .iter()
        .map(|f| f.text.clone())
        .collect();
    // 16 lines of the whole seed: each slot is mentioned by all 16: C(16,3) = 560
    // triangles per slot, in one clique, so still inside the cap and exact.
    let r = topology::read(&cl, &req);
    assert_eq!(r["status"], "OBSERVED");
    assert_eq!(r["betti"]["b0"], 1);
    assert_eq!(r["betti"]["b1"], 0);
    assert_eq!(r["triangles"], 560);
    // One line per sentence is 80 clauses: over the cap.
    let sentences: Vec<(String, String)> =
        (0..80).map(|i| (format!("c{i}"), "A".to_owned())).collect();
    assert_eq!(topology::read(&sentences, &req)["status"], "WITHHELD");
}

#[test]
fn s3_the_topology_rides_on_the_run_and_the_receipt_and_decides_nothing() {
    let run = supplier();
    let wire = run.to_wire_value();
    let p0 = &wire["trajectory"]["points"][0];
    assert_eq!(p0["topology"]["betti"]["b0"], 5);
    let r = receipt(&run);
    assert_eq!(
        r["trajectory"]["points"][0]["topology"],
        json!({"status": "OBSERVED", "b0": 5, "b1": 0, "class": "zero", "frustrated": false,
               "evidence_status": "prompt_only"})
    );
    // Each recorded seed clause mentions a different slot. Reload the stored
    // input and verify the five singleton components before comparing the runs.
    let stored = serde_json::to_vec(&run.to_store_value()).unwrap();
    let restored = Run::from_store_value(&serde_json::from_slice(&stored).unwrap()).unwrap();
    let replay = trajectory::of_run(&restored);
    let topology = &replay["points"][0]["topology"];
    assert_eq!(
        topology["components"],
        json!([["c0"], ["c1"], ["c2"], ["c3"], ["c4"]])
    );
    assert_eq!(topology["edges"], json!([]));
    let t = trajectory::of_run(&run);
    assert_eq!(replay, t);
    // The verdict, gates and healthier list never mention the topology.
    for p in t["points"].as_array().unwrap() {
        assert!(!p["verdict"].to_string().contains("topology"));
        assert!(!p["gates"].to_string().contains("topology"));
        assert!(!p["verdict"].to_string().contains("frustrat"));
    }
    assert!(!t["healthier_points"].to_string().contains("topology"));
}
