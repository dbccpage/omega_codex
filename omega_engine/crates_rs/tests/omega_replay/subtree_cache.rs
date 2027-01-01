//! SH-09a acceptance: leaf edits reuse cached siblings with an exact count,
//! an edit feeding every later node is "full re-run, reuse 0", and a changed
//! binary digest invalidates every entry.

use omega_replay::subtree_cache::{
    plan_edit, NodeAction, NodeEdit, ReuseKind, RunNode, SubtreeCache, Uncacheable, CLAIM_LIMIT,
};
use omega_types::execution_record::{
    BuildRef, ExecutionRecord, RecordMetadata, ReplayMaterialRef, UnixSeconds, NOT_RETAINED, RECORD_SCHEMA,
};
use serde_json::json;

const BIN_A: &str = "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const BIN_B: &str = "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

fn digest(tag: &str, n: usize) -> String {
    let hex = format!("{tag}{n}");
    format!("sha256:{:0>64}", hex.bytes().map(|b| format!("{:x}", b % 16)).collect::<String>())
}

fn record(n: usize, binary: Option<&str>) -> ExecutionRecord {
    let input = digest("i", n);
    let output = digest("o", n);
    ExecutionRecord {
        schema: RECORD_SCHEMA.into(),
        run_id: format!("run/{n}"),
        operation: Some("solve".into()),
        declaration_digest: Some(digest("c", n)),
        operator: None,
        input_sha256: input.clone(),
        instance_sha256: None,
        build: match binary {
            Some(b) => BuildRef::bound(b.into(), digest("att", 0), digest("man", 0)),
            None => BuildRef::unbound(None, "test"),
        },
        accepted_limits: json!({}),
        steps: vec![],
        output_sha256: output.clone(),
        outcome: json!({"kind": "Resolved"}),
        replay: ReplayMaterialRef {
            retention: "RETAINED".into(),
            input_bytes: input,
            command_bytes: None,
            output_bytes: output,
        },
        metadata: RecordMetadata { wall_start: UnixSeconds(0), wall_end: UnixSeconds(0) },
    }
}

/// n0 is the root; n1..n4 each read n0 only (siblings); n5 reads n1.
fn fan_run() -> Vec<RunNode> {
    let reads: [&[usize]; 6] = [&[], &[0], &[0], &[0], &[0], &[1]];
    reads
        .iter()
        .enumerate()
        .map(|(n, r)| RunNode {
            record: record(n, Some(BIN_A)),
            reads: r.to_vec(),
        })
        .collect()
}

/// A chain n0 -> n1 -> n2 -> n3: each node feeds every later node.
fn chain_run() -> Vec<RunNode> {
    (0..4)
        .map(|n| RunNode {
            record: record(n, Some(BIN_A)),
            reads: if n == 0 { vec![] } else { vec![n - 1] },
        })
        .collect()
}

fn cache_of(run: &[RunNode]) -> SubtreeCache {
    SubtreeCache::from_records(run.iter().map(|n| &n.record)).expect("cache")
}

fn contract_edit(node: usize) -> NodeEdit {
    NodeEdit {
        node,
        contract_digest: Some(digest("edited", node)),
        input_digest: None,
    }
}

#[test]
fn leaf_edit_reuses_every_cached_sibling_with_exact_count() {
    let run = fan_run();
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(3), BIN_A).expect("plan");
    assert_eq!(receipt.kind, ReuseKind::PartialReuse);
    assert_eq!(receipt.nodes[3], NodeAction::RerunEdited);
    // n0, n1, n2 precede the edit and are kept; n4 and n5 are reused.
    assert_eq!((receipt.kept, receipt.reused, receipt.rerun), (3, 2, 1));
    assert_eq!(receipt.summary, "partial re-run, reuse 2");
    assert_eq!(
        receipt.nodes[4],
        NodeAction::Reused {
            output_sha256: digest("o", 4)
        }
    );
    assert_eq!(receipt.claim_limit, CLAIM_LIMIT);
}

#[test]
fn edit_with_a_dependent_reruns_the_dependent_and_reuses_the_rest() {
    let run = fan_run();
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(1), BIN_A).expect("plan");
    assert_eq!(receipt.nodes[5], NodeAction::RerunUpstream { via: 1 });
    assert_eq!((receipt.kept, receipt.reused, receipt.rerun), (1, 3, 2));
}

#[test]
fn edit_feeding_every_later_node_is_full_rerun_reuse_zero() {
    let run = chain_run();
    for node in [0, 1] {
        let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(node), BIN_A).expect("plan");
        assert_eq!(receipt.kind, ReuseKind::FullRerun, "node {node}");
        assert_eq!(receipt.summary, "full re-run, reuse 0");
        assert_eq!(receipt.reused, 0);
        assert_eq!(receipt.kept, node as u64);
    }
    // The root of the fan also feeds every later node.
    let fan = fan_run();
    let receipt = plan_edit(&fan, &cache_of(&fan), &contract_edit(0), BIN_A).expect("plan");
    assert_eq!(receipt.kind, ReuseKind::FullRerun);
    assert_eq!((receipt.kept, receipt.reused, receipt.rerun), (0, 0, 6));
}

#[test]
fn changed_binary_invalidates_every_entry() {
    let run = fan_run();
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(3), BIN_B).expect("plan");
    assert_eq!(receipt.kind, ReuseKind::BinaryChanged);
    assert_eq!((receipt.kept, receipt.reused, receipt.rerun), (0, 0, 6));
    assert!(receipt.nodes.iter().all(NodeAction::reruns));
}

#[test]
fn uncacheable_records_never_reuse() {
    let mut run = fan_run();
    run[4].record.replay.retention = NOT_RETAINED.into();
    run[2].record.declaration_digest = None;
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(1), BIN_A).expect("plan");
    assert_eq!(
        receipt.nodes[4],
        NodeAction::RerunUncacheable {
            reason: Uncacheable::NotRetained
        }
    );
    assert_eq!(
        receipt.nodes[2],
        NodeAction::RerunUncacheable {
            reason: Uncacheable::NoContractDigest
        }
    );
    assert_eq!(receipt.reused, 1);
}

#[test]
fn an_unbound_build_is_uncacheable_and_counts_as_a_binary_change() {
    let mut run = fan_run();
    run[4].record = record(4, None);
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(3), BIN_A).expect("plan");
    assert_eq!(receipt.kind, ReuseKind::BinaryChanged);
    assert_eq!(
        receipt.nodes[4],
        NodeAction::RerunUncacheable {
            reason: Uncacheable::NoBinaryDigest
        }
    );
}

#[test]
fn refusals_are_typed() {
    let run = fan_run();
    let cache = cache_of(&run);
    let empty = NodeEdit {
        node: 2,
        contract_digest: Some(digest("c", 2)),
        input_digest: Some(digest("i", 2)),
    };
    assert_eq!(plan_edit(&run, &cache, &empty, BIN_A).unwrap_err().code, "EDIT_EMPTY");
    assert_eq!(
        plan_edit(&run, &cache, &contract_edit(9), BIN_A).unwrap_err().code,
        "EDIT_NODE_UNKNOWN"
    );
    let mut cyclic = fan_run();
    cyclic[1].reads = vec![2];
    assert_eq!(
        plan_edit(&cyclic, &cache, &contract_edit(1), BIN_A).unwrap_err().code,
        "RUN_NOT_TOPOLOGICAL"
    );
    let mut conflicting = record(1, Some(BIN_A));
    conflicting.output_sha256 = digest("o", 99);
    let mut c = cache.clone();
    assert_eq!(c.insert(&conflicting).unwrap_err().code, "CACHE_KEY_CONFLICT");
}

#[test]
fn receipt_serializes_with_integer_counts_only() {
    let run = fan_run();
    let receipt = plan_edit(&run, &cache_of(&run), &contract_edit(3), BIN_A).expect("plan");
    let text = serde_json::to_string(&receipt).expect("json");
    let value: serde_json::Value = serde_json::from_str(&text).expect("parse");
    for field in ["kept", "reused", "rerun"] {
        assert!(value[field].is_u64(), "{field}");
    }
}
