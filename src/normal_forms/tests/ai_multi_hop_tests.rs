//! Slice 4 falsifying tests: multi-hop composition and the AI/RAG/MCP
//! pipeline.
//! Invariant: token conservation is exact; a protected determinant drop
//! forces Reject; ASRF self-reference forces Refuse; a tampered ledger
//! refuses verification; watermarks never regress.

use normal_forms::ai::{
    coda_mur_projection, evaluate_obnf_projection_collision, evaluate_wdnf_candidate_cut,
    run_rag_mcp_pipeline, tokenize_whitespace, ContextChunk,
};
use normal_forms::composition::ledger::{build_sealed_loss_ledger, CODA_MUR_TRIGGER_ID};
use normal_forms::composition::multi_hop::{
    certificate_is_evidence_only, paid_revenue_agrees, project_and_rejoin, transport_hop,
    verify_multi_hop, WatermarkTracker,
};
use normal_forms::contracts::AuthorityEffect;
use normal_forms::domain::forms::AsrfStep;
use normal_forms::domain::freshness::{FreshnessPacket, ObserverSpec};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

fn row(id: &str, keep: &str, drop: &str) -> serde_json::Map<String, serde_json::Value> {
    let mut m = serde_json::Map::new();
    m.insert("id".to_string(), json!(id));
    m.insert("keep".to_string(), json!(keep));
    m.insert("dropme".to_string(), json!(drop));
    m
}

fn chunks() -> Vec<ContextChunk> {
    vec![
        ContextChunk {
            chunk_id: "c1".to_string(),
            tokens: tokenize_whitespace("a b c d"),
            protected_determinants: vec![],
        },
        ContextChunk {
            chunk_id: "c2".to_string(),
            tokens: tokenize_whitespace("e f"),
            protected_determinants: vec![],
        },
    ]
}

fn asrf_ok() -> AsrfStep {
    AsrfStep {
        producer: "p".to_string(),
        evaluator: "e".to_string(),
        caller_hash: "h1".to_string(),
        target_content_hash: "h2".to_string(),
        depth: 1,
        max_depth: 3,
        edges: vec![],
    }
}

fn observer() -> ObserverSpec {
    ObserverSpec {
        observer_id: "o1".to_string(),
        max_lag_seconds: 60,
        authorized_scopes: vec!["scope-a".to_string()],
    }
}

fn packet() -> FreshnessPacket {
    FreshnessPacket {
        replica_lag_seconds: Some(10),
        packet_scope: "scope-a".to_string(),
    }
}

#[test]
fn wdnf_cut_and_obnf_collision() {
    // Invariant: WDNF keeps witnessed tokens; OBNF detects a collision only
    // when distinct sources share a projection.
    let tokens = tokenize_whitespace("plain key:value other");
    let receipt = evaluate_wdnf_candidate_cut(&tokens);
    assert_eq!(receipt.kept, vec!["key:value".to_string()]);
    assert_eq!(receipt.cut.len(), 2);
    assert!(evaluate_obnf_projection_collision(&[
        ("a".to_string(), "x".to_string()),
        ("b".to_string(), "x".to_string()),
    ]));
    assert!(!evaluate_obnf_projection_collision(&[
        ("a".to_string(), "x".to_string()),
        ("b".to_string(), "y".to_string()),
    ]));
}

#[test]
fn coda_mur_token_conservation_and_protected_drop_reject() {
    // Invariant: retained + truncated == source, exactly.
    let rows = vec![row("1", "k", "d")];
    let protected: BTreeSet<String> = BTreeSet::new();
    let receipt = coda_mur_projection(&rows, &["dropme".to_string()], &chunks(), 3, 1, &protected)
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        receipt.retained_tokens + receipt.truncated_tokens,
        receipt.source_tokens
    );
    assert_eq!(receipt.source_tokens, 6);
    assert_eq!(receipt.retained_tokens, 3);

    // Negative control: erasing a protected determinant forces Reject.
    let mut protected2 = BTreeSet::new();
    protected2.insert("dropme".to_string());
    let refused = coda_mur_projection(&rows, &["dropme".to_string()], &chunks(), 3, 1, &protected2);
    assert!(refused.is_err());
    if let Err(r) = refused {
        assert_eq!(r.code, "PROTECTED_DETERMINANT_DROPPED");
    }
}

#[test]
fn rag_mcp_pipeline_end_to_end_and_asrf_refusal() {
    // Invariant: the pipeline returns a receipt with AuthorityEffect::None;
    // ASRF self-evaluation aborts it with a refusal.
    let rows = vec![row("1", "k", "d")];
    let protected = BTreeSet::new();
    let receipt = run_rag_mcp_pipeline(
        "plain key:value",
        &[("a".to_string(), "x".to_string())],
        &rows,
        &["dropme".to_string()],
        &chunks(),
        3,
        2,
        &protected,
        &asrf_ok(),
        &observer(),
        &packet(),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(receipt.authority_effect, AuthorityEffect::None);
    assert_eq!(
        receipt.coda.retained_tokens + receipt.coda.truncated_tokens,
        receipt.coda.source_tokens
    );

    let mut bad = asrf_ok();
    bad.evaluator = bad.producer.clone();
    let refused = run_rag_mcp_pipeline(
        "plain key:value",
        &[("a".to_string(), "x".to_string())],
        &rows,
        &["dropme".to_string()],
        &chunks(),
        3,
        2,
        &protected,
        &bad,
        &observer(),
        &packet(),
    );
    assert!(refused.is_err());

    // Negative control: an unauthorized observer scope refuses.
    let mut bad_packet = packet();
    bad_packet.packet_scope = "scope-x".to_string();
    let refused2 = run_rag_mcp_pipeline(
        "plain key:value",
        &[("a".to_string(), "x".to_string())],
        &rows,
        &["dropme".to_string()],
        &chunks(),
        3,
        2,
        &protected,
        &asrf_ok(),
        &observer(),
        &bad_packet,
    );
    assert!(refused2.is_err());
}

#[test]
fn multi_hop_watermark_ledger_and_examples() {
    // Invariant: watermarks are monotone; tampered ledgers refuse; transport
    // erases exactly the named attributes; examples agree on terms.
    let mut tracker = WatermarkTracker::default();
    assert!(tracker.advance("s", 10).is_ok());
    assert!(tracker.advance("s", 10).is_ok());
    assert!(tracker.advance("s", 9).is_err());

    let rows = vec![row("1", "k1", "d1"), row("2", "k2", "d2")];
    let (kept, ledger) =
        transport_hop(&rows, &["dropme".to_string()], "id").unwrap_or_else(|e| panic!("{e}"));
    assert!(kept
        .iter()
        .all(|r| !r.contains_key("dropme") && r.contains_key("keep")));
    let receipt = verify_multi_hop(&ledger, 2, 2).unwrap_or_else(|e| panic!("{e}"));
    assert!(receipt.ledger_verified);
    assert_eq!(receipt.authority_effect, AuthorityEffect::None);

    // Tamper control: mutating a sealed ledger entry breaks verification.
    let mut tampered = build_sealed_loss_ledger(&["dropme"], &rows, "id", CODA_MUR_TRIGGER_ID)
        .unwrap_or_else(|e| panic!("{e}"));
    if let Some(entry) = tampered.entries.first_mut() {
        entry.row_key = "tampered".to_string();
    }
    assert!(verify_multi_hop(&tampered, 1, 1).is_err());
    // Hop-count mismatch refuses even with a valid ledger.
    assert!(verify_multi_hop(&ledger, 1, 2).is_err());

    // Projection hop: a row missing the key refuses.
    let mut good = BTreeMap::new();
    good.insert("id".to_string(), "1".to_string());
    good.insert("keep".to_string(), "k".to_string());
    good.insert("extra".to_string(), "x".to_string());
    let projected =
        project_and_rejoin(&[good], "id", &["keep".to_string()]).unwrap_or_else(|e| panic!("{e}"));
    assert!(!projected[0].contains_key("extra"));
    let bad: BTreeMap<String, String> = BTreeMap::new();
    assert!(project_and_rejoin(&[bad], "id", &[]).is_err());

    // Worked examples.
    let payments = vec![("north".to_string(), 10), ("north".to_string(), 5)];
    let mut claimed = BTreeMap::new();
    claimed.insert("north".to_string(), 15);
    assert!(paid_revenue_agrees(&payments, &claimed).unwrap_or(false));
    claimed.insert("north".to_string(), 14);
    assert!(!paid_revenue_agrees(&payments, &claimed).unwrap_or(false));
    assert_eq!(
        certificate_is_evidence_only(false),
        "EVIDENCE_ONLY_UNVERIFIED"
    );
    assert_eq!(certificate_is_evidence_only(true), "BOUND");
}
