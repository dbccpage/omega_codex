//! Slice 4 falsifying tests: AI/RAG/MCP pipeline (structured WDNF cut,
//! structured OBNF collision, CODA_MUR token conservation & protected
//! determinant checks, ASRF guard, observer freshness gate) and multi-hop
//! composition (lossless projection/rejoin, watermarks, sealed loss ledger,
//! worked examples).

use normal_forms::ai::{
    coda_mur_projection, evaluate_obnf_projection_collision, evaluate_wdnf_candidate_cut,
    run_rag_mcp_pipeline, ContextChunk, RagMcpPipelineInput,
};
use normal_forms::composition::ledger::{build_sealed_loss_ledger, Row, CODA_MUR_TRIGGER_ID};
use normal_forms::composition::multi_hop::{
    certificate_is_evidence_only, paid_revenue_agrees, project_and_rejoin, transport_hop,
    verify_multi_hop, CertificateBindingStatus, WatermarkTracker,
};
use normal_forms::contracts::{AuthorityEffect, CanonicalTerminal};
use normal_forms::domain::forms::AsrfStep;
use normal_forms::domain::freshness::{FreshnessPacket, ObserverSpec};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

fn row(id: &str, keep: &str, dropme: &str) -> Row {
    let mut m = Row::new();
    m.insert("id".to_string(), Value::String(id.to_string()));
    m.insert("keep".to_string(), Value::String(keep.to_string()));
    m.insert("dropme".to_string(), Value::String(dropme.to_string()));
    m
}

fn chunks() -> Vec<ContextChunk> {
    vec![
        ContextChunk {
            chunk_id: "c1".to_string(),
            tokens: vec!["a".to_string(), "b".to_string(), "c".to_string(), "d".to_string()],
            protected_determinants: vec!["det1".to_string()],
        },
        ContextChunk {
            chunk_id: "c2".to_string(),
            tokens: vec!["e".to_string(), "f".to_string()],
            protected_determinants: vec!["det2".to_string()],
        },
    ]
}

fn asrf_ok() -> AsrfStep {
    AsrfStep {
        producer: "p1".to_string(),
        evaluator: "e1".to_string(),
        caller_hash: "h1".to_string(),
        target_content_hash: "h2".to_string(),
        depth: 0,
        max_depth: 2,
        edges: Vec::new(),
    }
}

fn observer() -> ObserverSpec {
    ObserverSpec {
        observer_id: "o1".to_string(),
        max_lag_seconds: 10,
        authorized_scopes: vec!["scope-a".to_string()],
    }
}

fn packet() -> FreshnessPacket {
    FreshnessPacket {
        replica_lag_seconds: Some(3),
        packet_scope: "scope-a".to_string(),
    }
}

#[test]
fn wdnf_cut_and_obnf_collision_enforce_level00_laws() {
    let c1 = row("c1", "alpha", "d1");
    let c2 = row("c2", "beta", "d2");
    let c1_same = row("c2", "alpha", "d1");

    // Support floor < 2 refuses.
    let sub = evaluate_wdnf_candidate_cut(std::slice::from_ref(&c1), "id", &["keep".to_string()], None, true);
    assert!(matches!(sub, Err(r) if r.code == "SubsingletonCollapseRefusal"));

    // Undeclared irreflexivity refuses.
    let noirr =
        evaluate_wdnf_candidate_cut(&[c1.clone(), c2.clone()], "id", &["keep".to_string()], None, false);
    assert!(matches!(noirr, Err(r) if r.code == "RequireIrreflexivityDeclaration"));

    // Self-difference rejects.
    let selfp = evaluate_wdnf_candidate_cut(
        &[c1.clone(), c2.clone()],
        "id",
        &["keep".to_string()],
        Some(&[("c1".to_string(), "c1".to_string())]),
        true,
    );
    assert!(matches!(selfp, Err(r) if r.code == "IrreflexivityViolation"));

    // Ghost distinction rejects.
    let ghost = evaluate_wdnf_candidate_cut(
        &[c1.clone(), c1_same.clone()],
        "id",
        &["keep".to_string()],
        Some(&[("c1".to_string(), "c2".to_string())]),
        true,
    );
    assert!(matches!(ghost, Err(r) if r.code == "GhostDistinctionViolation"));

    // Valid witnessed pair admits.
    let ok = evaluate_wdnf_candidate_cut(
        &[c1.clone(), c2.clone()],
        "id",
        &["keep".to_string()],
        Some(&[("c2".to_string(), "c1".to_string())]),
        true,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(ok.normalized_pairs, vec![("c1".to_string(), "c2".to_string())]);
    assert_eq!(ok.terminal, CanonicalTerminal::Preserve);

    // OBNF: empty protected list refuses; collision on protected rejects; non-key collision preserves.
    assert!(matches!(
        evaluate_obnf_projection_collision(&[c1.clone(), c2.clone()], "id", &["keep".to_string()], &[]),
        Err(r) if r.code == "RequireProtectedLawDeclaration"
    ));
    assert!(matches!(
        evaluate_obnf_projection_collision(
            &[c1.clone(), c1_same],
            "id",
            &["id".to_string(), "keep".to_string()],
            &["keep".to_string()]
        ),
        Err(r) if r.code == "PromoteToObstruction"
    ));
    let mut c2_same_drop = row("c2", "beta", "d1");
    c2_same_drop.insert("keep".to_string(), Value::String("beta".to_string()));
    let adm = evaluate_obnf_projection_collision(
        &[c1, c2_same_drop],
        "id",
        &["id".to_string(), "dropme".to_string()],
        &["id".to_string()],
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(adm.terminal, CanonicalTerminal::Preserve);
    assert_eq!(adm.colliding_pairs, vec![("c1".to_string(), "c2".to_string())]);
}

#[test]
fn coda_mur_token_conservation_collision_and_protected_drop_reject() {
    let rows = vec![row("1", "k", "d")];
    let protected: BTreeSet<String> = BTreeSet::new();
    let receipt =
        coda_mur_projection(&rows, &["dropme".to_string()], &chunks(), 3, 1, &protected, false)
            .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        receipt.retained_tokens + receipt.truncated_tokens,
        receipt.source_tokens
    );
    assert_eq!(receipt.source_tokens, 6);
    assert_eq!(receipt.retained_tokens, 3);
    assert_eq!(receipt.evicted_chunks, vec!["c2".to_string()]);

    // Forbidding eviction of a protected chunk rejects.
    assert!(matches!(
        coda_mur_projection(&rows, &["dropme".to_string()], &chunks(), 3, 1, &protected, true),
        Err(r) if r.code == "PROTECTED_CHUNK_EVICTED"
    ));

    // Distinct chunks colliding on protected_determinants reject.
    let mut colliding = chunks();
    colliding[1].protected_determinants = vec!["det1".to_string()];
    assert!(matches!(
        coda_mur_projection(&rows, &["dropme".to_string()], &colliding, 3, 2, &protected, false),
        Err(r) if r.code == "PROTECTED_DETERMINANT_COLLISION"
    ));

    // Erasing a protected determinant forces Reject.
    let mut protected2 = BTreeSet::new();
    protected2.insert("dropme".to_string());
    assert!(matches!(
        coda_mur_projection(&rows, &["dropme".to_string()], &chunks(), 3, 2, &protected2, false),
        Err(r) if r.code == "PROTECTED_DETERMINANT_DROPPED"
    ));
}

#[test]
fn rag_mcp_pipeline_end_to_end_and_refusals() {
    let rows = vec![row("c1", "k1", "d1"), row("c2", "k2", "d2")];
    let dist = vec!["keep".to_string()];
    let target = vec!["id".to_string(), "keep".to_string()];
    let obnf_prot = vec!["id".to_string()];
    let erased = vec!["dropme".to_string()];
    let protected = BTreeSet::new();
    let ch = chunks();
    let asrf = asrf_ok();
    let obs = observer();
    let pkt = packet();

    let input = RagMcpPipelineInput {
        candidates: &rows,
        key_field: "id",
        distinction_fields: &dist,
        asserted_pairs: None,
        irreflexivity_declared: true,
        projected_chunks: &rows,
        target_fields: &target,
        obnf_protected_fields: &obnf_prot,
        rows: &rows,
        erased_attributes: &erased,
        chunks: &ch,
        per_chunk_budget: 3,
        max_chunks: 2,
        protected: &protected,
        forbid_protected_eviction: true,
        asrf_step: &asrf,
        observer: &obs,
        packet: &pkt,
    };
    let receipt = run_rag_mcp_pipeline(&input).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(receipt.authority_effect, AuthorityEffect::None);
    assert_eq!(
        receipt.coda.retained_tokens + receipt.coda.truncated_tokens,
        receipt.coda.source_tokens
    );

    let mut bad_asrf = asrf_ok();
    bad_asrf.evaluator = bad_asrf.producer.clone();
    let bad_input = RagMcpPipelineInput {
        asrf_step: &bad_asrf,
        ..input
    };
    assert!(run_rag_mcp_pipeline(&bad_input).is_err());

    let mut bad_pkt = packet();
    bad_pkt.packet_scope = "scope-x".to_string();
    let bad_scope = RagMcpPipelineInput {
        candidates: &rows,
        key_field: "id",
        distinction_fields: &dist,
        asserted_pairs: None,
        irreflexivity_declared: true,
        projected_chunks: &rows,
        target_fields: &target,
        obnf_protected_fields: &obnf_prot,
        rows: &rows,
        erased_attributes: &erased,
        chunks: &ch,
        per_chunk_budget: 3,
        max_chunks: 2,
        protected: &protected,
        forbid_protected_eviction: true,
        asrf_step: &asrf,
        observer: &obs,
        packet: &bad_pkt,
    };
    assert!(run_rag_mcp_pipeline(&bad_scope).is_err());
}

#[test]
fn multi_hop_watermark_ledger_rejoin_and_examples() {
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

    let mut tampered = build_sealed_loss_ledger(&["dropme"], &rows, "id", CODA_MUR_TRIGGER_ID)
        .unwrap_or_else(|e| panic!("{e}"));
    if let Some(entry) = tampered.entries.first_mut() {
        entry.row_key = "tampered".to_string();
    }
    assert!(verify_multi_hop(&tampered, 1, 1).is_err());
    assert!(verify_multi_hop(&ledger, 1, 2).is_err());

    // Projection-and-rejoin reconstructs the full row and refuses duplicate keys.
    let mut good = BTreeMap::new();
    good.insert("id".to_string(), "1".to_string());
    good.insert("keep".to_string(), "k".to_string());
    good.insert("extra".to_string(), "x".to_string());
    let rejoined =
        project_and_rejoin(&[good.clone()], "id", &["keep".to_string()])
            .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(rejoined, vec![good.clone()]);
    assert!(project_and_rejoin(&[good.clone(), good], "id", &["keep".to_string()]).is_err());
    let bad: BTreeMap<String, String> = BTreeMap::new();
    assert!(project_and_rejoin(&[bad], "id", &[]).is_err());

    let payments = vec![("north".to_string(), 10), ("north".to_string(), 5)];
    let mut claimed = BTreeMap::new();
    claimed.insert("north".to_string(), 15);
    assert!(paid_revenue_agrees(&payments, &claimed).unwrap_or(false));
    claimed.insert("north".to_string(), 14);
    assert!(!paid_revenue_agrees(&payments, &claimed).unwrap_or(false));
    assert_eq!(
        certificate_is_evidence_only(false),
        CertificateBindingStatus::UnverifiedEvidenceOnly
    );
    assert_eq!(
        certificate_is_evidence_only(true),
        CertificateBindingStatus::BoundEvidenceOnly
    );
}
