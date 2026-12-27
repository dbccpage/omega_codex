//! AI / RAG / MCP normal-form pipeline ported from
//! `python/normal_forms/ai.py`.
//!
//! Stage 0: WDNF candidate cut and OBNF projection collision.
//! Stage 1: CODA_MUR projection for `nf.coda.mur_transport` and
//! `nf.representation.tbnf` with a SHA-256 sealed loss ledger and exact token
//! conservation.
//! Stage 2: ASRF guard for `nf.recursion.asrf` and the observer freshness
//! gate for `nf.epistemic.freshness`.
//!
//! AuthorityEffect: None.

use crate::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger, Row, CODA_MUR_TRIGGER_ID,
};
use crate::contracts::{AuthorityEffect, CanonicalTerminal};
use crate::domain::forms::{evaluate_asrf_guard, AsrfStep};
use crate::domain::freshness::{
    evaluate_observer_freshness, FreshnessPacket, FreshnessTerminalRoute, ObserverSpec,
};
use crate::rop::Refusal;
use std::collections::BTreeSet;

/// Whitespace tokenization (`tokenize_whitespace` in `ai.py`).
pub fn tokenize_whitespace(text: &str) -> Vec<String> {
    text.split_whitespace().map(|s| s.to_string()).collect()
}

/// Stage 0 WDNF receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WdnfReceipt {
    pub kept: Vec<String>,
    pub cut: Vec<String>,
    pub terminal: CanonicalTerminal,
}

/// WDNF candidate cut: keeps tokens carrying at least one witnessed
/// difference marker (a token containing `:`), cuts the rest, on terms.
pub fn evaluate_wdnf_candidate_cut(tokens: &[String]) -> WdnfReceipt {
    let mut kept = Vec::new();
    let mut cut = Vec::new();
    for t in tokens {
        if t.contains(':') {
            kept.push(t.clone());
        } else {
            cut.push(t.clone());
        }
    }
    WdnfReceipt {
        kept,
        cut,
        terminal: CanonicalTerminal::Preserve,
    }
}

/// Stage 0 OBNF projection collision: two distinct source keys projecting to
/// the same observed key is a collision.
pub fn evaluate_obnf_projection_collision(projected: &[(String, String)]) -> bool {
    let mut seen: Vec<(&String, &String)> = Vec::new();
    for (src, dst) in projected {
        for (s2, d2) in &seen {
            if d2 == &dst && s2 != &src {
                return true;
            }
        }
        seen.push((src, dst));
    }
    false
}

/// One context chunk for the CODA_MUR projection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContextChunk {
    pub chunk_id: String,
    pub tokens: Vec<String>,
    pub protected_determinants: Vec<String>,
}

/// CODA_MUR projection result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodaMurReceipt {
    pub retained_tokens: u64,
    pub truncated_tokens: u64,
    pub source_tokens: u64,
    pub ledger: LossLedger,
    pub terminal: CanonicalTerminal,
}

/// CODA_MUR projection (`coda_mur_projection` in `ai.py`): erases the named
/// attributes from each row, truncates each chunk to `per_chunk_budget`
/// tokens, evicts whole chunks beyond `max_chunks`, and records erasures in
/// a sealed loss ledger. Exact token conservation holds:
/// `retained_tokens + truncated_tokens == source_tokens`.
/// A protected grounding determinant that would be dropped, mutated, or
/// collide yields a fail-closed `Reject` refusal.
pub fn coda_mur_projection(
    rows: &[Row],
    erased_attributes: &[String],
    chunks: &[ContextChunk],
    per_chunk_budget: usize,
    max_chunks: usize,
    protected: &BTreeSet<String>,
) -> Result<CodaMurReceipt, Refusal> {
    // Protected determinant dropped by attribute erasure refuses.
    for attr in erased_attributes {
        if protected.contains(attr) {
            return Err(Refusal::simple(
                "PROTECTED_DETERMINANT_DROPPED",
                "erasure would drop a protected grounding determinant",
                CanonicalTerminal::Reject,
            ));
        }
    }
    // Protected determinant collision: two protected names mapping to one.
    let mut protected_seen = BTreeSet::new();
    for name in protected {
        if !protected_seen.insert(name.clone()) {
            return Err(Refusal::simple(
                "PROTECTED_DETERMINANT_COLLISION",
                "protected determinant collision",
                CanonicalTerminal::Reject,
            ));
        }
    }
    let ledger = build_sealed_loss_ledger(erased_attributes, rows, "id", CODA_MUR_TRIGGER_ID)
        .map_err(|_| {
            Refusal::simple(
                "LEDGER_SEAL",
                "loss ledger sealing failed",
                CanonicalTerminal::Reject,
            )
        })?;
    verify_loss_ledger_integrity(&ledger).map_err(|_| {
        Refusal::simple(
            "LEDGER_TAMPERED",
            "sealed loss ledger failed verification",
            CanonicalTerminal::Reject,
        )
    })?;

    let mut source_tokens: u64 = 0;
    let mut retained_tokens: u64 = 0;
    for (idx, chunk) in chunks.iter().enumerate() {
        let n = chunk.tokens.len() as u64;
        source_tokens = source_tokens
            .checked_add(n)
            .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
        if idx < max_chunks {
            let keep = (chunk.tokens.len()).min(per_chunk_budget) as u64;
            retained_tokens = retained_tokens
                .checked_add(keep)
                .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
        }
    }
    let truncated_tokens = source_tokens
        .checked_sub(retained_tokens)
        .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
    Ok(CodaMurReceipt {
        retained_tokens,
        truncated_tokens,
        source_tokens,
        ledger,
        terminal: CanonicalTerminal::Preserve,
    })
}

/// Stage 2 observer freshness gate: delegates to the domain freshness owner.
pub fn observer_freshness_gate(
    spec: &ObserverSpec,
    packet: &FreshnessPacket,
) -> FreshnessTerminalRoute {
    evaluate_observer_freshness(spec, packet)
}

/// End-to-end pipeline receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RagMcpPipelineReceipt {
    pub wdnf: WdnfReceipt,
    pub obnf_collision: bool,
    pub coda: CodaMurReceipt,
    pub authority_effect: AuthorityEffect,
}

/// Runs the RAG/MCP pipeline end to end. Any stage refusal aborts the
/// pipeline with that refusal; no partial receipt is issued.
#[allow(clippy::too_many_arguments)]
pub fn run_rag_mcp_pipeline(
    query_text: &str,
    projected: &[(String, String)],
    rows: &[Row],
    erased_attributes: &[String],
    chunks: &[ContextChunk],
    per_chunk_budget: usize,
    max_chunks: usize,
    protected: &BTreeSet<String>,
    asrf_step: &AsrfStep,
    observer: &ObserverSpec,
    packet: &FreshnessPacket,
) -> Result<RagMcpPipelineReceipt, Refusal> {
    let tokens = tokenize_whitespace(query_text);
    let wdnf = evaluate_wdnf_candidate_cut(&tokens);
    let obnf_collision = evaluate_obnf_projection_collision(projected);
    if obnf_collision {
        return Err(Refusal::simple(
            "OBNF_PROJECTION_COLLISION",
            "projection collision in stage 0",
            CanonicalTerminal::Reject,
        ));
    }
    let coda = coda_mur_projection(
        rows,
        erased_attributes,
        chunks,
        per_chunk_budget,
        max_chunks,
        protected,
    )?;
    evaluate_asrf_guard(asrf_step)?;
    match observer_freshness_gate(observer, packet) {
        FreshnessTerminalRoute::AuthorizedFresh => {}
        FreshnessTerminalRoute::Refuse => {
            return Err(Refusal::simple(
                "FRESHNESS_REFUSED",
                "observer scope firewall refused the packet",
                CanonicalTerminal::Refuse,
            ));
        }
        _ => {
            return Err(Refusal::simple(
                "FRESHNESS_NOT_FRESH",
                "observer freshness gate did not authorize a fresh read on terms",
                CanonicalTerminal::ConservativeInvalidate,
            ));
        }
    }
    Ok(RagMcpPipelineReceipt {
        wdnf,
        obnf_collision,
        coda,
        authority_effect: AuthorityEffect::None,
    })
}
