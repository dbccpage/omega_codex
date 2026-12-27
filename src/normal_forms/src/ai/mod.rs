//! AI / RAG / MCP normal-form pipeline grounded on
//! `python/normal_forms/ai.py`.
//!
//! Stage 0: WDNF Level 00 admitted cut (`evaluate_wdnf_candidate_cut`) and
//! OBNF projection collision relativization (`evaluate_obnf_projection_collision`).
//! Stage 1: CODA_MUR projection for `nf.coda.mur_transport` and
//! `nf.representation.tbnf` with a SHA-256 sealed loss ledger, protected
//! determinant collision/eviction checks, and exact token conservation.
//! Stage 2: ASRF guard for `nf.recursion.asrf` and the observer freshness
//! gate for `nf.epistemic.freshness`.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use crate::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger, Row, CODA_MUR_TRIGGER_ID,
};
use crate::contracts::{AuthorityEffect, CanonicalTerminal};
use crate::domain::forms::{evaluate_asrf_guard, AsrfStep};
use crate::domain::freshness::{
    evaluate_observer_freshness, FreshnessPacket, FreshnessTerminalRoute, ObserverSpec,
};
use crate::rop::Refusal;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

/// Whitespace tokenization (`tokenize_whitespace` in `ai.py`).
pub fn tokenize_whitespace(text: &str) -> Vec<String> {
    text.split_whitespace().map(|s| s.to_string()).collect()
}

/// Stage 0 WDNF receipt matching the Level 00 admitted cut contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WdnfReceipt {
    pub carrier_size: usize,
    pub normalized_pairs: Vec<(String, String)>,
    pub witness_multiplicity_erased: bool,
    pub local_terminal: String,
    pub terminal: CanonicalTerminal,
    pub admitted: bool,
    pub authority_effect: AuthorityEffect,
}

fn candidate_id(row: &Row, key_field: &str, idx: usize) -> String {
    match row.get(key_field) {
        Some(Value::String(s)) if !s.is_empty() => s.clone(),
        Some(Value::Null) | None => format!("idx_{idx}"),
        Some(other) => other.to_string(),
    }
}

/// Evaluates WDP Level 00 Admitted Cut (`nf.wdp.wdnf` / `nf.derivation.pdnf`):
/// 1. Support floor: `|X| >= 2` (else `Refuse` / `SubsingletonCollapseRefusal`).
/// 2. Irreflexivity law declared (else `Refuse` / `RequireIrreflexivityDeclaration`).
/// 3. No self-difference `(x, x)` in `asserted_pairs` (else `Reject` / `IrreflexivityViolation`).
/// 4. Every asserted pair `(x, y)` has at least one differing field in
///    `distinction_fields` (else `Reject` / `GhostDistinctionViolation`).
/// 5. Witness multiplicity is erased to sorted unique normalized pairs.
pub fn evaluate_wdnf_candidate_cut(
    candidates: &[Row],
    key_field: &str,
    distinction_fields: &[String],
    asserted_pairs: Option<&[(String, String)]>,
    irreflexivity_declared: bool,
) -> Result<WdnfReceipt, Refusal> {
    let ids: Vec<String> = candidates
        .iter()
        .enumerate()
        .map(|(i, r)| candidate_id(r, key_field, i))
        .collect();
    let unique_ids: BTreeSet<&str> = ids.iter().map(String::as_str).collect();
    if unique_ids.len() < 2 {
        return Err(Refusal::simple(
            "SubsingletonCollapseRefusal",
            "carrier requires at least 2 distinct elements",
            CanonicalTerminal::Refuse,
        ));
    }
    if !irreflexivity_declared {
        return Err(Refusal::simple(
            "RequireIrreflexivityDeclaration",
            "irreflexivity law must be declared",
            CanonicalTerminal::Refuse,
        ));
    }
    let mut by_id: BTreeMap<&str, &Row> = BTreeMap::new();
    for (id, row) in ids.iter().zip(candidates) {
        by_id.insert(id.as_str(), row);
    }

    let inferred: Vec<(String, String)>;
    let pairs: &[(String, String)] = match asserted_pairs {
        Some(p) => p,
        None => {
            let mut tmp = Vec::new();
            for i in 0..ids.len() {
                for j in (i + 1)..ids.len() {
                    tmp.push((ids[i].clone(), ids[j].clone()));
                }
            }
            inferred = tmp;
            &inferred
        }
    };

    let mut normalized = BTreeSet::new();
    for (left, right) in pairs {
        if left == right {
            return Err(Refusal::simple(
                "IrreflexivityViolation",
                "candidate asserted distinct from itself",
                CanonicalTerminal::Reject,
            ));
        }
        let (Some(lr), Some(rr)) = (by_id.get(left.as_str()), by_id.get(right.as_str())) else {
            return Err(Refusal::simple(
                "GhostDistinctionViolation",
                "asserted distinction references missing candidate",
                CanonicalTerminal::Reject,
            ));
        };
        let has_witness = distinction_fields
            .iter()
            .any(|f| match (lr.get(f), rr.get(f)) {
                (Some(a), Some(b)) => a != b,
                _ => false,
            });
        if !has_witness {
            if asserted_pairs.is_some() {
                return Err(Refusal::simple(
                    "GhostDistinctionViolation",
                    "asserted distinction lacks a differing witness field",
                    CanonicalTerminal::Reject,
                ));
            }
            continue;
        }
        let pair = if left <= right {
            (left.clone(), right.clone())
        } else {
            (right.clone(), left.clone())
        };
        normalized.insert(pair);
    }

    Ok(WdnfReceipt {
        carrier_size: unique_ids.len(),
        normalized_pairs: normalized.into_iter().collect(),
        witness_multiplicity_erased: true,
        local_terminal: "AdmittedCut".to_string(),
        terminal: CanonicalTerminal::Preserve,
        admitted: true,
        authority_effect: AuthorityEffect::None,
    })
}

/// Stage 0 OBNF collision receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObnfCollisionReceipt {
    pub protected_fields: Vec<String>,
    pub colliding_pairs: Vec<(String, String)>,
    pub violates_protected_law: bool,
    pub local_terminal: String,
    pub terminal: CanonicalTerminal,
    pub admitted: bool,
    pub authority_effect: AuthorityEffect,
}

/// Evaluates Obstruction Relativization Normal Form (`nf.derivation.obnf`):
/// - Empty `protected_fields` refuses (`RequireProtectedLawDeclaration`).
/// - Missing or `Value::Null` protected field rejects (`PromoteToObstruction`).
/// - Two distinct chunk IDs sharing the same protected-field tuple reject
///   (`PromoteToObstruction`, recording colliding pairs).
/// - Otherwise preserves (`AcceptAdmissibleCollision`, recording any
///   admissible non-key collisions).
pub fn evaluate_obnf_projection_collision(
    projected_chunks: &[Row],
    key_field: &str,
    target_fields: &[String],
    protected_fields: &[String],
) -> Result<ObnfCollisionReceipt, Refusal> {
    if protected_fields.is_empty() {
        return Err(Refusal::simple(
            "RequireProtectedLawDeclaration",
            "protected_fields must be non-empty",
            CanonicalTerminal::Refuse,
        ));
    }
    let mut seen_protected: Vec<(Vec<Value>, String)> = Vec::new();
    let mut violations: Vec<(String, String)> = Vec::new();

    for (idx, chunk) in projected_chunks.iter().enumerate() {
        let cid = candidate_id(chunk, key_field, idx);
        let mut sig = Vec::with_capacity(protected_fields.len());
        let mut missing = false;
        for f in protected_fields {
            match chunk.get(f) {
                None | Some(Value::Null) => {
                    violations.push((cid.clone(), "<null_protected_determinant>".to_string()));
                    missing = true;
                    break;
                }
                Some(v) => sig.push(v.clone()),
            }
        }
        if missing {
            continue;
        }
        if let Some((_, prev_id)) = seen_protected.iter().find(|(s, _)| s == &sig) {
            if prev_id != &cid {
                violations.push((prev_id.clone(), cid));
            }
        } else {
            seen_protected.push((sig, cid));
        }
    }

    if !violations.is_empty() {
        return Err(Refusal::simple(
            "PromoteToObstruction",
            "projection collision violates protected determinant law",
            CanonicalTerminal::Reject,
        ));
    }

    let non_key: Vec<&String> = target_fields
        .iter()
        .filter(|f| !protected_fields.contains(f))
        .collect();
    let mut admissible = Vec::new();
    if !non_key.is_empty() {
        let mut seen_nk: Vec<(Vec<Value>, String)> = Vec::new();
        for (idx, chunk) in projected_chunks.iter().enumerate() {
            let cid = candidate_id(chunk, key_field, idx);
            let sig: Vec<Value> = non_key
                .iter()
                .map(|f| chunk.get(*f).cloned().unwrap_or(Value::Null))
                .collect();
            if let Some((_, prev_id)) = seen_nk.iter().find(|(s, _)| s == &sig) {
                if prev_id != &cid {
                    admissible.push((prev_id.clone(), cid));
                }
            } else {
                seen_nk.push((sig, cid));
            }
        }
    }

    Ok(ObnfCollisionReceipt {
        protected_fields: protected_fields.to_vec(),
        colliding_pairs: admissible,
        violates_protected_law: false,
        local_terminal: "AcceptAdmissibleCollision".to_string(),
        terminal: CanonicalTerminal::Preserve,
        admitted: true,
        authority_effect: AuthorityEffect::None,
    })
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
    pub evicted_chunks: Vec<String>,
    pub ledger: LossLedger,
    pub terminal: CanonicalTerminal,
}

/// CODA_MUR projection: erases named attributes from rows, enforces protected
/// determinant preservation (no erased protected attribute, no empty/colliding
/// chunk protected-determinant tuples, and optional refusal of protected-chunk
/// eviction), verifies exact token conservation
/// (`retained_tokens + truncated_tokens == source_tokens`), and seals a
/// SHA-256 `LossLedger`.
pub fn coda_mur_projection(
    rows: &[Row],
    erased_attributes: &[String],
    chunks: &[ContextChunk],
    per_chunk_budget: usize,
    max_chunks: usize,
    protected: &BTreeSet<String>,
    forbid_protected_eviction: bool,
) -> Result<CodaMurReceipt, Refusal> {
    for attr in erased_attributes {
        if protected.contains(attr) {
            return Err(Refusal::simple(
                "PROTECTED_DETERMINANT_DROPPED",
                "erasure would drop a protected grounding determinant",
                CanonicalTerminal::Reject,
            ));
        }
    }

    let mut seen_tuples: BTreeSet<Vec<String>> = BTreeSet::new();
    for chunk in chunks {
        if !chunk.protected_determinants.is_empty() {
            if chunk.protected_determinants.iter().any(|d| d.trim().is_empty()) {
                return Err(Refusal::simple(
                    "PROTECTED_DETERMINANT_EMPTY",
                    "chunk carries an empty protected determinant",
                    CanonicalTerminal::Reject,
                ));
            }
            if !seen_tuples.insert(chunk.protected_determinants.clone()) {
                return Err(Refusal::simple(
                    "PROTECTED_DETERMINANT_COLLISION",
                    "distinct chunks collide on protected determinants",
                    CanonicalTerminal::Reject,
                ));
            }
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
    let mut evicted_chunks = Vec::new();
    for (idx, chunk) in chunks.iter().enumerate() {
        let n = chunk.tokens.len() as u64;
        source_tokens = source_tokens
            .checked_add(n)
            .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
        if idx < max_chunks {
            let keep = chunk.tokens.len().min(per_chunk_budget) as u64;
            retained_tokens = retained_tokens
                .checked_add(keep)
                .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
        } else {
            if forbid_protected_eviction && !chunk.protected_determinants.is_empty() {
                return Err(Refusal::simple(
                    "PROTECTED_CHUNK_EVICTED",
                    "budget would evict a chunk carrying protected determinants",
                    CanonicalTerminal::Reject,
                ));
            }
            evicted_chunks.push(chunk.chunk_id.clone());
        }
    }
    let truncated_tokens = source_tokens
        .checked_sub(retained_tokens)
        .ok_or_else(|| Refusal::overflow("ai::coda_mur_projection"))?;
    Ok(CodaMurReceipt {
        retained_tokens,
        truncated_tokens,
        source_tokens,
        evicted_chunks,
        ledger,
        terminal: CanonicalTerminal::Preserve,
    })
}

/// Bundled input for [`run_rag_mcp_pipeline`].
pub struct RagMcpPipelineInput<'a> {
    pub candidates: &'a [Row],
    pub key_field: &'a str,
    pub distinction_fields: &'a [String],
    pub asserted_pairs: Option<&'a [(String, String)]>,
    pub irreflexivity_declared: bool,
    pub projected_chunks: &'a [Row],
    pub target_fields: &'a [String],
    pub obnf_protected_fields: &'a [String],
    pub rows: &'a [Row],
    pub erased_attributes: &'a [String],
    pub chunks: &'a [ContextChunk],
    pub per_chunk_budget: usize,
    pub max_chunks: usize,
    pub protected: &'a BTreeSet<String>,
    pub forbid_protected_eviction: bool,
    pub asrf_step: &'a AsrfStep,
    pub observer: &'a ObserverSpec,
    pub packet: &'a FreshnessPacket,
}

/// End-to-end pipeline receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RagMcpPipelineReceipt {
    pub wdnf: WdnfReceipt,
    pub obnf: ObnfCollisionReceipt,
    pub coda: CodaMurReceipt,
    pub authority_effect: AuthorityEffect,
}

/// Runs the RAG/MCP pipeline end to end. Any stage refusal aborts the
/// pipeline with that refusal; no partial receipt is issued.
pub fn run_rag_mcp_pipeline(
    input: &RagMcpPipelineInput<'_>,
) -> Result<RagMcpPipelineReceipt, Refusal> {
    let wdnf = evaluate_wdnf_candidate_cut(
        input.candidates,
        input.key_field,
        input.distinction_fields,
        input.asserted_pairs,
        input.irreflexivity_declared,
    )?;
    let obnf = evaluate_obnf_projection_collision(
        input.projected_chunks,
        input.key_field,
        input.target_fields,
        input.obnf_protected_fields,
    )?;
    let coda = coda_mur_projection(
        input.rows,
        input.erased_attributes,
        input.chunks,
        input.per_chunk_budget,
        input.max_chunks,
        input.protected,
        input.forbid_protected_eviction,
    )?;
    evaluate_asrf_guard(input.asrf_step)?;
    match evaluate_observer_freshness(input.observer, input.packet) {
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
        obnf,
        coda,
        authority_effect: AuthorityEffect::None,
    })
}
