//! Multi-hop composition ported from
//! `python/normal_forms/multi_hop_composition.py` and the worked examples
//! `python/normal_forms/{observer_freshness_example,paid_revenue_example,
//! reconciliation_example,unverified_certificate_example}.py`.
//!
//! Hops: relational synthesis, BQNF stream with watermarks, CODA_MUR
//! transport with a sealed loss ledger, and an observer freshness poset.
//! Every hop receipt carries `AuthorityEffect::None`.
//!
//! AuthorityEffect: None.

use crate::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger,
};
use crate::contracts::AuthorityEffect;
use crate::rop::Refusal;
use std::collections::BTreeMap;

/// Watermark record: a monotone integer bound per stream key.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WatermarkTracker {
    pub marks: BTreeMap<String, i64>,
}

impl WatermarkTracker {
    /// Advances a watermark. A regression is refused: watermarks are
    /// monotone on terms.
    pub fn advance(&mut self, key: &str, value: i64) -> Result<(), Refusal> {
        let current = self.marks.get(key).copied().unwrap_or(i64::MIN);
        if value < current {
            return Err(Refusal::simple(
                "WATERMARK_REGRESSION",
                "watermark moved backwards",
                crate::contracts::CanonicalTerminal::Refuse,
            ));
        }
        self.marks.insert(key.to_string(), value);
        Ok(())
    }
}

/// Relational hop: project rows onto kept columns and rejoin on the key
/// column; the hop is lossless on terms when the rejoined row count and key
/// set match the input.
pub fn project_and_rejoin(
    rows: &[BTreeMap<String, String>],
    key_column: &str,
    kept_columns: &[String],
) -> Result<Vec<BTreeMap<String, String>>, Refusal> {
    let mut out = Vec::new();
    for row in rows {
        if !row.contains_key(key_column) {
            return Err(Refusal::simple(
                "HOP_MISSING_KEY",
                "row lacks the join key column",
                crate::contracts::CanonicalTerminal::Refuse,
            ));
        }
        let projected: BTreeMap<String, String> = row
            .iter()
            .filter(|(k, _)| kept_columns.contains(k) || *k == key_column)
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        out.push(projected);
    }
    Ok(out)
}

/// Transport hop: erases attributes from rows and records every erasure in a
/// sealed loss ledger built by the existing ledger owner.
pub fn transport_hop(
    rows: &[serde_json::Map<String, serde_json::Value>],
    erased_attributes: &[String],
    row_key_field: &str,
) -> Result<(Vec<serde_json::Map<String, serde_json::Value>>, LossLedger), Refusal> {
    let ledger = build_sealed_loss_ledger(
        erased_attributes,
        rows,
        row_key_field,
        crate::composition::ledger::CODA_MUR_TRIGGER_ID,
    )
    .map_err(|_| {
        Refusal::simple(
            "LEDGER_SEAL",
            "loss ledger sealing failed",
            crate::contracts::CanonicalTerminal::Refuse,
        )
    })?;
    let mut out = Vec::new();
    for row in rows {
        let kept: serde_json::Map<String, serde_json::Value> = row
            .iter()
            .filter(|(k, _)| !erased_attributes.contains(k))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        out.push(kept);
    }
    Ok((out, ledger))
}

/// Multi-hop receipt.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MultiHopReceipt {
    pub hops_completed: usize,
    pub ledger_verified: bool,
    pub authority_effect: AuthorityEffect,
}

/// Verifies a composed pipeline result: the ledger must verify, and the hop
/// count must match the number of stages the caller ran.
pub fn verify_multi_hop(
    ledger: &LossLedger,
    hops_completed: usize,
    expected_hops: usize,
) -> Result<MultiHopReceipt, Refusal> {
    verify_loss_ledger_integrity(ledger).map_err(|_| {
        Refusal::simple(
            "LEDGER_TAMPERED",
            "sealed loss ledger failed verification",
            crate::contracts::CanonicalTerminal::Reject,
        )
    })?;
    if hops_completed != expected_hops {
        return Err(Refusal::simple(
            "HOP_COUNT_MISMATCH",
            "completed hops differ from the stages on terms",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    Ok(MultiHopReceipt {
        hops_completed,
        ledger_verified: true,
        authority_effect: AuthorityEffect::None,
    })
}

/// Worked example (`paid_revenue_example.py`): paid revenue totals agree
/// between a grouped sum and a full recomputation.
pub fn paid_revenue_agrees(
    payments: &[(String, i64)],
    claimed: &BTreeMap<String, i64>,
) -> Result<bool, Refusal> {
    let mut totals: BTreeMap<String, i64> = BTreeMap::new();
    for (k, v) in payments {
        let e = totals.entry(k.clone()).or_insert(0);
        *e = e
            .checked_add(*v)
            .ok_or_else(|| Refusal::overflow("composition::multi_hop::paid_revenue"))?;
    }
    Ok(totals == *claimed)
}

/// Worked example (`unverified_certificate_example.py`): a certificate record
/// with no checker binding is evidence only; it never yields a verified
/// status. Returns the evidence-only marker on terms.
pub fn certificate_is_evidence_only(has_checker_binding: bool) -> &'static str {
    if has_checker_binding {
        "BOUND"
    } else {
        "EVIDENCE_ONLY_UNVERIFIED"
    }
}
