//! Bounded finite multi-hop composition helpers grounded on
//! `python/normal_forms/multi_hop_composition.py` and the worked examples.
//!
//! Hops: lossless projection-and-rejoin check on a unique key column,
//! transport hop with a sealed loss ledger, monotone watermarks, paid-revenue
//! agreement, and evidence-only certificate binding status.
//! Every hop receipt carries `AuthorityEffect::None`.
//!
//! AuthorityEffect: None.

use crate::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedger,
};
use crate::contracts::{AuthorityEffect, CanonicalTerminal};
use crate::rop::Refusal;
use std::collections::{BTreeMap, BTreeSet};

/// Evidence-only binding status for a certificate record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertificateBindingStatus {
    BoundEvidenceOnly,
    UnverifiedEvidenceOnly,
}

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
                CanonicalTerminal::Refuse,
            ));
        }
        self.marks.insert(key.to_string(), value);
        Ok(())
    }
}

/// Relational projection-and-rejoin hop: splits each row on `key_column` into
/// `(key_column ∪ kept_columns)` and `(key_column ∪ remaining_columns)`,
/// refuses missing or duplicate join keys (which would create spurious join
/// tuples), rejoins both projections on `key_column`, and returns the rejoined
/// rows.
pub fn project_and_rejoin(
    rows: &[BTreeMap<String, String>],
    key_column: &str,
    kept_columns: &[String],
) -> Result<Vec<BTreeMap<String, String>>, Refusal> {
    let mut seen_keys = BTreeSet::new();
    let mut left_proj: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut right_proj: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();

    for row in rows {
        let Some(key_val) = row.get(key_column) else {
            return Err(Refusal::simple(
                "HOP_MISSING_KEY",
                "row lacks the join key column",
                CanonicalTerminal::Refuse,
            ));
        };
        if !seen_keys.insert(key_val.clone()) {
            return Err(Refusal::simple(
                "HOP_DUPLICATE_KEY",
                "duplicate join key would produce a lossy rejoin",
                CanonicalTerminal::Refuse,
            ));
        }
        let mut left = BTreeMap::new();
        let mut right = BTreeMap::new();
        for (k, v) in row {
            if k == key_column {
                left.insert(k.clone(), v.clone());
                right.insert(k.clone(), v.clone());
            } else if kept_columns.contains(k) {
                left.insert(k.clone(), v.clone());
            } else {
                right.insert(k.clone(), v.clone());
            }
        }
        left_proj.insert(key_val.clone(), left);
        right_proj.insert(key_val.clone(), right);
    }

    let mut rejoined = Vec::with_capacity(rows.len());
    for row in rows {
        if let Some(key_val) = row.get(key_column) {
            let mut combined = BTreeMap::new();
            if let Some(l) = left_proj.get(key_val) {
                combined.extend(l.clone());
            }
            if let Some(r) = right_proj.get(key_val) {
                combined.extend(r.clone());
            }
            rejoined.push(combined);
        }
    }
    Ok(rejoined)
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
            CanonicalTerminal::Refuse,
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
            CanonicalTerminal::Reject,
        )
    })?;
    if hops_completed != expected_hops {
        return Err(Refusal::simple(
            "HOP_COUNT_MISMATCH",
            "completed hops differ from the stages on terms",
            CanonicalTerminal::Refuse,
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
/// is always evidence-only; binding status records whether it is attached to a
/// checker result.
pub fn certificate_is_evidence_only(has_checker_binding: bool) -> CertificateBindingStatus {
    if has_checker_binding {
        CertificateBindingStatus::BoundEvidenceOnly
    } else {
        CertificateBindingStatus::UnverifiedEvidenceOnly
    }
}
