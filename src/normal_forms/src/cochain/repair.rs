//! Bounded finite slice of BQNF repair, validator, F-sign, fixture loading,
//! CDC replay, sales cochain, and S(n) dispatch helpers.
//!
//! Sources (bounded finite subset, not a full parity port):
//! `python/normal_forms/{bqnf_repair,bqnf_fixture_loader,sales_cochain,
//! sn_dispatch,sn_forms}.py`,
//! `python/normal_forms/domain/{bqnf_fsign,bqnf_validator,fixture_ports}.py`,
//! and `python/replay_bqnf.py`.
//!
//! AuthorityEffect: None.

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;
use std::collections::BTreeMap;

/// Explicit CDC event operation kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CdcOp {
    Insert,
    Update,
    Delete,
}

/// One CDC event over a keyed row set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CdcEvent {
    pub op: CdcOp,
    pub key: String,
    pub before_image: Option<BTreeMap<String, i64>>,
    pub after_image: Option<BTreeMap<String, i64>>,
}

fn checked_image_sum(image: &BTreeMap<String, i64>) -> Result<i64, Refusal> {
    image
        .values()
        .try_fold(0i64, |acc, &v| acc.checked_add(v))
        .ok_or_else(|| Refusal::overflow("cochain::repair::apply_cdc_event"))
}

/// Applies a CDC event to grouped integer totals with fail-closed image and
/// checked-arithmetic validation:
/// - `Insert` requires `before_image: None` and `after_image: Some`.
/// - `Update` requires both `before_image: Some` and `after_image: Some`.
/// - `Delete` requires `before_image: Some` and `after_image: None`.
/// - Missing `before_image` on `Update`/`Delete` refuses with `CDC_MISSING_BEFORE_IMAGE`
///   (closing the `NF-14` planned test `bqnf_cdc_watermark_missing_before_image_refuses`).
/// - Negative amounts on any image refuse with `CDC_CORRUPT_PAYLOAD`.
pub fn apply_cdc_event(
    totals: &BTreeMap<String, i64>,
    event: &CdcEvent,
) -> Result<BTreeMap<String, i64>, Refusal> {
    let corrupt = |img: &BTreeMap<String, i64>| img.values().any(|v| *v < 0);
    if let Some(after) = &event.after_image {
        if corrupt(after) {
            return Err(Refusal::simple(
                "CDC_CORRUPT_PAYLOAD",
                "after-image carries a negative amount",
                CanonicalTerminal::Refuse,
            ));
        }
    }
    if let Some(before) = &event.before_image {
        if corrupt(before) {
            return Err(Refusal::simple(
                "CDC_CORRUPT_PAYLOAD",
                "before-image carries a negative amount",
                CanonicalTerminal::Refuse,
            ));
        }
    }
    match (event.op, &event.before_image, &event.after_image) {
        (CdcOp::Insert, None, Some(_)) => {}
        (CdcOp::Insert, Some(_), _) => {
            return Err(Refusal::simple(
                "CDC_INVALID_INSERT_IMAGE",
                "insert event must not carry a before-image",
                CanonicalTerminal::Refuse,
            ));
        }
        (CdcOp::Insert, None, None) => {
            return Err(Refusal::simple(
                "CDC_MISSING_AFTER_IMAGE",
                "insert event must carry an after-image",
                CanonicalTerminal::Refuse,
            ));
        }
        (CdcOp::Update, Some(_), Some(_)) => {}
        (CdcOp::Update, None, _) => {
            return Err(Refusal::simple(
                "CDC_MISSING_BEFORE_IMAGE",
                "update event requires a before-image",
                CanonicalTerminal::Refuse,
            ));
        }
        (CdcOp::Update, Some(_), None) => {
            return Err(Refusal::simple(
                "CDC_MISSING_AFTER_IMAGE",
                "update event requires an after-image",
                CanonicalTerminal::Refuse,
            ));
        }
        (CdcOp::Delete, Some(_), None) => {}
        (CdcOp::Delete, None, _) => {
            return Err(Refusal::simple(
                "CDC_MISSING_BEFORE_IMAGE",
                "delete event requires a before-image",
                CanonicalTerminal::Refuse,
            ));
        }
        (CdcOp::Delete, Some(_), Some(_)) => {
            return Err(Refusal::simple(
                "CDC_INVALID_DELETE_IMAGE",
                "delete event must not carry an after-image",
                CanonicalTerminal::Refuse,
            ));
        }
    }

    let before_sum = match &event.before_image {
        Some(m) => checked_image_sum(m)?,
        None => 0,
    };
    let after_sum = match &event.after_image {
        Some(m) => checked_image_sum(m)?,
        None => 0,
    };
    let mut out = totals.clone();
    let current = out.get(&event.key).copied().unwrap_or(0);
    let next = current
        .checked_sub(before_sum)
        .and_then(|v| v.checked_add(after_sum))
        .ok_or_else(|| Refusal::overflow("cochain::repair::apply_cdc_event"))?;
    out.insert(event.key.clone(), next);
    Ok(out)
}

/// Deterministic replay (`replay_bqnf.py`): folds CDC events in the given
/// order; replaying the same fixture twice yields the same totals.
pub fn replay_cdc_events(events: &[CdcEvent]) -> Result<BTreeMap<String, i64>, Refusal> {
    let mut totals = BTreeMap::new();
    for event in events {
        totals = apply_cdc_event(&totals, event)?;
    }
    Ok(totals)
}

/// BQNF validator slice (`bqnf_validator.py`): a boundary quotient record is
/// valid on terms when grouped totals match a full recomputation from rows.
pub fn validate_grouped_totals(
    rows: &[(String, i64)],
    totals: &BTreeMap<String, i64>,
) -> Result<CanonicalTerminal, Refusal> {
    let mut recomputed: BTreeMap<String, i64> = BTreeMap::new();
    for (key, amount) in rows {
        let entry = recomputed.entry(key.clone()).or_insert(0);
        *entry = entry
            .checked_add(*amount)
            .ok_or_else(|| Refusal::overflow("cochain::repair::validate_grouped_totals"))?;
    }
    if recomputed == *totals {
        Ok(CanonicalTerminal::Preserve)
    } else {
        Ok(CanonicalTerminal::Repair)
    }
}

/// Pure sign projection returning `-1`, `0`, or `1` for any integer.
pub fn sign_of(value: i64) -> i64 {
    match value.cmp(&0) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

/// Strict F-sign check: accepts only `-1`, `0`, or `1`; any other value refuses.
pub fn fsign(value: i64) -> Result<i64, Refusal> {
    if (-1..=1).contains(&value) {
        Ok(value)
    } else {
        Err(Refusal::simple(
            "FSIGN_OUT_OF_RANGE",
            "sign entry must be -1, 0, or 1",
            CanonicalTerminal::Refuse,
        ))
    }
}

/// Checks a sign vector is a valid F-sign assignment (entries in `-1/0/+1`).
pub fn validate_fsign_vector(signs: &[i64]) -> bool {
    signs.iter().all(|s| (-1..=1).contains(s))
}

/// Sales cochain slice (`sales_cochain.py`): additive insert agrees with full
/// recomputation for a region aggregate.
pub fn sales_region_total(sales: &[(String, i64)], region: &str) -> Result<i64, Refusal> {
    let mut total: i64 = 0;
    for (r, amount) in sales {
        if r == region {
            total = total
                .checked_add(*amount)
                .ok_or_else(|| Refusal::overflow("cochain::repair::sales_region_total"))?;
        }
    }
    Ok(total)
}

/// Whether `sn_dispatch.py` has a check for this contract id. It names the
/// form only: no S(n) form is evaluated in this crate.
pub fn sn_form_is_known(contract_id: &str) -> bool {
    matches!(
        contract_id,
        "nf.derivation.pdnf"
            | "pdnf"
            | "nf.derivation.rpnf"
            | "rpnf"
            | "nf.derivation.scnf"
            | "scnf"
            | "nf.epistemic.state"
            | "state"
            | "nf.epistemic.pvnf"
            | "pvnf"
            | "nf.physics.rpcnf"
    )
}

/// Fixture port check (`fixture_ports.py`): a fixture case is portable when its
/// identifier is non-empty and its expected terminal parses in the closed
/// vocabulary.
pub fn fixture_is_portable(case_id: &str, expected_terminal: &str) -> bool {
    !case_id.trim().is_empty() && CanonicalTerminal::parse(expected_terminal).is_some()
}
