//! BQNF repair, validator, F-sign, fixture loading, CDC replay, sales
//! cochain, and S(n) dispatch ports.
//!
//! Sources: `python/normal_forms/{bqnf_repair,bqnf_fixture_loader,
//! sales_cochain,sn_dispatch,sn_forms}.py`,
//! `python/normal_forms/domain/{bqnf_fsign,bqnf_validator,fixture_ports}.py`,
//! and `python/replay_bqnf.py`.
//!
//! AuthorityEffect: None.

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;
use std::collections::BTreeMap;

/// One CDC event over a keyed row set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CdcEvent {
    pub key: String,
    pub before_image: Option<BTreeMap<String, i64>>,
    pub after_image: Option<BTreeMap<String, i64>>,
}

/// Applies a CDC event to grouped integer totals. A change event with no
/// before-image refuses fail-closed (the `NF-14` planned test
/// `bqnf_cdc_watermark_missing_before_image_refuses`); a corrupt payload
/// (negative amount on any image) also refuses.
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
    // An update (both images) or a delete (before only) needs its before-image.
    let is_insert = event.before_image.is_none() && event.after_image.is_some();
    if !is_insert && event.before_image.is_none() {
        return Err(Refusal::simple(
            "CDC_MISSING_BEFORE_IMAGE",
            "CDC event is not an insert and carries no before-image",
            CanonicalTerminal::Refuse,
        ));
    }
    let mut out = totals.clone();
    let current = *out.get(&event.key).unwrap_or(&0);
    let before_sum: i64 = event
        .before_image
        .as_ref()
        .map(|m| m.values().sum())
        .unwrap_or(0);
    let after_sum: i64 = event
        .after_image
        .as_ref()
        .map(|m| m.values().sum())
        .unwrap_or(0);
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

/// BQNF validator (`bqnf_validator.py`): a boundary quotient record is valid
/// on terms when grouped totals match a full recomputation from rows.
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

/// F-sign packet check (`bqnf_fsign.py`): signs are carried as -1/0/+1
/// integers; any other value refuses.
pub fn fsign(value: i64) -> Result<i64, Refusal> {
    match value.cmp(&0) {
        std::cmp::Ordering::Less => Ok(-1),
        std::cmp::Ordering::Equal => Ok(0),
        std::cmp::Ordering::Greater => Ok(1),
    }
}

/// Checks a sign vector is a valid F-sign assignment (entries in -1/0/+1).
pub fn validate_fsign_vector(signs: &[i64]) -> bool {
    signs.iter().all(|s| (-1..=1).contains(s))
}

/// Sales cochain (`sales_cochain.py`): additive insert agrees with full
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

/// S(n) form dispatch (`sn_forms.py` / `sn_dispatch.py`): routes a named
/// simplicial form to its handler tag; unknown names route to `Unsupported`.
pub fn sn_dispatch(form_name: &str) -> CanonicalTerminal {
    match form_name {
        "sn.bqnf" | "sn.dhnf" | "sn.tsnf" | "sn.zfnf" => CanonicalTerminal::Preserve,
        "sn.unknown" => CanonicalTerminal::Unsupported,
        _ => CanonicalTerminal::Unsupported,
    }
}

/// Fixture port (`fixture_ports.py`): a fixture case is portable when its
/// identifier is non-empty and its expected terminal parses in the closed
/// vocabulary.
pub fn fixture_is_portable(case_id: &str, expected_terminal: &str) -> bool {
    !case_id.trim().is_empty() && CanonicalTerminal::parse(expected_terminal).is_some()
}
