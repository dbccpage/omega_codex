//! Extremum repair steps for one CDC removal or addition.
//!
//! Ports bqnf_extrema.py. The region cache is an insertion-ordered list of
//! region states (the Python dict of dicts); every repair step is logged to
//! `extrema_repair_log` in the in-memory store.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/bqnf_extrema.rs
//! (port of simplex-normal-forms 17a9adf normal_forms/bqnf_extrema.py).
//! AuthorityEffect: None.

use super::pyval::{float_repr, PyError};
use super::store::{ExtremaRepairLogRow, NormalFormsStore};
use std::collections::BTreeMap;

/// Counters and the batch terminal accumulated over one repair batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairTally {
    pub extrema_repairs: i64,
    pub fallback_recomputations: i64,
    pub quantile_repairs: i64,
    pub quantile_fallback_recomputations: i64,
    pub batch_terminal: String,
}

impl Default for RepairTally {
    fn default() -> Self {
        RepairTally {
            extrema_repairs: 0,
            fallback_recomputations: 0,
            quantile_repairs: 0,
            quantile_fallback_recomputations: 0,
            batch_terminal: "Repair".into(),
        }
    }
}

/// The cached aggregate state of one region.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RegionState {
    pub total_sales: f64,
    pub sale_count: i64,
    pub min_amount: Option<f64>,
    pub max_amount: Option<f64>,
    pub median_amount: Option<f64>,
}

/// Region states in insertion order, as the Python `current_cache` dict keeps them.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct RegionCache {
    entries: Vec<(String, RegionState)>,
}

impl RegionCache {
    pub fn new() -> Self {
        Self::default()
    }
    pub fn get(&self, region: &str) -> Option<&RegionState> {
        self.entries.iter().find(|(r, _)| r == region).map(|(_, s)| s)
    }
    pub fn get_mut(&mut self, region: &str) -> Option<&mut RegionState> {
        self.entries.iter_mut().find(|(r, _)| r == region).map(|(_, s)| s)
    }
    /// Insert or replace; a new region goes to the end.
    pub fn insert(&mut self, region: &str, state: RegionState) {
        match self.get_mut(region) {
            Some(s) => *s = state,
            None => self.entries.push((region.to_string(), state)),
        }
    }
    pub fn remove(&mut self, region: &str) -> Option<RegionState> {
        let i = self.entries.iter().position(|(r, _)| r == region)?;
        Some(self.entries.remove(i).1)
    }
    pub fn contains(&self, region: &str) -> bool {
        self.get(region).is_some()
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn iter(&self) -> impl Iterator<Item = (&str, &RegionState)> {
        self.entries.iter().map(|(r, s)| (r.as_str(), s))
    }
}

/// Net change of one region accumulated over a batch.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct RegionDelta {
    pub amount: f64,
    pub count: i64,
}

/// `ensure_extrema_repair_log_table`: the in-memory store always has the table.
pub fn ensure_extrema_repair_log_table(_store: &mut NormalFormsStore) {}

#[allow(clippy::too_many_arguments)]
fn log(
    store: &mut NormalFormsStore,
    region: &str,
    op_type: &str,
    amount: f64,
    destructive: bool,
    cochain_available: bool,
    route: &str,
    old_min: Option<f64>,
    new_min: Option<f64>,
    old_max: Option<f64>,
    new_max: Option<f64>,
    recomputed: bool,
) -> Result<(), PyError> {
    store.push_extrema_log(ExtremaRepairLogRow {
        repair_id: 0,
        region: region.to_string(),
        op_type: op_type.to_string(),
        affected_amount: Some(amount),
        is_destructive: destructive,
        cochain_available,
        terminal_route: route.to_string(),
        old_min,
        new_min,
        old_max,
        new_max,
        recomputation_fallback_executed: recomputed,
    })
}

fn show_region(r: Option<&str>) -> String {
    r.map_or_else(|| "None".to_string(), str::to_string)
}

fn show_amount(a: Option<f64>) -> String {
    a.map_or_else(|| "None".to_string(), float_repr)
}

/// Fold one CDC event into the per-region deltas; missing images raise ValueError.
pub fn accumulate_delta(
    region_deltas: &mut BTreeMap<String, RegionDelta>,
    op: &str,
    old_region: Option<&str>,
    new_region: Option<&str>,
    old_amount: Option<f64>,
    new_amount: Option<f64>,
) -> Result<(), PyError> {
    match op {
        "INSERT" => {
            let (Some(r), Some(a)) = (new_region, new_amount) else {
                return Err(PyError::value_error(format!(
                    "INSERT event missing required new image: region={}, amount={}",
                    show_region(new_region),
                    show_amount(new_amount)
                )));
            };
            let d = region_deltas.entry(r.to_string()).or_default();
            d.amount += a;
            d.count += 1;
        }
        "DELETE" => {
            let (Some(r), Some(a)) = (old_region, old_amount) else {
                return Err(PyError::value_error(format!(
                    "DELETE event missing required old image: region={}, amount={}",
                    show_region(old_region),
                    show_amount(old_amount)
                )));
            };
            let d = region_deltas.entry(r.to_string()).or_default();
            d.amount -= a;
            d.count -= 1;
        }
        _ => {
            let (Some(or), Some(nr), Some(oa), Some(na)) = (old_region, new_region, old_amount, new_amount) else {
                return Err(PyError::value_error(format!(
                    "UPDATE event missing required images: old=({}, {}), new=({}, {})",
                    show_region(old_region),
                    show_amount(old_amount),
                    show_region(new_region),
                    show_amount(new_amount)
                )));
            };
            if or == nr {
                region_deltas.entry(nr.to_string()).or_default().amount += na - oa;
            } else {
                let d = region_deltas.entry(or.to_string()).or_default();
                d.amount -= oa;
                d.count -= 1;
                let d = region_deltas.entry(nr.to_string()).or_default();
                d.amount += na;
                d.count += 1;
            }
        }
    }
    Ok(())
}

/// Remove one amount from a region's cached state, repairing min/max from the
/// extremum cochain when it was an extremum, else recomputing from base_sales.
pub fn apply_removal(
    store: &mut NormalFormsStore,
    cache: &mut RegionCache,
    region: &str,
    amount: f64,
    use_cochain: bool,
    tally: &mut RepairTally,
) -> Result<(), PyError> {
    let Some(state) = cache.get_mut(region) else { return Ok(()) };
    let (old_min, old_max) = (state.min_amount, state.max_amount);
    state.total_sales -= amount;
    state.sale_count = state.sale_count.checked_sub(1).ok_or_else(|| PyError::overflow("sale_count underflow"))?;
    if state.sale_count <= 0 {
        cache.remove(region);
        return log(store, region, "DELETE", amount, true, use_cochain, "Repair", old_min, None, old_max, None, false);
    }
    let destructive = old_min == Some(amount) || old_max == Some(amount);
    if !destructive {
        tally.extrema_repairs += 1;
        return log(store, region, "DELETE", amount, false, use_cochain, "Repair", old_min, old_min, old_max, old_max, false);
    }
    if use_cochain {
        let mut amounts = store.region_extremum_cochain.keys().filter(|(r, _)| r == region).map(|(_, a)| a.get());
        let row_min = amounts.next();
        let row_max = amounts.next_back().or(row_min);
        if let (Some(new_min), Some(new_max)) = (row_min, row_max) {
            if let Some(state) = cache.get_mut(region) {
                state.min_amount = Some(new_min);
                state.max_amount = Some(new_max);
            }
            tally.extrema_repairs += 1;
            return log(store, region, "DELETE", amount, true, true, "Repair", old_min, Some(new_min), old_max, Some(new_max), false);
        }
    }
    let amounts = store.sale_amounts(region);
    let new_min = amounts.iter().copied().reduce(f64::min);
    let new_max = amounts.iter().copied().reduce(f64::max);
    if let Some(state) = cache.get_mut(region) {
        state.min_amount = new_min;
        state.max_amount = new_max;
    }
    tally.fallback_recomputations += 1;
    tally.batch_terminal = "Recompute".into();
    log(store, region, "DELETE", amount, true, false, "Recompute", old_min, new_min, old_max, new_max, true)
}

/// Add one amount to a region's cached state (opening the region if new).
pub fn apply_addition(
    store: &mut NormalFormsStore,
    cache: &mut RegionCache,
    region: &str,
    amount: f64,
    op_label: &str,
    use_cochain: bool,
    tally: &mut RepairTally,
) -> Result<(), PyError> {
    let Some(state) = cache.get_mut(region) else {
        cache.insert(
            region,
            RegionState {
                total_sales: amount,
                sale_count: 1,
                min_amount: Some(amount),
                max_amount: Some(amount),
                median_amount: Some(amount),
            },
        );
        return log(store, region, op_label, amount, false, use_cochain, "Repair", None, Some(amount), None, Some(amount), false);
    };
    let (old_min, old_max) = (state.min_amount, state.max_amount);
    state.total_sales += amount;
    state.sale_count = state.sale_count.checked_add(1).ok_or_else(|| PyError::overflow("sale_count overflow"))?;
    let new_min = match old_min {
        Some(m) if !(amount < m) => m,
        _ => amount,
    };
    let new_max = match old_max {
        Some(m) if !(amount > m) => m,
        _ => amount,
    };
    state.min_amount = Some(new_min);
    state.max_amount = Some(new_max);
    tally.extrema_repairs += 1;
    log(store, region, op_label, amount, false, use_cochain, "Repair", old_min, Some(new_min), old_max, Some(new_max), false)
}
