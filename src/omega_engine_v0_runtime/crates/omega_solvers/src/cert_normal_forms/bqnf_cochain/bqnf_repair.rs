//! Incremental BQNF repair of the region sales cache.
//!
//! Ports bqnf_repair.py: drain the unprocessed sales CDC log, repair sums,
//! counts and extrema event by event, repair medians from the quantile
//! cochain within a tolerance (else recompute them), persist the cache,
//! mark the log processed, and audit the cache against base_sales.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/bqnf_repair.rs
//! (port of simplex-normal-forms 17a9adf normal_forms/bqnf_repair.py).
//! AuthorityEffect: None.

use super::bqnf_extrema::{accumulate_delta, apply_addition, apply_removal, RegionCache, RegionDelta, RegionState, RepairTally};
use super::pyval::PyError;
use super::sales_cochain::{compute_true_median, estimate_quantile};
use super::store::{sqlite_sum, CdcLogRow, NormalFormsStore, QuantileRepairLogRow};
use std::collections::{BTreeMap, BTreeSet};

/// The dictionary `process_bqnf_incremental_repair` returns. Keys the Python
/// leaves out on a path are `None` here (`deltas_applied` on the idle and
/// unsupported paths, `error` except on the unsupported path).
#[derive(Clone, Debug, PartialEq)]
pub struct RepairReport {
    pub terminal: String,
    pub events_processed: i64,
    pub verified_consistent: bool,
    pub error: Option<String>,
    pub deltas_applied: Option<BTreeMap<String, RegionDelta>>,
    pub cached_state: BTreeMap<String, (f64, i64)>,
    pub cached_extrema: BTreeMap<String, (Option<f64>, Option<f64>)>,
    pub cached_medians: BTreeMap<String, Option<f64>>,
    pub extrema_repairs: i64,
    pub fallback_recomputations: i64,
    pub quantile_repairs: i64,
    pub quantile_fallback_recomputations: i64,
}

/// Options of the repair batch (the Python keyword defaults).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct RepairOptions {
    pub use_cochain: bool,
    pub track_quantiles: bool,
    pub quantile_tolerance: f64,
}

impl Default for RepairOptions {
    fn default() -> Self {
        RepairOptions { use_cochain: true, track_quantiles: false, quantile_tolerance: 15.0 }
    }
}

type Views = (
    BTreeMap<String, (f64, i64)>,
    BTreeMap<String, (Option<f64>, Option<f64>)>,
    BTreeMap<String, Option<f64>>,
);

fn cache_view(cache: &RegionCache) -> Views {
    let mut state = BTreeMap::new();
    let mut extrema = BTreeMap::new();
    let mut medians = BTreeMap::new();
    for (r, s) in cache.iter() {
        state.insert(r.to_string(), (s.total_sales, s.sale_count));
        extrema.insert(r.to_string(), (s.min_amount, s.max_amount));
        medians.insert(r.to_string(), s.median_amount);
    }
    (state, extrema, medians)
}

fn stored_view(store: &NormalFormsStore) -> Views {
    let mut state = BTreeMap::new();
    let mut extrema = BTreeMap::new();
    let mut medians = BTreeMap::new();
    for row in &store.region_sales_cache {
        state.insert(row.region.clone(), (row.total_sales, row.sale_count));
        extrema.insert(row.region.clone(), (row.min_amount, row.max_amount));
        medians.insert(row.region.clone(), row.median_amount);
    }
    (state, extrema, medians)
}

fn unsupported(op: &str, cache: &RegionCache) -> RepairReport {
    let (cached_state, cached_extrema, cached_medians) = cache_view(cache);
    RepairReport {
        terminal: "Unsupported".into(),
        events_processed: 0,
        verified_consistent: false,
        error: Some(format!(
            "Unsupported CDC operator '{op}' cannot be incrementally maintained without recomputation"
        )),
        deltas_applied: None,
        cached_state,
        cached_extrema,
        cached_medians,
        extrema_repairs: 0,
        fallback_recomputations: 1,
        quantile_repairs: 0,
        quantile_fallback_recomputations: 0,
    }
}

/// Per-region (SUM, COUNT, MIN, MAX) of base_sales, `GROUP BY region`.
fn base_aggregates(store: &NormalFormsStore) -> BTreeMap<String, (f64, i64, f64, f64)> {
    store
        .sales_by_region()
        .into_iter()
        .map(|(r, amounts)| {
            let sum = sqlite_sum(amounts.iter().copied()).unwrap_or(0.0);
            let min = amounts.iter().copied().fold(f64::INFINITY, f64::min);
            let max = amounts.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            (r, (sum, amounts.len() as i64, min, max))
        })
        .collect()
}

fn idle(store: &NormalFormsStore) -> RepairReport {
    let base = base_aggregates(store);
    let base_totals: BTreeMap<String, (f64, i64)> = base.iter().map(|(r, v)| (r.clone(), (v.0, v.1))).collect();
    let base_extrema: BTreeMap<String, (Option<f64>, Option<f64>)> =
        base.iter().map(|(r, v)| (r.clone(), (Some(v.2), Some(v.3)))).collect();
    let (cached, cached_extrema, cached_medians) = stored_view(store);
    let regions: BTreeSet<&String> = cached.keys().chain(base_totals.keys()).collect();
    let consistent =
        cached == base_totals && regions.iter().all(|r| cached_extrema.get(*r) == base_extrema.get(*r));
    RepairReport {
        terminal: if consistent { "Preserve" } else { "Recompute" }.into(),
        events_processed: 0,
        verified_consistent: consistent,
        error: None,
        deltas_applied: None,
        cached_state: cached,
        cached_extrema,
        cached_medians,
        extrema_repairs: 0,
        fallback_recomputations: if consistent { 0 } else { 1 },
        quantile_repairs: 0,
        quantile_fallback_recomputations: 0,
    }
}

fn load_cache(store: &NormalFormsStore) -> RegionCache {
    let mut rows: Vec<_> = store.region_sales_cache.iter().collect();
    rows.sort_by_key(|r| r.rowid);
    let mut cache = RegionCache::new();
    for row in rows {
        cache.insert(
            &row.region,
            RegionState {
                total_sales: row.total_sales,
                sale_count: row.sale_count,
                min_amount: row.min_amount,
                max_amount: row.max_amount,
                median_amount: row.median_amount,
            },
        );
    }
    cache
}

fn quantiles(
    store: &mut NormalFormsStore,
    cache: &mut RegionCache,
    options: &RepairOptions,
    tally: &mut RepairTally,
) -> Result<(), PyError> {
    let tolerance = options.quantile_tolerance;
    let regions: Vec<String> = cache.iter().map(|(r, _)| r.to_string()).collect();
    for region in regions {
        let true_median = compute_true_median(store, &region);
        let estimated = if options.use_cochain { estimate_quantile(store, &region, 0.5) } else { None };
        if let (Some(est), Some(truth)) = (estimated, true_median) {
            let error = (est - truth).abs();
            let within = error <= tolerance;
            if let Some(s) = cache.get_mut(&region) {
                s.median_amount = Some(if within { est } else { truth });
            }
            if within {
                tally.quantile_repairs += 1;
            } else {
                tally.quantile_fallback_recomputations += 1;
                if options.track_quantiles {
                    tally.batch_terminal = "Recompute".into();
                }
            }
            store.push_quantile_log(QuantileRepairLogRow {
                repair_id: 0,
                region: region.clone(),
                op_type: "BATCH".into(),
                affected_amount: None,
                estimated_median: Some(est),
                true_median: Some(truth),
                error_delta: Some(error),
                tolerance: Some(tolerance),
                within_tolerance: within,
                terminal_route: if within { "Repair" } else { "Recompute" }.into(),
                recomputation_fallback_executed: !within,
            })?;
            continue;
        }
        if let Some(s) = cache.get_mut(&region) {
            s.median_amount = true_median;
        }
        let Some(truth) = true_median else { continue };
        tally.quantile_fallback_recomputations += 1;
        if options.track_quantiles {
            tally.batch_terminal = "Recompute".into();
        }
        store.push_quantile_log(QuantileRepairLogRow {
            repair_id: 0,
            region: region.clone(),
            op_type: "BATCH".into(),
            affected_amount: None,
            estimated_median: None,
            true_median: Some(truth),
            error_delta: None,
            tolerance: Some(tolerance),
            within_tolerance: false,
            terminal_route: "Recompute".into(),
            recomputation_fallback_executed: true,
        })?;
    }
    Ok(())
}

fn persist(store: &mut NormalFormsStore, cache: &RegionCache) -> Result<(), PyError> {
    if cache.is_empty() {
        store.region_sales_cache.clear();
    } else {
        store.region_sales_cache.retain(|row| cache.contains(&row.region));
    }
    for (region, s) in cache.iter() {
        store.upsert_cache(region, s.total_sales, s.sale_count, s.min_amount, s.max_amount, s.median_amount)?;
    }
    Ok(())
}

fn none_to_float() -> PyError {
    PyError::type_error("float() argument must be a string or a real number, not 'NoneType'")
}

fn audit(
    store: &NormalFormsStore,
    tally: &RepairTally,
    events: i64,
    deltas: BTreeMap<String, RegionDelta>,
) -> Result<RepairReport, PyError> {
    let recomputed = base_aggregates(store);
    let cached_full: BTreeMap<&str, (f64, i64, Option<f64>, Option<f64>)> = store
        .region_sales_cache
        .iter()
        .map(|r| (r.region.as_str(), (r.total_sales, r.sale_count, r.min_amount, r.max_amount)))
        .collect();
    let same_keys = recomputed.len() == cached_full.len() && recomputed.keys().all(|k| cached_full.contains_key(k.as_str()));
    let mut verified = same_keys;
    if same_keys {
        for (k, rc) in &recomputed {
            let c = cached_full[k.as_str()];
            if rc.1 != c.1 || !((rc.0 - c.0).abs() <= 1e-7) {
                verified = false;
                break;
            }
            let cmin = c.2.ok_or_else(none_to_float)?;
            if !((rc.2 - cmin).abs() <= 1e-7) {
                verified = false;
                break;
            }
            let cmax = c.3.ok_or_else(none_to_float)?;
            if !((rc.3 - cmax).abs() <= 1e-7) {
                verified = false;
                break;
            }
        }
    }
    let (cached_state, cached_extrema, cached_medians) = stored_view(store);
    Ok(RepairReport {
        terminal: tally.batch_terminal.clone(),
        events_processed: events,
        verified_consistent: verified,
        error: None,
        deltas_applied: Some(deltas),
        cached_state,
        cached_extrema,
        cached_medians,
        extrema_repairs: tally.extrema_repairs,
        fallback_recomputations: tally.fallback_recomputations,
        quantile_repairs: tally.quantile_repairs,
        quantile_fallback_recomputations: tally.quantile_fallback_recomputations,
    })
}

fn nonempty(r: &Option<String>) -> Option<&str> {
    r.as_deref().filter(|s| !s.is_empty())
}

/// Drain the unprocessed sales CDC log into the region sales cache.
pub fn process_bqnf_incremental_repair(store: &mut NormalFormsStore, options: &RepairOptions) -> Result<RepairReport, PyError> {
    let mut pending: Vec<CdcLogRow> = store.sales_cdc_log.iter().filter(|r| !r.processed).cloned().collect();
    pending.sort_by_key(|r| r.cdc_id);
    if pending.is_empty() {
        return Ok(idle(store));
    }
    let mut cache = load_cache(store);
    let mut deltas: BTreeMap<String, RegionDelta> = BTreeMap::new();
    let mut tally = RepairTally::default();
    let use_cochain = options.use_cochain;
    for row in &pending {
        let op = row.op_type.as_str();
        if !matches!(op, "INSERT" | "UPDATE" | "DELETE") {
            return Ok(unsupported(op, &cache));
        }
        accumulate_delta(
            &mut deltas,
            op,
            row.old_region.as_deref(),
            row.new_region.as_deref(),
            row.old_amount,
            row.new_amount,
        )?;
        let old = nonempty(&row.old_region).zip(row.old_amount);
        let new = nonempty(&row.new_region).zip(row.new_amount);
        match op {
            "INSERT" => {
                if let Some((r, a)) = new {
                    apply_addition(store, &mut cache, r, a, "INSERT", use_cochain, &mut tally)?;
                }
            }
            "DELETE" => {
                if let Some((r, a)) = old {
                    apply_removal(store, &mut cache, r, a, use_cochain, &mut tally)?;
                }
            }
            _ => {
                if let Some((r, a)) = old {
                    apply_removal(store, &mut cache, r, a, use_cochain, &mut tally)?;
                }
                if let Some((r, a)) = new {
                    apply_addition(store, &mut cache, r, a, "UPDATE", use_cochain, &mut tally)?;
                }
            }
        }
    }
    quantiles(store, &mut cache, options, &mut tally)?;
    persist(store, &cache)?;
    for row in store.sales_cdc_log.iter_mut() {
        row.processed = true;
    }
    audit(store, &tally, pending.len() as i64, deltas)
}
