//! Hops 2 and 2b of the multi-hop pipeline: streaming BQNF delta repair and the
//! MIN/MAX extremum and quantile cochains, both checked against a 3NF projection-join.
//!
//! Ports `BqnfStreamStageReceipt`, `SalesCochainCdcSpec`,
//! `CochainExtremaQuantileStageReceipt`, `_compute_boundary_group_totals`,
//! `_apply_cdc_event_to_rows`, `evaluate_stage2_bqnf_stream` and
//! `evaluate_stage2b_cochain_extrema_quantiles` from
//! `normal_forms/multi_hop_composition.py`. The SQLite session of the Python
//! is the in-memory [`NormalFormsEvaluator`] of the cochain port.
//!
//! Group totals are keyed by [`PyKey`], the hashable Python value of the group
//! column, so an integer customer key and a string region key behave as the
//! Python dictionary keys do.

use std::collections::BTreeMap;

use serde_json::Value;

use crate::cochain::bqnf_repair::RepairOptions;
use crate::cochain::bqnf_validator::{BqnfBoundary, BqnfCdcEvent, BqnfValidator};
use crate::cochain::evaluator::NormalFormsEvaluator;
use crate::cochain::pyval::{float_repr, py_eq, py_float, py_key, PyError, PyKey};
use crate::cochain::sales_cochain::{BucketSettings, CdcOptions, SalesCdcEvent};
use crate::cochain::store::NormalFormsStore;
use crate::domain::relational::{AttrSet, RelationalSchema};

use super::ledger::Row;
use super::pyhelp::{float_get_or_zero, float_item, get_or_null, int_item, str_tuple_repr};
use super::relational_hop::{check_instance_satisfies_fds, encode_composite_group_key, project_and_rejoin};

/// Group totals keyed by the Python value of the group column.
pub type GroupTotals = BTreeMap<PyKey, f64>;

/// CPython 3.12+ `sum()` over floats (Neumaier compensated summation from 0).
pub(crate) fn py_sum(values: &[f64]) -> f64 {
    let (mut hi, mut lo) = (0.0f64, 0.0f64);
    for &x in values {
        let t = hi + x;
        if hi.abs() >= x.abs() {
            lo += (hi - t) + x;
        } else {
            lo += (x - t) + hi;
        }
        hi = t;
    }
    if lo != 0.0 && lo.is_finite() {
        hi += lo;
    }
    hi
}

/// `_compute_boundary_group_totals`: predicated SUM of the boundary value column per group.
///
/// Groups default to `customer_id`; several groups (or `force_string_key`) key
/// the totals by the composite string. Totals within 1e-12 of zero are dropped.
pub fn compute_boundary_group_totals(
    rows: &[Row],
    boundary: &BqnfBoundary,
    force_string_key: bool,
) -> Result<GroupTotals, PyError> {
    let groups: Vec<String> =
        if boundary.groups.is_empty() { vec!["customer_id".to_string()] } else { boundary.groups.clone() };
    let val_attr = if boundary.attributes.iter().any(|a| a == "amount") {
        "amount".to_string()
    } else {
        boundary.attributes.last().cloned().unwrap_or_else(|| "amount".to_string())
    };
    let pred = boundary.predicates.first().map(String::as_str).unwrap_or("");
    let mut totals = GroupTotals::new();
    for row in rows {
        if BqnfValidator::parse_predicate(pred, row) {
            let key = if groups.len() > 1 || force_string_key {
                PyKey::Str(encode_composite_group_key(row, &groups)?)
            } else {
                py_key(get_or_null(row, &groups[0]))?
            };
            let add = float_get_or_zero(row, &val_attr)?;
            let slot = totals.entry(key).or_insert(0.0);
            *slot += add;
        }
    }
    totals.retain(|_, v| v.abs() > 1e-12);
    Ok(totals)
}

/// `_apply_cdc_event_to_rows`: the instance after one CDC event, matched on the primary key.
pub fn apply_cdc_event_to_rows(rows: &[Row], event: &BqnfCdcEvent, pk_attr: &str) -> Vec<Row> {
    let mut updated: Vec<Row> = rows.to_vec();
    let pk_of = |r: &Row| get_or_null(r, pk_attr).clone();
    match (event.op.as_str(), &event.old, &event.new) {
        ("INSERT", _, Some(new)) => {
            let pk_val = get_or_null(new, pk_attr).clone();
            updated.retain(|r| !py_eq(&pk_of(r), &pk_val));
            updated.push(new.clone());
        }
        ("DELETE", Some(old), _) => {
            let pk_val = get_or_null(old, pk_attr).clone();
            updated.retain(|r| !py_eq(&pk_of(r), &pk_val));
        }
        ("UPDATE", Some(old), Some(new)) => {
            let pk_val = old.get(pk_attr).cloned().unwrap_or_else(|| get_or_null(new, pk_attr).clone());
            if let Some(r) = updated.iter_mut().find(|r| py_eq(&pk_of(r), &pk_val)) {
                for (k, v) in new {
                    r.insert(k.clone(), v.clone());
                }
            }
        }
        _ => {}
    }
    updated
}

/// Receipt of Hop 2 (streaming BQNF delta evaluation over normalized relvars).
#[derive(Clone, Debug, PartialEq)]
pub struct BqnfStreamStageReceipt {
    pub terminal_route: String,
    pub canonical_terminal: String,
    pub event_decisions: Vec<String>,
    pub obstruction_classes: Vec<String>,
    pub incremental_totals_by_group: GroupTotals,
    pub batch_rejoined_totals_by_group: GroupTotals,
    pub commutes_with_relational_join: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

/// Hop 2: evaluate each CDC event with BQNF, apply it to the instance, keep the
/// incremental totals, and check they agree with a batch re-evaluation of the 3NF rejoin.
pub fn evaluate_stage2_bqnf_stream(
    schema: &RelationalSchema,
    nf3_components: &[AttrSet],
    initial_rows: &[Row],
    boundary: &BqnfBoundary,
    cdc_events: &[BqnfCdcEvent],
    pk_attribute: &str,
) -> Result<(BqnfStreamStageReceipt, Vec<Row>), PyError> {
    let mut current: Vec<Row> = initial_rows.to_vec();
    let mut inc = compute_boundary_group_totals(&current, boundary, false)?;
    let mut decisions: Vec<String> = Vec::new();
    let mut obstructions: Vec<String> = Vec::new();
    let group_attr = boundary.groups.first().cloned().unwrap_or_else(|| "customer_id".to_string());
    let failed = |route: &str, decisions: &[String], obstructions: &[String], inc: &GroupTotals, reason: Option<String>| {
        BqnfStreamStageReceipt {
            terminal_route: route.to_string(),
            canonical_terminal: route.to_string(),
            event_decisions: decisions.to_vec(),
            obstruction_classes: obstructions.to_vec(),
            incremental_totals_by_group: inc.clone(),
            batch_rejoined_totals_by_group: inc.clone(),
            commutes_with_relational_join: false,
            certified: false,
            authorized: false,
            authority_effect: "None".to_string(),
            reason,
        }
    };

    for ev in cdc_events {
        let res = BqnfValidator::evaluate(boundary, ev, None)?;
        decisions.push(res.terminal_route.clone());
        obstructions.push(res.obstruction_class.clone());
        if matches!(res.terminal_route.as_str(), "Invalidate" | "Unsupported" | "Refuse" | "ClosureFailure") {
            let r = failed(&res.terminal_route, &decisions, &obstructions, &inc, res.reason.clone());
            return Ok((r, current));
        }
        let candidate = apply_cdc_event_to_rows(&current, ev, pk_attribute);
        let (fd_ok, fd_err) = check_instance_satisfies_fds(&candidate, &schema.dependencies);
        if !fd_ok {
            let reason = format!("CDC event violated declared FD in normalized relvars: {}", fd_err.unwrap_or_default());
            return Ok((failed("ClosureFailure", &decisions, &obstructions, &inc, Some(reason)), current));
        }
        current = candidate;
        if res.terminal_route == "Repair" {
            if let Some(repair) = &res.repair {
                let m = repair.to_map();
                let g = m
                    .get(&group_attr)
                    .or_else(|| m.get("customer_id"))
                    .or_else(|| m.get("group_key"))
                    .cloned()
                    .unwrap_or(Value::Null);
                let delta = match m.get("delta_revenue").or_else(|| m.get("delta_sum")) {
                    Some(v) => py_float(v)?,
                    None => 0.0,
                };
                let key = py_key(&g)?;
                let new_val = inc.get(&key).copied().unwrap_or(0.0) + delta;
                if new_val.abs() <= 1e-12 {
                    inc.remove(&key);
                } else {
                    inc.insert(key, new_val);
                }
            }
        }
    }

    let (rejoin_ok, rejoined, _) = project_and_rejoin(&current, &schema.attributes, nf3_components)?;
    let batch = compute_boundary_group_totals(&rejoined, boundary, false)?;
    let commutes = rejoin_ok
        && inc.keys().chain(batch.keys()).all(|g| {
            (inc.get(g).copied().unwrap_or(0.0) - batch.get(g).copied().unwrap_or(0.0)).abs() <= 1e-9
        });
    let mut route = if decisions.iter().any(|d| d == "Repair") { "Repair" } else { "Preserve" };
    if !commutes {
        route = "ClosureFailure";
    }
    let receipt = BqnfStreamStageReceipt {
        terminal_route: route.to_string(),
        canonical_terminal: route.to_string(),
        event_decisions: decisions,
        obstruction_classes: obstructions,
        incremental_totals_by_group: inc,
        batch_rejoined_totals_by_group: batch,
        commutes_with_relational_join: commutes,
        certified: commutes,
        authorized: false,
        authority_effect: "None".to_string(),
        reason: if commutes {
            None
        } else {
            Some("Incremental BQNF state diverged from 3NF projection-join batch evaluation".to_string())
        },
    };
    Ok((receipt, rejoined))
}

/// One streaming CDC event for the extremum and quantile cochain engine.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct SalesCochainCdcSpec {
    pub op_type: String,
    pub sale_id: i64,
    pub old_region: Option<String>,
    pub new_region: Option<String>,
    pub old_amount: Option<f64>,
    pub new_amount: Option<f64>,
    pub old_row: Option<Row>,
    pub new_row: Option<Row>,
    pub event_timestamp: Option<f64>,
    pub ingestion_timestamp: Option<f64>,
}

impl SalesCochainCdcSpec {
    /// An event with the given operation and key and every optional field `None`.
    pub fn new(op_type: &str, sale_id: i64) -> Self {
        SalesCochainCdcSpec { op_type: op_type.to_string(), sale_id, ..Default::default() }
    }
}

/// Cached (total, count) of one group.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GroupState {
    pub total: f64,
    pub count: i64,
}

/// Cached MIN and MAX of one group.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GroupExtrema {
    pub min: Option<f64>,
    pub max: Option<f64>,
}

/// Receipt of Hop 2b (MIN/MAX priority-queue cochain and epsilon-BQNF quantile sketch).
#[derive(Clone, Debug, PartialEq)]
pub struct CochainExtremaQuantileStageReceipt {
    pub terminal_route: String,
    pub canonical_terminal: String,
    pub step_terminals: Vec<String>,
    pub events_processed: i64,
    pub verified_consistent: bool,
    pub commutes_with_3nf_rejoin: bool,
    pub quantile_accuracy_verified: bool,
    pub cached_state: BTreeMap<String, GroupState>,
    pub cached_extrema: BTreeMap<String, GroupExtrema>,
    pub cached_medians: BTreeMap<String, Option<f64>>,
    pub true_medians: BTreeMap<String, Option<f64>>,
    pub extrema_repairs: i64,
    pub fallback_recomputations: i64,
    pub quantile_repairs: i64,
    pub quantile_fallback_recomputations: i64,
    pub certified: bool,
    pub group_attributes: Vec<String>,
    pub dynamic_buckets_enabled: bool,
    pub bucket_splits_executed: i64,
    pub bucket_merges_executed: i64,
    pub quantile_invariants_verified: bool,
    pub active_bucket_counts: BTreeMap<String, i64>,
    pub authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

/// The keyword options shared by Hop 2b, the extended pipeline and the watermarked stream.
#[derive(Clone, Debug, PartialEq)]
pub struct CochainOptions {
    pub use_cochain: bool,
    pub track_quantiles: bool,
    pub quantile_tolerance: f64,
    pub pk_attribute: String,
    pub group_attributes: Vec<String>,
    pub dynamic_buckets: bool,
    pub bucket_width: f64,
    pub split_threshold: i64,
    pub merge_threshold: i64,
    pub min_bucket_width: f64,
}

impl Default for CochainOptions {
    /// The Python keyword defaults of Hop 2b and `run_extended_multi_hop_pipeline`.
    fn default() -> Self {
        CochainOptions {
            use_cochain: true,
            track_quantiles: true,
            quantile_tolerance: 15.0,
            pk_attribute: "sale_id".to_string(),
            group_attributes: vec!["region".to_string()],
            dynamic_buckets: false,
            bucket_width: 10.0,
            split_threshold: 8,
            merge_threshold: 3,
            min_bucket_width: 0.625,
        }
    }
}

impl CochainOptions {
    /// The Python keyword defaults of `evaluate_watermarked_cdc_stream_with_observer_poset`
    /// (dynamic buckets on).
    pub fn watermarked() -> Self {
        CochainOptions { dynamic_buckets: true, ..Self::default() }
    }

    pub(crate) fn cdc_options(&self) -> CdcOptions {
        CdcOptions {
            maintain_cochain: self.use_cochain,
            dynamic_buckets: self.dynamic_buckets,
            buckets: BucketSettings {
                bucket_width: self.bucket_width,
                split_threshold: self.split_threshold,
                merge_threshold: self.merge_threshold,
                min_bucket_width: self.min_bucket_width,
            },
        }
    }

    pub(crate) fn repair_options(&self) -> RepairOptions {
        RepairOptions {
            use_cochain: self.use_cochain,
            track_quantiles: self.track_quantiles,
            quantile_tolerance: self.quantile_tolerance,
        }
    }

    fn bucket_config_invalid(&self) -> bool {
        self.dynamic_buckets
            && (self.bucket_width <= 0.0
                || self.min_bucket_width <= 0.0
                || self.min_bucket_width > self.bucket_width + 1e-12
                || self.split_threshold < 2
                || self.merge_threshold < 0
                || self.merge_threshold >= self.split_threshold)
    }
}

/// Running counters of one Hop 2b stream.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    events: i64,
    extrema: i64,
    fallback: i64,
    quantile: i64,
    quantile_fallback: i64,
    splits: i64,
    merges: i64,
}

fn refused_2b(
    route: &str,
    steps: Vec<String>,
    tally: &Tally,
    group_attributes: &[String],
    dynamic: bool,
    early: bool,
    reason: String,
) -> CochainExtremaQuantileStageReceipt {
    CochainExtremaQuantileStageReceipt {
        terminal_route: route.to_string(),
        canonical_terminal: route.to_string(),
        step_terminals: steps,
        events_processed: tally.events,
        verified_consistent: false,
        commutes_with_3nf_rejoin: false,
        quantile_accuracy_verified: false,
        cached_state: BTreeMap::new(),
        cached_extrema: BTreeMap::new(),
        cached_medians: BTreeMap::new(),
        true_medians: BTreeMap::new(),
        extrema_repairs: tally.extrema,
        fallback_recomputations: tally.fallback,
        quantile_repairs: tally.quantile,
        quantile_fallback_recomputations: tally.quantile_fallback,
        certified: false,
        group_attributes: group_attributes.to_vec(),
        dynamic_buckets_enabled: dynamic,
        bucket_splits_executed: if early { 0 } else { tally.splits },
        bucket_merges_executed: if early { 0 } else { tally.merges },
        quantile_invariants_verified: !early,
        active_bucket_counts: BTreeMap::new(),
        authorized: false,
        authority_effect: "None".to_string(),
        reason: Some(reason),
    }
}

/// `SELECT region, COUNT(*) FROM region_quantile_cochain WHERE count > 0 GROUP BY region`.
pub(crate) fn active_bucket_counts(store: &NormalFormsStore) -> BTreeMap<String, i64> {
    let mut out = BTreeMap::new();
    for b in store.region_quantile_cochain.iter().filter(|b| b.count > 0) {
        *out.entry(b.region.clone()).or_insert(0) += 1;
    }
    out
}

/// The old and new group keys of an event: from its row images when they hold
/// every group column, else from its declared regions, else (old key only)
/// from the matching current row.
pub(crate) fn resolve_group_keys(
    ev: &SalesCochainCdcSpec,
    current: &[Row],
    grp: &[String],
    pk: &str,
) -> Result<(Option<String>, Option<String>), PyError> {
    let has_all = |r: &Row| grp.iter().all(|g| r.contains_key(g));
    let mut old_key = ev.old_region.clone();
    let mut new_key = ev.new_region.clone();
    match &ev.old_row {
        Some(r) if has_all(r) => old_key = Some(encode_composite_group_key(r, grp)?),
        _ => {
            if old_key.is_none() && matches!(ev.op_type.as_str(), "DELETE" | "UPDATE") {
                let mut matched = None;
                for r in current {
                    if int_item(r, pk)? == ev.sale_id {
                        matched = Some(r);
                        break;
                    }
                }
                if let Some(m) = matched.filter(|m| has_all(m)) {
                    old_key = Some(encode_composite_group_key(m, grp)?);
                }
            }
        }
    }
    if let Some(r) = ev.new_row.as_ref().filter(|r| has_all(r)) {
        new_key = Some(encode_composite_group_key(r, grp)?);
    }
    Ok((old_key, new_key))
}

pub(crate) fn sales_event(
    ev: &SalesCochainCdcSpec,
    old_key: Option<String>,
    new_key: Option<String>,
) -> SalesCdcEvent {
    SalesCdcEvent {
        op_type: ev.op_type.clone(),
        sale_id: ev.sale_id,
        old_region: old_key,
        new_region: new_key,
        old_amount: ev.old_amount,
        new_amount: ev.new_amount,
    }
}

fn rows_without(current: &[Row], pk: &str, sale_id: i64) -> Result<Vec<Row>, PyError> {
    let mut out = Vec::new();
    for r in current {
        if int_item(r, pk)? != sale_id {
            out.push(r.clone());
        }
    }
    Ok(out)
}

fn rows_replacing(current: &[Row], pk: &str, sale_id: i64, new_row: &Row) -> Result<Vec<Row>, PyError> {
    let mut out = Vec::new();
    for r in current {
        out.push(if int_item(r, pk)? == sale_id { new_row.clone() } else { r.clone() });
    }
    Ok(out)
}

/// Hop 2b: maintain MIN/MAX priority-queue cochains and quantile sketches (with
/// optional dynamic dyadic buckets and composite group keys) over a 3NF
/// instance, and check the caches against a 3NF rejoin and the true medians.
///
/// Returns the receipt and the rejoined final instance.
pub fn evaluate_stage2b_cochain_extrema_quantiles(
    schema: &RelationalSchema,
    nf3_components: &[AttrSet],
    initial_rows: &[Row],
    cochain_cdc_events: &[SalesCochainCdcSpec],
    options: &CochainOptions,
) -> Result<(CochainExtremaQuantileStageReceipt, Vec<Row>), PyError> {
    let mut current: Vec<Row> = initial_rows.to_vec();
    let grp = &options.group_attributes;
    let pk = options.pk_attribute.as_str();
    let dynamic = options.dynamic_buckets;
    let mut tally = Tally::default();
    let refuse_early = |reason: String, tally: &Tally| {
        refused_2b("Refuse", vec!["Refuse".to_string()], tally, grp, dynamic, true, reason)
    };

    if grp.is_empty() || grp.iter().any(|g| !schema.attributes.contains(g)) {
        let reason = format!("Invalid or undeclared group_attributes: {}", str_tuple_repr(grp));
        return Ok((refuse_early(reason, &tally), current));
    }
    if options.bucket_config_invalid() {
        let reason = format!(
            "Invalid dynamic bucket configuration: bucket_width={}, min_bucket_width={}, split_threshold={}, merge_threshold={}",
            float_repr(options.bucket_width),
            float_repr(options.min_bucket_width),
            options.split_threshold,
            options.merge_threshold
        );
        return Ok((refuse_early(reason, &tally), current));
    }

    let cdc = options.cdc_options();
    let repair = options.repair_options();
    let mut evaluator = NormalFormsEvaluator::new();
    for row in &current {
        if !row.contains_key(pk) || !row.contains_key("amount") || grp.iter().any(|g| !row.contains_key(g)) {
            let reason =
                format!("Initial row missing required cochain attributes ({pk}, {}, amount)", str_tuple_repr(grp));
            return Ok((refuse_early(reason, &Tally::default()), current));
        }
        let key = encode_composite_group_key(row, grp)?;
        let ev = SalesCdcEvent::insert(int_item(row, pk)?, &key, float_item(row, "amount")?);
        let reb = evaluator.apply_sales_cdc(&ev, &cdc)?;
        tally.splits += reb.splits_executed;
        tally.merges += reb.merges_executed;
    }
    let init_audit = evaluator.process_bqnf_incremental_repair(&repair)?;
    let mut steps: Vec<String> = Vec::new();
    let mut all_consistent = init_audit.verified_consistent;
    let mut last_audit = init_audit;

    for ev in cochain_cdc_events {
        let (old_key, new_key) = resolve_group_keys(ev, &current, grp, pk)?;
        let stop = |route: &str, steps: &[String], tally: &Tally, reason: String| {
            let mut s = steps.to_vec();
            s.push(route.to_string());
            refused_2b(route, s, tally, grp, dynamic, false, reason)
        };
        let candidate = match ev.op_type.as_str() {
            "INSERT" => {
                let Some(new_row) = ev.new_row.as_ref().filter(|_| new_key.is_some() && ev.new_amount.is_some())
                else {
                    let reason = "INSERT CDC event missing new group key, new_amount, or new_row payload".to_string();
                    return Ok((stop("Invalidate", &steps, &tally, reason), current));
                };
                let mut c = rows_without(&current, pk, ev.sale_id)?;
                c.push(new_row.clone());
                c
            }
            "DELETE" => {
                if old_key.is_none() || ev.old_amount.is_none() {
                    let reason = "DELETE CDC event missing old group key or old_amount".to_string();
                    return Ok((stop("Invalidate", &steps, &tally, reason), current));
                }
                rows_without(&current, pk, ev.sale_id)?
            }
            "UPDATE" => {
                let complete = old_key.is_some() && ev.old_amount.is_some() && new_key.is_some() && ev.new_amount.is_some();
                let Some(new_row) = ev.new_row.as_ref().filter(|_| complete) else {
                    let reason = "UPDATE CDC event missing old/new group key, amount, or new_row payload".to_string();
                    return Ok((stop("Invalidate", &steps, &tally, reason), current));
                };
                rows_replacing(&current, pk, ev.sale_id, new_row)?
            }
            other => {
                let reason = format!("Unsupported CDC op_type '{other}'");
                return Ok((stop("Unsupported", &steps, &tally, reason), current));
            }
        };
        let (fd_ok, fd_err) = check_instance_satisfies_fds(&candidate, &schema.dependencies);
        if !fd_ok {
            let reason = format!("CDC mutation violated declared FD in 3NF relvars: {}", fd_err.unwrap_or_default());
            return Ok((stop("ClosureFailure", &steps, &tally, reason), current));
        }
        current = candidate;
        let reb = evaluator.apply_sales_cdc(&sales_event(ev, old_key, new_key), &cdc)?;
        tally.splits += reb.splits_executed;
        tally.merges += reb.merges_executed;
        let audit = evaluator.process_bqnf_incremental_repair(&repair)?;
        tally.events += audit.events_processed;
        tally.extrema += audit.extrema_repairs;
        tally.fallback += audit.fallback_recomputations;
        tally.quantile += audit.quantile_repairs;
        tally.quantile_fallback += audit.quantile_fallback_recomputations;
        steps.push(audit.terminal.clone());
        all_consistent = all_consistent && audit.verified_consistent;
        last_audit = audit;
    }

    let (rejoin_ok, rejoined, _) = project_and_rejoin(&current, &schema.attributes, nf3_components)?;
    let mut by_region: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    for r in &rejoined {
        let reg = encode_composite_group_key(r, grp)?;
        by_region.entry(reg).or_default().push(float_item(r, "amount")?);
    }
    let cached_state: BTreeMap<String, GroupState> =
        last_audit.cached_state.iter().map(|(k, (t, c))| (k.clone(), GroupState { total: *t, count: *c })).collect();
    let cached_extrema: BTreeMap<String, GroupExtrema> = last_audit
        .cached_extrema
        .iter()
        .map(|(k, (lo, hi))| (k.clone(), GroupExtrema { min: *lo, max: *hi }))
        .collect();
    let cached_medians = last_audit.cached_medians.clone();

    let mut commutes = rejoin_ok && all_consistent;
    let regs: std::collections::BTreeSet<&String> = cached_state.keys().chain(by_region.keys()).collect();
    for reg in regs {
        let vals = by_region.get(reg).map(Vec::as_slice).unwrap_or(&[]);
        let st = cached_state.get(reg).copied().unwrap_or(GroupState { total: 0.0, count: 0 });
        let ex = cached_extrema.get(reg).copied().unwrap_or(GroupExtrema { min: None, max: None });
        if vals.is_empty() {
            if st.count != 0 || ex.min.is_some() || ex.max.is_some() {
                commutes = false;
            }
        } else {
            if st.count != vals.len() as i64 {
                commutes = false;
            }
            if (st.total - py_sum(vals)).abs() > 1e-9 {
                commutes = false;
            }
            let lo = vals.iter().copied().fold(vals[0], |a, b| if b < a { b } else { a });
            let hi = vals.iter().copied().fold(vals[0], |a, b| if b > a { b } else { a });
            if ex.min.map_or(true, |m| (m - lo).abs() > 1e-9) {
                commutes = false;
            }
            if ex.max.map_or(true, |m| (m - hi).abs() > 1e-9) {
                commutes = false;
            }
        }
    }

    let mut true_medians = BTreeMap::new();
    let mut quantile_ok = true;
    for reg in by_region.keys() {
        let t_med = evaluator.compute_true_median(reg);
        true_medians.insert(reg.clone(), t_med);
        if let Some(t) = t_med {
            match cached_medians.get(reg).copied().flatten() {
                Some(c) if (c - t).abs() <= options.quantile_tolerance + 1e-9 => {}
                _ => quantile_ok = false,
            }
        }
    }
    let q_inv_ok = if options.use_cochain { evaluator.verify_quantile_cochain_invariants(None).0 } else { true };
    let bucket_counts = active_bucket_counts(evaluator.store());

    let (route, cert) = if !commutes || !quantile_ok || !q_inv_ok {
        ("ClosureFailure", false)
    } else if steps.iter().any(|s| s == "Recompute") {
        ("Recompute", true)
    } else if steps.iter().any(|s| s == "Repair") || tally.events > 0 {
        ("Repair", true)
    } else {
        ("Preserve", true)
    };
    let receipt = CochainExtremaQuantileStageReceipt {
        terminal_route: route.to_string(),
        canonical_terminal: route.to_string(),
        step_terminals: steps,
        events_processed: tally.events,
        verified_consistent: all_consistent,
        commutes_with_3nf_rejoin: commutes,
        quantile_accuracy_verified: quantile_ok,
        cached_state,
        cached_extrema,
        cached_medians,
        true_medians,
        extrema_repairs: tally.extrema,
        fallback_recomputations: tally.fallback,
        quantile_repairs: tally.quantile,
        quantile_fallback_recomputations: tally.quantile_fallback,
        certified: cert,
        group_attributes: grp.clone(),
        dynamic_buckets_enabled: dynamic,
        bucket_splits_executed: tally.splits,
        bucket_merges_executed: tally.merges,
        quantile_invariants_verified: q_inv_ok,
        active_bucket_counts: bucket_counts,
        authorized: false,
        authority_effect: "None".to_string(),
        reason: if cert { None } else { Some("Cochain extrema/quantile state diverged from 3NF projection-join".to_string()) },
    };
    Ok((receipt, rejoined))
}
