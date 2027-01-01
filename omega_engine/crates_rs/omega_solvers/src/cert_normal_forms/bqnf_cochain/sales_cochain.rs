//! CDC application and the extremum and quantile cochains, including dynamic
//! dyadic bucket-boundary splitting and merging under skewed streams.
//!
//! Ports sales_cochain.py. Each function takes the in-memory
//! [`NormalFormsStore`] where the Python takes a SQLite connection, and runs
//! the same reads and writes in the same order, so a failure part-way leaves
//! the same partial state the uncommitted SQLite connection would hold.
//! Base cells are computed exactly from the integer ratios of the floats, as
//! the Python does with `float.as_integer_ratio`.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/sales_cochain.rs
//! (port of simplex-normal-forms 17a9adf normal_forms/sales_cochain.py).
//! AuthorityEffect: None.

use super::pyval::{bigint_to_f64, float_repr, PyError};
use super::store::{NormalFormsStore, RealKey};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// Bucket widths and thresholds of the quantile cochain (the Python keyword defaults).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BucketSettings {
    pub bucket_width: f64,
    pub split_threshold: i64,
    pub merge_threshold: i64,
    pub min_bucket_width: f64,
}

impl Default for BucketSettings {
    fn default() -> Self {
        BucketSettings { bucket_width: 10.0, split_threshold: 8, merge_threshold: 3, min_bucket_width: 0.625 }
    }
}

/// Options of `apply_sales_cdc` beyond the event itself.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CdcOptions {
    pub maintain_cochain: bool,
    pub dynamic_buckets: bool,
    pub buckets: BucketSettings,
}

impl Default for CdcOptions {
    fn default() -> Self {
        CdcOptions { maintain_cochain: true, dynamic_buckets: false, buckets: BucketSettings::default() }
    }
}

/// One sales CDC event as `apply_sales_cdc` receives it.
#[derive(Clone, Debug, PartialEq)]
pub struct SalesCdcEvent {
    pub op_type: String,
    pub sale_id: i64,
    pub old_region: Option<String>,
    pub new_region: Option<String>,
    pub old_amount: Option<f64>,
    pub new_amount: Option<f64>,
}

impl SalesCdcEvent {
    pub fn insert(sale_id: i64, region: &str, amount: f64) -> Self {
        SalesCdcEvent {
            op_type: "INSERT".into(),
            sale_id,
            old_region: None,
            new_region: Some(region.into()),
            old_amount: None,
            new_amount: Some(amount),
        }
    }
    /// A DELETE whose old image is looked up from base_sales.
    pub fn delete(sale_id: i64) -> Self {
        SalesCdcEvent { op_type: "DELETE".into(), sale_id, old_region: None, new_region: None, old_amount: None, new_amount: None }
    }
    /// An UPDATE whose old image is looked up from base_sales.
    pub fn update(sale_id: i64, region: &str, amount: f64) -> Self {
        SalesCdcEvent {
            op_type: "UPDATE".into(),
            sale_id,
            old_region: None,
            new_region: Some(region.into()),
            old_amount: None,
            new_amount: Some(amount),
        }
    }
}

/// Split and merge counts returned by `apply_sales_cdc`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RebalanceTotals {
    pub splits_executed: i64,
    pub merges_executed: i64,
}

/// The dictionary `rebalance_quantile_cochain` returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RebalanceReport {
    pub region: String,
    pub splits_executed: i64,
    pub merges_executed: i64,
    pub active_bucket_count: i64,
    pub total_mass: i64,
}

fn overflow_sqlite() -> PyError {
    PyError::overflow("Python int too large to convert to SQLite INTEGER")
}

fn add_count(a: i64, b: i64) -> Result<i64, PyError> {
    a.checked_add(b).ok_or_else(|| PyError::overflow("count sum exceeds the SQLite INTEGER range"))
}

/// `region_extremum_cochain` frequency +1 for (region, amount).
pub fn cochain_add(store: &mut NormalFormsStore, region: &str, amount: f64) -> Result<(), PyError> {
    let key = RealKey::new(amount).ok_or_else(|| PyError::integrity("null protected fact"))?;
    let entry = store.region_extremum_cochain.entry((region.to_string(), key)).or_insert(0);
    *entry = add_count(*entry, 1)?;
    Ok(())
}

/// `region_extremum_cochain` frequency -1 for (region, amount); the row goes at frequency 1.
pub fn cochain_remove(store: &mut NormalFormsStore, region: &str, amount: f64) {
    let Some(key) = RealKey::new(amount) else { return };
    let k = (region.to_string(), key);
    match store.region_extremum_cochain.get(&k).copied() {
        None => {}
        Some(f) if f <= 1 => {
            store.region_extremum_cochain.remove(&k);
        }
        Some(f) => {
            store.region_extremum_cochain.insert(k, f - 1);
        }
    }
}

/// `float.as_integer_ratio()` of a finite float, as (numerator, positive denominator).
fn integer_ratio(x: f64) -> (BigInt, BigInt) {
    if x == 0.0 {
        return (BigInt::zero(), BigInt::from(1u8));
    }
    let bits = x.to_bits();
    let negative = bits >> 63 == 1;
    let exp_bits = ((bits >> 52) & 0x7ff) as i64;
    let frac = bits & ((1u64 << 52) - 1);
    let (mant, exp) = if exp_bits == 0 { (frac, -1074) } else { (frac | (1u64 << 52), exp_bits - 1075) };
    let mut n = BigInt::from(mant);
    let mut d = BigInt::from(1u8);
    if exp >= 0 {
        n <<= exp as usize;
    } else {
        d <<= (-exp) as usize;
    }
    if negative {
        n = -n;
    }
    (n, d)
}

/// Floor division with a positive divisor (Python `//`).
fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a / b;
    if (a % b).is_zero() || a >= &BigInt::zero() {
        q
    } else {
        q - 1
    }
}

/// `int * float` in Python: the int is rounded to float (OverflowError if too large).
fn int_times(i: &BigInt, w: f64) -> Result<f64, PyError> {
    Ok(bigint_to_f64(i)? * w)
}

/// Find a representable base interval containing amount, without tolerances.
///
/// Returns the cell index and its bounds `[index * width, (index + 1) * width)`.
pub fn base_cell(amount: f64, bucket_width: f64) -> Result<(BigInt, f64, f64), PyError> {
    if !amount.is_finite() || !bucket_width.is_finite() || bucket_width <= 0.0 {
        return Err(PyError::value_error("Quantile values and widths must be finite, with positive width."));
    }
    let (n, d) = integer_ratio(amount);
    let (wn, wd) = integer_ratio(bucket_width);
    let mut index = floor_div(&(n * wd), &(d * wn));
    let low = int_times(&index, bucket_width)?;
    let high = int_times(&(&index + 1), bucket_width)?;
    if amount < low {
        index -= 1;
    } else if amount >= high {
        index += 1;
    }
    let low = int_times(&index, bucket_width)?;
    let high = int_times(&(&index + 1), bucket_width)?;
    if !(low.is_finite() && high.is_finite() && low <= amount && amount < high) {
        return Err(PyError::value_error("Quantile base interval is not representable for this amount/width."));
    }
    Ok((index, low, high))
}

fn bucket_exists(store: &NormalFormsStore, region: &str, bucket_id: i64) -> bool {
    store.region_quantile_cochain.iter().any(|b| b.region == region && b.bucket_id == bucket_id)
}

/// Python `int(round(x))` for a float.
fn round_to_int(x: f64) -> Result<BigInt, PyError> {
    if x.is_nan() {
        return Err(PyError::value_error("cannot convert float NaN to integer"));
    }
    if x.is_infinite() {
        return Err(PyError::overflow("cannot convert float infinity to integer"));
    }
    Ok(num_traits::FromPrimitive::from_f64(x.round_ties_even()).unwrap_or_else(BigInt::zero))
}

fn to_sqlite_int(i: &BigInt) -> Result<i64, PyError> {
    i.to_i64().ok_or_else(overflow_sqlite)
}

/// Allocates a deterministic integer bucket_id for a newly inserted interval.
fn allocate_bucket_id(store: &NormalFormsStore, region: &str, lower_bound: f64, bucket_width: f64) -> Result<i64, PyError> {
    let default_id = to_sqlite_int(&base_cell(lower_bound, bucket_width)?.0)?;
    if !bucket_exists(store, region, default_id) {
        return Ok(default_id);
    }
    let scaled_id = to_sqlite_int(&round_to_int(lower_bound * 1024.0)?)?;
    if !bucket_exists(store, region, scaled_id) {
        return Ok(scaled_id);
    }
    let max = store.region_quantile_cochain.iter().filter(|b| b.region == region).map(|b| b.bucket_id).max().unwrap_or(0);
    max.checked_add(1).ok_or_else(|| PyError::overflow("bucket_id exceeds the SQLite INTEGER range"))
}

/// Finds the maximal dyadic sub-interval of the base cell containing amount
/// that is disjoint from all existing active buckets of region.
fn find_disjoint_dyadic_interval(
    store: &NormalFormsStore,
    region: &str,
    amount: f64,
    bucket_width: f64,
    min_bucket_width: f64,
) -> Result<(f64, f64), PyError> {
    let (_, mut low, mut high) = base_cell(amount, bucket_width)?;
    let existing: Vec<(f64, f64)> = store
        .region_quantile_cochain
        .iter()
        .filter(|b| b.region == region && b.count > 0 && b.lower_bound < high && b.upper_bound > low)
        .map(|b| (b.lower_bound, b.upper_bound))
        .collect();
    while !existing.is_empty() {
        if !existing.iter().any(|&(bl, bh)| bl < high && bh > low) {
            break;
        }
        let mid = low + 0.5 * (high - low);
        if (high - low) / 2.0 < min_bucket_width || !(low < mid && mid < high) {
            return Err(PyError::value_error(
                "No disjoint representable quantile interval at the configured minimum width.",
            ));
        }
        if amount < mid {
            high = mid;
        } else {
            low = mid;
        }
    }
    Ok((low, high))
}

/// The narrowest bucket containing amount (`ORDER BY width ASC, bucket_id ASC LIMIT 1`).
fn narrowest_containing(store: &NormalFormsStore, region: &str, amount: f64) -> Option<(i64, i64)> {
    store
        .region_quantile_cochain
        .iter()
        .filter(|b| b.region == region && b.lower_bound <= amount && amount < b.upper_bound)
        .min_by(|a, b| {
            (a.upper_bound - a.lower_bound)
                .partial_cmp(&(b.upper_bound - b.lower_bound))
                .unwrap_or(Ordering::Equal)
                .then(a.bucket_id.cmp(&b.bucket_id))
        })
        .map(|b| (b.bucket_id, b.count))
}

/// Count +1 in the narrowest bucket containing amount, or open a new disjoint dyadic bucket.
pub fn quantile_cochain_add(
    store: &mut NormalFormsStore,
    region: &str,
    amount: f64,
    bucket_width: f64,
    min_bucket_width: f64,
) -> Result<(), PyError> {
    if let Some((bucket_id, _)) = narrowest_containing(store, region, amount) {
        for b in store.region_quantile_cochain.iter_mut().filter(|b| b.region == region && b.bucket_id == bucket_id) {
            b.count = add_count(b.count, 1)?;
        }
        return Ok(());
    }
    let (lower, upper) = find_disjoint_dyadic_interval(store, region, amount, bucket_width, min_bucket_width)?;
    let bucket_id = allocate_bucket_id(store, region, lower, bucket_width)?;
    store.insert_bucket(region, bucket_id, lower, upper, 1)
}

/// Count -1 in the narrowest bucket containing amount; the bucket goes at count 1.
///
/// The Python signature also takes `bucket_width`, which it never reads.
pub fn quantile_cochain_remove(store: &mut NormalFormsStore, region: &str, amount: f64) {
    let Some((bucket_id, count)) = narrowest_containing(store, region, amount) else { return };
    if count <= 1 {
        store.region_quantile_cochain.retain(|b| !(b.region == region && b.bucket_id == bucket_id));
        return;
    }
    for b in store.region_quantile_cochain.iter_mut().filter(|b| b.region == region && b.bucket_id == bucket_id) {
        b.count -= 1;
    }
}

/// Exact value frequencies for region from region_extremum_cochain, else from base_sales.
fn load_region_value_frequencies(store: &NormalFormsStore, region: &str) -> Vec<(f64, i64)> {
    let rows: Vec<(f64, i64)> = store
        .region_extremum_cochain
        .iter()
        .filter(|((r, _), _)| r == region)
        .map(|((_, a), f)| (a.get(), *f))
        .collect();
    if !rows.is_empty() {
        return rows.into_iter().filter(|(_, f)| *f > 0).collect();
    }
    let mut grouped: BTreeMap<RealKey, i64> = BTreeMap::new();
    for a in store.sale_amounts(region) {
        if let Some(k) = RealKey::new(a) {
            *grouped.entry(k).or_insert(0) += 1;
        }
    }
    grouped.into_iter().map(|(k, f)| (k.get(), f)).collect()
}

fn count_points_in_half_open_interval(points: &[(f64, i64)], low: f64, high: f64) -> Result<i64, PyError> {
    let mut total = 0i64;
    for &(a, f) in points {
        if low <= a && a < high {
            total = add_count(total, f)?;
        }
    }
    Ok(total)
}

type Bucket = (f64, f64, i64);

fn sort_by_low(buckets: &mut [Bucket]) {
    buckets.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap_or(Ordering::Equal));
}

/// Dynamically splits overloaded buckets (count > split_threshold) by dyadic
/// bisection down to min_bucket_width and merges under-populated sibling and
/// cousin sub-buckets (combined count <= merge_threshold) bottom-up within
/// each base cell.
pub fn rebalance_quantile_cochain(
    store: &mut NormalFormsStore,
    region: &str,
    settings: &BucketSettings,
) -> Result<RebalanceReport, PyError> {
    let BucketSettings { bucket_width, split_threshold, merge_threshold, min_bucket_width } = *settings;
    if !bucket_width.is_finite()
        || !min_bucket_width.is_finite()
        || bucket_width <= 0.0
        || min_bucket_width <= 0.0
        || min_bucket_width > bucket_width
    {
        return Err(PyError::value_error(format!(
            "Invalid bucket_width ({}) or min_bucket_width ({})",
            float_repr(bucket_width),
            float_repr(min_bucket_width)
        )));
    }
    if split_threshold < 2 || merge_threshold < 0 || merge_threshold >= split_threshold {
        return Err(PyError::value_error(format!(
            "Invalid thresholds: merge_threshold ({merge_threshold}) must be in [0, split_threshold ({split_threshold}) - 1]"
        )));
    }
    let initial_rows = store.ordered_buckets(region, true);
    if initial_rows.is_empty() {
        store.region_quantile_cochain.retain(|b| b.region != region);
        return Ok(RebalanceReport {
            region: region.to_string(),
            splits_executed: 0,
            merges_executed: 0,
            active_bucket_count: 0,
            total_mass: 0,
        });
    }
    let points = load_region_value_frequencies(store, region);
    let mut splits_executed = 0i64;
    let mut merges_executed = 0i64;

    // Phase 1: top-down dyadic splitting of buckets with count > split_threshold.
    let mut split_buckets: Vec<Bucket> = Vec::new();
    for row in &initial_rows {
        let mut stack: std::collections::VecDeque<Bucket> = std::collections::VecDeque::new();
        stack.push_back((row.lower_bound, row.upper_bound, row.count));
        while let Some((low, high, cnt)) = stack.pop_front() {
            if cnt <= 0 {
                continue;
            }
            let width = high - low;
            let mid = low + 0.5 * width;
            if cnt > split_threshold && width / 2.0 >= min_bucket_width && low < mid && mid < high {
                let left_cnt = count_points_in_half_open_interval(&points, low, mid)?;
                let right_cnt = cnt - left_cnt;
                splits_executed += 1;
                stack.push_front((mid, high, right_cnt));
                stack.push_front((low, mid, left_cnt));
            } else {
                split_buckets.push((low, high, cnt));
            }
        }
    }
    sort_by_low(&mut split_buckets);

    // Maximal dyadic depth with bucket_width / 2^d_max >= min_bucket_width.
    let mut d_max = 0i32;
    while bucket_width / 2f64.powi(d_max + 1) >= min_bucket_width && d_max < 16 {
        d_max += 1;
    }

    // Phase 2: bottom-up sibling and cousin merging within each base cell.
    let mut by_base_cell: BTreeMap<BigInt, Vec<Bucket>> = BTreeMap::new();
    for b in &split_buckets {
        let idx = base_cell(b.0, bucket_width)?.0;
        by_base_cell.entry(idx).or_default().push(*b);
    }
    let mut final_buckets: Vec<Bucket> = Vec::new();
    for (b_idx, mut cell_buckets) in by_base_cell {
        let cell_low = int_times(&b_idx, bucket_width)?;
        for depth in (0..d_max).rev() {
            let parent_width = bucket_width / 2f64.powi(depth);
            let mut grouped: BTreeMap<BigInt, Vec<Bucket>> = BTreeMap::new();
            for b in &cell_buckets {
                let p_k = base_cell(b.0 - cell_low, parent_width)?.0;
                grouped.entry(p_k).or_default().push(*b);
            }
            let mut next_cell_buckets: Vec<Bucket> = Vec::new();
            for (p_k, grp) in grouped {
                let mut grp_sum = 0i64;
                for x in &grp {
                    grp_sum = add_count(grp_sum, x.2)?;
                }
                let has_narrower_child = grp.iter().any(|x| (x.1 - x.0) < parent_width);
                let p_low = cell_low + int_times(&p_k, parent_width)?;
                let p_high = p_low + parent_width;
                let contained = grp.iter().all(|x| p_low <= x.0 && x.0 < x.1 && x.1 <= p_high);
                let disjoint = cell_buckets.iter().all(|x| grp.contains(x) || x.1 <= p_low || p_high <= x.0);
                if grp_sum <= merge_threshold && (grp.len() >= 2 || has_narrower_child) && contained && disjoint {
                    merges_executed += std::cmp::max(1, grp.len() as i64 - 1);
                    next_cell_buckets.push((p_low, p_high, grp_sum));
                } else {
                    next_cell_buckets.extend(grp);
                }
            }
            cell_buckets = next_cell_buckets;
        }
        final_buckets.extend(cell_buckets.into_iter().filter(|b| b.2 > 0));
    }
    sort_by_low(&mut final_buckets);

    // Rewrite the region's buckets with strictly increasing bucket_id.
    store.region_quantile_cochain.retain(|b| b.region != region);
    let mut used_ids: BTreeSet<i64> = BTreeSet::new();
    let mut total_mass = 0i64;
    for &(low, high, cnt) in &final_buckets {
        let mut candidate = to_sqlite_int(&round_to_int(low * 1024.0)?)?;
        if used_ids.contains(&candidate) {
            let max = used_ids.iter().next_back().copied().unwrap_or(0);
            candidate = max.checked_add(1).ok_or_else(overflow_sqlite)?;
        }
        used_ids.insert(candidate);
        store.insert_bucket(region, candidate, low, high, cnt)?;
        total_mass = add_count(total_mass, cnt)?;
    }
    Ok(RebalanceReport {
        region: region.to_string(),
        splits_executed,
        merges_executed,
        active_bucket_count: final_buckets.len() as i64,
        total_mass,
    })
}

/// Checks the structural invariants of region_quantile_cochain: mass
/// conservation against base_sales, positive counts and non-degenerate
/// intervals, pairwise disjoint ordered intervals, and exact point-to-bucket
/// membership. Returns `(ok, violations)`.
pub fn verify_quantile_cochain_invariants(store: &NormalFormsStore, region: Option<&str>) -> (bool, Vec<String>) {
    let regions: Vec<String> = match region {
        Some(r) => vec![r.to_string()],
        None => {
            let mut all: BTreeSet<String> = store.base_sales.values().map(|r| r.region.clone()).collect();
            all.extend(store.region_quantile_cochain.iter().map(|b| b.region.clone()));
            all.into_iter().collect()
        }
    };
    let mut violations = Vec::new();
    for reg in &regions {
        let sales = store.sale_amounts(reg);
        let buckets = store.ordered_buckets(reg, false);
        let bucket_mass: i128 = buckets.iter().map(|b| i128::from(b.count)).sum();
        if bucket_mass != sales.len() as i128 {
            violations.push(format!(
                "Region '{reg}' mass mismatch: quantile cochain sum={bucket_mass} != base_sales count={}",
                sales.len()
            ));
        }
        let mut prev_high: Option<f64> = None;
        for b in &buckets {
            let (low, high, cnt) = (b.lower_bound, b.upper_bound, b.count);
            let (lo, hi) = (float_repr(low), float_repr(high));
            if cnt <= 0 {
                violations.push(format!("Region '{reg}' bucket {} has non-positive count {cnt}", b.bucket_id));
            }
            if high <= low {
                violations.push(format!("Region '{reg}' bucket {} has degenerate interval [{lo}, {hi})", b.bucket_id));
            }
            if let Some(p) = prev_high {
                if low < p {
                    violations.push(format!(
                        "Region '{reg}' bucket {} [{lo}, {hi}) overlaps previous upper_bound {}",
                        b.bucket_id,
                        float_repr(p)
                    ));
                }
            }
            prev_high = Some(high);
            let actual = sales.iter().filter(|&&a| low <= a && a < high).count();
            if actual as i128 != i128::from(cnt) {
                violations.push(format!(
                    "Region '{reg}' bucket {} [{lo}, {hi}) count={cnt} != actual base_sales rows={actual}",
                    b.bucket_id
                ));
            }
        }
    }
    (violations.is_empty(), violations)
}

/// Linear interpolation of the q-quantile inside the bucket reaching rank q * total.
pub fn estimate_quantile(store: &NormalFormsStore, region: &str, q: f64) -> Option<f64> {
    let buckets = store.ordered_buckets(region, true);
    if buckets.is_empty() {
        return None;
    }
    let total_count: i128 = buckets.iter().map(|b| i128::from(b.count)).sum();
    if total_count == 0 {
        return None;
    }
    let target_rank = q * total_count as f64;
    let mut cumulative: i128 = 0;
    for b in &buckets {
        let count = i128::from(b.count);
        if (cumulative + count) as f64 >= target_rank {
            let fraction = if count > 0 { (target_rank - cumulative as f64) / count as f64 } else { 0.0 };
            return Some(b.lower_bound + fraction * (b.upper_bound - b.lower_bound));
        }
        cumulative += count;
    }
    buckets.last().map(|b| b.upper_bound)
}

/// Exact median of base_sales amounts for region (mean of the two middle values when even).
pub fn compute_true_median(store: &NormalFormsStore, region: &str) -> Option<f64> {
    let mut amounts = store.sale_amounts(region);
    if amounts.is_empty() {
        return None;
    }
    amounts.sort_by(|a, b| a.partial_cmp(b).unwrap_or(Ordering::Equal));
    let n = amounts.len();
    if n % 2 == 1 {
        return Some(amounts[n / 2]);
    }
    Some((amounts[n / 2 - 1] + amounts[n / 2]) / 2.0)
}

/// Apply one sales CDC event to base_sales, maintain both cochains, optionally
/// rebalance the quantile buckets of the affected regions, and log the event.
pub fn apply_sales_cdc(
    store: &mut NormalFormsStore,
    event: &SalesCdcEvent,
    options: &CdcOptions,
) -> Result<RebalanceTotals, PyError> {
    let op_type = event.op_type.as_str();
    let sale_id = event.sale_id;
    let mut old_region = event.old_region.clone();
    let mut old_amount = event.old_amount;
    let new_region = event.new_region.as_deref();
    let new_amount = event.new_amount;
    let b = &options.buckets;
    if matches!(op_type, "UPDATE" | "DELETE") && (old_region.is_none() || old_amount.is_none()) {
        if let Some(row) = store.base_sales.get(&sale_id) {
            if old_region.is_none() {
                old_region = Some(row.region.clone());
            }
            if old_amount.is_none() {
                old_amount = Some(row.amount);
            }
        }
    }
    let mut affected: BTreeSet<String> = BTreeSet::new();
    let maintain = options.maintain_cochain;
    match op_type {
        "INSERT" => {
            store.insert_sale(sale_id, new_region, new_amount)?;
            if let (true, Some(r), Some(a)) = (maintain, new_region, new_amount) {
                cochain_add(store, r, a)?;
                quantile_cochain_add(store, r, a, b.bucket_width, b.min_bucket_width)?;
                affected.insert(r.to_string());
            }
        }
        "DELETE" => {
            store.delete_sale(sale_id);
            if let (true, Some(r), Some(a)) = (maintain, old_region.as_deref(), old_amount) {
                cochain_remove(store, r, a);
                quantile_cochain_remove(store, r, a);
                affected.insert(r.to_string());
            }
        }
        "UPDATE" => {
            store.update_sale(sale_id, new_region, new_amount)?;
            if maintain {
                if let (Some(r), Some(a)) = (old_region.as_deref(), old_amount) {
                    cochain_remove(store, r, a);
                    quantile_cochain_remove(store, r, a);
                    affected.insert(r.to_string());
                }
                if let (Some(r), Some(a)) = (new_region, new_amount) {
                    cochain_add(store, r, a)?;
                    quantile_cochain_add(store, r, a, b.bucket_width, b.min_bucket_width)?;
                    affected.insert(r.to_string());
                }
            }
        }
        _ => {}
    }
    let mut totals = RebalanceTotals::default();
    if maintain && options.dynamic_buckets {
        for reg in &affected {
            let reb = rebalance_quantile_cochain(store, reg, b)?;
            totals.splits_executed += reb.splits_executed;
            totals.merges_executed += reb.merges_executed;
        }
    }
    store.append_cdc(op_type, sale_id, old_region.as_deref(), new_region, old_amount, new_amount)?;
    Ok(totals)
}
