//! Shared helpers of the composition tests: CPython's `random.Random`
//! (MT19937), the schema and sample builders of tests/test_multi_hop_composition.py,
//! and the per-receipt summary lines whose SHA-256 is compared with the
//! Python reference run.
#![allow(dead_code)]

use normal_forms::cochain::pyval::float_repr;
use normal_forms::cochain::pyval::PyKey;
use normal_forms::composition::*;
use normal_forms::domain::relational::{attr_set, FunctionalDependency, RelationalSchema};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// CPython `random.Random(seed)` for a seed below 2**32.
pub struct PyRandom {
    mt: [u32; 624],
    index: usize,
}

impl PyRandom {
    pub fn new(seed: u32) -> Self {
        let mut r = PyRandom { mt: [0; 624], index: 624 };
        r.init_genrand(19650218);
        let key = [seed];
        let (mut i, mut j) = (1usize, 0usize);
        for _ in 0..624.max(key.len()) {
            let prev = r.mt[i - 1] ^ (r.mt[i - 1] >> 30);
            r.mt[i] = (r.mt[i] ^ prev.wrapping_mul(1664525)).wrapping_add(key[j]).wrapping_add(j as u32);
            i += 1;
            j += 1;
            if i >= 624 {
                r.mt[0] = r.mt[623];
                i = 1;
            }
            if j >= key.len() {
                j = 0;
            }
        }
        for _ in 0..623 {
            let prev = r.mt[i - 1] ^ (r.mt[i - 1] >> 30);
            r.mt[i] = (r.mt[i] ^ prev.wrapping_mul(1566083941)).wrapping_sub(i as u32);
            i += 1;
            if i >= 624 {
                r.mt[0] = r.mt[623];
                i = 1;
            }
        }
        r.mt[0] = 0x8000_0000;
        r
    }

    fn init_genrand(&mut self, s: u32) {
        self.mt[0] = s;
        for i in 1..624 {
            let prev = self.mt[i - 1] ^ (self.mt[i - 1] >> 30);
            self.mt[i] = 1812433253u32.wrapping_mul(prev).wrapping_add(i as u32);
        }
        self.index = 624;
    }

    fn next_u32(&mut self) -> u32 {
        if self.index >= 624 {
            for k in 0..624 {
                let y = (self.mt[k] & 0x8000_0000) | (self.mt[(k + 1) % 624] & 0x7fff_ffff);
                let mut v = self.mt[(k + 397) % 624] ^ (y >> 1);
                if y & 1 == 1 {
                    v ^= 0x9908_b0df;
                }
                self.mt[k] = v;
            }
            self.index = 0;
        }
        let mut y = self.mt[self.index];
        self.index += 1;
        y ^= y >> 11;
        y ^= (y << 7) & 0x9d2c_5680;
        y ^= (y << 15) & 0xefc6_0000;
        y ^= y >> 18;
        y
    }

    /// `random.random()`.
    pub fn random(&mut self) -> f64 {
        let a = (self.next_u32() >> 5) as f64;
        let b = (self.next_u32() >> 6) as f64;
        (a * 67108864.0 + b) * (1.0 / 9007199254740992.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        let k = 64 - n.leading_zeros();
        assert!(k <= 32, "sample sizes stay below 2**32 here");
        loop {
            let r = (self.next_u32() >> (32 - k)) as u64;
            if r < n {
                return r;
            }
        }
    }

    /// `random.randint(a, b)`.
    pub fn randint(&mut self, a: i64, b: i64) -> i64 {
        a + self.below((b - a + 1) as u64) as i64
    }

    /// `random.choice(seq)`.
    pub fn choice<T: Clone>(&mut self, seq: &[T]) -> T {
        seq[self.below(seq.len() as u64) as usize].clone()
    }

    /// `random.uniform(a, b)`.
    pub fn uniform(&mut self, a: f64, b: f64) -> f64 {
        a + (b - a) * self.random()
    }

    /// `random.shuffle(x)`.
    pub fn shuffle<T>(&mut self, x: &mut [T]) {
        for i in (1..x.len()).rev() {
            let j = self.below(i as u64 + 1) as usize;
            x.swap(i, j);
        }
    }
}

/// `_sample_power_law_amount`.
pub fn power_law(rng: &mut PyRandom, x_min: f64, scale: f64, alpha: f64, x_max: f64) -> f64 {
    let u = rng.uniform(0.01, 0.985);
    let raw = x_min + scale * ((1.0 - u).powf(-1.0 / alpha) - 1.0);
    py_round(raw.min(x_max), 4)
}

/// A row from `(key, value)` pairs.
pub fn row(pairs: &[(&str, Value)]) -> Row {
    pairs.iter().map(|(k, v)| (k.to_string(), v.clone())).collect()
}

pub fn fd(det: &[&str], dep: &[&str]) -> FunctionalDependency {
    FunctionalDependency::new(attr_set(det.iter().copied()), attr_set(dep.iter().copied())).unwrap()
}

pub fn schema(heading: &[&str], fds: Vec<FunctionalDependency>, domain: Option<&str>) -> RelationalSchema {
    let deps: BTreeSet<FunctionalDependency> = fds.into_iter().collect();
    match domain {
        Some(d) => RelationalSchema::with_domains(
            attr_set(heading.iter().copied()),
            deps,
            heading.iter().map(|a| (a.to_string(), d.to_string())).collect(),
        ),
        None => RelationalSchema::new(attr_set(heading.iter().copied()), deps),
    }
}

pub const SALES_HEADING: [&str; 6] = ["sale_id", "customer_id", "customer_zip", "region", "amount", "audit_nonce"];

/// `_build_sales_cochain_schema`.
pub fn sales_cochain_schema() -> RelationalSchema {
    schema(
        &SALES_HEADING,
        vec![
            fd(&["sale_id"], &["customer_id", "amount", "audit_nonce"]),
            fd(&["customer_id"], &["customer_zip"]),
            fd(&["customer_zip"], &["region"]),
        ],
        Some("scalar"),
    )
}

pub const COMPOSITE_HEADING: [&str; 9] =
    ["sale_id", "customer_id", "customer_zip", "merchant_id", "region", "channel", "tier", "amount", "audit_nonce"];

/// `_build_composite_group_sales_schema`.
pub fn composite_group_schema() -> RelationalSchema {
    schema(
        &COMPOSITE_HEADING,
        vec![
            fd(&["sale_id"], &["customer_id", "merchant_id", "amount", "audit_nonce"]),
            fd(&["customer_id"], &["customer_zip"]),
            fd(&["customer_zip"], &["region"]),
            fd(&["merchant_id"], &["channel", "tier"]),
        ],
        Some("scalar"),
    )
}

pub fn strs(items: &[&str]) -> Vec<String> {
    items.iter().map(|s| s.to_string()).collect()
}

pub fn verified(id: &str) -> Option<Value> {
    Some(serde_json::json!({"verifier_id": id, "executed": true, "outcome": "verified"}))
}

pub fn obs(id: &str, lag: i64, scopes: &[&str]) -> ObserverSpecT {
    ObserverSpecT { observer_id: id.to_string(), max_lag_seconds: lag, authorized_scopes: strs(scopes) }
}
pub use normal_forms::composition::examples::ObserverSpec as ObserverSpecT;

pub fn packet(value_ref: &str, scope: &str, lag: Value) -> Map<String, Value> {
    row(&[("value_ref", value_ref.into()), ("packet_scope", scope.into()), ("replica_lag_seconds", lag)])
}

// ---------------------------------------------------------------------------
// Summary lines (the same text as the Python recorder of the reference run).
// ---------------------------------------------------------------------------

pub fn pyb(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

fn f_opt(v: Option<f64>) -> String {
    v.map(float_repr).unwrap_or_else(|| "None".into())
}

fn srepr(s: &str) -> String {
    normal_forms::cochain::pyval::str_repr(s)
}

pub fn list_repr(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| srepr(s)).collect::<Vec<_>>().join(", "))
}

pub fn tuple_repr(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| srepr(s)).collect();
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

fn tuples_repr(items: &[Vec<String>]) -> String {
    let parts: Vec<String> = items.iter().map(|t| tuple_repr(t)).collect();
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

fn kv_sorted(mut items: Vec<(String, String)>) -> String {
    items.sort();
    format!("{{{}}}", items.into_iter().map(|(k, v)| format!("{k}:{v}")).collect::<Vec<_>>().join(","))
}

fn key_repr(k: &PyKey) -> String {
    match k {
        PyKey::None => "None".into(),
        PyKey::Int(i) => i.to_string(),
        PyKey::Float(bits) => float_repr(f64::from_bits(*bits)),
        PyKey::Str(s) => srepr(s),
    }
}

fn kv_totals(t: &GroupTotals) -> String {
    kv_sorted(t.iter().map(|(k, v)| (key_repr(k), float_repr(*v))).collect())
}

fn kv_opt(t: &BTreeMap<String, Option<f64>>) -> String {
    kv_sorted(t.iter().map(|(k, v)| (srepr(k), f_opt(*v))).collect())
}

fn kv_int(t: &BTreeMap<String, i64>) -> String {
    kv_sorted(t.iter().map(|(k, v)| (srepr(k), v.to_string())).collect())
}

pub fn s1(r: &RelationalSynthesisStageReceipt) -> String {
    format!(
        "s1 {} {} {} {} {}{}{}{}",
        r.terminal_route,
        pyb(r.certified),
        tuples_repr(&r.nf3_components),
        tuples_repr(&r.bcnf_components),
        pyb(r.nf3_lossless),
        pyb(r.nf3_dependency_preserving),
        pyb(r.bcnf_lossless),
        pyb(r.bcnf_dependency_preserving)
    )
}

pub fn s2(r: Option<&BqnfStreamStageReceipt>) -> String {
    let Some(r) = r else { return "s2 None".into() };
    format!(
        "s2 {} {} {} {} {}",
        r.terminal_route,
        tuple_repr(&r.event_decisions),
        kv_totals(&r.incremental_totals_by_group),
        kv_totals(&r.batch_rejoined_totals_by_group),
        pyb(r.certified)
    )
}

pub fn s2b(r: Option<&CochainExtremaQuantileStageReceipt>) -> String {
    let Some(r) = r else { return "s2b None".into() };
    let cs: Vec<String> =
        r.cached_state.iter().map(|(k, v)| format!("{k}:{}:{}", float_repr(v.total), v.count)).collect();
    let ce: Vec<String> = r.cached_extrema.iter().map(|(k, v)| format!("{k}:{}:{}", f_opt(v.min), f_opt(v.max))).collect();
    format!(
        "s2b {} {} {} ev={} x={},{},{},{} b={},{} {{{}}} {{{}}} {} {} {} {}{}{}",
        r.terminal_route,
        pyb(r.certified),
        list_repr(&r.step_terminals),
        r.events_processed,
        r.extrema_repairs,
        r.fallback_recomputations,
        r.quantile_repairs,
        r.quantile_fallback_recomputations,
        r.bucket_splits_executed,
        r.bucket_merges_executed,
        cs.join(","),
        ce.join(","),
        kv_opt(&r.cached_medians),
        kv_opt(&r.true_medians),
        kv_int(&r.active_bucket_counts),
        pyb(r.commutes_with_3nf_rejoin),
        pyb(r.quantile_accuracy_verified),
        pyb(r.quantile_invariants_verified)
    )
}

pub fn s3(r: Option<&CodaMurTransportStageReceipt>) -> String {
    let Some(r) = r else { return "s3 None".into() };
    format!(
        "s3 {} {} {} {} {} {}",
        r.local_route,
        r.canonical_terminal,
        r.obstruction_class,
        list_repr(&r.composed_erased_attributes),
        list_repr(&r.hop_routes),
        pyb(r.certified)
    )
}

pub fn s4(r: Option<&ObserverPosetStageReceipt>) -> String {
    let Some(r) = r else { return "s4 None".into() };
    format!(
        "s4 {} {} {} {} {}{}",
        r.terminal_route,
        r.canonical_terminal,
        list_repr(&r.admitted_observers),
        list_repr(&r.rejected_observers),
        pyb(r.poset_chain_valid),
        pyb(r.monotonicity_preserved)
    )
}

pub fn wm(r: &WatermarkedStreamReceipt) -> Vec<String> {
    let mut lines = vec![format!(
        "wm {} {} {} {},{},{},{},{},{},{} {} {} {} {} {}{}{}",
        r.terminal_route,
        r.canonical_terminal,
        pyb(r.certified),
        r.events_submitted,
        r.events_applied,
        r.out_of_order_events_applied,
        r.late_events_rejected_or_quarantined,
        r.historical_bucket_mutations_on_late_events,
        r.total_bucket_splits,
        r.total_bucket_merges,
        float_repr(r.final_watermark_timestamp),
        float_repr(r.max_event_timestamp),
        float_repr(r.max_observed_replica_lag_seconds),
        r.poset_threshold_shifts,
        pyb(r.lag_anti_monotonicity_verified),
        pyb(r.all_step_posets_monotonic),
        pyb(r.converges_to_event_time_order)
    )];
    for sr in &r.step_receipts {
        lines.push(format!(
            " step {} {} {} {} {} {} {} {} {} {} {} {} {},{} {} {} {} {} {}",
            sr.step_index,
            sr.sale_id,
            sr.op_type,
            float_repr(sr.event_timestamp),
            float_repr(sr.ingestion_timestamp),
            float_repr(sr.max_event_timestamp),
            float_repr(sr.watermark_timestamp),
            pyb(sr.is_out_of_order),
            float_repr(sr.event_lateness_seconds),
            float_repr(sr.effective_replica_lag_seconds),
            pyb(sr.within_watermark),
            sr.cochain_step_terminal,
            sr.bucket_splits_at_step,
            sr.bucket_merges_at_step,
            kv_int(&sr.active_bucket_counts),
            kv_opt(&sr.cached_medians),
            kv_opt(&sr.true_medians),
            sr.observer_poset_terminal,
            list_repr(&sr.admitted_observers)
        ));
    }
    lines.push(format!(" final {}", s2b(r.final_cochain_receipt.as_ref())));
    lines.push(format!(" obs {}", s4(r.final_observer_poset_receipt.as_ref())));
    lines.push(format!(" coda {}", s3(r.coda_mur_receipt.as_ref())));
    lines
}

pub fn mh(r: &MultiHopCompositionReceipt) -> Vec<String> {
    vec![
        format!("mh {} {}", r.overall_terminal, pyb(r.certified)),
        s1(&r.stage1_relational),
        s2(r.stage2_bqnf.as_ref()),
        s3(r.stage3_coda_mur.as_ref()),
    ]
}

pub fn ext(r: &ExtendedMultiHopCompositionReceipt) -> Vec<String> {
    vec![
        format!("ext {} {}", r.overall_terminal, pyb(r.certified)),
        s1(&r.stage1_relational),
        s2b(r.stage2_cochain.as_ref()),
        s3(r.stage3_coda_mur.as_ref()),
        s4(r.stage4_observer_poset.as_ref()),
    ]
}

pub fn ledger_line(l: &Value) -> String {
    format!("ledger {} {}", l["merkle_digest"].as_str().unwrap(), l["record_count"])
}

/// A recorder of summary lines, compared at the end with the Python reference digest.
#[derive(Default)]
pub struct Trace {
    pub lines: Vec<String>,
}

impl Trace {
    pub fn push(&mut self, line: String) {
        self.lines.push(line);
    }
    pub fn extend(&mut self, lines: Vec<String>) {
        self.lines.extend(lines);
    }
    pub fn ledger(&mut self, erased: &[&str], rows: &[Row], key: &str) -> Value {
        let l = build_sealed_loss_ledger(erased, rows, key, CODA_MUR_TRIGGER_ID);
        self.push(ledger_line(&l));
        l
    }
    pub fn check(&self, label: &str, want_lines: usize, want_sha256: &str) {
        let text = self.lines.join("\n");
        if let Ok(dir) = std::env::var("COMPOSITION_TRACE_DIR") {
            std::fs::write(format!("{dir}/{label}.txt"), format!("{text}\n")).unwrap();
        }
        let digest: String = Sha256::digest(text.as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(self.lines.len(), want_lines, "{label}: line count differs from the Python reference");
        assert_eq!(digest, want_sha256, "{label}: summary digest differs from the Python reference");
    }
}
