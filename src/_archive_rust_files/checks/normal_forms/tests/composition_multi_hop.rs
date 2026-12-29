//! Replays tests/test_multi_hop_composition.py (15 tests) against the Rust port of
//! normal_forms/multi_hop_composition.py.
//!
//! Each randomized test draws its inputs from a port of CPython's
//! `random.Random` with the Python seed, so the trials are the Python trials.
//! Besides the Python assertions, every receipt the Python test produces is
//! summarized into one line (stage routes, counters, cached totals, extrema,
//! medians, bucket counts, observer admissions); the SHA-256 of those lines
//! must equal the digest recorded from the Python run of the same test.

mod composition_support;

use composition_support::*;
use normal_forms::cochain::bqnf_validator::{BqnfBoundary, BqnfCdcEvent};
use normal_forms::cochain::evaluator::NormalFormsEvaluator;
use normal_forms::cochain::sales_cochain::{BucketSettings, CdcOptions, SalesCdcEvent};
use normal_forms::composition::*;
use normal_forms::domain::relational::{
    attr_set, check_3nf, check_bcnf, check_dependency_preservation, check_lossless_decomposition, AttrSet,
    FunctionalDependency, RelationalSchema,
};
use normal_forms::domain::relational_advanced::{
    decompose_bcnf_tree, project_functional_dependencies, synthesize_3nf_bernstein,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

fn obj(v: Value) -> Row {
    match v {
        Value::Object(m) => m,
        _ => panic!("expected an object"),
    }
}

fn sum_boundary(aggregate: &str) -> BqnfBoundary {
    BqnfBoundary {
        relations: strs(&["Orders"]),
        attributes: strs(&["customer_id", "status", "amount"]),
        predicates: strs(&["status = paid"]),
        groups: strs(&["customer_id"]),
        aggregates: strs(&[aggregate]),
        retained_structure: vec![],
    }
}

fn pj(trace: &mut Trace, rows: &[Row], heading: &AttrSet, comps: &[AttrSet]) -> (bool, Vec<Row>, Vec<Row>) {
    let r = project_and_rejoin(rows, heading, comps).unwrap();
    trace.push(format!("pj {} {} {}", pyb(r.0), r.1.len(), r.2.len()));
    r
}

fn stage1(trace: &mut Trace, schema: &RelationalSchema, rows: &[Row]) -> (RelationalSynthesisStageReceipt, Vec<Row>) {
    let (r, rows) = evaluate_stage1_relational_synthesis(schema, rows).unwrap();
    trace.push(format!("{} rows={}", s1(&r), rows.len()));
    (r, rows)
}

fn stage2b(
    trace: &mut Trace,
    schema: &RelationalSchema,
    s1r: &RelationalSynthesisStageReceipt,
    rows: &[Row],
    events: &[SalesCochainCdcSpec],
    options: &CochainOptions,
) -> CochainExtremaQuantileStageReceipt {
    let (r, out) =
        evaluate_stage2b_cochain_extrema_quantiles(schema, &s1r.nf3_component_sets(), rows, events, options).unwrap();
    trace.push(format!("{} rows={}", s2b(Some(&r)), out.len()));
    r
}

fn multi_hop(
    trace: &mut Trace,
    schema: &RelationalSchema,
    rows: &[Row],
    boundary: &BqnfBoundary,
    events: &[BqnfCdcEvent],
    hops: &[CodaMurHopSpec],
) -> MultiHopCompositionReceipt {
    let r = run_multi_hop_pipeline(schema, rows, boundary, events, hops, "order_id").unwrap();
    trace.extend(mh(&r));
    r
}

#[allow(clippy::too_many_arguments)]
fn extended(
    trace: &mut Trace,
    schema: &RelationalSchema,
    rows: &[Row],
    events: &[SalesCochainCdcSpec],
    hops: &[CodaMurHopSpec],
    poset: &[ObserverSpecT],
    packet: &Row,
    options: &CochainOptions,
) -> ExtendedMultiHopCompositionReceipt {
    let r = run_extended_multi_hop_pipeline(schema, rows, events, hops, poset, packet, options).unwrap();
    trace.extend(ext(&r));
    r
}

#[allow(clippy::too_many_arguments)]
fn watermarked(
    trace: &mut Trace,
    schema: &RelationalSchema,
    rows: &[Row],
    events: &[SalesCochainCdcSpec],
    spec: &WatermarkSpec,
    poset: &[ObserverSpecT],
    hops: Option<&[CodaMurHopSpec]>,
    options: &CochainOptions,
) -> WatermarkedStreamReceipt {
    let r = evaluate_watermarked_cdc_stream_with_observer_poset(schema, rows, events, spec, poset, hops, options).unwrap();
    trace.extend(wm(&r));
    r
}

fn hop(
    name: &str,
    source: &[&str],
    target: &[&str],
    group: &str,
    ledger: Option<Value>,
    verifier: Option<Value>,
) -> CodaMurHopSpec {
    let mut h = CodaMurHopSpec::new(name, source, target, group, "amount");
    h.loss_ledger = ledger;
    h.target_verifier = verifier;
    h
}

fn paid_hop(name: &str, source: &[&str], target: &[&str], ledger: Option<Value>, verifier: Option<Value>) -> CodaMurHopSpec {
    let mut h = hop(name, source, target, "customer_id", ledger, verifier);
    h.predicate_attribute = Some("status".into());
    h.predicate_expected_value = Some("paid".into());
    h
}

fn grouped_hop(name: &str, source: &[&str], target: &[&str], groups: &[&str], ledger: Value, verifier: &str) -> CodaMurHopSpec {
    let mut h = hop(name, source, target, groups[0], Some(ledger), verified(verifier));
    h.group_attributes = Some(strs(groups));
    h
}

/// `_generate_random_schema_and_instance`.
fn random_schema_and_instance(rng: &mut PyRandom) -> (RelationalSchema, Vec<Row>) {
    let composite = rng.choice(&[true, false]);
    let mut attrs = vec!["order_id", "customer_id", "customer_zip", "region", "status", "amount", "audit_nonce"];
    let mut fds: Vec<FunctionalDependency> = Vec::new();
    if composite {
        attrs.push("line_no");
        fds.push(fd(&["order_id"], &["customer_id"]));
        fds.push(fd(&["order_id", "line_no"], &["status", "amount", "audit_nonce"]));
    } else {
        fds.push(fd(&["order_id"], &["customer_id", "status", "amount", "audit_nonce"]));
    }
    fds.push(fd(&["customer_id"], &["customer_zip"]));
    fds.push(fd(&["customer_zip"], &["region"]));
    let schema = schema(&attrs, fds, Some("scalar_text_or_num"));
    let cust_to_zip: BTreeMap<i64, String> = (1..7).map(|c| (c, format!("ZIP_{}", 1000 + c * 7))).collect();
    let zip_to_region: BTreeMap<String, String> =
        cust_to_zip.values().enumerate().map(|(i, z)| (z.clone(), format!("REG_{}", i % 3))).collect();
    let order_to_cust: BTreeMap<i64, i64> = (1..15).map(|o| (o, rng.randint(1, 6))).collect();
    let num_orders = rng.randint(5, 12);
    let mut rows = Vec::new();
    for oid in 1..=num_orders {
        let cid = order_to_cust[&oid];
        let czip = cust_to_zip[&cid].clone();
        let reg = zip_to_region[&czip].clone();
        let status = rng.choice(&["paid", "pending"]);
        let amount = (rng.randint(1, 20) * 10) as f64;
        let nonce = format!("nonce_{oid}_{}", rng.randint(100, 999));
        let mut r = obj(json!({"order_id": oid, "customer_id": cid, "customer_zip": czip, "region": reg,
            "status": status, "amount": amount, "audit_nonce": nonce}));
        if composite {
            r.insert("line_no".into(), json!(1));
        }
        rows.push(r);
    }
    (schema, rows)
}

#[test]
fn randomized_3nf_bcnf_synthesis_and_lossless_join_100_trials() {
    let mut rng = PyRandom::new(20261029);
    let mut trace = Trace::default();
    for trial in 0..100 {
        let (schema, rows) = random_schema_and_instance(&mut rng);
        let nf3 = synthesize_3nf_bernstein(&schema);
        assert!(nf3.len() >= 2, "trial {trial}: expected decomposition");
        let deps = schema.dependency_list();
        for comp in &nf3 {
            let proj: BTreeSet<_> = project_functional_dependencies(&deps, comp).into_iter().collect();
            let (ok, err) = check_3nf(&RelationalSchema::new(comp.clone(), proj));
            assert!(ok, "trial {trial}: 3NF check failed on {comp:?}: {err:?}");
        }
        assert!(check_lossless_decomposition(&schema, &nf3).unwrap().0, "trial {trial}: 3NF not lossless");
        assert!(check_dependency_preservation(&schema, &nf3).0, "trial {trial}: 3NF lost FDs");
        let bcnf_rels = decompose_bcnf_tree(&schema);
        let bcnf: Vec<AttrSet> = bcnf_rels.iter().map(|r| r.attributes.clone()).collect();
        for r in &bcnf_rels {
            assert!(check_bcnf(r).0, "trial {trial}: BCNF check failed");
        }
        assert!(check_lossless_decomposition(&schema, &bcnf).unwrap().0, "trial {trial}: BCNF not lossless");
        let (ok3, re3, sp3) = pj(&mut trace, &rows, &schema.attributes, &nf3);
        assert!(ok3, "trial {trial}: 3NF instance join had spurious rows: {sp3:?}");
        assert_eq!(re3.len(), rows.len());
        let (okb, reb, spb) = pj(&mut trace, &rows, &schema.attributes, &bcnf);
        assert!(okb, "trial {trial}: BCNF instance join had spurious rows: {spb:?}");
        assert_eq!(reb.len(), rows.len());
    }
    trace.check("test_randomized_3nf_bcnf_synthesis_and_lossless_join_100_trials", 200, "3f1930e75b0bee27b5468aa01a78c741fd03a91498fdf55f2b4c41b244430aef");
}

#[test]
fn randomized_end_to_end_3hop_commutation_100_trials() {
    let mut rng = PyRandom::new(31415926);
    let mut trace = Trace::default();
    let base = ["order_id", "customer_id", "customer_zip", "region", "status", "amount", "audit_nonce"];
    let schema = schema(
        &base,
        vec![
            fd(&["order_id"], &["customer_id", "status", "amount", "audit_nonce"]),
            fd(&["customer_id"], &["customer_zip"]),
            fd(&["customer_zip"], &["region"]),
        ],
        Some("scalar"),
    );
    let boundary = sum_boundary("SUM(amount)");
    for trial in 0..100 {
        let cust_zip = |c: i64| format!("Z{c}00");
        let zip_reg = |c: i64| format!("R{}", c % 2);
        let mut rows = Vec::new();
        let mut active: BTreeMap<i64, Row> = BTreeMap::new();
        for oid in 1..9 {
            let cid = rng.randint(1, 5);
            let status = rng.choice(&["paid", "pending"]);
            let amount = (rng.randint(1, 15) * 10) as f64;
            let r = obj(json!({"order_id": oid, "customer_id": cid, "customer_zip": cust_zip(cid), "region": zip_reg(cid),
                "status": status, "amount": amount, "audit_nonce": format!("n_{oid}")}));
            rows.push(r.clone());
            active.insert(oid, r);
        }
        let mut events = Vec::new();
        let mut next_oid = 100;
        for _ in 0..10 {
            let op = rng.choice(&["UPDATE_VALUE", "UPDATE_NOOP", "INSERT", "DELETE"]);
            if op == "INSERT" || active.is_empty() {
                let cid = rng.randint(1, 5);
                let status = rng.choice(&["paid", "pending"]);
                let amount = (rng.randint(1, 15) * 10) as f64;
                let r = obj(json!({"order_id": next_oid, "customer_id": cid, "customer_zip": cust_zip(cid),
                    "region": zip_reg(cid), "status": status, "amount": amount, "audit_nonce": format!("n_{next_oid}")}));
                events.push(BqnfCdcEvent::new("INSERT", "Orders", None, Some(r.clone())));
                active.insert(next_oid, r);
                next_oid += 1;
            } else if op == "DELETE" && active.len() > 2 {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active.remove(&t).unwrap();
                events.push(BqnfCdcEvent::new("DELETE", "Orders", Some(old), None));
            } else if op == "UPDATE_NOOP" {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active[&t].clone();
                let mut new = old.clone();
                new.insert("audit_nonce".into(), json!(format!("n_{t}_mut_{}", rng.randint(1, 999))));
                events.push(BqnfCdcEvent::new("UPDATE", "Orders", Some(old), Some(new.clone())));
                active.insert(t, new);
            } else {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active[&t].clone();
                let mut new = old.clone();
                new.insert("status".into(), json!(rng.choice(&["paid", "pending"])));
                new.insert("amount".into(), json!((rng.randint(1, 25) * 10) as f64));
                events.push(BqnfCdcEvent::new("UPDATE", "Orders", Some(old), Some(new.clone())));
                active.insert(t, new);
            }
        }
        let lossless_chain = trial % 5 == 0;
        let hops = if lossless_chain {
            vec![
                paid_hop("hop1_identity", &base, &base, None, verified("v1")),
                paid_hop("hop2_identity", &base, &base, None, verified("v2")),
            ]
        } else {
            let h1 = ["order_id", "customer_id", "customer_zip", "region", "status", "amount"];
            let h2 = ["order_id", "customer_id", "status", "amount"];
            let l1 = trace.ledger(&["audit_nonce"], &rows, "order_id");
            let l2 = trace.ledger(&["customer_zip", "region"], &rows, "order_id");
            vec![
                paid_hop("hop1_drop_nonce", &base, &h1, Some(l1), verified("v_hop1")),
                paid_hop("hop2_drop_geo", &h1, &h2, Some(l2), verified("v_hop2")),
                paid_hop("hop3_lossless_analytical", &h2, &h2, None, verified("v_hop3")),
            ]
        };
        let r = multi_hop(&mut trace, &schema, &rows, &boundary, &events, &hops);
        assert!(r.certified, "trial {trial} failed certification: {r:?}");
        assert!(r.end_to_end_commutes);
        assert!(!r.authorized && !r.certified_implies_authorized);
        assert_eq!(r.authority_effect, "None");
        assert!(r.stage2_bqnf.as_ref().unwrap().commutes_with_relational_join);
        let s3r = r.stage3_coda_mur.as_ref().unwrap();
        if lossless_chain {
            assert_eq!(s3r.local_route, "TransportOk");
            assert_eq!(s3r.canonical_terminal, "Preserve");
            assert!(s3r.composed_erased_attributes.is_empty());
        } else {
            assert_eq!(s3r.local_route, "DegradedTransportWithLoss");
            assert_eq!(s3r.canonical_terminal, "Quarantine");
            assert_eq!(s3r.composed_erased_attributes, strs(&["audit_nonce", "customer_zip", "region"]));
            assert_eq!(s3r.loss_ledger_triggers, strs(&[CODA_MUR_TRIGGER_ID, CODA_MUR_TRIGGER_ID]));
        }
    }
    trace.check("test_randomized_end_to_end_3hop_commutation_100_trials", 560, "fa156ab5f4f663624d9dcfb99573df2464c0378d90e53fc205de807c077b8506");
}

fn sales_row(sid: i64, cid: i64, zip: &str, reg: &str, amount: f64, nonce: &str) -> Row {
    obj(json!({"sale_id": sid, "customer_id": cid, "customer_zip": zip, "region": reg, "amount": amount, "audit_nonce": nonce}))
}

fn delete_event(sid: i64, region: &str, amount: f64) -> SalesCochainCdcSpec {
    let mut e = SalesCochainCdcSpec::new("DELETE", sid);
    e.old_region = Some(region.into());
    e.old_amount = Some(amount);
    e
}

fn insert_event(sid: i64, region: Option<&str>, amount: f64, new_row: Row) -> SalesCochainCdcSpec {
    let mut e = SalesCochainCdcSpec::new("INSERT", sid);
    e.new_region = region.map(String::from);
    e.new_amount = Some(amount);
    e.new_row = Some(new_row);
    e
}

fn update_event(sid: i64, old: Row, new: Row, with_regions: bool) -> SalesCochainCdcSpec {
    let mut e = SalesCochainCdcSpec::new("UPDATE", sid);
    if with_regions {
        e.old_region = old["region"].as_str().map(String::from);
        e.new_region = new["region"].as_str().map(String::from);
    }
    e.old_amount = old["amount"].as_f64();
    e.new_amount = new["amount"].as_f64();
    e.old_row = Some(old);
    e.new_row = Some(new);
    e
}

fn amount_of(r: &Row) -> f64 {
    r["amount"].as_f64().unwrap()
}

fn first_by(rows: &[&Row], better: impl Fn(f64, f64) -> bool) -> Row {
    let mut best = rows[0];
    for r in &rows[1..] {
        if better(amount_of(r), amount_of(best)) {
            best = r;
        }
    }
    best.clone()
}

#[test]
fn randomized_extrema_cochain_vs_fallback_recomputation_80_trials() {
    let mut rng = PyRandom::new(27182818);
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    let cust_zip = |c: i64| ["10001", "20002", "30003", "40004"][(c - 1) as usize];
    let zip_reg = |z: &str| if z == "10001" || z == "20002" { "REG_EAST" } else { "REG_WEST" };
    for trial in 0..80 {
        let mut init = Vec::new();
        let mut active: BTreeMap<i64, Row> = BTreeMap::new();
        for sid in 1..9 {
            let cid = (sid % 4) + 1;
            let cz = cust_zip(cid);
            let amount = (rng.randint(2, 40) * 5 + sid) as f64;
            let r = sales_row(sid, cid, cz, zip_reg(cz), amount, &format!("n_{sid}"));
            init.push(r.clone());
            active.insert(sid, r);
        }
        let (s1r, rejoined) = stage1(&mut trace, &schema, &init);
        assert!(s1r.certified);
        let east: Vec<&Row> = active.values().filter(|r| r["region"] == "REG_EAST").collect();
        let max_east = first_by(&east, |a, b| a > b);
        let max_sid = max_east["sale_id"].as_i64().unwrap();
        active.remove(&max_sid);
        let mut events = vec![delete_event(max_sid, max_east["region"].as_str().unwrap(), amount_of(&max_east))];
        let mut next_sid = 100;
        for _ in 0..5 {
            let op = rng.choice(&["INSERT", "UPDATE", "DELETE_EXTREMUM"]);
            let random_update = |rng: &mut PyRandom, active: &mut BTreeMap<i64, Row>, events: &mut Vec<SalesCochainCdcSpec>| {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active[&t].clone();
                let mut new = old.clone();
                new.insert("amount".into(), json!((rng.randint(1, 60) * 3) as f64));
                active.insert(t, new.clone());
                events.push(update_event(t, old, new, true));
            };
            if op == "INSERT" || active.len() <= 3 {
                let cid = rng.randint(1, 4);
                let cz = cust_zip(cid);
                let reg = zip_reg(cz);
                let a1 = rng.randint(1, 50) * 4;
                let amt = (a1 + rng.randint(1, 3)) as f64;
                let r = sales_row(next_sid, cid, cz, reg, amt, &format!("n_{next_sid}"));
                events.push(insert_event(next_sid, Some(reg), amt, r.clone()));
                active.insert(next_sid, r);
                next_sid += 1;
            } else if op == "DELETE_EXTREMUM" {
                let west: Vec<&Row> = active.values().filter(|r| r["region"] == "REG_WEST").collect();
                if west.len() >= 2 {
                    let min_west = first_by(&west, |a, b| a < b);
                    let sid = min_west["sale_id"].as_i64().unwrap();
                    active.remove(&sid);
                    events.push(delete_event(sid, min_west["region"].as_str().unwrap(), amount_of(&min_west)));
                } else {
                    random_update(&mut rng, &mut active, &mut events);
                }
            } else {
                random_update(&mut rng, &mut active, &mut events);
            }
        }
        let opts = |use_cochain| CochainOptions { use_cochain, track_quantiles: false, ..CochainOptions::default() };
        let rc = stage2b(&mut trace, &schema, &s1r, &rejoined, &events, &opts(true));
        assert!(rc.certified, "trial {trial}: cochain repair failed certification");
        assert!(rc.verified_consistent && rc.commutes_with_3nf_rejoin);
        assert_eq!(rc.fallback_recomputations, 0);
        assert!(rc.extrema_repairs >= 1);
        assert_eq!(rc.terminal_route, "Repair");
        let rf = stage2b(&mut trace, &schema, &s1r, &rejoined, &events, &opts(false));
        assert!(rf.certified, "trial {trial}: fallback recomputation failed certification");
        assert!(rf.verified_consistent && rf.commutes_with_3nf_rejoin);
        assert!(rf.fallback_recomputations >= 1);
        assert_eq!(rf.terminal_route, "Recompute");
        assert_eq!(rc.cached_state, rf.cached_state);
        assert_eq!(rc.cached_extrema, rf.cached_extrema);
    }
    trace.check("test_randomized_extrema_cochain_vs_fallback_recomputation_80_trials", 240, "ff594c986f42698735bca0259a076bc4885e0f1f540721069c3ba3a9c0f96e4c");
}

#[test]
fn randomized_epsilon_bqnf_quantile_sketch_tolerance_regimes_80_trials() {
    let mut rng = PyRandom::new(16180339);
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    for trial in 0..80 {
        let base_b = (rng.randint(1, 8) * 10) as f64;
        let init = vec![
            sales_row(1, 1, "10001", "REG_NORTH", base_b + 1.0, "n_1"),
            sales_row(2, 1, "10001", "REG_NORTH", base_b + 3.0, "n_2"),
            sales_row(3, 1, "10001", "REG_NORTH", base_b + 42.0, "n_3"),
            sales_row(4, 2, "20002", "REG_SOUTH", base_b + 14.0, "n_4"),
            sales_row(5, 2, "20002", "REG_SOUTH", base_b + 28.0, "n_5"),
        ];
        let (s1r, rejoined) = stage1(&mut trace, &schema, &init);
        assert!(s1r.certified);
        let mut events = Vec::new();
        for step in 0..4 {
            let sid = 10 + step;
            let cid = rng.choice(&[1i64, 2]);
            let (cz, reg) = if cid == 1 { ("10001", "REG_NORTH") } else { ("20002", "REG_SOUTH") };
            let tens = rng.randint(1, 12) * 10;
            let amt = (tens + rng.choice(&[1i64, 2, 3, 4, 6, 7, 8, 9])) as f64;
            events.push(insert_event(sid, Some(reg), amt, sales_row(sid, cid, cz, reg, amt, &format!("n_{sid}"))));
        }
        let opts = |tol| CochainOptions { quantile_tolerance: tol, ..CochainOptions::default() };
        let ok = stage2b(&mut trace, &schema, &s1r, &rejoined, &events, &opts(120.0));
        assert!(ok.certified && ok.quantile_accuracy_verified, "trial {trial}: generous tolerance failed");
        assert_eq!(ok.quantile_fallback_recomputations, 0);
        assert!(ok.quantile_repairs >= 1);
        assert_eq!(ok.terminal_route, "Repair");
        let mid = stage2b(&mut trace, &schema, &s1r, &rejoined, &events, &opts(12.0));
        assert!(mid.certified && mid.quantile_accuracy_verified, "trial {trial}: intermediate tolerance failed");
        for (reg, t) in &mid.true_medians {
            assert!((mid.cached_medians[reg].unwrap() - t.unwrap()).abs() <= 12.0 + 1e-9);
        }
        let zero = stage2b(&mut trace, &schema, &s1r, &rejoined, &events, &opts(0.0));
        assert!(zero.certified && zero.quantile_accuracy_verified, "trial {trial}: zero tolerance failed");
        assert!(zero.quantile_fallback_recomputations >= 1);
        assert_eq!(zero.terminal_route, "Recompute");
        for (reg, t) in &zero.true_medians {
            assert!((zero.cached_medians[reg].unwrap() - t.unwrap()).abs() < 5e-10);
        }
    }
    trace.check("test_randomized_epsilon_bqnf_quantile_sketch_tolerance_regimes_80_trials", 320, "18c4d40dd7a48b963571c11b8aa977c90053082cee16f945f4c1bf6d346c5b14");
}

#[test]
fn randomized_4hop_end_to_end_with_observer_poset_monotonicity_100_trials() {
    let mut rng = PyRandom::new(14142135);
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    let heading = SALES_HEADING;
    let cust_zip = |c: i64| format!("ZIP_{c}00");
    let zip_reg = |c: i64| if c <= 2 { "US-EAST" } else { "US-WEST" };
    let poset = vec![
        obs("O1_hft_2s", 2, &["regional_sales"]),
        obs("O2_ops_10s", 10, &["regional_sales", "ops_dashboard"]),
        obs("O3_exec_30s", 30, &["regional_sales", "ops_dashboard", "exec_report"]),
        obs("O4_warehouse_60s", 60, &["regional_sales", "ops_dashboard", "exec_report", "cold_archive"]),
    ];
    for trial in 0..100 {
        let mut init = Vec::new();
        let mut active: BTreeMap<i64, Row> = BTreeMap::new();
        for sid in 1..8 {
            let cid = rng.randint(1, 4);
            let a = rng.randint(1, 25) * 8;
            let amount = (a + rng.randint(1, 7)) as f64;
            let r = sales_row(sid, cid, &cust_zip(cid), zip_reg(cid), amount, &format!("n_{sid}"));
            init.push(r.clone());
            active.insert(sid, r);
        }
        let mut events = Vec::new();
        let mut next_sid = 50;
        for _ in 0..6 {
            let op = rng.choice(&["INSERT", "UPDATE", "DELETE"]);
            if op == "INSERT" || active.len() <= 3 {
                let cid = rng.randint(1, 4);
                let a = rng.randint(1, 30) * 6;
                let amt = (a + rng.randint(1, 5)) as f64;
                let reg = zip_reg(cid);
                let r = sales_row(next_sid, cid, &cust_zip(cid), reg, amt, &format!("n_{next_sid}"));
                events.push(insert_event(next_sid, Some(reg), amt, r.clone()));
                active.insert(next_sid, r);
                next_sid += 1;
            } else if op == "DELETE" {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active.remove(&t).unwrap();
                events.push(delete_event(t, old["region"].as_str().unwrap(), amount_of(&old)));
            } else {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active[&t].clone();
                let mut new = old.clone();
                let a = rng.randint(1, 35) * 5;
                new.insert("amount".into(), json!((a + rng.randint(1, 4)) as f64));
                active.insert(t, new.clone());
                events.push(update_event(t, old, new, true));
            }
        }
        let h1 = ["sale_id", "customer_id", "customer_zip", "region", "amount"];
        let h2 = ["sale_id", "region", "amount"];
        let l1 = trace.ledger(&["audit_nonce"], &init, "sale_id");
        let l2 = trace.ledger(&["customer_id", "customer_zip"], &init, "sale_id");
        let hops = vec![
            hop("hop1_strip_nonce", &heading, &h1, "region", Some(l1), verified("v_h1")),
            hop("hop2_strip_customer", &h1, &h2, "region", Some(l2), verified("v_h2")),
        ];
        let lag = rng.choice(&[1i64, 5, 15, 45]);
        let pkt = packet(&format!("region_sales_cache:trial_{trial}"), "regional_sales", json!(lag));
        let opts = CochainOptions {
            use_cochain: trial % 4 != 0,
            quantile_tolerance: if trial % 3 != 0 { 25.0 } else { 0.0 },
            ..CochainOptions::default()
        };
        let r = extended(&mut trace, &schema, &init, &events, &hops, &poset, &pkt, &opts);
        assert!(r.certified, "trial {trial} failed certification: {r:?}");
        assert!(r.end_to_end_commutes && !r.authorized && !r.certified_implies_authorized);
        let c2 = r.stage2_cochain.as_ref().unwrap();
        let c3 = r.stage3_coda_mur.as_ref().unwrap();
        let c4 = r.stage4_observer_poset.as_ref().unwrap();
        assert!(c2.verified_consistent && c2.commutes_with_3nf_rejoin && c2.quantile_accuracy_verified);
        assert!(c3.commutation_verified && c4.poset_chain_valid && c4.monotonicity_preserved);
        let all = ["O1_hft_2s", "O2_ops_10s", "O3_exec_30s", "O4_warehouse_60s"];
        let cut = match lag {
            1 => 0,
            5 => 1,
            15 => 2,
            _ => 3,
        };
        assert_eq!(c4.admitted_observers, strs(&all[cut..]));
        assert_eq!(c4.rejected_observers, strs(&all[..cut]));
        match lag {
            1 => assert_eq!(c4.terminal_route, "AuthorizedFresh"),
            5 => assert_eq!(c4.terminal_route, "PartialPosetAdmissibility"),
            _ => {}
        }
    }
    trace.check("test_randomized_4hop_end_to_end_with_observer_poset_monotonicity_100_trials", 700, "dc08e8c8c1ff51b4be67fca48a51591289cfa73176b592529b2d75d6ef85f7af");
}

#[test]
fn dynamic_quantile_bucket_splitting_and_merging_under_skewed_power_law_80_trials() {
    let mut rng = PyRandom::new(20261030);
    let dyn_opts = CdcOptions {
        maintain_cochain: true,
        dynamic_buckets: true,
        buckets: BucketSettings { bucket_width: 16.0, split_threshold: 4, merge_threshold: 2, min_bucket_width: 0.5 },
    };
    let static_opts = CdcOptions {
        maintain_cochain: true,
        dynamic_buckets: false,
        buckets: BucketSettings { bucket_width: 16.0, ..BucketSettings::default() },
    };
    let region = "POWER_LAW_HEAD";
    let mut trace = Trace::default();
    let apply = |trace: &mut Trace, ev: &mut NormalFormsEvaluator, e: &SalesCdcEvent, o: &CdcOptions| {
        let r = ev.apply_sales_cdc(e, o).unwrap();
        trace.push(format!("apply {},{}", r.splits_executed, r.merges_executed));
        r
    };
    let inv = |trace: &mut Trace, ev: &NormalFormsEvaluator| {
        let (ok, errs) = ev.verify_quantile_cochain_invariants(Some(region));
        trace.push(format!("inv {} {}", pyb(ok), errs.len()));
        (ok, errs)
    };
    let opt = |v: Option<f64>| v.map(float_r).unwrap_or_else(|| "None".into());
    for trial in 0..80 {
        let alpha = rng.uniform(1.8, 3.2);
        let samples: Vec<f64> = (0..18).map(|_| power_law(&mut rng, 10.0, 1.2, alpha, 150.0)).collect();
        let mut ev_dyn = NormalFormsEvaluator::new();
        let mut ev_static = NormalFormsEvaluator::new();
        let mut splits = 0;
        for (i, amt) in samples.iter().enumerate() {
            let sid = i as i64 + 1;
            splits += apply(&mut trace, &mut ev_dyn, &SalesCdcEvent::insert(sid, region, *amt), &dyn_opts).splits_executed;
            apply(&mut trace, &mut ev_static, &SalesCdcEvent::insert(sid, region, *amt), &static_opts);
            let (ok, errs) = inv(&mut trace, &ev_dyn);
            assert!(ok, "trial {trial} step {sid} invariant violation: {errs:?}");
        }
        assert!(splits >= 2, "trial {trial}: expected dyadic bucket splits");
        let truth = ev_dyn.compute_true_median(region);
        trace.push(format!("med {}", opt(truth)));
        let est_dyn = ev_dyn.estimate_quantile(region, 0.5);
        trace.push(format!("est {}", opt(est_dyn)));
        let est_static = ev_static.estimate_quantile(region, 0.5);
        trace.push(format!("est {}", opt(est_static)));
        let (truth, est_dyn, est_static) = (truth.unwrap(), est_dyn.unwrap(), est_static.unwrap());
        let (err_dyn, err_static) = ((est_dyn - truth).abs(), (est_static - truth).abs());
        assert!(err_dyn <= err_static + 1.0, "trial {trial}: dynamic error {err_dyn} exceeded static {err_static}");
        let active = |ev: &NormalFormsEvaluator| ev.store().ordered_buckets(region, true);
        let peak = active(&ev_dyn).len();
        assert!(peak >= 2);
        let mut merges = 0;
        for del in 1..18usize {
            let mut e = SalesCdcEvent::delete(del as i64);
            e.old_region = Some(region.into());
            e.old_amount = Some(samples[del - 1]);
            merges += apply(&mut trace, &mut ev_dyn, &e, &dyn_opts).merges_executed;
            let (ok, errs) = inv(&mut trace, &ev_dyn);
            assert!(ok, "trial {trial} delete {del} invariant violation: {errs:?}");
        }
        assert!(merges >= 1, "trial {trial}: expected dyadic bucket merges on drain");
        let drained = active(&ev_dyn);
        assert_eq!(drained.len(), 1);
        assert!(drained.len() < peak);
        let width = drained.iter().map(|b| b.upper_bound - b.lower_bound).fold(f64::INFINITY, f64::min);
        assert!((width - 16.0).abs() < 5e-7);
    }
    trace.check("test_dynamic_quantile_bucket_splitting_and_merging_under_skewed_power_law_80_trials", 80 * 91, DYNAMIC_DIGEST);
}

fn float_r(x: f64) -> String {
    normal_forms::cochain::pyval::float_repr(x)
}

const DYNAMIC_DIGEST: &str = "85422f5591805f7d5787a5b5b278723d6367c4d3a2d96ae84ea5cd13ea20f959";

fn merch(mid: i64) -> (&'static str, &'static str) {
    match mid {
        101 => ("B2B", "GOLD"),
        102 => ("B2B", "SILVER"),
        103 => ("RETAIL", "GOLD"),
        _ => ("RETAIL", "SILVER"),
    }
}

fn composite_row(sid: i64, cid: i64, mid: i64, amount: f64, nonce: &str) -> Row {
    let cz = ["10001", "20002", "30003", "40004"][(cid - 1) as usize];
    let reg = if cid <= 2 { "US-EAST" } else { "US-WEST" };
    let (chan, tier) = merch(mid);
    obj(json!({"sale_id": sid, "customer_id": cid, "customer_zip": cz, "merchant_id": mid, "region": reg,
        "channel": chan, "tier": tier, "amount": amount, "audit_nonce": nonce}))
}

const H1_COMPOSITE: [&str; 8] = ["sale_id", "customer_id", "customer_zip", "merchant_id", "region", "channel", "tier", "amount"];
const H2_COMPOSITE: [&str; 5] = ["sale_id", "region", "channel", "tier", "amount"];

#[test]
fn multi_column_composite_grouping_keys_4hop_power_law_80_trials() {
    let mut rng = PyRandom::new(987654321);
    let mut trace = Trace::default();
    let schema = composite_group_schema();
    let poset = vec![
        obs("O1_rt_2s", 2, &["composite_sales"]),
        obs("O2_ops_15s", 15, &["composite_sales", "ops"]),
        obs("O3_batch_60s", 60, &["composite_sales", "ops", "archive"]),
    ];
    for trial in 0..80 {
        let groups: Vec<&str> = if trial % 2 == 0 { vec!["region", "channel"] } else { vec!["region", "channel", "tier"] };
        let mut init = Vec::new();
        let mut active: BTreeMap<i64, Row> = BTreeMap::new();
        for sid in 1..13 {
            let (cid, mid) = if sid <= 8 { (1, 101) } else { (3, 103) };
            let amt = power_law(&mut rng, 20.0, 1.5, 2.5, 180.0);
            let r = composite_row(sid, cid, mid, amt, &format!("n_{sid}"));
            init.push(r.clone());
            active.insert(sid, r);
        }
        let mut events = Vec::new();
        let mut next_sid = 100;
        for step in 0..8 {
            let op = rng.choice(&["INSERT", "UPDATE_CROSS_GROUP", "DELETE"]);
            if op == "INSERT" || active.len() <= 5 {
                let cid = rng.choice(&[1i64, 2, 3, 4]);
                let mid = rng.choice(&[101i64, 102, 103, 104]);
                let amt = power_law(&mut rng, 20.0, 1.5, 2.5, 180.0);
                let r = composite_row(next_sid, cid, mid, amt, &format!("n_{next_sid}"));
                events.push(insert_event(next_sid, None, amt, r.clone()));
                active.insert(next_sid, r);
                next_sid += 1;
            } else if op == "DELETE" {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active.remove(&t).unwrap();
                let mut e = SalesCochainCdcSpec::new("DELETE", t);
                e.old_amount = Some(amount_of(&old));
                e.old_row = Some(old);
                events.push(e);
            } else {
                let keys: Vec<i64> = active.keys().copied().collect();
                let t = rng.choice(&keys);
                let old = active[&t].clone();
                let cid = rng.choice(&[1i64, 2, 3, 4]);
                let mid = rng.choice(&[101i64, 102, 103, 104]);
                let amt = power_law(&mut rng, 20.0, 1.5, 2.5, 180.0);
                let new = composite_row(t, cid, mid, amt, &format!("n_{t}_u{step}"));
                active.insert(t, new.clone());
                events.push(update_event(t, old, new, false));
            }
        }
        let l1 = trace.ledger(&["audit_nonce"], &init, "sale_id");
        let l2 = trace.ledger(&["customer_id", "customer_zip", "merchant_id"], &init, "sale_id");
        let hops = vec![
            grouped_hop("hop1_drop_audit_nonce", &COMPOSITE_HEADING, &H1_COMPOSITE, &groups, l1, "v_h1"),
            grouped_hop("hop2_drop_entity_ids", &H1_COMPOSITE, &H2_COMPOSITE, &groups, l2, "v_h2"),
        ];
        let lag = rng.choice(&[1i64, 8, 35]);
        let pkt = packet(&format!("composite_sales_cache:trial_{trial}"), "composite_sales", json!(lag));
        let opts = CochainOptions {
            quantile_tolerance: 25.0,
            group_attributes: strs(&groups),
            dynamic_buckets: true,
            bucket_width: 16.0,
            split_threshold: 3,
            merge_threshold: 1,
            min_bucket_width: 0.5,
            ..CochainOptions::default()
        };
        let r = extended(&mut trace, &schema, &init, &events, &hops, &poset, &pkt, &opts);
        assert!(r.certified, "trial {trial} failed certification: {r:?}");
        assert!(r.end_to_end_commutes && !r.authorized && !r.certified_implies_authorized);
        let c2 = r.stage2_cochain.as_ref().unwrap();
        assert_eq!(c2.group_attributes, strs(&groups));
        assert!(c2.dynamic_buckets_enabled && c2.quantile_invariants_verified && c2.commutes_with_3nf_rejoin);
        assert!(c2.bucket_splits_executed >= 1);
        for key in c2.cached_state.keys() {
            let decoded = decode_composite_group_key(key, &groups).unwrap();
            assert_eq!(decoded.iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(), groups);
            let as_row: Row = decoded.into_iter().map(|(k, v)| (k, Value::String(v))).collect();
            assert_eq!(&encode_composite_group_key(&as_row, &groups).unwrap(), key);
        }
        assert!(r.stage3_coda_mur.as_ref().unwrap().commutation_verified);
        assert!(r.stage4_observer_poset.as_ref().unwrap().monotonicity_preserved);
    }
    trace.check("test_multi_column_composite_grouping_keys_4hop_power_law_80_trials", 560, "5664f610513925e38768ce2da05c5e7b0f25cabc0ee2f22fc0a7d3576b805fb8");
}

#[test]
fn composite_group_key_and_dynamic_bucket_mutation_refusals() {
    let mut trace = Trace::default();
    let schema = composite_group_schema();
    let init = vec![composite_row(1, 1, 101, 25.0, "n_1"), composite_row(2, 1, 101, 75.0, "n_2")];
    let poset = vec![obs("O1", 5, &["composite_sales"]), obs("O2", 30, &["composite_sales", "archive"])];
    let pkt = packet("sales:US-EAST|B2B|GOLD", "composite_sales", json!(2));
    let three = ["region", "channel", "tier"];
    let mut identity = hop("h1_identity", &COMPOSITE_HEADING, &COMPOSITE_HEADING, "region", None, verified("v1"));
    identity.group_attributes = Some(strs(&three));
    let valid_hops = vec![identity];
    let base = CochainOptions { group_attributes: strs(&three), dynamic_buckets: true, ..CochainOptions::default() };

    let no_tier = ["sale_id", "customer_id", "customer_zip", "merchant_id", "region", "channel", "amount", "audit_nonce"];
    let ledger = trace.ledger(&["tier"], &init, "sale_id");
    let drops_tier = grouped_hop("drop_composite_tier", &COMPOSITE_HEADING, &no_tier, &three, ledger, "v1");
    let r5a = extended(&mut trace, &schema, &init, &[], &[drops_tier], &poset, &pkt, &base);
    assert!(!r5a.certified);
    assert_eq!(r5a.overall_terminal, "Reject");
    let c3 = r5a.stage3_coda_mur.as_ref().unwrap();
    assert_eq!(c3.local_route, "TransportViolation");
    assert_eq!(c3.obstruction_class, "[NonZero - ErasedProtectedBoundarySkeleton]");
    assert_eq!(
        c3.reason.as_deref(),
        Some("Hop 'drop_composite_tier' erased protected boundary attributes required for update commutation: ['tier']")
    );

    let bad_thresholds = CochainOptions { split_threshold: 4, merge_threshold: 4, ..base.clone() };
    let r5b = extended(&mut trace, &schema, &init, &[], &valid_hops, &poset, &pkt, &bad_thresholds);
    assert!(!r5b.certified);
    assert_eq!(r5b.overall_terminal, "Refuse");
    let c2 = r5b.stage2_cochain.as_ref().unwrap();
    assert_eq!(c2.terminal_route, "Refuse");
    assert_eq!(
        c2.reason.as_deref(),
        Some("Invalid dynamic bucket configuration: bucket_width=10.0, min_bucket_width=0.625, split_threshold=4, merge_threshold=4")
    );

    let undeclared = CochainOptions { group_attributes: strs(&["region", "undeclared_dimension"]), ..base.clone() };
    let r5c = extended(&mut trace, &schema, &init, &[], &valid_hops, &poset, &pkt, &undeclared);
    assert!(!r5c.certified);
    assert_eq!(r5c.overall_terminal, "Refuse");
    assert_eq!(
        r5c.stage2_cochain.as_ref().unwrap().reason.as_deref(),
        Some("Invalid or undeclared group_attributes: ('region', 'undeclared_dimension')")
    );

    let mut new_row = init[1].clone();
    new_row.insert("channel".into(), json!("CONFLICTING_CHANNEL_FOR_MERCHANT_101"));
    new_row.insert("amount".into(), json!(85.0));
    let bad_update = update_event(2, init[1].clone(), new_row, false);
    let r5d = extended(&mut trace, &schema, &init, &[bad_update], &valid_hops, &poset, &pkt, &base);
    assert!(!r5d.certified);
    assert_eq!(r5d.overall_terminal, "ClosureFailure");
    let c2 = r5d.stage2_cochain.as_ref().unwrap();
    assert_eq!(c2.terminal_route, "ClosureFailure");
    assert_eq!(
        c2.reason.as_deref(),
        Some("CDC mutation violated declared FD in 3NF relvars: Instance FD violation on merchant_id -> channel,tier: key (101,) maps to both ('B2B', 'GOLD') and ('CONFLICTING_CHANNEL_FOR_MERCHANT_101', 'GOLD')")
    );
    trace.check("test_composite_group_key_and_dynamic_bucket_mutation_refusals", 21, "2011b1e25d3230f677cdcedc3ca4073d867e32d300420b1312d2eb5a7fa9a6c6");
}

#[test]
fn observer_freshness_and_cochain_mutation_refusal_matrix() {
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    let init = vec![
        sales_row(1, 10, "10001", "US-EAST", 25.0, "n_1"),
        sales_row(2, 10, "10001", "US-EAST", 75.0, "n_2"),
    ];
    let valid_events = vec![delete_event(2, "US-EAST", 75.0)];
    let hops = vec![hop("h1_identity", &SALES_HEADING, &SALES_HEADING, "region", None, verified("v1"))];
    let poset = vec![obs("O1_strict", 5, &["regional_sales"]), obs("O2_relaxed", 30, &["regional_sales", "archive"])];
    let opts = CochainOptions::default();
    let run = |trace: &mut Trace, events: &[SalesCochainCdcSpec], poset: &[ObserverSpecT], pkt: Row| {
        extended(trace, &schema, &init, events, &hops, poset, &pkt, &opts)
    };

    let r = run(&mut trace, &valid_events, &poset, packet("sales:US-EAST", "", json!(2)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    assert_eq!(r.stage4_observer_poset.as_ref().unwrap().terminal_route, "Refuse");

    let r = run(&mut trace, &valid_events, &poset, packet("sales:US-EAST", "regional_sales", json!(-1)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "ConservativeInvalidate");
    assert_eq!(r.stage4_observer_poset.as_ref().unwrap().terminal_route, "ConservativeInvalidate");

    let r = run(&mut trace, &valid_events, &poset, packet("sales:US-EAST", "restricted_pii", json!(2)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    let c4 = r.stage4_observer_poset.as_ref().unwrap();
    assert_eq!(c4.terminal_route, "Refuse");
    assert_eq!(c4.reason.as_deref(), Some("Observer is not authorized for packet scope: 'restricted_pii'."));

    let broken = vec![obs("O1_loose", 60, &["regional_sales"]), obs("O2_tight", 5, &["regional_sales", "archive"])];
    let r = run(&mut trace, &valid_events, &broken, packet("sales:US-EAST", "regional_sales", json!(2)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    let c4 = r.stage4_observer_poset.as_ref().unwrap();
    assert!(!c4.poset_chain_valid);
    assert_eq!(c4.terminal_route, "PosetOrderViolation");
    assert_eq!(
        c4.reason.as_deref(),
        Some("Observer poset chain violated O_0 <= O_1: O1_loose (lag=60, scopes=('regional_sales',)) is not more stringent than O2_tight (lag=5, scopes=('regional_sales', 'archive'))")
    );

    let r = run(&mut trace, &valid_events, &poset, packet("sales:US-EAST", "regional_sales", json!(120)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Invalidate");
    assert_eq!(r.stage4_observer_poset.as_ref().unwrap().terminal_route, "RefreshRequired");

    let breach = insert_event(3, Some("US-EAST"), 40.0, sales_row(3, 10, "99999_CONFLICT", "US-EAST", 40.0, "n_3"));
    let r = run(&mut trace, &[breach], &poset, packet("sales:US-EAST", "regional_sales", json!(2)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "ClosureFailure");
    assert_eq!(r.stage2_cochain.as_ref().unwrap().terminal_route, "ClosureFailure");

    let mut malformed = delete_event(2, "US-EAST", 0.0);
    malformed.old_amount = None;
    let r = run(&mut trace, &[malformed], &poset, packet("sales:US-EAST", "regional_sales", json!(2)));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Invalidate");
    let c2 = r.stage2_cochain.as_ref().unwrap();
    assert_eq!(c2.terminal_route, "Invalidate");
    assert_eq!(c2.step_terminals, strs(&["Invalidate"]));
    trace.check("test_observer_freshness_and_cochain_mutation_refusal_matrix", 35, "f8eb274a74732e07e2f4aff342b25125ea243830619cb296f0fa165f7da6fbf3");
}

const ORDER_HEADING: [&str; 5] = ["order_id", "customer_id", "customer_zip", "status", "amount"];

fn order_fds() -> Vec<FunctionalDependency> {
    vec![fd(&["order_id"], &["customer_id", "status", "amount"]), fd(&["customer_id"], &["customer_zip"])]
}

fn order_row(oid: i64, zip: &str, status: &str, amount: f64) -> Row {
    obj(json!({"order_id": oid, "customer_id": 10, "customer_zip": zip, "status": status, "amount": amount}))
}

fn orders_event(op: &str, old: Option<Value>, new: Option<Value>) -> BqnfCdcEvent {
    BqnfCdcEvent::new(op, "Orders", old.map(obj), new.map(obj))
}

#[test]
fn schema_mutation_matrix_stage1_relational_refusals() {
    let mut trace = Trace::default();
    let rows = vec![order_row(1, "10001", "paid", 50.0), order_row(2, "10001", "pending", 30.0)];
    let boundary = sum_boundary("SUM(amount)");
    let hops = vec![paid_hop("h1", &ORDER_HEADING, &ORDER_HEADING, None, verified("v1"))];

    let deps: BTreeSet<_> = order_fds().into_iter().collect();
    let domains = ORDER_HEADING
        .iter()
        .map(|a| (a.to_string(), if *a == "amount" { "json_array" } else { "scalar" }.to_string()))
        .collect();
    let non_atomic = RelationalSchema::with_domains(attr_set(ORDER_HEADING), deps.clone(), domains);
    let r = multi_hop(&mut trace, &non_atomic, &rows, &boundary, &[], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    assert_eq!(r.stage1_relational.terminal_route, "SchemaMutationRefusal");

    let dangling = RelationalSchema::new(attr_set(["order_id", "customer_id", "status", "amount"]), deps.clone());
    let r = multi_hop(&mut trace, &dangling, &rows, &boundary, &[], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    assert_eq!(r.stage1_relational.terminal_route, "SchemaMutationRefusal");
    assert_eq!(
        r.stage1_relational.reason.as_deref(),
        Some("FD customer_id -> customer_zip references attributes outside declared heading: ['customer_zip']")
    );

    let valid = RelationalSchema::new(attr_set(ORDER_HEADING), deps);
    let violating = vec![order_row(1, "10001", "paid", 50.0), order_row(2, "99999", "paid", 30.0)];
    let r = multi_hop(&mut trace, &valid, &violating, &boundary, &[], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    assert_eq!(r.stage1_relational.terminal_route, "InstanceFdViolationRefusal");
    assert_eq!(
        r.stage1_relational.reason.as_deref(),
        Some("Instance FD violation on customer_id -> customer_zip: key (10,) maps to both ('10001',) and ('99999',)")
    );
    trace.check("test_schema_mutation_matrix_stage1_relational_refusals", 12, "5dfc897d0e712ce4a0e83324fa81ccaddc4b72caa55bf8d67895298457edc535");
}

#[test]
fn schema_mutation_matrix_stage2_bqnf_refusals() {
    let mut trace = Trace::default();
    let schema = schema(&ORDER_HEADING, order_fds(), None);
    let rows = vec![order_row(1, "10001", "paid", 50.0)];
    let boundary = sum_boundary("SUM(amount)");
    let hops = vec![paid_hop("h1", &ORDER_HEADING, &ORDER_HEADING, None, verified("v1"))];

    let missing = orders_event(
        "UPDATE",
        Some(json!({"order_id": 1, "customer_id": 10, "amount": 50.0})),
        Some(json!({"order_id": 1, "customer_id": 10, "amount": 80.0})),
    );
    let r = multi_hop(&mut trace, &schema, &rows, &boundary, &[missing], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Invalidate");

    let valid = orders_event(
        "UPDATE",
        Some(json!({"order_id": 1, "customer_id": 10, "customer_zip": "10001", "status": "paid", "amount": 50.0})),
        Some(json!({"order_id": 1, "customer_id": 10, "customer_zip": "10001", "status": "paid", "amount": 80.0})),
    );
    let r = multi_hop(&mut trace, &schema, &rows, &sum_boundary("MAX(amount)"), &[valid], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Unsupported");

    let breach = orders_event(
        "INSERT",
        None,
        Some(json!({"order_id": 2, "customer_id": 10, "customer_zip": "BROKEN_ZIP", "status": "paid", "amount": 25.0})),
    );
    let r = multi_hop(&mut trace, &schema, &rows, &boundary, &[breach], &hops);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "ClosureFailure");
    assert!(r.stage2_bqnf.as_ref().unwrap().reason.as_deref().unwrap().starts_with("CDC event violated declared FD"));
    trace.check("test_schema_mutation_matrix_stage2_bqnf_refusals", 12, "dce8bbec0de65e48317035f6af02644e20f7f2401c46e7b931303598d88167ac");
}

#[test]
fn schema_mutation_matrix_stage3_coda_mur_refusals() {
    let mut trace = Trace::default();
    let lossy = ["order_id", "customer_id", "status", "amount"];
    let schema = schema(&ORDER_HEADING, order_fds(), None);
    let rows = vec![order_row(1, "10001", "paid", 50.0)];
    let boundary = sum_boundary("SUM(amount)");
    let ev = orders_event(
        "UPDATE",
        Some(json!({"order_id": 1, "customer_id": 10, "customer_zip": "10001", "status": "paid", "amount": 50.0})),
        Some(json!({"order_id": 1, "customer_id": 10, "customer_zip": "10001", "status": "paid", "amount": 90.0})),
    );
    let events = [ev];
    let run = |trace: &mut Trace, h: CodaMurHopSpec| multi_hop(trace, &schema, &rows, &boundary, &events, &[h]);

    let r = run(&mut trace, paid_hop("drop_zip_no_ledger", &ORDER_HEADING, &lossy, None, verified("v1")));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    let c3 = r.stage3_coda_mur.as_ref().unwrap();
    assert_eq!(c3.local_route, "LossLedgerMissing");
    assert_eq!(c3.reason.as_deref(), Some("Hop 'drop_zip_no_ledger' erases ['customer_zip'] without a LossLedger"));

    let mut tampered = trace.ledger(&["customer_zip"], &rows, "order_id");
    tampered["merkle_digest"] = json!("0".repeat(64));
    let r = run(&mut trace, paid_hop("drop_zip_tampered", &ORDER_HEADING, &lossy, Some(tampered), verified("v1")));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    let c3 = r.stage3_coda_mur.as_ref().unwrap();
    assert_eq!(c3.local_route, "LossLedgerMissing");
    assert_eq!(c3.obstruction_class, "[NonZero - TamperedLossLedger]");
    assert!(c3.reason.as_deref().unwrap().contains("LossLedger seal invalid: Digest mismatch: declared 0000"));

    let valid_ledger = trace.ledger(&["customer_zip"], &rows, "order_id");
    let pending = Some(json!({"verifier_id": "v1", "executed": false, "outcome": "pending"}));
    let r = run(&mut trace, paid_hop("pending_verifier", &ORDER_HEADING, &lossy, Some(valid_ledger.clone()), pending));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Refuse");
    assert_eq!(r.stage3_coda_mur.as_ref().unwrap().local_route, "AuthorityLaundering");

    let bad_target = ["order_id", "customer_id", "status"];
    let drop_amount = trace.ledger(&["customer_zip", "amount"], &rows, "order_id");
    let r = run(&mut trace, paid_hop("drop_protected_amount", &ORDER_HEADING, &bad_target, Some(drop_amount), verified("v1")));
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Reject");
    assert_eq!(r.stage3_coda_mur.as_ref().unwrap().local_route, "TransportViolation");

    let mut drift = paid_hop("commutation_drift", &ORDER_HEADING, &lossy, Some(valid_ledger), verified("v1"));
    drift.injected_target_tamper_delta = 5.0;
    let r = run(&mut trace, drift);
    assert!(!r.certified);
    assert_eq!(r.overall_terminal, "Reject");
    let c3 = r.stage3_coda_mur.as_ref().unwrap();
    assert_eq!(c3.local_route, "TransportViolation");
    assert_eq!(c3.obstruction_class, "[NonZero - CommutationSquareDivergence]");
    trace.check("test_schema_mutation_matrix_stage3_coda_mur_refusals", 23, "572dd551bae577a9420bc353998bfafb91398ad53bf813ca90fd576259ed47c7");
}

fn timed(mut e: SalesCochainCdcSpec, t_event: f64, t_ingest: f64) -> SalesCochainCdcSpec {
    e.event_timestamp = Some(t_event);
    e.ingestion_timestamp = Some(t_ingest);
    e
}

fn timed_delete(r: &Row, t_event: f64, t_ingest: f64) -> SalesCochainCdcSpec {
    let mut e = SalesCochainCdcSpec::new("DELETE", r["sale_id"].as_i64().unwrap());
    e.old_amount = Some(amount_of(r));
    e.old_row = Some(r.clone());
    timed(e, t_event, t_ingest)
}

#[test]
fn watermarked_out_of_order_late_cdc_quantile_mutations_and_poset_shifts_80_trials() {
    let mut rng = PyRandom::new(20261030);
    let mut trace = Trace::default();
    let schema = composite_group_schema();
    let poset = vec![
        obs("O1_rt_2s", 2, &["composite_sales"]),
        obs("O2_ops_10s", 10, &["composite_sales", "ops"]),
        obs("O3_exec_30s", 30, &["composite_sales", "ops", "exec"]),
        obs("O4_batch_90s", 90, &["composite_sales", "ops", "exec", "archive"]),
    ];
    let spec = WatermarkSpec {
        allowed_lateness_seconds: 50.0,
        initial_watermark_seconds: 0.0,
        base_replica_lag_seconds: 1.0,
        packet_scope: "composite_sales".into(),
        reject_beyond_watermark: true,
    };
    let all4 = strs(&["O1_rt_2s", "O2_ops_10s", "O3_exec_30s", "O4_batch_90s"]);
    for trial in 0..80 {
        let groups: Vec<&str> = if trial % 2 == 0 { vec!["region"] } else { vec!["region", "channel"] };
        let init: Vec<Row> = (1..5)
            .map(|sid| composite_row(sid, 1, 101, power_law(&mut rng, 10.0, 0.8, 2.6, 22.0), &format!("init_{sid}")))
            .collect();
        let mut mk = |sid: i64, args: (f64, f64, f64, f64), tag: &str| {
            composite_row(sid, 1, 101, power_law(&mut rng, args.0, args.1, args.2, args.3), tag)
        };
        let r10 = mk(10, (10.0, 0.8, 2.6, 15.0), "s10");
        let r11 = mk(11, (10.0, 0.8, 2.6, 15.0), "s11");
        let r12 = mk(12, (10.0, 0.6, 2.8, 13.5), "s12_late");
        let r13 = mk(13, (10.0, 0.6, 2.8, 13.5), "s13");
        let r14 = mk(14, (10.0, 0.5, 2.9, 12.5), "s14_late");
        let r10u = mk(10, (18.0, 1.2, 2.4, 28.0), "s10_upd_late");
        let ins = |r: &Row| insert_event(r["sale_id"].as_i64().unwrap(), None, amount_of(r), r.clone());
        let events = vec![
            timed(ins(&r10), 10.0, 11.0),
            timed(ins(&r11), 25.0, 26.0),
            timed(ins(&r12), 19.0, 27.0),
            timed(ins(&r13), 45.0, 46.0),
            timed(ins(&r14), 27.0, 48.0),
            timed(update_event(10, r10.clone(), r10u.clone(), false), 30.0, 72.0),
            timed_delete(&init[0], 35.0, 75.0),
            timed_delete(&init[1], 38.0, 76.0),
            timed_delete(&init[2], 40.0, 77.0),
            timed_delete(&r11, 41.0, 78.0),
            timed_delete(&r12, 42.0, 79.0),
            timed_delete(&init[3], 80.0, 81.0),
        ];
        let l1 = trace.ledger(&["audit_nonce"], &init, "sale_id");
        let l2 = trace.ledger(&["customer_id", "customer_zip", "merchant_id"], &init, "sale_id");
        let hops = vec![
            grouped_hop("hop1_drop_nonce", &COMPOSITE_HEADING, &H1_COMPOSITE, &groups, l1, "v_wm_1"),
            grouped_hop("hop2_drop_entities", &H1_COMPOSITE, &H2_COMPOSITE, &groups, l2, "v_wm_2"),
        ];
        let opts = CochainOptions {
            quantile_tolerance: 25.0,
            group_attributes: strs(&groups),
            dynamic_buckets: true,
            bucket_width: 16.0,
            split_threshold: 4,
            merge_threshold: 2,
            min_bucket_width: 0.5,
            ..CochainOptions::default()
        };
        let r = watermarked(&mut trace, &schema, &init, &events, &spec, &poset, Some(&hops), &opts);
        assert!(r.certified, "trial {trial} failed: {:?}", r.reason);
        assert!(!r.authorized && !r.certified_implies_authorized);
        assert_eq!(r.authority_effect, "None");
        assert_eq!((r.events_submitted, r.events_applied), (12, 12));
        assert_eq!(r.out_of_order_events_applied, 8);
        assert_eq!(r.late_events_rejected_or_quarantined, 0);
        assert!(r.historical_bucket_mutations_on_late_events >= 3);
        assert!(r.total_bucket_splits >= 2 && r.total_bucket_merges >= 1);
        assert!(r.poset_threshold_shifts >= 4);
        assert!(r.lag_anti_monotonicity_verified && r.all_step_posets_monotonic && r.converges_to_event_time_order);
        assert!((r.final_watermark_timestamp - 30.0).abs() < 5e-7);
        assert!((r.max_event_timestamp - 80.0).abs() < 5e-7);
        let st = &r.step_receipts;
        assert_eq!(st[0].admitted_observers, all4);
        assert!(st[2].is_out_of_order);
        assert_eq!(st[2].admitted_observers, all4[1..]);
        assert_eq!(st[2].rejected_observers, all4[..1]);
        assert_eq!(st[3].admitted_observers, all4);
        assert!(st[4].is_out_of_order);
        assert_eq!(st[4].admitted_observers, all4[2..]);
        assert!(st[5].is_out_of_order);
        assert_eq!(st[5].admitted_observers, all4[3..]);
        assert_eq!(st[11].admitted_observers, all4);
        assert!(r.coda_mur_receipt.as_ref().unwrap().commutation_verified);
    }
    trace.check("test_watermarked_out_of_order_late_cdc_quantile_mutations_and_poset_shifts_80_trials", 1440, "2ab4d2a535242727da33b91f3b420c1fe1c17c6b4b65feb81fe614fba52995aa");
}

fn wm_dynamic() -> CochainOptions {
    CochainOptions {
        bucket_width: 16.0,
        split_threshold: 4,
        merge_threshold: 2,
        min_bucket_width: 0.5,
        ..CochainOptions::watermarked()
    }
}

#[test]
fn out_of_order_insert_permutation_dyadic_bucket_path_invariance_60_trials() {
    let mut rng = PyRandom::new(31415926);
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    let poset = vec![
        obs("O1_3s", 3, &["regional_sales"]),
        obs("O2_15s", 15, &["regional_sales", "ops"]),
        obs("O3_60s", 60, &["regional_sales", "ops", "archive"]),
    ];
    let spec = WatermarkSpec {
        allowed_lateness_seconds: 60.0,
        base_replica_lag_seconds: 1.0,
        ..WatermarkSpec::new(60.0)
    };
    for trial in 0..60 {
        let init = vec![sales_row(1, 1, "10001", "US-EAST", 10.5, "n_1")];
        let canonical: Vec<SalesCochainCdcSpec> = (0..14)
            .map(|idx| {
                let sid = 10 + idx;
                let t = 10.0 + 2.0 * idx as f64;
                let amt = power_law(&mut rng, 10.0, 1.0, 2.7, 80.0);
                let row = sales_row(sid, 1, "10001", "US-EAST", amt, &format!("n_{sid}"));
                timed(insert_event(sid, Some("US-EAST"), amt, row), t, t + 1.0)
            })
            .collect();
        let identity: Vec<usize> = (0..14).collect();
        let mut perm = identity.clone();
        loop {
            rng.shuffle(&mut perm);
            if perm != identity {
                break;
            }
        }
        let mut ingest = 12.0;
        let permuted: Vec<SalesCochainCdcSpec> = perm
            .iter()
            .map(|&p| {
                let base = &canonical[p];
                let step = rng.choice(&[1.0, 2.5, 4.0]);
                ingest = f64::max(ingest + step, base.event_timestamp.unwrap() + 1.0);
                let mut e = base.clone();
                e.ingestion_timestamp = Some(ingest);
                e
            })
            .collect();
        let rc = watermarked(&mut trace, &schema, &init, &canonical, &spec, &poset, None, &wm_dynamic());
        let rp = watermarked(&mut trace, &schema, &init, &permuted, &spec, &poset, None, &wm_dynamic());
        assert!(rc.certified);
        assert!(rp.certified, "trial {trial}: permuted stream failed: {:?}", rp.reason);
        assert!(rp.out_of_order_events_applied >= 1 && rp.historical_bucket_mutations_on_late_events >= 1);
        assert!(rp.converges_to_event_time_order && rp.lag_anti_monotonicity_verified);
        let (fc, fp) = (rc.final_cochain_receipt.as_ref().unwrap(), rp.final_cochain_receipt.as_ref().unwrap());
        assert_eq!(fc.active_bucket_counts, fp.active_bucket_counts);
        assert!((fc.cached_medians["US-EAST"].unwrap() - fp.cached_medians["US-EAST"].unwrap()).abs() < 5e-10);
        assert!((fc.true_medians["US-EAST"].unwrap() - fp.true_medians["US-EAST"].unwrap()).abs() < 5e-10);
    }
    trace.check("test_out_of_order_insert_permutation_dyadic_bucket_path_invariance_60_trials", 2160, "59567d7ea2e0f8945c5daa8d3b862f3858baccab560d1364188ddfa6905b3667");
}

#[test]
fn watermarked_late_event_and_causal_anomaly_refusal_matrix() {
    let mut trace = Trace::default();
    let schema = sales_cochain_schema();
    let init = vec![sales_row(1, 1, "10001", "US-EAST", 25.0, "n_1")];
    let poset = vec![obs("O1_2s", 2, &["regional_sales"]), obs("O2_20s", 20, &["regional_sales", "ops"])];
    let strict = WatermarkSpec { allowed_lateness_seconds: 10.0, base_replica_lag_seconds: 1.0, ..WatermarkSpec::new(10.0) };
    let r2 = sales_row(2, 1, "10001", "US-EAST", 35.0, "n_2");
    let r3 = sales_row(3, 1, "10001", "US-EAST", 45.0, "n_3");
    let ins2 = insert_event(2, Some("US-EAST"), 35.0, r2.clone());
    let ins3 = insert_event(3, Some("US-EAST"), 45.0, r3.clone());
    let opts = CochainOptions::watermarked();
    let run = |trace: &mut Trace, events: &[SalesCochainCdcSpec], spec: &WatermarkSpec| {
        watermarked(trace, &schema, &init, events, spec, &poset, None, &opts)
    };

    let beyond = vec![timed(ins2.clone(), 30.0, 31.0), timed(ins3.clone(), 15.0, 32.0)];
    let r = run(&mut trace, &beyond, &strict);
    assert!(!r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("LateEventExceedsWatermark", "Invalidate"));
    assert_eq!(r.late_events_rejected_or_quarantined, 1);
    assert_eq!(
        r.reason.as_deref(),
        Some("Step 2: late event (t_event=15.0) fell below advancing watermark (W=20.0, allowed_lateness=10.0)")
    );

    let quarantine = WatermarkSpec { reject_beyond_watermark: false, ..strict.clone() };
    let r = run(&mut trace, &beyond, &quarantine);
    assert!(r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("WatermarkedQuarantine", "Quarantine"));
    assert_eq!((r.events_submitted, r.events_applied), (2, 1));
    assert_eq!(r.late_events_rejected_or_quarantined, 1);
    assert_eq!(r.step_receipts[1].cochain_step_terminal, "QuarantinedLateEvent");

    let r = run(&mut trace, &[timed(ins2.clone(), 12.0, 8.0)], &strict);
    assert!(!r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("NegativeEventLagViolation", "ConservativeInvalidate"));
    assert_eq!(r.reason.as_deref(), Some("Step 1: ingestion_timestamp (8.0) precedes event_timestamp (12.0)"));

    let r = run(&mut trace, &[timed(ins2.clone(), 15.0, 20.0), timed(ins3.clone(), 16.0, 18.0)], &strict);
    assert!(!r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("OutOfOrderIngestionClock", "Invalidate"));
    assert_eq!(r.reason.as_deref(), Some("Step 2: non-monotonic physical ingestion timestamp (18.0 < previous 20.0)"));

    let r = run(&mut trace, &[timed(delete_event(99, "US-EAST", 35.0), 10.0, 11.0)], &strict);
    assert!(!r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("CausalKeyViolation", "Invalidate"));
    assert_eq!(r.reason.as_deref(), Some("Step 1: out-of-order DELETE arrived before INSERT for sale_id=99"));

    let mut missing = timed(ins2.clone(), 0.0, 11.0);
    missing.event_timestamp = None;
    let r = run(&mut trace, &[missing], &strict);
    assert!(!r.certified);
    assert_eq!(r.terminal_route, "ConservativeInvalidate");

    let r = run(&mut trace, &[], &WatermarkSpec::new(-5.0));
    assert!(!r.certified);
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("Refuse", "Refuse"));
    trace.check("test_watermarked_late_event_and_causal_anomaly_refusal_matrix", 32, "526267a6e6d26ce91d3f7f167e0075636e2c54ba57787e2a8567c880ba24ac17");
}
