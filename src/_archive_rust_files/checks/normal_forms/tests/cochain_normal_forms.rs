//! Replay of the cochain parts of tests/test_normal_forms.py,
//! tests/test_streaming_correctness.py and the streaming BQNF blueprint of
//! tests/test_import_flow.py, plus the SQLite constraint behaviour of the
//! evaluator session (expected values from the Python package).

use normal_forms::cochain::{
    apply_removal, cochain_add, quantile_cochain_add, rebalance_quantile_cochain, BqnfBoundary, BqnfCdcEvent,
    BqnfRepair, BqnfValidator, BucketSettings, CdcOptions, FlatEnrollment, NormalFormsEvaluator, NormalFormsStore,
    PyErrorKind, RegionCache, RegionState, RepairTally, SalesCdcEvent,
};
use serde_json::{json, Map, Value};

fn obj(v: Value) -> Map<String, Value> {
    match v {
        Value::Object(m) => m,
        _ => panic!("not an object"),
    }
}

fn flat(student: i64, name: &str, course: &str) -> FlatEnrollment {
    FlatEnrollment { student_id: student, student_name: name.into(), course_code: course.into() }
}

#[test]
fn relational_and_cochain_evaluators() {
    let mut ev = NormalFormsEvaluator::new();
    let rows = ev.normalize_0nf_to_1nf(&[(1, "Alice", "Math,Physics")]).unwrap();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows, vec![flat(1, "Alice", "Math"), flat(1, "Alice", "Physics")]);
    let w5 = ev
        .evaluate_5nf_project_join_integrity(&[("Alice", "Acme", "Widget"), ("Alice", "Globex", "Gadget"), ("Bob", "Acme", "Gadget")])
        .unwrap();
    assert!(!w5.is_5nf_compliant);
    assert_eq!((w5.fill2_count, w5.shell2_count, w5.spurious_tuples_count), (3, 4, 1));
    assert_eq!(w5.spurious_tuples, vec![("Alice".to_string(), "Acme".to_string(), "Gadget".to_string())]);
    assert!(!w5.instance_obeys_declared_ternary_join);
    assert_eq!(w5.schema_in_5nf, None);
    let ok = ev
        .evaluate_5nf_project_join_integrity(&[("Alice", "Acme", "Widget"), ("Bob", "Globex", "Gadget")])
        .unwrap();
    assert!(ok.is_5nf_compliant && ok.spurious_tuples.is_empty() && ok.shell2_count == 2);
}

#[test]
fn bqnf_paid_status_transition_repairs_revenue() {
    let res = BqnfValidator::evaluate_case(&obj(json!({
        "boundary": {
            "relations": ["Orders"],
            "attributes": ["customer_id", "status", "amount"],
            "predicates": ["status = paid"],
            "groups": ["customer_id"],
            "aggregates": ["SUM(amount)"],
        },
        "event": {
            "op": "UPDATE",
            "relation": "Orders",
            "old": {"order_id": 1, "customer_id": 7, "status": "pending", "amount": 50},
            "new": {"order_id": 1, "customer_id": 7, "status": "paid", "amount": 80},
        },
    })))
    .unwrap();
    assert_eq!(res["terminal_route"], json!("Repair"));
    assert_eq!(res["authorized"], json!(false));
    // Python: full dictionary
    assert_eq!(
        Value::Object(res),
        json!({"normal_form": "BQNF", "decision": "Repair", "terminal_route": "Repair", "obstruction_class": "[0]",
               "repair": {"customer_id": 7, "delta_revenue": 80.0}, "evidence_sufficient": true,
               "certified": true, "authorized": false})
    );
}

#[test]
fn domain_relation_scope_precedes_image_validation() {
    let boundary = BqnfBoundary::from_dict(&obj(json!({
        "relations": ["sales"],
        "attributes": ["amount", "status", "region"],
        "predicates": ["status = paid"],
        "aggregates": ["SUM(amount)", "MAX(amount)"],
        "groups": ["region"],
    })))
    .unwrap();
    let outside = BqnfValidator::evaluate(&boundary, &BqnfCdcEvent::new("INSERT", "unrelated", None, None), None).unwrap();
    assert_eq!(outside.decision, "Preserve");
    assert_eq!(outside.reason.as_deref(), Some("Relation is outside the declared boundary."));
    let truncate = BqnfValidator::evaluate(&boundary, &BqnfCdcEvent::new("TRUNCATE", "sales", None, None), None).unwrap();
    assert_eq!(truncate.decision, "Unsupported");
    assert_eq!(truncate.reason.as_deref(), Some("Unsupported CDC operation: TRUNCATE"));
    assert!(!truncate.certified);
}

#[test]
fn streaming_blueprint_extremum_repair_and_rebalance() {
    let mut store = NormalFormsStore::new();
    for (i, val) in [20.0, 45.0, 80.0, 150.0].into_iter().enumerate() {
        store.insert_sale(i as i64 + 1, Some("EMEA"), Some(val)).unwrap();
        cochain_add(&mut store, "EMEA", val).unwrap();
        quantile_cochain_add(&mut store, "EMEA", val, 10.0, 0.625).unwrap();
    }
    // Python: [('EMEA', 2, 20.0, 30.0, 1), ('EMEA', 4, 40.0, 50.0, 1), ('EMEA', 8, 80.0, 90.0, 1), ('EMEA', 15, 150.0, 160.0, 1)]
    let buckets: Vec<(i64, f64, f64, i64)> =
        store.region_quantile_cochain.iter().map(|b| (b.bucket_id, b.lower_bound, b.upper_bound, b.count)).collect();
    assert_eq!(buckets, vec![(2, 20.0, 30.0, 1), (4, 40.0, 50.0, 1), (8, 80.0, 90.0, 1), (15, 150.0, 160.0, 1)]);

    let boundary = BqnfBoundary {
        relations: vec!["orders".into()],
        attributes: vec!["amount".into(), "status".into()],
        predicates: vec!["status = completed".into()],
        aggregates: vec!["SUM(amount)".into()],
        ..BqnfBoundary::default()
    };
    let event = BqnfCdcEvent::new(
        "UPDATE",
        "orders",
        Some(obj(json!({"amount": 45.0, "status": "completed"}))),
        Some(obj(json!({"amount": 85.0, "status": "completed"}))),
    );
    let eval = BqnfValidator::evaluate(&boundary, &event, None).unwrap();
    assert_eq!(eval.decision, "Repair");
    assert_eq!(eval.repair.as_ref().and_then(|r| r.get_f64("delta_revenue")), Some(40.0));
    assert_eq!(eval.repair, Some(BqnfRepair::Revenue { customer_id: Value::Null, delta_revenue: 40.0 }));

    let mut cache = RegionCache::new();
    cache.insert(
        "EMEA",
        RegionState { total_sales: 295.0, sale_count: 4, min_amount: Some(20.0), max_amount: Some(150.0), median_amount: None },
    );
    let mut tally = RepairTally::default();
    store.region_extremum_cochain.retain(|(r, a), _| !(r == "EMEA" && a.get() == 150.0));
    apply_removal(&mut store, &mut cache, "EMEA", 150.0, true, &mut tally).unwrap();
    // Python: {'EMEA': {'total_sales': 145.0, 'sale_count': 3, 'min_amount': 20.0, 'max_amount': 80.0}}
    let s = cache.get("EMEA").unwrap();
    assert_eq!((s.total_sales, s.sale_count, s.min_amount, s.max_amount), (145.0, 3, Some(20.0), Some(80.0)));
    assert_eq!(tally, RepairTally { extrema_repairs: 1, ..RepairTally::default() });
    // Python log row: ('EMEA', 'DELETE', 150.0, 1, 1, 'Repair', 20.0, 20.0, 150.0, 80.0, 0)
    let log = &store.extrema_repair_log[0];
    assert_eq!(
        (log.is_destructive, log.cochain_available, log.terminal_route.as_str(), log.old_max, log.new_max),
        (true, true, "Repair", Some(150.0), Some(80.0))
    );

    let settings = BucketSettings { bucket_width: 10.0, split_threshold: 4, merge_threshold: 1, min_bucket_width: 0.625 };
    let receipt = rebalance_quantile_cochain(&mut store, "EMEA", &settings).unwrap();
    assert_eq!(receipt.region, "EMEA");
    assert_eq!((receipt.splits_executed, receipt.merges_executed, receipt.active_bucket_count, receipt.total_mass), (0, 0, 4, 4));
    let ids: Vec<i64> = store.region_quantile_cochain.iter().map(|b| b.bucket_id).collect();
    assert_eq!(ids, vec![20480, 40960, 81920, 153600]);
}

#[test]
fn session_constraints_match_sqlite() {
    // Expected messages and residual state from the Python session.
    let mut ev = NormalFormsEvaluator::new();
    let o = CdcOptions::default();
    let r = ev.apply_sales_cdc(&SalesCdcEvent::insert(1, "N", 5.0), &o).unwrap();
    assert_eq!((r.splits_executed, r.merges_executed), (0, 0));
    let dup = ev.apply_sales_cdc(&SalesCdcEvent::insert(1, "N", 6.0), &o).unwrap_err();
    assert_eq!((dup.kind, dup.message.as_str()), (PyErrorKind::IntegrityError, "UNIQUE constraint failed: base_sales.sale_id"));
    let mut no_region = SalesCdcEvent::insert(2, "N", 6.0);
    no_region.new_region = None;
    assert_eq!(ev.apply_sales_cdc(&no_region, &o).unwrap_err().message, "null protected fact");
    assert_eq!(ev.apply_sales_cdc(&SalesCdcEvent::insert(3, "N", f64::NAN), &o).unwrap_err().message, "null protected fact");
    let inf = ev.apply_sales_cdc(&SalesCdcEvent::insert(4, "N", f64::INFINITY), &o).unwrap_err();
    assert_eq!(
        (inf.kind, inf.message.as_str()),
        (PyErrorKind::ValueError, "Quantile values and widths must be finite, with positive width.")
    );
    assert_eq!(ev.apply_sales_cdc(&SalesCdcEvent::delete(99), &o).unwrap_err().message, "null protected fact");
    let mut truncate = SalesCdcEvent::delete(1);
    truncate.op_type = "TRUNCATE".into();
    assert_eq!(
        ev.apply_sales_cdc(&truncate, &o).unwrap_err().message,
        "CHECK constraint failed: op_type IN ('INSERT', 'UPDATE', 'DELETE')"
    );
    let mut null_update = SalesCdcEvent::update(1, "N", 3.0);
    null_update.new_region = None;
    assert_eq!(ev.apply_sales_cdc(&null_update, &o).unwrap_err().message, "null protected fact");
    ev.apply_sales_cdc(&SalesCdcEvent::update(1, "S", 3.0), &o).unwrap();

    let s = ev.store();
    // Python base_sales: (1, 'S', 3.0), (4, 'N', inf)
    let base: Vec<(i64, &str, f64)> = s.base_sales.iter().map(|(k, r)| (*k, r.region.as_str(), r.amount)).collect();
    assert_eq!(base, vec![(1, "S", 3.0), (4, "N", f64::INFINITY)]);
    // Python sales_cdc_log: (1, 'INSERT', 1, None, 'N', None, 5.0, 0), (2, 'UPDATE', 1, 'N', 'S', 5.0, 3.0, 0)
    let log: Vec<(i64, &str, Option<&str>, Option<f64>)> =
        s.sales_cdc_log.iter().map(|r| (r.cdc_id, r.op_type.as_str(), r.old_region.as_deref(), r.old_amount)).collect();
    assert_eq!(log, vec![(1, "INSERT", None, None), (2, "UPDATE", Some("N"), Some(5.0))]);
    // Python region_quantile_cochain: ('S', 0, 0.0, 10.0, 1)
    let q: Vec<(&str, i64, f64, f64, i64)> = s
        .region_quantile_cochain
        .iter()
        .map(|b| (b.region.as_str(), b.bucket_id, b.lower_bound, b.upper_bound, b.count))
        .collect();
    assert_eq!(q, vec![("S", 0, 0.0, 10.0, 1)]);
    // Python region_extremum_cochain: ('N', inf, 1), ('S', 3.0, 1)
    let e: Vec<(&str, f64, i64)> = s.region_extremum_cochain.iter().map(|((r, a), f)| (r.as_str(), a.get(), *f)).collect();
    assert_eq!(e, vec![("N", f64::INFINITY, 1), ("S", 3.0, 1)]);

    let dup_course = ev.normalize_0nf_to_1nf(&[(2, "B", "x,x")]).unwrap_err();
    assert_eq!(
        dup_course.message,
        "UNIQUE constraint failed: student_enrollments_1nf.student_id, student_enrollments_1nf.course_code"
    );
    let dup_student = ev.normalize_0nf_to_1nf(&[(2, "B", "x"), (2, "C", "y")]).unwrap_err();
    assert_eq!(dup_student.message, "UNIQUE constraint failed: student_records_0nf.student_id");
    // Python: rows come back in student_id order, empty courses dropped.
    let rows = ev.normalize_0nf_to_1nf(&[(3, "B", " x ,, y"), (1, "C", "z")]).unwrap();
    assert_eq!(rows, vec![flat(1, "C", "z"), flat(3, "B", "x"), flat(3, "B", "y")]);
    assert_eq!(ev.store().student_enrollments_1nf[&(3, "x".to_string())].course_title, "Title of x");
    let dup_fill = ev.evaluate_5nf_project_join_integrity(&[("a", "b", "c"), ("a", "b", "c")]).unwrap_err();
    assert_eq!(
        dup_fill.message,
        "UNIQUE constraint failed: consulting_fill2.consultant_id, consulting_fill2.company_id, consulting_fill2.product_id"
    );

    let bad_width = BucketSettings { bucket_width: -1.0, ..BucketSettings::default() };
    assert_eq!(
        ev.rebalance_quantile_cochain("N", &bad_width).unwrap_err().message,
        "Invalid bucket_width (-1.0) or min_bucket_width (0.625)"
    );
    let bad_thresholds = BucketSettings { split_threshold: 3, merge_threshold: 3, ..BucketSettings::default() };
    assert_eq!(
        ev.rebalance_quantile_cochain("N", &bad_thresholds).unwrap_err().message,
        "Invalid thresholds: merge_threshold (3) must be in [0, split_threshold (3) - 1]"
    );
    let inf_width = BucketSettings { bucket_width: f64::INFINITY, ..BucketSettings::default() };
    assert_eq!(
        ev.rebalance_quantile_cochain("N", &inf_width).unwrap_err().message,
        "Invalid bucket_width (inf) or min_bucket_width (0.625)"
    );
}

#[test]
fn transaction_rolls_back_on_error_and_keeps_on_success() {
    let mut ev = NormalFormsEvaluator::new();
    let o = CdcOptions::default();
    let kept = ev.transaction(|s| normal_forms::cochain::apply_sales_cdc(s, &SalesCdcEvent::insert(1, "N", 1.0), &o));
    assert!(kept.is_ok());
    let failed = ev.transaction(|s| {
        normal_forms::cochain::apply_sales_cdc(s, &SalesCdcEvent::insert(2, "N", 2.0), &o)?;
        normal_forms::cochain::apply_sales_cdc(s, &SalesCdcEvent::insert(1, "N", 3.0), &o)
    });
    assert_eq!(failed.unwrap_err().kind, PyErrorKind::IntegrityError);
    assert_eq!(ev.store().base_sales.keys().copied().collect::<Vec<_>>(), vec![1]);
    assert_eq!(ev.store().sales_cdc_log.len(), 1);
    let store = ev.close();
    assert_eq!(store.region_extremum_cochain.len(), 1);
}
