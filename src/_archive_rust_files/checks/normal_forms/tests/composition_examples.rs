//! Replays the four demo modules (paid_revenue_example.py,
//! unverified_certificate_example.py, observer_freshness_example.py,
//! reconciliation_example.py) on their `omega_engine_normal_forms/data/*.json` cases, and
//! the helpers of multi_hop_composition.py that tests/test_multi_hop_composition.py
//! reaches only through the pipelines: the sealed loss ledger, composite keys,
//! instance FD checks, project-and-rejoin, boundary totals, CDC application,
//! the Stage 2/3/4 receipts on their own, and the quantile snapshot.
//!
//! Expected values come from running the Python sources with `python3 -I`. A
//! group of outputs is compared as the SHA-256 of its lines (each followed by a
//! newline), the same text the Python reference printed; short outputs are
//! compared literally. `COMPOSITION_TRACE_DIR` makes the test write its lines.

mod composition_support;

use composition_support::{fd, strs, PyRandom};
use normal_forms::cochain::bqnf_validator::{BqnfBoundary, BqnfCdcEvent};
use normal_forms::cochain::evaluator::NormalFormsEvaluator;
use normal_forms::cochain::pyval::{float_repr, str_repr, PyErrorKind, PyKey};
use normal_forms::cochain::sales_cochain::{BucketSettings, CdcOptions, SalesCdcEvent};
use normal_forms::composition::examples::{
    classify_defect_cocycle, evaluate_freshness, evaluate_reconciliation, verify_observer_lattice_monotonicity,
    ObserverSpec,
};
use normal_forms::composition::*;
use normal_forms::domain::pyfmt::json_dumps_sorted;
use normal_forms::domain::relational::{attr_set, AttrSet, RelationalSchema};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

fn dump(v: &Value) -> String {
    json_dumps_sorted(v)
}

fn obj(v: Value) -> Row {
    match v {
        Value::Object(m) => m,
        other => panic!("expected an object, got {other}"),
    }
}

fn pybool(b: bool) -> &'static str {
    if b {
        "True"
    } else {
        "False"
    }
}

/// SHA-256 of the lines, each followed by a newline (what `grep | sha256sum` hashed).
fn check_lines(label: &str, lines: &[String], want_count: usize, want_sha256: &str) {
    let text: String = lines.iter().map(|l| format!("{l}\n")).collect();
    if let Ok(dir) = std::env::var("COMPOSITION_TRACE_DIR") {
        std::fs::write(format!("{dir}/examples_{label}.txt"), &text).unwrap();
    }
    let digest: String = Sha256::digest(text.as_bytes()).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(lines.len(), want_count, "{label}: line count differs from the Python reference");
    assert_eq!(digest, want_sha256, "{label}: digest differs from the Python reference");
}

fn key_repr(k: &PyKey) -> String {
    match k {
        PyKey::None => "None".to_string(),
        PyKey::Int(i) => i.to_string(),
        PyKey::Float(bits) => float_repr(f64::from_bits(*bits)),
        PyKey::Str(s) => str_repr(s),
    }
}

/// Python `sorted((repr(k), v) for k, v in totals.items())` as `[[repr, v], ...]` JSON.
fn totals_json(t: &GroupTotals) -> Value {
    let mut pairs: Vec<(String, f64)> = t.iter().map(|(k, v)| (key_repr(k), *v)).collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)));
    Value::Array(pairs.into_iter().map(|(k, v)| json!([k, v])).collect())
}

/// The same list printed with Python `repr`: `[("'x'", 4.0)]`.
fn totals_repr(t: &GroupTotals) -> String {
    let mut pairs: Vec<(String, f64)> = t.iter().map(|(k, v)| (key_repr(k), *v)).collect();
    pairs.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.total_cmp(&b.1)));
    let items: Vec<String> = pairs.iter().map(|(k, v)| format!("({}, {})", str_repr(k), float_repr(*v))).collect();
    format!("[{}]", items.join(", "))
}

fn sorted_rows(rows: &[Row]) -> Value {
    let mut v: Vec<Value> = rows.iter().cloned().map(Value::Object).collect();
    v.sort_by_key(dump);
    Value::Array(v)
}

fn rows_value(rows: &[Row]) -> Value {
    Value::Array(rows.iter().cloned().map(Value::Object).collect())
}

fn s3_json(r: &CodaMurTransportStageReceipt) -> Value {
    json!({
        "local_route": r.local_route, "canonical_terminal": r.canonical_terminal,
        "obstruction_class": r.obstruction_class, "commutation_verified": r.commutation_verified,
        "composed_erased_attributes": r.composed_erased_attributes, "loss_ledger_triggers": r.loss_ledger_triggers,
        "hop_routes": r.hop_routes, "certified": r.certified, "authorized": r.authorized,
        "authority_effect": r.authority_effect, "reason": r.reason,
    })
}

fn s4_json(r: &ObserverPosetStageReceipt) -> Value {
    json!({
        "terminal_route": r.terminal_route, "canonical_terminal": r.canonical_terminal,
        "poset_chain_valid": r.poset_chain_valid, "monotonicity_preserved": r.monotonicity_preserved,
        "observer_decisions": r.observer_decisions, "admitted_observers": r.admitted_observers,
        "rejected_observers": r.rejected_observers, "certified": r.certified, "authorized": r.authorized,
        "certified_implies_authorized": r.certified_implies_authorized,
        "authority_effect": r.authority_effect, "reason": r.reason,
    })
}

fn s2_json(r: &BqnfStreamStageReceipt) -> Value {
    json!({
        "terminal_route": r.terminal_route, "canonical_terminal": r.canonical_terminal,
        "event_decisions": r.event_decisions, "obstruction_classes": r.obstruction_classes,
        "incremental_totals_by_group": totals_json(&r.incremental_totals_by_group),
        "batch_rejoined_totals_by_group": totals_json(&r.batch_rejoined_totals_by_group),
        "commutes_with_relational_join": r.commutes_with_relational_join, "certified": r.certified,
        "authorized": r.authorized, "authority_effect": r.authority_effect, "reason": r.reason,
    })
}

// ---------------------------------------------------------------------------
// omega_engine_normal_forms/data/*.json, replayed through the example modules
// ---------------------------------------------------------------------------

const CDC_EVENTS: &str = r#"[{"description":"Case 1: pending -> paid (Row added to the paid aggregate)","view":"paid_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["SUM(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":42,"customer_id":7,"amount":100,"status":"pending"},"new":{"order_id":42,"customer_id":7,"amount":120,"status":"paid"}}},{"description":"Case 2: paid -> paid with amount change (Row value updated within the aggregate)","view":"paid_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["SUM(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":43,"customer_id":7,"amount":100,"status":"paid"},"new":{"order_id":43,"customer_id":7,"amount":120,"status":"paid"}}},{"description":"Case 3: paid -> pending (Row removed from the paid aggregate)","view":"paid_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["SUM(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":43,"customer_id":7,"amount":100,"status":"paid"},"new":{"order_id":43,"customer_id":7,"amount":100,"status":"pending"}}},{"description":"Case 4: updated_at only change (No change to columns in the boundary)","view":"paid_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["SUM(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":43,"customer_id":7,"amount":100,"status":"paid","updated_at":"2026-05-19T09:00:00Z"},"new":{"order_id":43,"customer_id":7,"amount":100,"status":"paid","updated_at":"2026-05-19T09:05:00Z"}}},{"description":"Case 5: Missing CDC status/amount evidence","view":"paid_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["SUM(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":43,"customer_id":7},"new":{"order_id":43,"customer_id":7}}},{"description":"Case 6: Unsupported aggregate (MAX without extremum witness)","view":"max_revenue_by_customer","boundary":{"relations":["Orders"],"attributes":["customer_id","amount","status"],"predicates":["status = paid"],"groups":["customer_id"],"aggregates":["MAX(amount)"]},"event":{"op":"UPDATE","relation":"Orders","old":{"order_id":43,"customer_id":7,"amount":100,"status":"paid"},"new":{"order_id":43,"customer_id":7,"amount":80,"status":"paid"}}}]"#;

const TRANSPORT_CERTIFICATES: &str = r#"[{"description":"Case 1: Pending certificate (no verifier has processed it)","certificate_id":"cert_001","source_regime":"sql_query","target_regime":"cache_shape","morphism_kind":"project","loss_ledger_ref":"ledger_001","descent_witness_ref":"chi_001","verifier_outcome":"pending"},{"description":"Case 2: Missing verifier altogether","certificate_id":"cert_002","source_regime":"sql_query","target_regime":"cache_shape","morphism_kind":"project","loss_ledger_ref":"ledger_002","descent_witness_ref":"chi_002","verifier_outcome":null},{"description":"Case 3: Verifier exists and has validated the certificate","certificate_id":"cert_003","source_regime":"sql_query","target_regime":"cache_shape","morphism_kind":"project","loss_ledger_ref":"ledger_003","descent_witness_ref":"chi_003","verifier_outcome":"verified","independent_verifier":{"verifier_id":"morphism_verifier_v1","executed":true,"outcome":"verified"},"policy_decision":{"policy_id":"transport_policy_v1","accepted":true,"authorized_scope":"cache_shape"}}]"#;

const OBSERVERS: &str = r#"[{"description":"Scenario A: Normal read within replica lag SLA bounds for dashboard but stale for trading engine","packet":{"value":42,"read_at":"2026-05-19T12:00:00Z","replica_lag_seconds":7,"packet_scope":"public"},"observers":[{"observer_id":"dashboard","max_lag_seconds":10,"authorized_scopes":["public"]},{"observer_id":"trading_engine","max_lag_seconds":2,"authorized_scopes":["public"]}]},{"description":"Scenario B: Incomplete lag metadata in read packet","packet":{"value":99,"read_at":"2026-05-19T12:00:00Z","replica_lag_seconds":null,"packet_scope":"public"},"observers":[{"observer_id":"dashboard","max_lag_seconds":10,"authorized_scopes":["public"]}]},{"description":"Scenario C: Read outside authorized scope","packet":{"value":150,"read_at":"2026-05-19T12:00:00Z","replica_lag_seconds":1,"packet_scope":"restricted"},"observers":[{"observer_id":"external_analyst","max_lag_seconds":30,"authorized_scopes":["public_only"]}]}]"#;

const CROSS_DOMAIN_RECONCILIATION: &str = r#"[{"case_id":"case_01_exact_reconciliation","description":"Case 1: Exact reconciliation with zero obstruction, sealed loss ledger, and active target verifier","source_domain":"relational_ledger","target_domain":"balance_sheet_summary","morphism":{"morphism_id":"morph_ledger_to_summary_01","kind":"quotient_projection","source_records":[{"account_id":"ACC-1001","amount_cents":50000,"currency":"USD","tx_id":"TX-01","audit_nonce":"n1"},{"account_id":"ACC-1001","amount_cents":-20000,"currency":"USD","tx_id":"TX-02","audit_nonce":"n2"},{"account_id":"ACC-1002","amount_cents":75000,"currency":"USD","tx_id":"TX-03","audit_nonce":"n3"}],"target_state":[{"account_id":"ACC-1001","balance_cents":30000,"currency":"USD"},{"account_id":"ACC-1002","balance_cents":75000,"currency":"USD"}]},"loss_ledger":{"ledger_id":"loss_001","erased_attributes":["tx_id","audit_nonce"],"kernel_dimension":1,"loss_policy":"explicit_projection"},"target_verifier":{"verifier_id":"verifier_balance_v1","outcome":"verified"}},{"case_id":"case_02_coboundary_repairable_defect","description":"Case 2: Exact coboundary defect with compensating transaction witness","source_domain":"relational_ledger","target_domain":"balance_sheet_summary","morphism":{"morphism_id":"morph_ledger_to_summary_02","kind":"quotient_projection","source_records":[{"account_id":"ACC-2001","amount_cents":100000,"currency":"USD","tx_id":"TX-10","audit_nonce":"n10"}],"target_state":[{"account_id":"ACC-2001","balance_cents":125000,"currency":"USD"}],"pending_compensations":[{"account_id":"ACC-2001","amount_cents":25000,"currency":"USD","witness_ref":"W-PENDING-01"}]},"loss_ledger":{"ledger_id":"loss_002","erased_attributes":["tx_id","audit_nonce"],"kernel_dimension":0,"loss_policy":"explicit_projection"},"target_verifier":{"verifier_id":"verifier_balance_v1","outcome":"verified"}},{"case_id":"case_03_homological_obstruction_refusal","description":"Case 3: Non-trivial cycle obstruction (unreconciled phantom divergence without compensating witness)","source_domain":"relational_ledger","target_domain":"balance_sheet_summary","morphism":{"morphism_id":"morph_ledger_to_summary_03","kind":"quotient_projection","source_records":[{"account_id":"ACC-3001","amount_cents":40000,"currency":"USD","tx_id":"TX-20","audit_nonce":"n20"}],"target_state":[{"account_id":"ACC-3001","balance_cents":999999,"currency":"USD"}],"pending_compensations":[]},"loss_ledger":{"ledger_id":"loss_003","erased_attributes":["tx_id","audit_nonce"],"kernel_dimension":0,"loss_policy":"explicit_projection"},"target_verifier":{"verifier_id":"verifier_balance_v1","outcome":"verified"}},{"case_id":"case_04_missing_loss_ledger","description":"Case 4: Lossy transport morphism with missing loss ledger (fails closed)","source_domain":"relational_ledger","target_domain":"balance_sheet_summary","morphism":{"morphism_id":"morph_ledger_to_summary_04","kind":"quotient_projection","source_records":[{"account_id":"ACC-4001","amount_cents":10000,"currency":"USD","tx_id":"TX-30","audit_nonce":"n30"}],"target_state":[{"account_id":"ACC-4001","balance_cents":10000,"currency":"USD"}]},"loss_ledger":null,"target_verifier":{"verifier_id":"verifier_balance_v1","outcome":"verified"}},{"case_id":"case_05_target_verifier_authority_laundering","description":"Case 5: Reconciled morphism with unconfirmed (pending) target verifier fails closed to AuthorityLaundering","source_domain":"relational_ledger","target_domain":"balance_sheet_summary","morphism":{"morphism_id":"morph_ledger_to_summary_05","kind":"quotient_projection","source_records":[{"account_id":"ACC-5001","amount_cents":20000,"currency":"USD","tx_id":"TX-40","audit_nonce":"n40"}],"target_state":[{"account_id":"ACC-5001","balance_cents":20000,"currency":"USD"}]},"loss_ledger":{"ledger_id":"loss_005","erased_attributes":["tx_id","audit_nonce"],"kernel_dimension":0,"loss_policy":"explicit_projection"},"target_verifier":{"verifier_id":"verifier_balance_v1","outcome":"pending"}}]"#;

fn fixture(text: &str) -> Vec<Value> {
    match serde_json::from_str(text).unwrap() {
        Value::Array(items) => items,
        _ => panic!("fixture is not a list"),
    }
}

#[test]
fn paid_revenue_example_replays_cdc_events_fixture() {
    let lines: Vec<String> = fixture(CDC_EVENTS)
        .into_iter()
        .map(|c| dump(&Value::Object(evaluate_bqnf(&obj(c)).unwrap())))
        .collect();
    assert_eq!(
        lines[0],
        r#"{"authorized":false,"certified":true,"decision":"Repair","evidence_sufficient":true,"normal_form":"BQNF","obstruction_class":"[0]","repair":{"customer_id":7,"delta_revenue":120.0},"terminal_route":"Repair"}"#
    );
    assert!(lines[4].contains(r#""reason":"Missing required columns in event. Old missing: ['amount', 'status'], New missing: ['amount', 'status']""#));
    check_lines("cdc_events", &lines, 6, "5eed398520afe1e69deaa43c92dc9170cb8a33e59b09ce7888c9bb4a7d8926b1");
}

#[test]
fn unverified_certificate_example_replays_transport_certificates_fixture() {
    let routes = ["AuthorityLaundering", "MissingVerifier", "Accept"];
    let lines: Vec<String> = fixture(TRANSPORT_CERTIFICATES)
        .into_iter()
        .zip(routes)
        .map(|(c, route)| {
            let r = evaluate_certificate(&obj(c), None, None);
            assert_eq!(r["terminal_route"], route);
            dump(&r)
        })
        .collect();
    check_lines("transport_certificates", &lines, 3, "eb31669ebc021aa5ae0dd998ca9dcd7d1d69b84cb7b6dc6e65844461b8d15459");
}

#[test]
fn observer_freshness_example_replays_observers_fixture() {
    let lines: Vec<String> =
        fixture(OBSERVERS).iter().map(|s| dump(&Value::Array(evaluate_freshness(s).unwrap()))).collect();
    assert_eq!(
        lines[2],
        r#"[{"authorized":false,"observer_id":"external_analyst","reason":"Observer is not authorized for packet scope: 'restricted'.","terminal_route":"Refuse"}]"#
    );
    check_lines("observers", &lines, 3, "c406989371a7c99f0fd883b07e0f24c5923995869966b861b9df0402fff318e9");
}

#[test]
fn reconciliation_example_replays_cross_domain_fixture() {
    let lines: Vec<String> =
        fixture(CROSS_DOMAIN_RECONCILIATION).iter().map(|c| dump(&evaluate_reconciliation(c).unwrap())).collect();
    assert!(lines[2].contains(r#""discrepancies":{"ACC-3001:USD":959999}"#));
    assert!(lines[3].contains(r#""terminal_route":"LossLedgerMissing""#));
    check_lines("cross_domain_reconciliation", &lines, 5, "9707723cafe30e297d1db5c0323236150d5d18c578d16800d6de5cf2f50dce8b");
}

#[test]
fn certificate_verifier_policy_matrix_matches_python() {
    let vt = |_: &Map<String, Value>| -> Result<bool, String> { Ok(true) };
    let vf = |_: &Map<String, Value>| -> Result<bool, String> { Ok(false) };
    let vx = |_: &Map<String, Value>| -> Result<bool, String> { Err("boom".to_string()) };
    let unexec = json!({"executed": false, "outcome": "verified"});
    let exec_rej = json!({"executed": true, "outcome": "rejected"});
    let exec_none = json!({"executed": true});
    let str_claim = json!("trust me");
    let num = json!(7);
    let ok = json!({"executed": true, "outcome": "verified"});
    let pend = json!({"executed": true, "outcome": "pending"});
    let verifiers: Vec<(&str, Option<Authority>)> = vec![
        ("none", None),
        ("true", Some(Authority::Callable(&vt))),
        ("false", Some(Authority::Callable(&vf))),
        ("raise", Some(Authority::Callable(&vx))),
        ("unexec", Some(Authority::Record(&unexec))),
        ("exec_rej", Some(Authority::Record(&exec_rej))),
        ("exec_none", Some(Authority::Record(&exec_none))),
        ("str", Some(Authority::Record(&str_claim))),
        ("num", Some(Authority::Record(&num))),
        ("ok", Some(Authority::Record(&ok))),
        ("pend", Some(Authority::Record(&pend))),
    ];
    let acc = json!({"accepted": true});
    let rej = json!({"accepted": false});
    let scope_bad = json!({"accepted": 1, "authorized_scope": "other"});
    let scope_ok = json!({"accepted": true, "authorized_scope": "cache_shape"});
    let yes = json!("yes");
    let policies: Vec<(&str, Option<Authority>)> = vec![
        ("none", None),
        ("acc", Some(Authority::Record(&acc))),
        ("rej", Some(Authority::Record(&rej))),
        ("scope_bad", Some(Authority::Record(&scope_bad))),
        ("scope_ok", Some(Authority::Record(&scope_ok))),
        ("ptrue", Some(Authority::Callable(&vt))),
        ("praise", Some(Authority::Callable(&vx))),
        ("str", Some(Authority::Record(&yes))),
    ];
    let mut lines = Vec::new();
    for (vk, v) in &verifiers {
        for (pk, p) in &policies {
            for raw in [json!("verified"), Value::Null, json!("pending")] {
                let cert = obj(json!({"certificate_id": "c9", "target_regime": "cache_shape", "verifier_outcome": raw}));
                let r = evaluate_certificate(&cert, *v, *p);
                // Authority only comes from an executed verifier and an accepting, in-scope policy.
                if r["authorized"] == true {
                    assert!(matches!(*vk, "true" | "ok") && matches!(*pk, "acc" | "scope_ok" | "ptrue"), "{vk} {pk}");
                    assert_ne!(raw, "pending");
                }
                lines.push(format!("C {vk} {pk} {} {}", dump(&raw), dump(&r)));
            }
        }
    }
    check_lines("certificates", &lines, 264, "ef4c659538309ef3d6c7041ebd8a242d91d81eecebfea25cb7f2ae6cbbf5d617");
}

// ---------------------------------------------------------------------------
// Sealed loss ledger
// ---------------------------------------------------------------------------

fn ledger_rows() -> Vec<Row> {
    vec![
        obj(json!({"sale_id": 1, "region": "EU", "amount": 12.5, "nonce": "a", "pii": null})),
        obj(json!({"region": "US", "amount": 3, "nonce": "bé"})),
        obj(json!({"sale_id": "k3", "region": "EU", "amount": 1e-7, "pii": [1, 2]})),
    ]
}

#[test]
fn build_sealed_loss_ledger_matches_python_digests() {
    let rows = ledger_rows();
    let l1 = build_sealed_loss_ledger(&["pii", "nonce", "nonce"], &rows, "sale_id", CODA_MUR_TRIGGER_ID);
    let l2 = build_sealed_loss_ledger::<&str>(&[], &[], "sale_id", "custom.trigger");
    let l3 = build_sealed_loss_ledger(&["amount"], &rows, "region", CODA_MUR_TRIGGER_ID);
    assert_eq!(l1["erased_attributes"], json!(["nonce", "pii"]));
    assert_eq!(l1["entries"][1]["row_key"], "1", "a row without the key attribute is keyed by its position");
    assert_eq!(
        dump(&l2),
        r#"{"authority_effect":"None","entries":[],"erased_attributes":[],"merkle_digest":"d6ec52a0909839b72a23178c3f525aadbdec3531051828dc1ab5da057f8fdde5","record_count":0,"sealed":true,"trigger_id":"custom.trigger"}"#
    );
    check_lines("L1", &[format!("L1 {}", dump(&l1))], 1, "9d52312abfe3285157045858041897e14bcba9cd4f0189da78f1924d1ed9f148");
    check_lines("L2", &[format!("L2 {}", dump(&l2))], 1, "194bb02f1e3739c2bb60952a2d1bae9680a82ecee88b45a9954632eb92ddcafc");
    check_lines("L3", &[format!("L3 {}", dump(&l3))], 1, "d2d53b13c9129426159d53fc066670e452cf2859548bfc71a9d30ffb94b2f1a6");
    let recomputed =
        loss_ledger_digest(&l1["entries"], &l1["erased_attributes"], &l1["record_count"], &l1["trigger_id"]).unwrap();
    assert_eq!(recomputed, l1["merkle_digest"].as_str().unwrap());
}

#[test]
fn verify_loss_ledger_integrity_matrix_matches_python() {
    let base = build_sealed_loss_ledger(&["nonce"], &ledger_rows(), "sale_id", CODA_MUR_TRIGGER_ID);
    let digest = base["merkle_digest"].clone();
    let with = |changes: &[(&str, Option<Value>)]| {
        let mut x = base.clone();
        for (k, v) in changes {
            let m = x.as_object_mut().unwrap();
            match v {
                Some(v) => m.insert(k.to_string(), v.clone()),
                None => m.remove(*k),
            };
        }
        x
    };
    let mut tampered = base.clone();
    tampered["entries"][0]["erased_fields"]["__truncated_token_count__"] = json!(9999);
    let cases = vec![
        base.clone(),
        json!("not a dict"),
        json!({}),
        json!({"erased_attributes": []}),
        json!({"erased_attributes": ["a"]}),
        json!({"erased_attributes": ["a"], "sealed": true}),
        json!({"erased_attributes": ["a"], "is_sealed": true, "entries": []}),
        with(&[("record_count", None)]),
        with(&[("record_count", Some(json!(99)))]),
        with(&[("record_count", Some(json!(3.0)))]),
        with(&[("merkle_digest", None)]),
        with(&[("merkle_digest", Some(json!("")))]),
        with(&[("merkle_digest", None), ("head_digest", Some(digest.clone()))]),
        with(&[("merkle_digest", Some(json!(""))), ("head_digest", Some(json!("bad")))]),
        with(&[("trigger_id", Some(json!("other")))]),
        with(&[("erased_attributes", Some(json!("nonce")))]),
        with(&[("sealed", Some(json!(1))), ("entries", Some(Value::Null))]),
        with(&[("merkle_digest", Some(json!(5)))]),
        json!({"erased_attributes": "xy", "entries": {"k": 1}, "record_count": 1, "merkle_digest": "d"}),
        tampered,
    ];
    let mut lines = Vec::new();
    for (i, c) in cases.iter().enumerate() {
        let (ok, reason) = verify_loss_ledger_integrity(c).unwrap();
        lines.push(format!("V {i} {} {}", dump(c), dump(&json!([ok, reason]))));
    }
    assert!(lines[0].ends_with(" [true,null]"));
    assert!(lines[8].ends_with(r#" [false,"Record count mismatch: declared 99, actual 3"]"#));
    assert!(lines[18].ends_with(
        r#" [false,"Digest mismatch: declared d, computed 731ed8de08668fe5e8c311ed45ad4ac6df1fe0a49005f22fb84f9249728a39f1"]"#
    ));
    check_lines("V", &lines, 20, "812f2434fef5113e3b8689fdb687c87cc5575a17d85c5ce6e43031b20dc0fe53");
}

#[test]
fn reconciliation_with_sealed_and_tampered_ledgers_matches_python() {
    let src = vec![obj(json!({"account_id": "A", "amount_cents": 5, "tx_id": "t1"}))];
    let ok_l = build_sealed_loss_ledger(&["tx_id"], &src, "tx_id", CODA_MUR_TRIGGER_ID);
    let mut bad_l = ok_l.clone();
    bad_l["record_count"] = json!(7);
    let mut cases = Vec::new();
    for lg in [ok_l, bad_l] {
        cases.push(json!({
            "case_id": "c",
            "morphism": {"kind": "quotient_projection", "source_records": src,
                         "target_state": [{"account_id": "A", "balance_cents": 5}]},
            "loss_ledger": lg,
            "target_verifier": {"outcome": "verified"},
        }));
    }
    for tv in [json!("verified"), Value::Null, json!({"outcome": "nope"})] {
        cases.push(json!({"case_id": 3, "target_verifier": tv}));
    }
    let results: Vec<Value> = cases.iter().map(|c| evaluate_reconciliation(c).unwrap()).collect();
    assert_eq!(results[0]["terminal_route"], "Preserve");
    assert_eq!(
        results[1]["reason"],
        "Loss ledger failed cryptographic seal verification: Record count mismatch: declared 7, actual 1"
    );
    assert_eq!(results[2]["obstruction_class"], "[NonZero - UnauthenticatedVerifierString]");
    let lines: Vec<String> = cases.iter().zip(&results).map(|(c, r)| format!("R {} {}", dump(c), dump(r))).collect();
    check_lines("R", &lines, 5, "9cb483549dad4795ead526fcf3f67be9991afd81e3af7edd2506743b9dbebbd4");

    let defect = BTreeMap::from([("A:USD".to_string(), 5i64)]);
    let comp = json!({"account_id": "A", "amount_cents": 5, "currency": "USD"});
    let classify = |d: &BTreeMap<String, i64>, c: &[Value]| classify_defect_cocycle(d, c).unwrap();
    assert_eq!(classify(&defect, &[]), ("Refuse".to_string(), "[NonZero - UnreconciledDiscrepancy]".to_string()));
    assert_eq!(classify(&defect, &[comp]), ("Repair".to_string(), "[0]".to_string()));
    assert_eq!(classify(&BTreeMap::new(), &[]), ("Preserve".to_string(), "[0]".to_string()));
}

/// The Blueprint 4 shape of tests/test_import_flow.py: seal a ledger of erased
/// context, then show that a smuggled field in any entry breaks the seal.
/// (The Python test builds its ledger with `normal_forms.ai`, which is not part
/// of this module; the sealed ledger here comes from `build_sealed_loss_ledger`.)
#[test]
fn property_sealed_ledgers_verify_and_every_tamper_is_detected() {
    let mut rng = PyRandom::new(20260517);
    let attrs = ["a", "b", "c", "d"];
    for trial in 0..120 {
        let n = rng.randint(0, 6) as usize;
        let rows: Vec<Row> = (0..n)
            .map(|i| {
                let mut r = Map::new();
                if rng.random() < 0.8 {
                    r.insert("k".into(), json!(format!("r{trial}_{i}")));
                }
                for a in attrs {
                    if rng.random() < 0.6 {
                        r.insert(a.into(), json!(rng.randint(-50, 50)));
                    }
                }
                r
            })
            .collect();
        let erased: Vec<&str> = attrs.iter().copied().filter(|_| rng.random() < 0.5).collect();
        let ledger = build_sealed_loss_ledger(&erased, &rows, "k", CODA_MUR_TRIGGER_ID);
        assert_eq!(ledger["record_count"], json!(n));
        let (ok, reason) = verify_loss_ledger_integrity(&ledger).unwrap();
        if erased.is_empty() {
            assert_eq!(reason.as_deref(), Some("Loss ledger has no declared erased attributes"));
            continue;
        }
        assert!(ok, "trial {trial}: {reason:?}");
        // Every entry holds exactly the erased values its row carries.
        for (entry, r) in ledger["entries"].as_array().unwrap().iter().zip(&rows) {
            let fields = entry["erased_fields"].as_object().unwrap();
            let want: BTreeSet<&str> = erased.iter().copied().filter(|a| r.contains_key(*a)).collect();
            assert_eq!(fields.keys().map(String::as_str).collect::<BTreeSet<_>>(), want);
        }
        if n == 0 {
            continue;
        }
        let at = rng.randint(0, n as i64 - 1) as usize;
        let mut t1 = ledger.clone();
        t1["entries"][at]["erased_fields"]["__truncated_token_count__"] = json!(rng.randint(1, 9999));
        let mut t2 = ledger.clone();
        t2["entries"][at]["row_key"] = json!(format!("forged{trial}"));
        let mut t3 = ledger.clone();
        t3["entries"].as_array_mut().unwrap().remove(at);
        let mut t4 = ledger.clone();
        t4["trigger_id"] = json!("other.trigger");
        for (label, t) in [("field", t1), ("row_key", t2), ("drop", t3), ("trigger", t4)] {
            let (ok, reason) = verify_loss_ledger_integrity(&t).unwrap();
            assert!(!ok, "trial {trial}: tamper {label} was not detected");
            let reason = reason.unwrap();
            assert!(
                reason.starts_with("Digest mismatch") || reason.starts_with("Record count mismatch"),
                "trial {trial} {label}: {reason}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Composite keys, instance FDs, project and rejoin
// ---------------------------------------------------------------------------

#[test]
fn composite_group_keys_match_python() {
    let r = obj(json!({"a": 1, "b": null, "c": 2.5, "d": "x|y"}));
    let e = encode_composite_group_key(&r, &["a", "b", "c", "d"]).unwrap();
    assert_eq!(e, "1|None|2.5|x|y");
    let mut lines = vec![format!("E {e}")];
    let pairs = |v: Vec<(String, String)>| dump(&json!(v.into_iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>()));
    lines.push(format!("D {}", pairs(decode_composite_group_key("x|y|z", &["a", "b", "c"]).unwrap())));
    let err = decode_composite_group_key("x|y", &["a"]).unwrap_err();
    assert_eq!((err.kind, err.message.as_str()), (PyErrorKind::ValueError, "Composite key 'x|y' has 2 parts, expected 1 for ('a',)"));
    lines.push(format!("D {}", pairs(decode_composite_group_key("p|q", &["a", "a"]).unwrap())));
    check_lines("E", &lines[..1], 1, "01f0e055dac0728b363bb19b3f005bad5c27a13437eb4ddaf108bdb49999b09a");
    check_lines("D", &lines[1..], 2, "4386270d4dbc1f1ba93d3c0018c4ee8382021b9caee437c5616f595ee57018be");
    let err = encode_composite_group_key::<&str>(&r, &[]).unwrap_err();
    assert_eq!((err.kind, err.message.as_str()), (PyErrorKind::ValueError, "group_attributes must be non-empty"));
    let err = encode_composite_group_key(&obj(json!({"a": 1})), &["b"]).unwrap_err();
    assert_eq!((err.kind, err.message.as_str()), (PyErrorKind::KeyError, "'b'"));
}

#[test]
fn property_composite_keys_round_trip() {
    let mut rng = PyRandom::new(99);
    let alphabet: Vec<char> = "abcXYZ019 _-é".chars().collect();
    for _ in 0..300 {
        let width = rng.randint(1, 5) as usize;
        let attrs: Vec<String> = (0..width).map(|i| format!("g{i}")).collect();
        let mut r = Map::new();
        for a in &attrs {
            let len = rng.randint(0, 6);
            let s: String = (0..len).map(|_| rng.choice(&alphabet)).collect();
            r.insert(a.clone(), json!(s));
        }
        let key = encode_composite_group_key(&r, &attrs).unwrap();
        let back = decode_composite_group_key(&key, &attrs).unwrap();
        let want: Vec<(String, String)> = attrs.iter().map(|a| (a.clone(), r[a].as_str().unwrap().to_string())).collect();
        assert_eq!(back, want);
        assert!(decode_composite_group_key(&format!("{key}|extra"), &attrs).is_err());
    }
}

#[test]
fn instance_fd_checks_match_python() {
    let fds = vec![fd(&["a"], &["b", "c"])];
    let cases = [
        json!([{"a": 1, "b": 2, "c": 3}, {"a": 1.0, "b": 2, "c": 3}]),
        json!([{"a": 1, "b": 2, "c": 3}, {"a": true, "b": 2, "c": 4}]),
        json!([{"a": 1, "b": 2}]),
        json!([{"a": "k", "b": [1], "c": null}, {"a": "k", "b": [1], "c": null}]),
    ];
    let lines: Vec<String> = cases
        .iter()
        .map(|c| {
            let rows: Vec<Row> = c.as_array().unwrap().iter().cloned().map(obj).collect();
            let (ok, reason) = check_instance_satisfies_fds(&rows, &fds);
            format!("F {}", dump(&json!([ok, reason])))
        })
        .collect();
    assert_eq!(lines[1], r#"F [false,"Instance FD violation on a -> b,c: key (True,) maps to both (2, 3) and (2, 4)"]"#);
    assert_eq!(lines[2], r#"F [false,"Row missing attribute required by FD a -> b,c: {'a': 1, 'b': 2}"]"#);
    check_lines("F", &lines, 4, "9e4adf9d748ed51dfaa1f1e135d906efc10caee668579161a847311e2eff7e6e");
}

#[test]
fn project_and_rejoin_matches_python() {
    let rel: Vec<Row> = [
        json!({"a": 1, "b": 1, "c": 1}),
        json!({"a": 1, "b": 2, "c": 2}),
        json!({"a": 2, "b": 1, "c": 2}),
        json!({"a": 1, "b": 1, "c": 1}),
    ]
    .into_iter()
    .map(obj)
    .collect();
    let heading = attr_set(["a", "b", "c"]);
    let mut lines = Vec::new();
    for comps in [vec![vec!["a", "b"], vec!["b", "c"]], vec![vec!["a", "b", "c"]], vec![vec!["a", "b"], vec!["a", "c"]]] {
        let comps: Vec<AttrSet> = comps.into_iter().map(attr_set).collect();
        let (ok, rec, sp) = project_and_rejoin(&rel, &heading, &comps).unwrap();
        lines.push(format!("J {} {} {}", pybool(ok), dump(&rows_value(&rec)), dump(&sorted_rows(&sp))));
    }
    assert_eq!(lines[1], r#"J True [{"a":1,"b":1,"c":1},{"a":1,"b":2,"c":2},{"a":2,"b":1,"c":2}] []"#);
    check_lines("J", &lines, 3, "c5dff2d3046ca5dad6dc6bff07813bbddd8f257d5cf3017c5eea7196936dfce9");
}

#[test]
fn property_lossless_decompositions_rejoin_without_spurious_rows() {
    // a -> b holds by construction, so {a,b} |x| {a,c} is lossless (Heath).
    let mut rng = PyRandom::new(4242);
    let heading = attr_set(["a", "b", "c"]);
    let comps = vec![attr_set(["a", "b"]), attr_set(["a", "c"])];
    let fds = vec![fd(&["a"], &["b"])];
    for _ in 0..80 {
        let b_of: Vec<i64> = (0..5).map(|_| rng.randint(0, 3)).collect();
        let n = rng.randint(1, 12) as usize;
        let rows: Vec<Row> = (0..n)
            .map(|_| {
                let a = rng.randint(0, 4);
                obj(json!({"a": a, "b": b_of[a as usize], "c": rng.randint(0, 3)}))
            })
            .collect();
        assert_eq!(check_instance_satisfies_fds(&rows, &fds), (true, None));
        let (ok, rec, sp) = project_and_rejoin(&rows, &heading, &comps).unwrap();
        assert!(ok && sp.is_empty());
        let distinct: BTreeSet<String> = rows.iter().map(|r| dump(&Value::Object(r.clone()))).collect();
        assert_eq!(rec.len(), distinct.len());
    }
}

// ---------------------------------------------------------------------------
// Boundary totals and CDC application
// ---------------------------------------------------------------------------

fn boundary(attributes: &[&str], predicates: &[&str], groups: &[&str], aggregate: &str) -> BqnfBoundary {
    BqnfBoundary {
        relations: strs(&["R"]),
        attributes: strs(attributes),
        predicates: strs(predicates),
        groups: strs(groups),
        aggregates: strs(&[aggregate]),
        retained_structure: vec![],
    }
}

#[test]
fn boundary_group_totals_match_python() {
    let b = boundary(&["g", "v"], &["s = 'on'"], &["g"], "SUM(v)");
    let rows: Vec<Row> = [
        json!({"g": 1, "v": 2.5, "s": "on"}),
        json!({"g": 1.0, "v": -2.5, "s": "on"}),
        json!({"g": "x", "v": 4, "s": "on"}),
        json!({"g": "x", "v": 9, "s": "off"}),
        json!({"g": null, "s": "on"}),
    ]
    .into_iter()
    .map(obj)
    .collect();
    let b2 = boundary(&["v", "w"], &[], &[], "SUM(w)");
    let lines = vec![
        format!("T {}", totals_repr(&compute_boundary_group_totals(&rows, &b, false).unwrap())),
        format!("T {}", totals_repr(&compute_boundary_group_totals(&rows, &b, true).unwrap())),
        format!(
            "T {}",
            totals_repr(&compute_boundary_group_totals(&[obj(json!({"customer_id": 5, "w": 1, "v": 100}))], &b2, false).unwrap())
        ),
    ];
    assert_eq!(lines[0], r#"T [("'x'", 4.0)]"#);
    assert_eq!(lines[1], r#"T [("'1'", 2.5), ("'1.0'", -2.5), ("'x'", 4.0)]"#);
    assert_eq!(lines[2], "T [('5', 1.0)]");
    check_lines("T", &lines, 3, "9c8807a52fe1a9012f6e5931ea731b95ac7338402a87d412d27e78b388151027");
}

#[test]
fn apply_cdc_event_to_rows_matches_python() {
    let base = vec![obj(json!({"id": 1, "x": "a"})), obj(json!({"id": 2, "x": "b"}))];
    let ev = |op: &str, old: Option<Value>, new: Option<Value>| BqnfCdcEvent::new(op, "R", old.map(obj), new.map(obj));
    let events = [
        ev("INSERT", None, Some(json!({"id": 2, "x": "B"}))),
        ev("DELETE", Some(json!({"id": 1.0})), None),
        ev("UPDATE", Some(json!({"id": 2})), Some(json!({"x": "z", "y": 1}))),
        ev("UPDATE", Some(json!({"x": "q"})), Some(json!({"id": 1, "x": "w"}))),
        ev("INSERT", None, None),
        ev("MERGE", Some(json!({"id": 1})), Some(json!({"id": 1}))),
    ];
    let lines: Vec<String> =
        events.iter().map(|e| format!("A {}", dump(&rows_value(&apply_cdc_event_to_rows(&base, e, "id"))))).collect();
    assert_eq!(lines[1], r#"A [{"id":2,"x":"b"}]"#, "DELETE matches 1.0 against 1");
    check_lines("A", &lines, 6, "6d1b113a108ad94d3238e798c2f761cbe6bb70cebb581f95a633214a2b5e2b41");
}

#[test]
fn property_insert_then_delete_restores_the_instance() {
    let mut rng = PyRandom::new(31337);
    for _ in 0..100 {
        let n = rng.randint(0, 8);
        let rows: Vec<Row> = (0..n).map(|i| obj(json!({"id": i, "v": rng.randint(0, 99)}))).collect();
        let fresh = obj(json!({"id": n + rng.randint(0, 5), "v": -1}));
        let ins = apply_cdc_event_to_rows(&rows, &BqnfCdcEvent::new("INSERT", "R", None, Some(fresh.clone())), "id");
        assert_eq!(ins.len(), rows.len() + 1);
        assert_eq!(ins.last(), Some(&fresh));
        let del = apply_cdc_event_to_rows(&ins, &BqnfCdcEvent::new("DELETE", "R", Some(fresh), None), "id");
        assert_eq!(del, rows);
    }
}

// ---------------------------------------------------------------------------
// Stage receipts called directly
// ---------------------------------------------------------------------------

fn orders_schema() -> RelationalSchema {
    composition_support::schema(
        &["order_id", "customer_id", "cust_zip", "amount", "status"],
        vec![fd(&["order_id"], &["customer_id", "amount", "status"]), fd(&["customer_id"], &["cust_zip"])],
        None,
    )
}

#[test]
fn stage2_bqnf_stream_direct_matches_python() {
    let schema = orders_schema();
    let rows: Vec<Row> = [
        json!({"order_id": 1, "customer_id": 7, "cust_zip": "z7", "amount": 10, "status": "paid"}),
        json!({"order_id": 2, "customer_id": 8, "cust_zip": "z8", "amount": 5.5, "status": "pending"}),
        json!({"order_id": 3, "customer_id": 7, "cust_zip": "z7", "amount": 2.25, "status": "paid"}),
    ]
    .into_iter()
    .map(obj)
    .collect();
    let (s1r, r1) = evaluate_stage1_relational_synthesis(&schema, &rows).unwrap();
    let comps = s1r.nf3_component_sets();
    assert_eq!(comps.len(), 2);
    let ev = |op: &str, old: Option<Value>, new: Option<Value>| BqnfCdcEvent::new(op, "Orders", old.map(obj), new.map(obj));
    let events = vec![
        ev(
            "UPDATE",
            Some(json!({"order_id": 2, "customer_id": 8, "amount": 5.5, "status": "pending"})),
            Some(json!({"order_id": 2, "customer_id": 8, "amount": 6, "status": "paid"})),
        ),
        ev("INSERT", None, Some(json!({"order_id": 4, "customer_id": 9, "cust_zip": "z9", "amount": 1, "status": "paid"}))),
        ev("DELETE", Some(json!({"order_id": 1, "customer_id": 7, "amount": 10, "status": "paid"})), None),
    ];
    let missing = ev("UPDATE", Some(json!({"order_id": 3, "customer_id": 7})), Some(json!({"order_id": 3, "customer_id": 7})));
    let orders = |aggregate: &str| BqnfBoundary {
        relations: strs(&["Orders"]),
        ..boundary(&["customer_id", "status", "amount"], &["status = paid"], &["customer_id"], aggregate)
    };
    let sum = orders("SUM(amount)");
    let want = [
        (
            r#"{"authority_effect":"None","authorized":false,"batch_rejoined_totals_by_group":[["7",2.25],["8",6.0],["9",1.0]],"canonical_terminal":"Repair","certified":true,"commutes_with_relational_join":true,"event_decisions":["Repair","Repair","Repair"],"incremental_totals_by_group":[["7",2.25],["8",6.0],["9",1.0]],"obstruction_classes":["[0]","[0]","[0]"],"reason":null,"terminal_route":"Repair"}"#,
            r#"[{"amount":1,"cust_zip":"z9","customer_id":9,"order_id":4,"status":"paid"},{"amount":2.25,"cust_zip":"z7","customer_id":7,"order_id":3,"status":"paid"},{"amount":6,"cust_zip":"z8","customer_id":8,"order_id":2,"status":"paid"}]"#,
        ),
        (
            r#"{"authority_effect":"None","authorized":false,"batch_rejoined_totals_by_group":[["7",12.25],["8",6.0]],"canonical_terminal":"Invalidate","certified":false,"commutes_with_relational_join":false,"event_decisions":["Repair","Invalidate"],"incremental_totals_by_group":[["7",12.25],["8",6.0]],"obstruction_classes":["[0]","[NonZero - MissingEvidence]"],"reason":"Missing required columns in event. Old missing: ['status', 'amount'], New missing: ['status', 'amount']","terminal_route":"Invalidate"}"#,
            r#"[{"amount":10,"cust_zip":"z7","customer_id":7,"order_id":1,"status":"paid"},{"amount":2.25,"cust_zip":"z7","customer_id":7,"order_id":3,"status":"paid"},{"amount":6,"cust_zip":"z8","customer_id":8,"order_id":2,"status":"paid"}]"#,
        ),
        (
            r#"{"authority_effect":"None","authorized":false,"batch_rejoined_totals_by_group":[["7",12.25]],"canonical_terminal":"Preserve","certified":true,"commutes_with_relational_join":true,"event_decisions":[],"incremental_totals_by_group":[["7",12.25]],"obstruction_classes":[],"reason":null,"terminal_route":"Preserve"}"#,
            r#"[{"amount":10,"cust_zip":"z7","customer_id":7,"order_id":1,"status":"paid"},{"amount":2.25,"cust_zip":"z7","customer_id":7,"order_id":3,"status":"paid"},{"amount":5.5,"cust_zip":"z8","customer_id":8,"order_id":2,"status":"pending"}]"#,
        ),
    ];
    let streams = [events.clone(), vec![events[0].clone(), missing], vec![]];
    for (stream, (want_receipt, want_rows)) in streams.iter().zip(want) {
        let (r, out) = evaluate_stage2_bqnf_stream(&schema, &comps, &r1, &sum, stream, "order_id").unwrap();
        assert_eq!(dump(&s2_json(&r)), want_receipt);
        assert_eq!(dump(&sorted_rows(&out)), want_rows);
    }
    let max = orders("MAX(amount)");
    let (r, out) = evaluate_stage2_bqnf_stream(&schema, &comps, &r1, &max, &events, "order_id").unwrap();
    assert_eq!((r.terminal_route.as_str(), r.canonical_terminal.as_str()), ("Unsupported", "Unsupported"));
    assert_eq!(r.event_decisions, strs(&["Unsupported"]));
    assert_eq!(
        r.reason.as_deref(),
        Some("Aggregate functions MAX/MIN without extremum witness require auxiliary state or full table recomputation.")
    );
    assert_eq!(out.len(), 3);
}

#[test]
fn stage3_and_stage4_refusal_receipts_match_python() {
    let empty = GroupTotals::new();
    let verified = json!({"executed": true, "outcome": "verified"});
    let mut lines = vec![format!("S3 {}", dump(&s3_json(&evaluate_stage3_coda_mur_chain(&[], &[], &empty, &empty, &[]).unwrap())))];
    let mut invents = CodaMurHopSpec::new("h", &["a", "v"], &["a", "v", "z"], "a", "v");
    invents.target_verifier = Some(verified.clone());
    let mut bare = CodaMurHopSpec::new("h", &["a", "v"], &["a", "v"], "a", "v");
    bare.target_verifier = Some(json!("verified"));
    let mut unbooked = CodaMurHopSpec::new("h", &["a", "v", "e"], &["a", "v"], "a", "v");
    unbooked.target_verifier = Some(verified.clone());
    unbooked.loss_ledger = Some(json!({"erased_attributes": ["x"], "trigger_id": CODA_MUR_TRIGGER_ID}));
    let mut no_trigger = CodaMurHopSpec::new("h", &["a", "v", "e"], &["a", "v"], "a", "v");
    no_trigger.target_verifier = Some(verified);
    no_trigger.loss_ledger = Some(json!({"erased_attributes": ["e"], "trigger_id": null}));
    for hop in [invents, bare, unbooked, no_trigger] {
        let r = evaluate_stage3_coda_mur_chain(&[], &[], &empty, &empty, &[hop]).unwrap();
        lines.push(format!("S3 {}", dump(&s3_json(&r))));
    }
    assert!(lines[4].contains(r#""reason":"Hop 'h' LossLedger must declare trigger_id 'coda_mur.unmapped_field_drop', got 'None'""#));
    check_lines("S3", &lines, 5, "252fc9b757dfd531f32035da7ca9e3124a57a40b7971e056f989a17c955be43c");

    let pk = |lag: Option<Value>| {
        let mut p = obj(json!({"packet_scope": "s"}));
        if let Some(l) = lag {
            p.insert("replica_lag_seconds".into(), l);
        }
        p
    };
    let poset = vec![
        ObserverSpec { observer_id: "o1".into(), max_lag_seconds: 5, authorized_scopes: strs(&["s"]) },
        ObserverSpec { observer_id: "o2".into(), max_lag_seconds: 9, authorized_scopes: strs(&["s", "t"]) },
    ];
    let mut lines =
        vec![format!("S4 {}", dump(&s4_json(&evaluate_stage4_observer_freshness_poset(&pk(Some(json!(1))), &[]).unwrap())))];
    for lag in [Some(json!(7)), Some(json!(2.5)), None] {
        lines.push(format!("S4 {}", dump(&s4_json(&evaluate_stage4_observer_freshness_poset(&pk(lag), &poset).unwrap()))));
    }
    assert!(lines[1].contains(r#""terminal_route":"PartialPosetAdmissibility""#));
    check_lines("S4", &lines, 4, "4a0082a89deaebdc67c3fcf17ec83af083eced14736eb703123e23018424b55c");

    // The domain monotonicity check agrees with Stage 4 on the same chain.
    let chain: Vec<Value> = poset
        .iter()
        .map(|o| json!({"observer_id": o.observer_id, "max_lag_seconds": o.max_lag_seconds, "authorized_scopes": o.authorized_scopes}))
        .collect();
    let (mono, _) = verify_observer_lattice_monotonicity(&chain, &json!({"packet_scope": "s", "replica_lag_seconds": 7})).unwrap();
    assert!(mono);
}

#[test]
fn quantile_snapshot_matches_python() {
    let mut rng = PyRandom::new(7);
    let options = CdcOptions {
        maintain_cochain: true,
        dynamic_buckets: true,
        buckets: BucketSettings { bucket_width: 10.0, split_threshold: 4, merge_threshold: 1, min_bucket_width: 0.625 },
    };
    let mut evaluator = NormalFormsEvaluator::new();
    for i in 0..40 {
        let region = rng.choice(&["EU", "US|web"]);
        let amount = py_round(rng.uniform(0.0, 40.0), 3);
        evaluator.apply_sales_cdc(&SalesCdcEvent::insert(i, region, amount), &options).unwrap();
    }
    for i in (0..40).step_by(3) {
        let delete = SalesCdcEvent {
            op_type: "DELETE".into(),
            sale_id: i,
            old_region: None,
            new_region: None,
            old_amount: None,
            new_amount: None,
        };
        evaluator.apply_sales_cdc(&delete, &options).unwrap();
    }
    let snap = snapshot_quantile_cochain(evaluator.store());
    let as_json: Map<String, Value> = snap
        .iter()
        .map(|(k, rows)| (k.clone(), Value::Array(rows.iter().map(|(lo, hi, c)| json!([lo, hi, c])).collect())))
        .collect();
    assert_eq!(
        dump(&Value::Object(as_json)),
        r#"{"EU":[[0.0,2.5,2],[2.5,5.0,3],[10.0,20.0,3],[20.0,30.0,2],[30.0,35.0,3],[35.0,40.0,1]],"US|web":[[0.0,5.0,3],[5.0,10.0,1],[10.0,20.0,2],[20.0,22.5,1],[22.5,25.0,1],[25.0,30.0,3],[30.0,40.0,1]]}"#
    );
}

#[test]
fn py_round_matches_python_round() {
    let cases = [
        (2.675, 2, 2.67),
        (0.5, 0, 0.0),
        (1.5, 0, 2.0),
        (2.5, 0, 2.0),
        (-0.125, 2, -0.12),
        (1e-10, 9, 0.0),
        (123.4567891234, 9, 123.456789123),
        (0.1 + 0.2, 9, 0.3),
    ];
    for (x, n, want) in cases {
        assert_eq!(py_round(x, n).to_bits(), f64::to_bits(want), "round({x}, {n})");
    }
    assert!(py_round(f64::NAN, 3).is_nan());
    assert_eq!(py_round(f64::INFINITY, 3), f64::INFINITY);
}
