//! Falsifying tests for NF-IR multi-target lowering (guard decorator, SQLite
//! trigger DDL, seeded counterexample fixture synthesis, and scalar lowering)
//! (`NF-16`, `NF-34`).

use normal_forms::ir::{
    compile_to_python_decorator, compile_to_sqlite_triggers, evaluate_nf_kernel,
    evaluate_nf_kernel_with, lower_coda_mur_to_kernel_spec, lower_scalar, parse_int_scalar,
    sanitize_ident, synthesize_counterexample_fixtures, NFKernelSpec, ScalarTerm, SpecOrNode,
    DEFAULT_LOWERED_PRODUCER_IDENTITY, DEFAULT_TABLE_NAME,
};
use serde_json::json;

#[test]
fn sanitize_ident_and_sqlite_trigger_lowering_refuse_unsafe_identifiers() {
    assert_eq!(sanitize_ident("valid_tbl.1:a-b").ok().as_deref(), Some("\"valid_tbl.1:a-b\""));
    assert!(sanitize_ident("").is_err());
    assert!(sanitize_ident("1bad").is_err());
    assert!(sanitize_ident("tbl; DROP TABLE x").is_err());
    assert!(sanitize_ident("tbl\"quote").is_err());
    assert!(sanitize_ident("tbl\n").is_err());

    let fd_spec = NFKernelSpec::new("nf.classical.bcnf", "id", &["a", "b"], &["a"], &["b"]);
    let bundle = match compile_to_sqlite_triggers(&fd_spec, DEFAULT_TABLE_NAME) {
        Ok(b) => b,
        Err(e) => panic!("sqlite lowering failed: {e}"),
    };
    assert!(bundle.create_table_sql.contains("CREATE TABLE \"nf_carrier\""));
    assert!(bundle.before_insert_trigger_sql.contains("PromoteToObstruction:b"));
    assert!(bundle.before_update_trigger_sql.contains("existing.rowid != OLD.rowid"));

    let transport = lower_coda_mur_to_kernel_spec(
        &["id", "sec", "ext"],
        &["id", "sec"],
        "id",
        &["sec"],
        "nf.coda.mur_transport",
        true,
    );
    let t_bundle = match compile_to_sqlite_triggers(&transport, "mur_tbl") {
        Ok(b) => b,
        Err(e) => panic!("transport sqlite lowering failed: {e}"),
    };
    assert!(t_bundle.before_insert_trigger_sql.contains("TransportViolation:sec"));
    assert!(compile_to_sqlite_triggers(&fd_spec, "bad name;").is_err());
}

#[test]
fn synthesized_counterexamples_all_fail_with_expected_terminal_and_valid_passes() {
    let fd_spec = NFKernelSpec::new("nf.classical.bcnf", "id", &["a", "b"], &["a"], &["b"]);
    let (valid_rows, fixtures) = synthesize_counterexample_fixtures(&fd_spec, 1337);
    assert_eq!(valid_rows.len(), 3);
    assert!(evaluate_nf_kernel(&fd_spec, &valid_rows).admitted);
    assert!(fixtures.len() >= 4);

    for fx in &fixtures {
        let rec = evaluate_nf_kernel_with(
            &fd_spec,
            &fx.carrier_rows,
            fx.asserted_pairs.as_deref(),
            true,
        );
        assert!(
            !rec.admitted,
            "fixture {} unexpectedly admitted",
            fx.failure_kind
        );
        assert_eq!(
            rec.canonical_terminal, fx.expected_canonical_terminal,
            "fixture {} terminal mismatch",
            fx.failure_kind
        );
    }

    // Same synthesis invariants on RepresentationTransport mode.
    let mur_spec = lower_coda_mur_to_kernel_spec(
        &["id", "sec", "ext"],
        &["id", "sec"],
        "id",
        &["sec"],
        "nf.coda.mur_transport",
        true,
    );
    let (mur_valid, mur_fx) = synthesize_counterexample_fixtures(&mur_spec, 7);
    assert!(evaluate_nf_kernel(&mur_spec, &mur_valid).admitted);
    for fx in &mur_fx {
        let rec = evaluate_nf_kernel_with(
            &mur_spec,
            &fx.carrier_rows,
            fx.asserted_pairs.as_deref(),
            true,
        );
        assert!(!rec.admitted, "mur fixture {} unexpectedly admitted", fx.failure_kind);
        assert_eq!(rec.canonical_terminal, fx.expected_canonical_terminal);
    }
}

#[test]
fn lowered_guard_and_scalar_lowering_enforce_fail_closed_terms() {
    let spec = NFKernelSpec::new("nf.classical.bcnf", "id", &["a", "b"], &["a"], &["b"]);
    let (valid_rows, fixtures) = synthesize_counterexample_fixtures(&spec, 9);

    let guard_no_auth = compile_to_python_decorator(
        SpecOrNode::Spec(spec.clone()),
        false,
        None,
        DEFAULT_LOWERED_PRODUCER_IDENTITY,
    );
    let run_ok = guard_no_auth.call(&valid_rows, None, |r| r.len());
    assert!(run_ok.function_executed);
    assert_eq!(run_ok.function_output, Some(3));
    assert!(!run_ok.authorized);

    if let Some(bad_fx) = fixtures.iter().find(|f| f.failure_kind == "obstructed_collision") {
        let run_bad = guard_no_auth.call(&bad_fx.carrier_rows, None, |r| r.len());
        assert!(!run_bad.function_executed);
        assert_eq!(run_bad.function_output, None);
        assert_eq!(run_bad.canonical_terminal, "Reject");
    } else {
        panic!("expected obstructed_collision fixture");
    }

    let guard_auth = compile_to_python_decorator(
        SpecOrNode::Spec(spec),
        true,
        None,
        DEFAULT_LOWERED_PRODUCER_IDENTITY,
    );
    let blocked = guard_auth.call(&valid_rows, None, |r| r.len());
    assert!(blocked.certified);
    assert!(!blocked.authorized);
    assert!(!blocked.function_executed);
    assert_eq!(blocked.function_output, None);

    let allowed = guard_auth.call(
        &valid_rows,
        Some(json!({"verifier_identity": "external_gate", "outcome": "authorized"})),
        |r| r.len(),
    );
    assert!(allowed.authorized);
    assert!(allowed.function_executed);
    assert_eq!(allowed.function_output, Some(3));

    assert_eq!(lower_scalar(&ScalarTerm::Int(-7)), "-7");
    assert_eq!(lower_scalar(&ScalarTerm::Bool(true)), "true");
    assert_eq!(parse_int_scalar("123").ok(), Some(123));
    assert!(parse_int_scalar("1.0").is_err());
    assert!(parse_int_scalar("1e2").is_err());
    assert!(parse_int_scalar("abc").is_err());
}
