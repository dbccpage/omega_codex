//! Slice 1 falsifying tests: ROP carriers, golden schemas, parser,
//! v0/v1 validators, migration, catalog inventory, schema totality, SQL
//! rendering, and relational evaluation.
//! Invariant: refusals never escalate authority; invalid input refuses.

use normal_forms::contracts::golden::{
    check_golden_fields, check_terminal_routes, definition_for, CLASSICAL_DEFINITIONS,
};
use normal_forms::contracts::parser::{
    catalog_inventory, count_fd_violations, domain_index, migrate_v0_to_v1, parse_contract_json,
    render_create_table_sql, schema_totality, validate_v0, validate_v1,
};
use normal_forms::contracts::{AuthorityEffect, CanonicalTerminal};
use normal_forms::rop::{sequence, traverse, Refusal, RopResult};

#[test]
fn refusal_validation_rejects_bad_identifier_and_empty_message() {
    // Invariant: a refusal code must be a canonical identifier.
    assert!(Refusal::new(
        "bad code!",
        "msg",
        "",
        CanonicalTerminal::Refuse,
        Default::default()
    )
    .is_err());
    assert!(Refusal::new(
        "OK_CODE",
        "  ",
        "",
        CanonicalTerminal::Refuse,
        Default::default()
    )
    .is_err());
    let ok = Refusal::new(
        "OK_CODE",
        "msg",
        "",
        CanonicalTerminal::Refuse,
        Default::default(),
    );
    assert!(ok.is_ok());
    if let Ok(r) = Refusal::refuse("X1", "no") {
        assert!(r.is_non_escalating());
        assert_eq!(r.authority_effect, AuthorityEffect::None);
    } else {
        panic!("refuse should build");
    }
}

#[test]
fn rop_sequence_and_traverse_stop_at_first_refusal() {
    // Invariant: sequence/traverse propagate the first non-Ok variant.
    let refusal = Refusal::simple("STOP", "halt", CanonicalTerminal::Refuse);
    let seq: RopResult<Vec<i32>, String> = sequence(vec![
        RopResult::Ok(1),
        RopResult::Refused(refusal.clone()),
        RopResult::Ok(3),
    ]);
    assert!(seq.is_refusal());
    let trav: RopResult<Vec<i32>, String> = traverse(vec![1, 2], |x| RopResult::Ok(x + 1));
    assert_eq!(trav, RopResult::Ok(vec![2, 3]));
    assert_eq!(trav.authority_effect(), AuthorityEffect::None);
}

#[test]
fn golden_definitions_cover_exactly_the_11_classical_true_nfs() {
    // Invariant: the golden table is exactly the 11 classical true NFs.
    assert_eq!(CLASSICAL_DEFINITIONS.len(), 11);
    assert!(CLASSICAL_DEFINITIONS
        .iter()
        .all(|d| d.qualifies_as_true_normal_form));
    assert_eq!(
        definition_for("nf.classical.bcnf").map(|d| d.short_name),
        Some("BCNF")
    );
    // Negative control: an extended form is not in the classical table.
    assert!(definition_for("nf.change.bqnf").is_none());
}

#[test]
fn golden_field_check_and_terminal_routes_refuse_unknowns() {
    // Invariant: missing required fields and unknown terminals are reported.
    let doc = serde_json::json!({"contract_id": "nf.classical.1nf"});
    assert!(!check_golden_fields(&doc).is_empty());
    let routes = vec!["Preserve".to_string(), "NotATerminal".to_string()];
    assert_eq!(check_terminal_routes(&routes).len(), 1);
    assert!(check_terminal_routes(&["Refuse".to_string()]).is_empty());
}

const V0_DOC: &str = r#"{
  "schema_version": "smplx.nf.contract.v0",
  "identity": {"id": "nf.classical.1nf"},
  "canonical_terminal_map": {"ok": "Preserve"},
  "certified_implies_authorized": false,
  "authority_effect": "None"
}"#;

#[test]
fn parser_v0_v1_and_migration_on_terms() {
    // Invariant: a v0 document parses, validates as v0, fails v1, and
    // migrates to v1 with identity unchanged.
    let contract = parse_contract_json(V0_DOC, "test").unwrap_or_else(|e| panic!("{e:?}"));
    assert!(validate_v0(&contract).is_empty());
    assert!(!validate_v1(&contract).is_empty());
    let migrated = migrate_v0_to_v1(&contract).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(migrated.schema_version, "smplx.nf.contract.v1");
    assert_eq!(migrated.identity.id, "nf.classical.1nf");
    // Negative control: migrating a v1 document refuses.
    assert!(migrate_v0_to_v1(&migrated).is_err());
    // Negative control: malformed JSON is a typed violation, not a panic.
    assert!(parse_contract_json("{not json", "bad").is_err());
}

#[test]
fn catalog_totality_sql_and_fd_evaluation_negative_controls() {
    // Invariant: duplicate IDs are reported, missing fields break totality,
    // unsafe SQL identifiers refuse, and FD violations are counted exactly.
    let c1 = parse_contract_json(V0_DOC, "a").unwrap_or_else(|e| panic!("{e:?}"));
    let (distinct, dups) = catalog_inventory(&[c1.clone(), c1]);
    assert_eq!(distinct, 1);
    assert_eq!(dups, vec!["nf.classical.1nf".to_string()]);

    let docs = vec![
        serde_json::json!({"a": 1}),
        serde_json::json!({"a": 1, "b": 2}),
    ];
    assert_eq!(schema_totality(&docs, &["a", "b"]), vec!["b".to_string()]);
    assert!(schema_totality(&docs, &["a"]).is_empty());

    assert!(render_create_table_sql("t1", &[("c1", "INTEGER")]).is_ok());
    assert!(render_create_table_sql("t; DROP", &[("c1", "INTEGER")]).is_err());
    assert!(render_create_table_sql("t1", &[("c1", "INTEGER; DROP")]).is_err());

    let rows = vec![
        vec!["a".to_string(), "x".to_string()],
        vec!["a".to_string(), "y".to_string()],
        vec!["b".to_string(), "x".to_string()],
    ];
    assert_eq!(count_fd_violations(&rows, &[0], 1), 1);

    let idx = domain_index(&["nf.classical.1nf".to_string(), "nf.change.bqnf".to_string()]);
    assert_eq!(idx.get("classical").map(|v| v.len()), Some(1));
    assert_eq!(idx.get("change").map(|v| v.len()), Some(1));
}
