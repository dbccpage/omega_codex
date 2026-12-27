//! Slice 2 falsifying tests: CDC repair/replay, BQNF validator, F-sign,
//! sales cochain, S(n) dispatch, and relational extensions.
//! Invariant: missing before-images and corrupt CDC payloads refuse;
//! relational extension checkers separate their stated counterexamples.

use normal_forms::cochain::repair::{
    apply_cdc_event, fixture_is_portable, fsign, replay_cdc_events, sales_region_total,
    sn_dispatch, validate_fsign_vector, validate_grouped_totals, CdcEvent,
};
use normal_forms::contracts::CanonicalTerminal;
use normal_forms::relational::extensions::{
    attr_set, gyo_is_acyclic, is_dknf, is_etnf, is_rfnf, is_sknf, mvd_is_trivial, nest,
    temporal_6nf_ok, tsou_fischer_tree, unnest, Interval, Mvd,
};
use std::collections::BTreeMap;

fn img(pairs: &[(&str, i64)]) -> BTreeMap<String, i64> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

#[test]
fn bqnf_cdc_watermark_missing_before_image_refuses() {
    // NF-14 planned test, now implemented: a non-insert CDC event with no
    // before-image refuses fail-closed.
    let totals = BTreeMap::new();
    let event = CdcEvent {
        key: "north".to_string(),
        before_image: None,
        after_image: None,
    };
    let result = apply_cdc_event(&totals, &event);
    assert!(result.is_err());
    if let Err(r) = result {
        assert_eq!(r.code, "CDC_MISSING_BEFORE_IMAGE");
        assert_eq!(r.terminal, CanonicalTerminal::Refuse);
    }
}

#[test]
fn cdc_corrupt_payload_refuses_and_replay_is_deterministic() {
    // Invariant: negative amounts refuse; replaying a fixture twice agrees.
    let totals = BTreeMap::new();
    let corrupt = CdcEvent {
        key: "north".to_string(),
        before_image: None,
        after_image: Some(img(&[("amt", -5)])),
    };
    assert!(apply_cdc_event(&totals, &corrupt).is_err());

    let events = vec![
        CdcEvent {
            key: "north".to_string(),
            before_image: None,
            after_image: Some(img(&[("amt", 10)])),
        },
        CdcEvent {
            key: "north".to_string(),
            before_image: Some(img(&[("amt", 10)])),
            after_image: Some(img(&[("amt", 14)])),
        },
        CdcEvent {
            key: "south".to_string(),
            before_image: None,
            after_image: Some(img(&[("amt", 3)])),
        },
    ];
    let first = replay_cdc_events(&events).unwrap_or_else(|e| panic!("{e}"));
    let second = replay_cdc_events(&events).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(first, second);
    assert_eq!(first.get("north"), Some(&14));
    assert_eq!(first.get("south"), Some(&3));
}

#[test]
fn bqnf_validator_fsign_sales_and_sn_dispatch() {
    // Invariant: grouped totals matching recomputation route to Preserve,
    // a mismatch routes to Repair; signs are exactly -1/0/+1.
    let rows = vec![
        ("north".to_string(), 5),
        ("north".to_string(), 7),
        ("south".to_string(), 2),
    ];
    let mut totals = BTreeMap::new();
    totals.insert("north".to_string(), 12);
    totals.insert("south".to_string(), 2);
    assert_eq!(
        validate_grouped_totals(&rows, &totals).unwrap_or_else(|e| panic!("{e}")),
        CanonicalTerminal::Preserve
    );
    totals.insert("south".to_string(), 99);
    assert_eq!(
        validate_grouped_totals(&rows, &totals).unwrap_or_else(|e| panic!("{e}")),
        CanonicalTerminal::Repair
    );

    assert_eq!(fsign(-9).unwrap_or_else(|e| panic!("{e}")), -1);
    assert_eq!(fsign(0).unwrap_or_else(|e| panic!("{e}")), 0);
    assert_eq!(fsign(4).unwrap_or_else(|e| panic!("{e}")), 1);
    assert!(validate_fsign_vector(&[-1, 0, 1]));
    assert!(!validate_fsign_vector(&[-1, 2]));

    let sales = vec![
        ("north".to_string(), 10),
        ("south".to_string(), 3),
        ("north".to_string(), 5),
    ];
    assert_eq!(
        sales_region_total(&sales, "north").unwrap_or_else(|e| panic!("{e}")),
        15
    );
    assert_eq!(sn_dispatch("sn.bqnf"), CanonicalTerminal::Preserve);
    assert_eq!(sn_dispatch("sn.nope"), CanonicalTerminal::Unsupported);
    assert!(fixture_is_portable("case-1", "Preserve"));
    assert!(!fixture_is_portable("", "Preserve"));
    assert!(!fixture_is_portable("case-1", "Bogus"));
}

#[test]
fn relational_extension_checkers_and_counterexamples() {
    // Invariant: each checker accepts its positive case and rejects the
    // named negative control.
    let heading = attr_set(&["a", "b", "c"]);
    let trivial = Mvd {
        determinant: attr_set(&["a"]),
        dependent: attr_set(&["a", "b", "c"]),
    };
    assert!(mvd_is_trivial(&trivial, &heading));
    let nontrivial = Mvd {
        determinant: attr_set(&["a"]),
        dependent: attr_set(&["b"]),
    };
    assert!(!mvd_is_trivial(&nontrivial, &heading));

    // ETNF: FD a->c with c prime passes; a->b with b non-prime fails.
    let prime = attr_set(&["c"]);
    assert!(is_etnf(&[(attr_set(&["a"]), "c".to_string())], &prime, &[]));
    assert!(!is_etnf(
        &[(attr_set(&["a"]), "b".to_string())],
        &prime,
        &[]
    ));

    // RFNF: nested determinants for one dependent fail.
    assert!(is_rfnf(&[(attr_set(&["a"]), "b".to_string())]));
    assert!(!is_rfnf(&[
        (attr_set(&["a"]), "b".to_string()),
        (attr_set(&["a", "c"]), "b".to_string()),
    ]));

    // SKNF: a key properly containing another key fails minimality.
    assert!(is_sknf(&[attr_set(&["a"]), attr_set(&["b", "c"])]));
    assert!(!is_sknf(&[attr_set(&["a"]), attr_set(&["a", "b"])]));

    // DKNF: a non-domain/non-key constraint fails.
    assert!(is_dknf(&["domain", "key"]));
    assert!(!is_dknf(&["domain", "check"]));
}

#[test]
fn nf2_nest_unnest_roundtrip_and_non_pnf_counterexample() {
    // Invariant: nest then unnest returns the same row multiset; a row
    // missing the key column is a non-PNF witness and refuses nesting.
    let mut r1 = BTreeMap::new();
    r1.insert("dept".to_string(), "eng".to_string());
    r1.insert("emp".to_string(), "ada".to_string());
    let mut r2 = BTreeMap::new();
    r2.insert("dept".to_string(), "eng".to_string());
    r2.insert("emp".to_string(), "bo".to_string());
    let rows = vec![r1.clone(), r2.clone()];
    let nested = nest(&rows, "dept").unwrap_or_else(|e| panic!("{e}"));
    let mut flat = unnest(&nested);
    let mut expected = rows.clone();
    flat.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    expected.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    assert_eq!(flat, expected);

    let mut bad = BTreeMap::new();
    bad.insert("emp".to_string(), "cy".to_string());
    assert!(nest(&[bad], "dept").is_err());
}

#[test]
fn gyo_temporal_and_tsou_fischer() {
    // Invariant: GYO reduces an acyclic hypergraph and stalls on a cycle;
    // temporal 6NF rejects overlapping intervals; Tsou-Fischer splits on a
    // non-superkey determinant.
    assert!(gyo_is_acyclic(&[
        attr_set(&["a", "b"]),
        attr_set(&["b", "c"])
    ]));
    assert!(!gyo_is_acyclic(&[
        attr_set(&["a", "b"]),
        attr_set(&["b", "c"]),
        attr_set(&["c", "a"]),
    ]));

    assert!(temporal_6nf_ok(&[
        Interval { start: 0, end: 5 },
        Interval { start: 5, end: 9 }
    ]));
    assert!(!temporal_6nf_ok(&[
        Interval { start: 0, end: 6 },
        Interval { start: 5, end: 9 }
    ]));
    assert!(!temporal_6nf_ok(&[Interval { start: 5, end: 5 }]));

    let heading = attr_set(&["a", "b", "c"]);
    let fds = vec![(attr_set(&["a"]), "b".to_string())];
    let tree = tsou_fischer_tree(&heading, &fds, &|det: &_| det.len() >= 3, 4);
    assert_eq!(tree.split_determinant, Some(attr_set(&["a"])));
    assert_eq!(tree.children.len(), 2);
}
