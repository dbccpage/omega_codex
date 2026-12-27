//! Slice 2 falsifying tests: CDC repair/replay, BQNF validator, F-sign,
//! sales cochain, S(n) dispatch, and relational extensions.
//! Invariant: missing before-images, corrupt CDC payloads, checked-sum
//! overflows, and out-of-range F-signs refuse fail-closed; relational
//! extension checkers separate their stated counterexamples.

use normal_forms::cochain::repair::{
    apply_cdc_event, fixture_is_portable, fsign, replay_cdc_events, sales_region_total, sign_of,
    sn_dispatch, validate_fsign_vector, validate_grouped_totals, CdcEvent, CdcOp,
};
use normal_forms::contracts::CanonicalTerminal;
use normal_forms::relational::extensions::{
    attr_set, gyo_is_acyclic, is_dknf, is_etnf, is_rfnf, is_sknf, keys_are_minimal, mvd_is_trivial,
    nest, temporal_6nf_ok, tsou_fischer_tree, unnest, ConstraintKind, Interval, Mvd,
};
use std::collections::BTreeMap;

fn img(pairs: &[(&str, i64)]) -> BTreeMap<String, i64> {
    pairs.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

#[test]
fn bqnf_cdc_watermark_missing_before_image_refuses() {
    let totals = BTreeMap::new();
    let update = CdcEvent {
        op: CdcOp::Update,
        key: "north".to_string(),
        before_image: None,
        after_image: Some(img(&[("amt", 10)])),
    };
    let res = apply_cdc_event(&totals, &update);
    assert!(res.is_err());
    if let Err(r) = res {
        assert_eq!(r.code, "CDC_MISSING_BEFORE_IMAGE");
        assert_eq!(r.terminal, CanonicalTerminal::Refuse);
    }

    let delete = CdcEvent {
        op: CdcOp::Delete,
        key: "north".to_string(),
        before_image: None,
        after_image: None,
    };
    let res2 = apply_cdc_event(&totals, &delete);
    assert!(res2.is_err());
    if let Err(r) = res2 {
        assert_eq!(r.code, "CDC_MISSING_BEFORE_IMAGE");
    }
}

#[test]
fn cdc_overflow_corrupt_payload_refuse_and_replay_is_deterministic() {
    let totals = BTreeMap::new();
    let corrupt = CdcEvent {
        op: CdcOp::Insert,
        key: "north".to_string(),
        before_image: None,
        after_image: Some(img(&[("amt", -5)])),
    };
    assert!(apply_cdc_event(&totals, &corrupt).is_err());

    let overflow = CdcEvent {
        op: CdcOp::Insert,
        key: "north".to_string(),
        before_image: None,
        after_image: Some(img(&[("a", i64::MAX), ("b", 1)])),
    };
    let ov_err = apply_cdc_event(&totals, &overflow);
    assert!(ov_err.is_err());
    if let Err(r) = ov_err {
        assert_eq!(r.code, "COMPUTATIONAL_OVERFLOW");
        assert_eq!(r.terminal, CanonicalTerminal::BudgetUnknown);
    }

    let events = vec![
        CdcEvent {
            op: CdcOp::Insert,
            key: "north".to_string(),
            before_image: None,
            after_image: Some(img(&[("amt", 10)])),
        },
        CdcEvent {
            op: CdcOp::Update,
            key: "north".to_string(),
            before_image: Some(img(&[("amt", 10)])),
            after_image: Some(img(&[("amt", 14)])),
        },
        CdcEvent {
            op: CdcOp::Insert,
            key: "south".to_string(),
            before_image: None,
            after_image: Some(img(&[("amt", 3)])),
        },
        CdcEvent {
            op: CdcOp::Delete,
            key: "south".to_string(),
            before_image: Some(img(&[("amt", 3)])),
            after_image: None,
        },
    ];
    let first = replay_cdc_events(&events).unwrap_or_else(|e| panic!("{e}"));
    let second = replay_cdc_events(&events).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(first, second);
    assert_eq!(first.get("north"), Some(&14));
    assert_eq!(first.get("south"), Some(&0));
}

#[test]
fn bqnf_validator_fsign_sales_and_sn_dispatch() {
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

    assert_eq!(fsign(-1).unwrap_or_else(|e| panic!("{e}")), -1);
    assert_eq!(fsign(0).unwrap_or_else(|e| panic!("{e}")), 0);
    assert_eq!(fsign(1).unwrap_or_else(|e| panic!("{e}")), 1);
    assert!(fsign(2).is_err());
    assert!(fsign(-9).is_err());
    assert_eq!(sign_of(-9), -1);
    assert_eq!(sign_of(4), 1);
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
    let heading = attr_set(["a", "b", "c"]);
    let trivial = Mvd {
        determinant: attr_set(["a"]),
        dependent: attr_set(["a", "b", "c"]),
    };
    assert!(mvd_is_trivial(&trivial, &heading));
    let nontrivial = Mvd {
        determinant: attr_set(["a"]),
        dependent: attr_set(["b"]),
    };
    assert!(!mvd_is_trivial(&nontrivial, &heading));

    let superkeys = vec![attr_set(["a", "c"])];
    let good_jd = vec![attr_set(["a", "c"]), attr_set(["a", "b"])];
    let bad_jd = vec![attr_set(["a", "b"]), attr_set(["b", "c"])];
    let good_jds = vec![good_jd];
    let bad_jds = vec![bad_jd];
    assert!(is_sknf(&good_jds, &heading, &superkeys));
    assert!(!is_sknf(&bad_jds, &heading, &superkeys));

    let prime = attr_set(["c"]);
    let fds_ok = vec![(attr_set(["a"]), "c".to_string())];
    let fds_bad = vec![(attr_set(["a"]), "b".to_string())];
    assert!(is_etnf(&good_jds, &fds_ok, &heading, &prime, &superkeys));
    assert!(!is_etnf(&bad_jds, &fds_ok, &heading, &prime, &superkeys));
    assert!(!is_etnf(&good_jds, &fds_bad, &heading, &prime, &superkeys));

    assert!(is_rfnf(&[(attr_set(["a"]), "c".to_string())]));
    assert!(!is_rfnf(&[
        (attr_set(["a"]), "c".to_string()),
        (attr_set(["a", "b"]), "c".to_string()),
    ]));

    assert!(keys_are_minimal(&[attr_set(["a", "b"])]));
    assert!(!keys_are_minimal(&[attr_set(["a"]), attr_set(["a", "b"])]));

    assert!(is_dknf(&[ConstraintKind::Domain, ConstraintKind::Key]));
    assert!(!is_dknf(&[
        ConstraintKind::Domain,
        ConstraintKind::Other("trigger".to_string())
    ]));
}

#[test]
fn nf2_nest_unnest_roundtrip_and_non_pnf_counterexample() {
    let mut r1 = BTreeMap::new();
    r1.insert("k".to_string(), "1".to_string());
    r1.insert("v".to_string(), "x".to_string());
    let mut r2 = BTreeMap::new();
    r2.insert("k".to_string(), "1".to_string());
    r2.insert("v".to_string(), "y".to_string());
    let mut r3 = BTreeMap::new();
    r3.insert("k".to_string(), "2".to_string());
    r3.insert("v".to_string(), "z".to_string());

    let nested = nest(&[r1.clone(), r2.clone(), r3.clone()], "k")
        .unwrap_or_else(|e| panic!("{e}"));
    // Key column is factored out of each nested payload row.
    assert!(!nested.groups["1"][0].contains_key("k"));
    let back = unnest(&nested);
    let mut expected = vec![r1.clone(), r2, r3];
    expected.sort();
    assert_eq!(back, expected);

    // Duplicate nested row under same key fails PNF.
    assert!(nest(&[r1.clone(), r1], "k").is_err());

    // Missing key column refuses as non-PNF witness.
    let mut bad = BTreeMap::new();
    bad.insert("v".to_string(), "x".to_string());
    assert!(nest(&[bad], "k").is_err());
}

#[test]
fn gyo_temporal_and_tsou_fischer() {
    let acyclic = vec![attr_set(["a", "b"]), attr_set(["b", "c"])];
    assert!(gyo_is_acyclic(&acyclic));
    let cyclic = vec![
        attr_set(["a", "b"]),
        attr_set(["b", "c"]),
        attr_set(["c", "a"]),
    ];
    assert!(!gyo_is_acyclic(&cyclic));

    assert!(temporal_6nf_ok(&[
        Interval { start: 0, end: 5 },
        Interval { start: 5, end: 10 },
    ]));
    assert!(!temporal_6nf_ok(&[
        Interval { start: 0, end: 6 },
        Interval { start: 5, end: 10 },
    ]));
    assert!(!temporal_6nf_ok(&[Interval { start: 5, end: 5 }]));

    // Local superkey check: R(a, b, c) with a -> b and b -> c splits into
    // (a, b) and (a, c); child (a, c) has local FD a -> c via closure, so a is
    // locally a superkey of (a, c) even though a alone is global too.
    let heading = attr_set(["s", "c", "i"]);
    let fds = vec![
        (attr_set(["s", "c"]), "i".to_string()),
        (attr_set(["i"]), "c".to_string()),
    ];
    let tree = tsou_fischer_tree(&heading, &fds, 4);
    assert_eq!(tree.split_determinant, Some(attr_set(["i"])));
    assert_eq!(tree.children.len(), 2);
    // Child (i, c) stops because i -> c makes i a local superkey of (i, c).
    assert!(tree.children[0].split_determinant.is_none());
}
