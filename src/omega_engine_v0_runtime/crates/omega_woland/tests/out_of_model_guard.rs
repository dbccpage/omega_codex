//! AuthorityEffect: None.

use std::collections::BTreeMap;

use omega_woland::out_of_model_guard::{
    guard_seat_gluing, guard_with_certificate_for_test, DomainDeclaration, DomainEvidence,
    EdgeEvidence, GuardedVerdict, GUARD_CODES,
};
use omega_woland::seat_cover::{
    glue_seat_replies, NoGlueCertificate, SeatCoverDeclaration, SeatGluing, SeatReply, SeatValues,
};

fn declaration() -> DomainDeclaration {
    DomainDeclaration::z2_sign_gauge(&[
        ("ferromagnetic", false),
        ("antiferromagnetic", true),
        ("same", false),
        ("differs", true),
    ])
}

fn edge(a: &str, b: &str, token: &str, flipped: bool) -> EdgeEvidence {
    EdgeEvidence {
        a: a.to_string(),
        b: b.to_string(),
        token: token.to_string(),
        flipped,
    }
}

fn evidence(text: &str, family: Option<&str>, edges: Option<Vec<EdgeEvidence>>) -> DomainEvidence {
    DomainEvidence {
        instance_text: text.to_string(),
        declared_family: family.map(str::to_string),
        edges,
    }
}

fn bits(pairs: &[(&str, u8)]) -> BTreeMap<String, u8> {
    pairs
        .iter()
        .map(|(point, bit)| ((*point).to_string(), *bit))
        .collect()
}

fn gauge_gluing(target: &[&str], seats: &[(&str, &[&str], &[(&str, u8)])]) -> SeatGluing {
    let contexts: Vec<(&str, &[&str])> = seats.iter().map(|(seat, points, _)| (*seat, *points)).collect();
    let decl = SeatCoverDeclaration::gauge(target, &contexts).expect("gauge declaration");
    let mut replies = Vec::new();
    for (seat, _, values) in seats {
        replies.push(SeatReply::gauge(seat, &bits(values), &decl).expect("gauge reply"));
    }
    glue_seat_replies(&decl, &replies)
        .expect("gauge glue")
        .verdict()
        .clone()
}

fn function_gluing() -> SeatGluing {
    let decl = SeatCoverDeclaration::function(&["a", "b"], &[("s", &["a", "b"])], &["0", "1"])
        .expect("function declaration");
    let raw = br#"{"schema_version":"omega.woland.seat-reply.v1","seat_id":"s","kind":"FUNCTION","values":[{"point":"a","value":"0"},{"point":"b","value":"0"}],"authority_effect":"None"}"#;
    let reply = SeatReply::parse(raw, &decl).expect("function reply");
    glue_seat_replies(&decl, &[reply])
        .expect("function glue")
        .verdict()
        .clone()
}

fn fitting_glue() -> SeatGluing {
    gauge_gluing(&["a", "b"], &[("s", &["a", "b"], &[("a", 0), ("b", 0)])])
}

fn z2_edge(a: &str, b: &str, token: &str, flipped: bool) -> Vec<EdgeEvidence> {
    vec![edge(a, b, token, flipped)]
}

#[test]
fn a_condorcet_control_is_never_accepted_whatever_the_extractor_claims() {
    let decl = declaration();
    let glue = fitting_glue();
    let text = "a beats b. b beats c. c beats a.";
    let expected = [
        (
            evidence(text, None, Some(z2_edge("a", "b", "ferromagnetic", false))),
            GuardedVerdict::Deferred {
                code: "OUT_OF_MODEL_FAMILY_UNDECLARED",
            },
        ),
        (
            evidence(text, Some("CONDORCET"), Some(z2_edge("a", "b", "ferromagnetic", false))),
            GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_FAMILY",
            },
        ),
        (
            evidence(text, Some("Z2_SIGN_GAUGE"), None),
            GuardedVerdict::Deferred {
                code: "OUT_OF_MODEL_NO_EVIDENCE",
            },
        ),
        (
            evidence(text, Some("Z2_SIGN_GAUGE"), Some(vec![])),
            GuardedVerdict::Deferred {
                code: "OUT_OF_MODEL_NO_EVIDENCE",
            },
        ),
        (
            evidence(text, Some("Z2_SIGN_GAUGE"), Some(z2_edge("a", "b", "beats", false))),
            GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_UNDECLARED_RELATION",
            },
        ),
        (
            evidence(text, Some("Z2_SIGN_GAUGE"), Some(z2_edge("a", "b", "ferromagnetic", false))),
            GuardedVerdict::Refused {
                code: "OUT_OF_MODEL_TOKEN_NOT_IN_TEXT",
            },
        ),
    ];
    let mismatches: Vec<_> = expected
        .into_iter()
        .filter(|(case, wanted)| guard_seat_gluing(&decl, case, &glue) != *wanted)
        .map(|(_, wanted)| wanted)
        .collect();
    assert_eq!(mismatches, Vec::<GuardedVerdict>::new());
}

#[test]
fn antiferromagnetic_does_not_witness_ferromagnetic() {
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "antiferromagnetic a b",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &fitting_glue(),
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_TOKEN_NOT_IN_TEXT",
        }
    );
}

#[test]
fn a_declared_bit_that_disagrees_with_the_edge_is_refused() {
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", true)),
        ),
        &fitting_glue(),
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_TOKEN_MISMATCH",
        }
    );
}

#[test]
fn an_endpoint_missing_from_the_text_is_refused() {
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &fitting_glue(),
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_UNKNOWN_POINT",
        }
    );
}

#[test]
fn an_in_domain_case_with_a_fitting_section_is_accepted() {
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &fitting_glue(),
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Accepted {
            global: BTreeMap::from([("a".to_string(), false), ("b".to_string(), false)]),
        }
    );
}

#[test]
fn a_glued_section_that_fails_an_edge_is_refused_not_accepted() {
    let glue = gauge_gluing(&["a", "b"], &[("s", &["a", "b"], &[("a", 0), ("b", 1)])]);
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &glue,
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Refused {
            code: "GUARD_SECTION_CONTRADICTS_EVIDENCE",
        }
    );
}

#[test]
fn a_function_glue_with_the_same_rendered_map_is_out_of_kind_and_the_gauge_glue_is_accepted() {
    let function_verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &function_gluing(),
    );
    let gauge_verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &fitting_glue(),
    );
    assert_eq!(
        function_verdict,
        GuardedVerdict::Refused {
            code: "OUT_OF_MODEL_SECTION_KIND",
        }
    );
    assert_eq!(
        gauge_verdict,
        GuardedVerdict::Accepted {
            global: BTreeMap::from([("a".to_string(), false), ("b".to_string(), false)]),
        }
    );
    assert_eq!(
        matches!(function_gluing(), SeatGluing::Glue { global: SeatValues::Function(_) }),
        true
    );
}

#[test]
fn an_ambiguous_gluing_is_deferred() {
    let glue = gauge_gluing(
        &["a", "b", "c"],
        &[("ab", &["a", "b"], &[("a", 0), ("b", 0)])],
    );
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b c ferromagnetic",
            Some("Z2_SIGN_GAUGE"),
            Some(z2_edge("a", "b", "ferromagnetic", false)),
        ),
        &glue,
    );
    assert_eq!(
        verdict,
        GuardedVerdict::Deferred {
            code: "GUARD_AMBIGUOUS",
        }
    );
}

#[test]
fn a_carrier_certificate_that_fails_replay_is_refused() {
    let glue = gauge_gluing(
        &["a", "b", "c"],
        &[
            ("ab", &["a", "b"], &[("a", 0), ("b", 0)]),
            ("ac", &["a", "c"], &[("a", 0), ("c", 0)]),
            ("bc", &["b", "c"], &[("b", 0), ("c", 1)]),
        ],
    );
    let case = evidence(
        "a b c same differs",
        Some("Z2_SIGN_GAUGE"),
        Some(vec![
            edge("a", "b", "same", false),
            edge("a", "c", "same", false),
            edge("b", "c", "differs", true),
        ]),
    );
    let verdict = guard_with_certificate_for_test(&declaration(), &case, &glue, &[1, 0, 0]);
    assert_eq!(
        verdict,
        GuardedVerdict::Refused {
            code: "GUARD_CARRIER_REPLAY_MISMATCH",
        }
    );
}

#[test]
fn a_seat_odd_cycle_on_a_solvable_path_is_a_disagreement_not_an_instance_obstruction() {
    let glue = gauge_gluing(
        &["a", "b", "c"],
        &[
            ("ab", &["a", "b"], &[("a", 0), ("b", 0)]),
            ("ac", &["a", "c"], &[("a", 0), ("c", 1)]),
            ("bc", &["b", "c"], &[("b", 0), ("c", 0)]),
        ],
    );
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b c same",
            Some("Z2_SIGN_GAUGE"),
            Some(vec![
                edge("a", "b", "same", false),
                edge("b", "c", "same", false),
            ]),
        ),
        &glue,
    );
    assert_eq!(
        verdict,
        GuardedVerdict::SeatsDisagree {
            seats: NoGlueCertificate::OddCycle {
                nerve_edges: vec![
                    ("ab".to_string(), "ac".to_string()),
                    ("ab".to_string(), "bc".to_string()),
                    ("ac".to_string(), "bc".to_string()),
                ],
                overlap_difference: vec![0, 0, 1],
                even_subgraph: vec![1, 1, 1],
            },
        }
    );
}

#[test]
fn an_odd_sign_triangle_is_an_instance_obstruction_with_a_carrier_certificate() {
    let glue = gauge_gluing(
        &["a", "b", "c"],
        &[
            ("ab", &["a", "b"], &[("a", 0), ("b", 0)]),
            ("ac", &["a", "c"], &[("a", 0), ("c", 0)]),
            ("bc", &["b", "c"], &[("b", 0), ("c", 1)]),
        ],
    );
    let verdict = guard_seat_gluing(
        &declaration(),
        &evidence(
            "a b c same differs",
            Some("Z2_SIGN_GAUGE"),
            Some(vec![
                edge("a", "b", "same", false),
                edge("a", "c", "same", false),
                edge("b", "c", "differs", true),
            ]),
        ),
        &glue,
    );
    let SeatGluing::NoGlue(seats) = glue else {
        panic!("triangle seats glued");
    };
    assert_eq!(
        verdict,
        GuardedVerdict::InstanceObstructed {
            carrier: omega_woland::out_of_model_guard::CarrierParityCertificate {
                edges: vec![
                    ("a".to_string(), "b".to_string()),
                    ("a".to_string(), "c".to_string()),
                    ("b".to_string(), "c".to_string()),
                ],
                signs: vec![0, 0, 1],
                even_subgraph: vec![1, 1, 1],
            },
            seats,
        }
    );
}

#[test]
fn the_guard_code_set_is_closed() {
    assert_eq!(
        GUARD_CODES,
        [
            "OUT_OF_MODEL_FAMILY_UNDECLARED",
            "OUT_OF_MODEL_FAMILY",
            "OUT_OF_MODEL_NO_EVIDENCE",
            "OUT_OF_MODEL_UNDECLARED_RELATION",
            "OUT_OF_MODEL_TOKEN_NOT_IN_TEXT",
            "OUT_OF_MODEL_TOKEN_MISMATCH",
            "OUT_OF_MODEL_UNKNOWN_POINT",
            "OUT_OF_MODEL_SECTION_KIND",
            "GUARD_SECTION_CONTRADICTS_EVIDENCE",
            "GUARD_AMBIGUOUS",
            "GUARD_CARRIER_REPLAY_MISMATCH",
        ]
    );
}
