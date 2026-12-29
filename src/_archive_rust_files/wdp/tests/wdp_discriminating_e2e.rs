//! Milestone 5 WDP End-to-End Discriminating Test.
//!
//! Executes the unified running discriminating example `(x, y)` from public input to receipt
//! across `genesis_report_runtime`, `question_preserving_encoding`, `presheaf`,
//! `engine_obstruction`, `coda::pipeline`, and `authority_gap`, including:
//! 1. Valid anchored/repaired `(x, y)` passing end-to-end with deterministic replay;
//! 2. Altered adversarial `(x, y)` preserving `R(x) = R(y)` while changing `A(x) != A(y)`
//!    even with regenerated superficial metadata (fresh IDs, updated `request_sha256`,
//!    forged `Decision::Decoder`, `fda_license_granted = true`, recomputed `AuthorityPacket`
//!    hashes), failing closed for the mathematical collision / exactness reasons;
//! 3. Explicit refusals: `DER-52` 3-window parity frustration (`SheafGluingObstruction` +
//!    non-zero `DualWitnessCertificate` / `Gamma2`) and `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`,
//!    plus cross-language concrete refusal parity checks matching `CosmosSpineChecks.lean`.

use std::collections::{BTreeMap, BTreeSet};

use engine_category_theory::finite_report_query::{ReportQueryDecision, ReportQueryRefusal};
use engine_category_theory::finite_section_separation::{
    SectionRecord, SeparationOutcome, SeparationRefusal,
};
use engine_functional::gamma2::Gamma2Functional;
use engine_wdp::authority_gap::{
    evaluate_exactness_fraud_criterion, Attestation, AuthorityPacket, Institution, ObserverPacket,
    Proposal, Residual, Terminal, TerminalStatus, TraceRecord,
};
use engine_wdp::coda::layer3_cs::Layer3Cs;
use engine_wdp::coda::layer4_cs_q::Layer4CsQ;
use engine_wdp::coda::pipeline::{evaluate_coda_pipeline, evaluate_coda_pipeline_with_grant};
use engine_wdp::coda::types::{
    ExternalAuthorityGrant, FirewallDecision, LayerId, ProblemInstance, ResidualPair, TerminalKind,
};
use engine_wdp::genesis_primitive_execution::PrimitiveEvent;
use engine_wdp::genesis_questions::{Answer, ProtectedQuestion, Question};
use engine_wdp::genesis_report_runtime::{
    evaluate, request_sha256, source_sha256, verify, Decision, Fact, GlobalRequest, NamedHistory,
    RepairAllowance, Request, REQUEST_SCHEMA,
};
use engine_wdp::obstruction::{solve_exact_potential, Cochain1};
use engine_wdp::presheaf::{
    solve_observer_descent, verify_descent_receipt, verify_global_report, CoveringSieve,
    LocalReportSection,
};
use engine_wdp::question_preserving_encoding::{
    check as check_qpe, encode_cochain, parse_cochain, verify_cochain, Refusal as QpeRefusal, Task,
};
use engine_wdp::types::rint as q;
use engine_wdp::FiniteComplex;
use num_traits::Zero;
use serde_json::json;

fn history_x(id: &str) -> NamedHistory {
    // x: literal `<>` seed only -> HasDatum("datum_y") = false
    NamedHistory {
        id: id.into(),
        events: vec![PrimitiveEvent::Supply { token: "<>".into() }],
    }
}

fn history_y(id: &str) -> NamedHistory {
    // y: literal `<>` seed + admitted datum -> HasDatum("datum_y") = true
    NamedHistory {
        id: id.into(),
        events: vec![
            PrimitiveEvent::Supply { token: "<>".into() },
            PrimitiveEvent::AdmitDatum {
                token: "datum_y".into(),
            },
        ],
    }
}

fn build_genesis_request(
    histories: Vec<NamedHistory>,
    report: Vec<String>,
    observed_columns: Vec<usize>,
    contexts: BTreeSet<u64>,
    cover: Vec<u64>,
    locals: Vec<usize>,
) -> Request {
    Request {
        schema_version: REQUEST_SCHEMA.into(),
        source_sha256: source_sha256(),
        histories,
        questions: vec![
            ProtectedQuestion {
                id: "has_datum_y".into(),
                question: Question::HasDatum("datum_y".into()),
            },
            ProtectedQuestion {
                id: "has_absent_z".into(),
                question: Question::HasDatum("absent_z".into()),
            },
        ],
        continuations: vec![NamedHistory {
            id: "now".into(),
            events: vec![],
        }],
        report,
        global: Some(GlobalRequest {
            observed_columns,
            contexts,
            cover,
            locals,
            fact_column: 1,
            work_limit: 1_000_000,
        }),
        repair: Some(RepairAllowance {
            max_steps: 16,
            max_pair_checks: 10_000,
        }),
    }
}

fn triangle_complex() -> FiniteComplex {
    let vertices = BTreeSet::from(["v0".to_string(), "v1".to_string(), "v2".to_string()]);
    let edges = vec![
        ("v0".to_string(), "v1".to_string()),
        ("v1".to_string(), "v2".to_string()),
        ("v2".to_string(), "v0".to_string()),
    ];
    FiniteComplex::new(vertices, edges, vec![("v0".into(), "v1".into(), "v2".into())]).unwrap()
}

fn triangle_d0_matrix() -> Vec<Vec<num_rational::BigRational>> {
    // Edge order: (v0,v1), (v1,v2), (v2,v0) on vertices [v0, v1, v2]
    vec![
        vec![q(-1), q(1), q(0)],
        vec![q(0), q(-1), q(1)],
        vec![q(1), q(0), q(-1)],
    ]
}

fn anchored_coda_problem(problem_id: &str) -> ProblemInstance {
    let mut p = ProblemInstance::new(problem_id);
    p.raw_data = "running_pair_anchored".into();
    p.candidate_sieve = vec!["anchored_x_y".into()];
    p.coarse_profile = vec![0, 1];
    p.fine_profile = vec![0, 1];
    p.projection_map = BTreeMap::from([(0, 0), (1, 1)]);
    // C^0 vertex anchor differentiates x=[0,0,0] and y=[1,1,1]
    p.local_sections = BTreeMap::from([
        ("hist_x".to_string(), vec![q(0), q(0), q(0)]),
        ("hist_y".to_string(), vec![q(1), q(1), q(1)]),
    ]);
    p.d0 = triangle_d0_matrix();
    p.d1 = vec![vec![q(1), q(1), q(1)]];
    // d0 * [0,0,0] = [0,0,0] and d0 * [1,1,1] = [0,0,0]
    p.defect_cochain = vec![q(0), q(0), q(0)];
    p
}

fn three_window_sieve() -> CoveringSieve {
    let carrier = BTreeSet::from(["x0".to_string(), "x1".to_string(), "x2".to_string()]);
    let contexts = BTreeMap::from([
        (
            "W01".to_string(),
            BTreeSet::from(["x0".to_string(), "x1".to_string()]),
        ),
        (
            "W12".to_string(),
            BTreeSet::from(["x1".to_string(), "x2".to_string()]),
        ),
        (
            "W20".to_string(),
            BTreeSet::from(["x2".to_string(), "x0".to_string()]),
        ),
    ]);
    CoveringSieve::new(carrier, contexts).unwrap()
}

fn bound_authority_packet(
    proposal_id: &str,
    generator_id: &str,
    decider_id: &str,
    residual: Residual,
    claims_exactness: bool,
    status: TerminalStatus,
    replay_digest: Option<String>,
) -> AuthorityPacket {
    let proposal = Proposal {
        proposal_id: proposal_id.to_string(),
        generator_id: generator_id.to_string(),
        payload: "anchored_x_y_witness".to_string(),
        context: "WDP-E2E-discriminating-pair".to_string(),
    };
    let trace = TraceRecord::create(
        format!("trace_{proposal_id}"),
        vec![
            "genesis_report_runtime::evaluate".into(),
            "question_preserving_encoding::verify_cochain".into(),
            "coda::pipeline::evaluate_coda_pipeline_with_grant".into(),
        ],
        vec!["engine_wdp".into()],
        vec!["hist_x".into(), "hist_y".into()],
        Some(&proposal),
    );
    let observer = ObserverPacket {
        carrier: "C0_vertex_anchored_triangle".into(),
        local_states: vec!["hist_x:[0,0,0]".into(), "hist_y:[1,1,1]".into()],
        comparisons: vec!["l1_distance=3".into()],
        defects: residual.refusal_reasons.clone(),
        admissible_repairs: vec!["anchor_c0_value_at_zero".into()],
        gauge: "l1_quotient".into(),
        closure_diagnostics: vec!["d1*d0=0".into()],
    };
    let terminal = Terminal {
        status,
        decider_id: decider_id.to_string(),
        is_human_or_delegated_body: true,
        justification: "replayed against source-bound WDP verifier".into(),
        claims_exactness,
        tolerated_defect_mass: q(0),
        tolerated_unverified_scope: vec![],
        tolerated_refusal_reasons: vec![],
    };
    let institution = Institution {
        entity_id: "anomalon_review_board".into(),
        governing_jurisdiction: "declared_finite_terms".into(),
        accountable_officer: "officer_human".into(),
        appeal_path: "review_tribunal".into(),
    };
    let attestation = Attestation {
        descent_executed: true,
        verification_hash: String::new(),
        replay_receipt: replay_digest,
    };
    let mut packet = AuthorityPacket {
        proposal,
        trace,
        observer,
        residual,
        terminal,
        attestation,
        institution,
    };
    packet.attestation.verification_hash = packet.compute_binding_hash();
    packet
}

#[test]
fn valid_repaired_anchored_pair_passes_end_to_end_with_deterministic_replay() {
    // 1. Genesis runtime: separated `Fact` report distinguishes x (no datum) from y (has datum_y)
    let valid_req = build_genesis_request(
        vec![history_x("hist_x"), history_y("hist_y")],
        vec!["fact_0".into(), "fact_1".into()],
        vec![1, 2],
        BTreeSet::from([0, 1, 2, 3]),
        vec![1, 2],
        vec![0, 0],
    );
    let genesis_res = evaluate(&valid_req).expect("valid genesis request evaluates");
    assert_eq!(genesis_res.request_sha256, request_sha256(&valid_req).unwrap());
    assert_eq!(
        genesis_res.answers,
        vec![
            vec![
                Answer::Boolean(true),
                Answer::Boolean(false),
                Answer::Boolean(false),
            ],
            vec![
                Answer::Boolean(true),
                Answer::Boolean(true),
                Answer::Boolean(false),
            ],
        ]
    );
    assert!(matches!(
        genesis_res.report,
        Decision::Decoder { ref entries }
            if entries == &vec![
                ("fact_0".into(), vec![Answer::Boolean(true), Answer::Boolean(false), Answer::Boolean(false)]),
                ("fact_1".into(), vec![Answer::Boolean(true), Answer::Boolean(true), Answer::Boolean(false)]),
            ]
    ));
    assert_eq!(
        genesis_res.global.as_ref().unwrap().fact,
        Fact::Certified {
            answer: Answer::Boolean(false)
        }
    );
    verify(&valid_req, &genesis_res).expect("source-bound genesis replay passes");

    // 2. Transport (x, y) onto C^0 via question_preserving_encoding:
    // x = [0, 0, 0] for value_at_zero = 0 (f_x = 0, derivative [0, 0]);
    // y = [1, 1, 1] for value_at_zero = 1 (f_y = 1 + t + t^2, derivative [1, 2], same edges [0, 0, 0]).
    let task_x = Task {
        derivative: [0, 0],
        value_at_zero: 0,
    };
    let task_y = Task {
        derivative: [1, 2],
        value_at_zero: 1,
    };
    let rep_x = encode_cochain(task_x, [0, 0, 0]).unwrap();
    let rep_y = encode_cochain(task_y, [1, 1, 1]).unwrap();
    assert_eq!(rep_x.edges, [0, 0, 0]);
    assert_eq!(rep_y.edges, [0, 0, 0]);
    assert_ne!(rep_x.anchor, rep_y.anchor);
    assert_eq!(
        verify_cochain(task_x, &serde_json::to_string(&rep_x).unwrap()),
        Ok(true)
    );
    assert_eq!(
        verify_cochain(task_y, &serde_json::to_string(&rep_y).unwrap()),
        Ok(true)
    );

    // 3. Presheaf gluing on the consistent 3-window cover
    let sieve = three_window_sieve();
    let consistent_sections = vec![
        LocalReportSection::new(
            "W01".into(),
            BTreeMap::from([("x0".into(), "0".into()), ("x1".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W12".into(),
            BTreeMap::from([("x1".into(), "0".into()), ("x2".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W20".into(),
            BTreeMap::from([("x2".into(), "0".into()), ("x0".into(), "0".into())]),
        ),
    ];
    let descent = solve_observer_descent(&sieve, &consistent_sections).unwrap();
    assert!(descent.is_compatible);
    assert!(descent.obstruction.is_none());
    let global_sec = descent.global_section.as_ref().unwrap();
    assert!(verify_global_report(&sieve, &consistent_sections, global_sec).unwrap());
    assert!(verify_descent_receipt(&descent).unwrap());

    // 4. Cochain obstruction / exactness certificate verification (Phi_1 = 0)
    let complex = triangle_complex();
    let exact_h = Cochain1 {
        values: BTreeMap::from([
            (("v0".into(), "v1".into()), q(0)),
            (("v1".into(), "v2".into()), q(0)),
            (("v2".into(), "v0".into()), q(0)),
        ]),
    };
    let cert = solve_exact_potential(&complex, &exact_h).unwrap();
    assert!(cert.is_exact);
    assert!(cert.phi1_value.is_zero());
    cert.verify(&complex, &exact_h, None).unwrap();

    // 5. CODA 9-stage pipeline: zero defect + anchored separation routes to ClosedResidual (never Authorized)
    let coda_problem = anchored_coda_problem("wdp_e2e_valid_xy");
    let coda_out_1 = evaluate_coda_pipeline_with_grant(&coda_problem, None);
    let coda_out_2 = evaluate_coda_pipeline_with_grant(&coda_problem, None);
    assert_eq!(coda_out_1, coda_out_2);
    assert_eq!(coda_out_1.terminal_kind, TerminalKind::ClosedResidual);
    assert_eq!(
        coda_out_1.firewall_decision,
        FirewallDecision::RouteClosedResidual
    );
    assert_eq!(
        coda_out_1.residual_pair,
        Some(ResidualPair::new(q(0), q(0)))
    );
    assert!(coda_out_1.authority_token.is_none());
    assert!(coda_out_1.layer_records.iter().all(|r| r.succeeded));

    // 6. AuthorityGap 7-layer binding check
    let valid_packet = bound_authority_packet(
        "prop_valid_xy",
        "agent_proposer",
        "officer_human",
        Residual {
            defect_mass: q(0),
            unverified_scope: vec![],
            refusal_reasons: vec![],
        },
        true,
        TerminalStatus::AuthorizedUnderObserver,
        Some(coda_out_1.evidence_digest.clone()),
    );
    let (ok, msg) = evaluate_exactness_fraud_criterion(&valid_packet);
    assert!(ok, "valid packet should pass structural check: {msg}");
}

#[test]
fn altered_adversarial_same_report_with_regenerated_metadata_is_rejected() {
    // Preserve collapsed report R(x) = R(y) while changing A(x) != A(y),
    // AND regenerate superficial metadata (fresh IDs, recomputed request_sha256,
    // forged Decoder decision, fresh candidate_sieve, fda_license_granted = true,
    // recomputed AuthorityPacket hashes).

    // 1. Genesis runtime: R(x) = R(y) = "forgotten", A(x) = false != true = A(y)
    let altered_req = build_genesis_request(
        vec![
            history_x("fresh_candidate_x_v2"),
            history_y("fresh_candidate_y_v2"),
        ],
        vec!["forgotten".into(), "forgotten".into()],
        // Observe only collapsed columns (availability=true, absent_z=false for both x and y)
        vec![0, 2],
        BTreeSet::from([0, 1, 2, 3]),
        vec![1, 2],
        vec![0, 0],
    );
    let altered_eval = evaluate(&altered_req).expect("evaluation produces collision decision");
    // Recomputed superficial metadata matches the altered request, yet the mathematical collision remains:
    assert_eq!(
        altered_eval.request_sha256,
        request_sha256(&altered_req).unwrap()
    );
    assert_eq!(
        altered_eval.report,
        Decision::Collision {
            first: 0,
            second: 1,
            report: "forgotten".into(),
            first_answer: vec![
                Answer::Boolean(true),
                Answer::Boolean(false),
                Answer::Boolean(false),
            ],
            second_answer: vec![
                Answer::Boolean(true),
                Answer::Boolean(true),
                Answer::Boolean(false),
            ],
        }
    );
    assert_eq!(
        altered_eval.global.as_ref().unwrap().fact,
        Fact::Undetermined {
            first: 0,
            second: 1
        }
    );
    // Even with repair steps computed, global_rechecks still replay the original collapsed report:
    for recheck in &altered_eval.repair.as_ref().unwrap().global_rechecks {
        assert_eq!(
            recheck.as_ref().unwrap().fact,
            Fact::Undetermined {
                first: 0,
                second: 1
            }
        );
    }

    // Adversary forges a ResultPacket claiming Decision::Decoder while keeping regenerated request_sha256
    let mut forged_decoder_packet = altered_eval.clone();
    forged_decoder_packet.report = Decision::Decoder {
        entries: vec![(
            "forgotten".into(),
            vec![
                Answer::Boolean(true),
                Answer::Boolean(false),
                Answer::Boolean(false),
            ],
        )],
    };
    let err = verify(&altered_req, &forged_decoder_packet).unwrap_err();
    assert_eq!(err.code, "CANDIDATE");

    // 2. Question-preserving encoding: R(x) = R(y) = edges([0, 0, 0]), Gamma_2 = 0,
    //    yet y = [1, 1, 1] fails check for Task(value_at_zero = 0).
    let task_zero = Task {
        derivative: [0, 0],
        value_at_zero: 0,
    };
    let wire_y_under_task_zero =
        serde_json::to_string(&encode_cochain(task_zero, [1, 1, 1]).unwrap()).unwrap();
    assert_eq!(
        Gamma2Functional::checked_face([0, 0, 0]).unwrap(),
        0,
        "edges are closed, so closure alone cannot distinguish x from y"
    );
    assert_eq!(
        verify_cochain(task_zero, &wire_y_under_task_zero),
        Ok(false)
    );
    assert_eq!(check_qpe(task_zero, [1, 1, 1]), Ok(false));

    // Adversary alters task metadata in wire JSON to value_at_zero = 1 while verifier expects task_zero:
    let mut tampered_wire: serde_json::Value =
        serde_json::from_str(&wire_y_under_task_zero).unwrap();
    tampered_wire["task"]["value_at_zero"] = json!(1);
    assert_eq!(
        verify_cochain(task_zero, &tampered_wire.to_string()),
        Err(QpeRefusal::TaskMismatch)
    );

    // 3. CODA Layer 3 report-query contract, Layer 4 declared separation, and full CODA pipeline
    let (rec3, out3) = Layer3Cs::evaluate_report_query(
        &["hist_x", "hist_y"],
        &["forgotten"],
        &[false, true],
        &[("hist_x", "forgotten"), ("hist_y", "forgotten")],
        &[("hist_x", false), ("hist_y", true)],
    );
    assert!(!rec3.succeeded);
    assert!(matches!(
        out3,
        Ok(ReportQueryDecision::Collision(ref c))
            if c.first == "hist_x" && c.second == "hist_y" && c.report == "forgotten"
    ));

    let sec_x = SectionRecord::new(
        "hist_x".to_string(),
        &["e01", "e12", "e20"],
        &[("e01", q(0)), ("e12", q(0)), ("e20", q(0))],
    )
    .unwrap();
    let sec_y = SectionRecord::new(
        "hist_y".to_string(),
        &["e01", "e12", "e20"],
        &[("e01", q(0)), ("e12", q(0)), ("e20", q(0))],
    )
    .unwrap();
    let (rec4, out4) = Layer4CsQ::evaluate_declared_separation(
        &[sec_x, sec_y],
        &["e01", "e12", "e20"],
        &[("e01", q(1)), ("e12", q(1)), ("e20", q(1))],
        &[vec!["hist_x".into()], vec!["hist_y".into()]],
    );
    assert!(!rec4.succeeded);
    assert!(matches!(
        out4,
        Ok(SeparationOutcome::ZeroCollision { .. })
    ));

    // Full CODA pipeline with unanchored equal local sections [0, 0, 0] and regenerated metadata
    // (`problem_id`, `candidate_sieve`, `fda_license_granted = true`):
    let mut unanchored_problem = ProblemInstance::new("wdp_e2e_adversarial_regen_v99");
    unanchored_problem.raw_data = "regenerated_wrapper_metadata".into();
    unanchored_problem.candidate_sieve = vec!["regenerated_cand_01".into()];
    unanchored_problem.coarse_profile = vec![0];
    unanchored_problem.fine_profile = vec![0, 1];
    unanchored_problem.projection_map = BTreeMap::from([(0, 0), (1, 0)]);
    unanchored_problem.local_sections = BTreeMap::from([
        ("hist_x".to_string(), vec![q(0), q(0), q(0)]),
        ("hist_y".to_string(), vec![q(0), q(0), q(0)]),
    ]);
    unanchored_problem.d0 = triangle_d0_matrix();
    unanchored_problem.d1 = vec![vec![q(1), q(1), q(1)]];
    unanchored_problem.defect_cochain = vec![q(0), q(0), q(0)];
    unanchored_problem.fda_license_granted = true;

    let coda_refused = evaluate_coda_pipeline_with_grant(&unanchored_problem, None);
    assert_eq!(coda_refused.terminal_kind, TerminalKind::Refused);
    assert_eq!(coda_refused.firewall_decision, FirewallDecision::RouteRefused);
    assert!(coda_refused.authority_token.is_none());
    let layer4_rec = coda_refused
        .layer_records
        .iter()
        .find(|r| r.layer_id == LayerId::CS_Q)
        .expect("CS_Q record present");
    assert!(!layer4_rec.succeeded);
    assert!(
        layer4_rec.diagnostic_message.contains("colliding sections"),
        "expected collision refusal, got: {}",
        layer4_rec.diagnostic_message
    );

    // 4. AuthorityGap: even if all trace & binding hashes are freshly recomputed over a non-zero
    //    collision residual (or self-critique), ExactnessFraudCriterion refuses authorization.
    let fraudulent_packet = bound_authority_packet(
        "prop_regen_999",
        "agent_proposer",
        "officer_human",
        Residual {
            defect_mass: q(1),
            unverified_scope: vec![],
            refusal_reasons: vec!["Collision(hist_x, hist_y)".into()],
        },
        true,
        TerminalStatus::AuthorizedUnderObserver,
        Some(coda_refused.evidence_digest),
    );
    let (ok, msg) = evaluate_exactness_fraud_criterion(&fraudulent_packet);
    assert!(!ok);
    assert!(msg.contains("Exactness fraud violation"));

    let self_critique_packet = bound_authority_packet(
        "prop_self_999",
        "agent_proposer",
        "agent_proposer",
        Residual {
            defect_mass: q(0),
            unverified_scope: vec![],
            refusal_reasons: vec![],
        },
        true,
        TerminalStatus::AuthorizedUnderObserver,
        Some("replay_digest".into()),
    );
    let (ok_self, msg_self) = evaluate_exactness_fraud_criterion(&self_critique_packet);
    assert!(!ok_self);
    assert!(msg_self.contains("Self-Critique Non-Authority Violation"));
}

#[test]
fn explicit_refusals_der52_three_window_frustration_and_external_grant() {
    // 1. DER-52 3-window overlap frustration (matches Lean `three_window_frustrated_parity_obstruction`
    //    and `speckerTarget = (false, false, true)` on windows [0,1], [1,2], [2,0]).
    let sieve = three_window_sieve();
    let frustrated_sections = vec![
        LocalReportSection::new(
            "W01".into(),
            BTreeMap::from([("x0".into(), "0".into()), ("x1".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W12".into(),
            BTreeMap::from([("x1".into(), "0".into()), ("x2".into(), "0".into())]),
        ),
        LocalReportSection::new(
            "W20".into(),
            BTreeMap::from([("x2".into(), "0".into()), ("x0".into(), "1".into())]),
        ),
    ];
    let descent = solve_observer_descent(&sieve, &frustrated_sections).unwrap();
    assert!(!descent.is_compatible);
    assert!(descent.global_section.is_none());
    let obs = descent.obstruction.as_ref().expect("obstruction present");
    assert_eq!(obs.point, "x0");
    assert_eq!(obs.value_i, "0");
    assert_eq!(obs.value_j, "1");
    assert!(verify_descent_receipt(&descent).unwrap());

    // Forging `is_compatible = true` on the obstructed receipt is rejected by `verify_descent_receipt`
    let mut forged_descent = descent.clone();
    forged_descent.is_compatible = true;
    forged_descent.obstruction = None;
    forged_descent.global_section = Some(BTreeMap::from([
        ("x0".into(), "0".into()),
        ("x1".into(), "0".into()),
        ("x2".into(), "0".into()),
    ]));
    assert!(!verify_descent_receipt(&forged_descent).unwrap());

    // 2. Non-zero DualWitnessCertificate (Phi_1 = 1) + Gamma_2 = 1 on the 3-window cycle
    let complex = triangle_complex();
    let frustrated_h = Cochain1 {
        values: BTreeMap::from([
            (("v0".into(), "v1".into()), q(0)),
            (("v1".into(), "v2".into()), q(0)),
            (("v2".into(), "v0".into()), q(1)),
        ]),
    };
    let dual_cert = solve_exact_potential(&complex, &frustrated_h).unwrap();
    assert!(!dual_cert.is_exact);
    assert_eq!(dual_cert.phi1_value, q(1));
    assert_eq!(
        dual_cert.dual_witness_c1.values,
        BTreeMap::from([
            (("v0".into(), "v1".into()), q(1)),
            (("v1".into(), "v2".into()), q(1)),
            (("v2".into(), "v0".into()), q(1)),
        ])
    );
    dual_cert.verify(&complex, &frustrated_h, None).unwrap();

    // Feed the frustrated 3-window cochain into CODA 9-stage pipeline
    let mut frustrated_coda = anchored_coda_problem("der52_three_window_frustration");
    frustrated_coda.defect_cochain = vec![q(0), q(0), q(1)];
    let frustrated_out = evaluate_coda_pipeline(&frustrated_coda);
    assert_eq!(frustrated_out.terminal_kind, TerminalKind::Refused);
    assert_eq!(
        frustrated_out.firewall_decision,
        FirewallDecision::RouteRefused
    );
    assert_eq!(
        frustrated_out.residual_pair,
        Some(ResidualPair::new(q(1), q(1)))
    );
    let dw = frustrated_out.dual_witness.as_ref().expect("dual witness emitted");
    assert_eq!(dw.pairing_value, q(1));
    assert_eq!(dw.vector, vec![q(1), q(1), q(1)]);

    // 3. Unauthorized external grant refusal: `EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`
    let valid_problem = anchored_coda_problem("external_grant_refusal_check");
    let untrusted_grant = ExternalAuthorityGrant {
        grant_id: "grant_forged_001".into(),
        signature_hex: "deadbeef".repeat(8),
        grantee: "agent_alpha".into(),
    };
    let grant_out = evaluate_coda_pipeline_with_grant(&valid_problem, Some(&untrusted_grant));
    assert_eq!(grant_out.terminal_kind, TerminalKind::Refused);
    assert_eq!(grant_out.firewall_decision, FirewallDecision::RouteRefused);
    assert!(grant_out.authority_token.is_none());
    let fda_rec = grant_out
        .layer_records
        .iter()
        .find(|r| r.layer_id == LayerId::FDA)
        .expect("FDA record present");
    assert!(!fda_rec.succeeded);
    assert_eq!(fda_rec.diagnostic_message, "EXTERNAL_GRANT_VERIFIER_UNAVAILABLE");

    // 4. Additional cross-language refusal parity checks (§3.3(2))
    let mut non_closed = encode_cochain(
        Task {
            derivative: [0, 0],
            value_at_zero: 0,
        },
        [0, 0, 0],
    )
    .unwrap();
    non_closed.edges = [0, 0, 1];
    assert_eq!(
        parse_cochain(
            Task {
                derivative: [0, 0],
                value_at_zero: 0,
            },
            &serde_json::to_string(&non_closed).unwrap()
        ),
        Err(QpeRefusal::NonClosedReport)
    );

    let (_, rq_refusal) = Layer3Cs::evaluate_report_query(
        &[0, 1],
        &["p"],
        &[10],
        &[(0, "p"), (1, "p"), (99, "p")],
        &[(0, 10), (1, 10)],
    );
    assert!(matches!(
        rq_refusal,
        Err(ReportQueryRefusal::ExtraneousAssignment { .. })
    ));

    let r0 = SectionRecord::new("a".into(), &["x"], &[("x", q(0))]).unwrap();
    let r1 = SectionRecord::new("b".into(), &["x"], &[("x", q(1))]).unwrap();
    let (_, sep_refusal) = Layer4CsQ::evaluate_declared_separation(
        &[r0, r1],
        &["x"],
        &[("x", q(1))],
        &[vec!["a".into(), "b".into()]],
    );
    assert!(matches!(
        sep_refusal,
        Err(SeparationRefusal::IdentificationNotZero { .. })
    ));
}

#[test]
fn cosmos_spine_checks_cross_language_parity() {
    // 1. Pre-Genesis frame & singleton parity (matches `CosmosSpineChecks.pregenesis_frame_parity`
    //    and `engine_wdp::paper_derivation_controls::pregenesis_owe05_slice`).
    //    In `genesis_report_runtime`, a literal `<>` (`[0x3C, 0x3E]`) prefix is required;
    //    malformed `"<?"` (`[0x3C, 0x3F]`) is refused with `ADMISSION` / `MissingLiteralRoot`,
    //    and singleton `[false]` (`history_x`) vs `[false, true]` (`history_y`) splits answers.
    assert_eq!(std::str::from_utf8(&[0x3C, 0x3E]).unwrap(), "<>");
    let bad_frame = std::str::from_utf8(&[0x3C, 0x3F]).unwrap();
    assert_eq!(bad_frame, "<?");
    let malformed_req = build_genesis_request(
        vec![NamedHistory {
            id: "bad_frame".into(),
            events: vec![PrimitiveEvent::Supply {
                token: bad_frame.into(),
            }],
        }],
        vec!["r0".into()],
        vec![0, 2],
        BTreeSet::from([0, 1, 2, 3]),
        vec![1, 2],
        vec![0, 0],
    );
    assert_eq!(evaluate(&malformed_req).unwrap_err().code, "ADMISSION");

    // 2. WDP unanchored `(x, y)` collision, `d1 * d0 = 0`, and `nonClosedEdge = (0, 0, 1)`
    //    (matches `CosmosSpineChecks.wdp_running_pair_and_lift_refusal` & `d1_comp_d0_eq_zero`).
    let d0 = triangle_d0_matrix();
    let d1 = [q(1), q(1), q(1)];
    // Verify d1 * d0 = 0 on every column (and every C^0 vector v)
    for col in 0..3 {
        let comp: num_rational::BigRational = (0..3).map(|row| &d1[row] * &d0[row][col]).sum();
        assert!(comp.is_zero(), "d1 * d0 must vanish on column {col}");
    }
    // Check x = [0, 0, 0] vs y = [1, 1, 1] under d0Triangle: identical C^1 = [0, 0, 0],
    // distinct value_at_zero (0 vs 1), and non-factorization via Layer3Cs::evaluate_report_query.
    let d0_of = |v: [i64; 3]| -> [i64; 3] { [v[1] - v[0], v[2] - v[1], v[0] - v[2]] };
    assert_eq!(d0_of([0, 0, 0]), [0, 0, 0]);
    assert_eq!(d0_of([1, 1, 1]), [0, 0, 0]);
    let (_, q_out) = Layer3Cs::evaluate_report_query(
        &["cochainX", "cochainY"],
        &[[0i64, 0, 0]],
        &[0i64, 1],
        &[("cochainX", [0, 0, 0]), ("cochainY", [0, 0, 0])],
        &[("cochainX", 0), ("cochainY", 1)],
    );
    assert!(matches!(q_out, Ok(ReportQueryDecision::Collision(_))));

    // nonClosedEdge = (0, 0, 1): d1 = 1, dualDot([1, 1, 1], [0, 0, 1]) = 1, and
    // dualDot([1, 1, 1], d0(v)) = 0 for all v (already verified by d1 * d0 = 0 since d1 = [1, 1, 1]).
    assert_eq!(Gamma2Functional::checked_face([0, 0, 1]).unwrap(), 1);
    let complex = triangle_complex();
    let non_closed_h = Cochain1 {
        values: BTreeMap::from([
            (("v0".into(), "v1".into()), q(0)),
            (("v1".into(), "v2".into()), q(0)),
            (("v2".into(), "v0".into()), q(1)),
        ]),
    };
    let cert = solve_exact_potential(&complex, &non_closed_h).unwrap();
    assert_eq!(cert.phi1_value, q(1));
    assert_eq!(
        cert.dual_witness_c1.values,
        BTreeMap::from([
            (("v0".into(), "v1".into()), q(1)),
            (("v1".into(), "v2".into()), q(1)),
            (("v2".into(), "v0".into()), q(1)),
        ])
    );

    // 3. U1 BypassContact running pair: `live` (flag=false, Answered=true) vs `servo`
    //    (flag=true, Answered=false) share identical `.original` reading (`false`),
    //    so original-only report collides while adding `bypass_flag` separates them.
    let (rec_orig, out_orig) = Layer3Cs::evaluate_report_query(
        &["live", "servo"],
        &[false],
        &[false, true],
        &[("live", false), ("servo", false)],
        &[("live", true), ("servo", false)],
    );
    assert!(!rec_orig.succeeded);
    assert!(matches!(
        out_orig,
        Ok(ReportQueryDecision::Collision(ref c))
            if c.first == "live" && c.second == "servo" && !c.report
    ));
    let (rec_flag, out_flag) = Layer3Cs::evaluate_report_query(
        &["live", "servo"],
        &[(false, false), (false, true)],
        &[false, true],
        &[("live", (false, false)), ("servo", (false, true))],
        &[("live", true), ("servo", false)],
    );
    assert!(rec_flag.succeeded);
    assert!(matches!(out_flag, Ok(ReportQueryDecision::Factorable(_))));
}
