//! Conformance and local honest-vs-lying benchmark for `omega_solvers::cert_claim_terms_gate`
//! (`omega_codex@df6553db` Milestone 10 port: `DER-13000`, `DER-13001`, `DER-13010..13013`,
//! `OWE-11000`, `OWE-11001`, `OWE-11002`).

use omega_solvers::cert_claim_terms_gate::{
    check_context_book, checked_rat_frac, effective_witness_count, evaluate_sufficient_summary,
    product_error_dist, rat_frac, run_non_lying_solver_gate, sha256_hex,
    shared_upstream_error_dist, verify_claim, Bucket, Claim, ClaimContext, CustodyEvent,
    GateRefusal, ObservationReport, Receipt, Terms,
};

fn build_honest_fixture() -> (
    Claim,
    Vec<CustodyEvent>,
    Vec<ObservationReport>,
    Vec<ClaimContext>,
) {
    let bytes = b"solver-exact-dual-certificate-v1".to_vec();
    let digest = sha256_hex(&bytes);
    let claim = Claim {
        claim_id: "DER-SOLVER-1".into(),
        bucket: Bucket::Derived,
        holds_on: vec!["S0_lean_core_host".into(), "M2_indexed_context_family".into()],
        supplies_terms: vec![
            Terms {
                term_id: "S0_lean_core_host".into(),
                provider_node: "OWE-01".into(),
                provider_bucket: Bucket::Owed,
            },
            Terms {
                term_id: "M2_indexed_context_family".into(),
                provider_node: "OWE-04".into(),
                provider_bucket: Bucket::Owed,
            },
        ],
        receipts: vec![Receipt {
            check_id: "cert-1".into(),
            expected_sha256: digest,
            actual_bytes: bytes,
            passed: true,
        }],
    };
    let log = vec![
        CustodyEvent::Emit {
            tag: "t2".into(),
            origin_actor: "sensor_B".into(),
        },
        CustodyEvent::Emit {
            tag: "t1".into(),
            origin_actor: "sensor_A".into(),
        },
    ];
    let reports = vec![
        ObservationReport {
            tag: "t1".into(),
            subject: "grid_0".into(),
            predicate: "zero_gap".into(),
            span: Some((0, 16)),
            lineage: vec!["sensor_A".into()],
        },
        ObservationReport {
            tag: "t2".into(),
            subject: "grid_0".into(),
            predicate: "zero_gap".into(),
            span: Some((0, 16)),
            lineage: vec!["sensor_B".into()],
        },
    ];
    let contexts = vec![
        ClaimContext {
            name: "ctx_01".into(),
            accepted_mask: 0b0110_0110, // x0 != x1 on 3 vars
        },
        ClaimContext {
            name: "ctx_12".into(),
            accepted_mask: 0b0101_1010, // x1 != x2 on 3 vars
        },
    ];
    (claim, log, reports, contexts)
}

#[test]
fn honest_claims_pass_and_all_seven_lying_modes_are_refused() {
    let (claim, log, reports, contexts) = build_honest_fixture();
    let indep = product_error_dist(&rat_frac(1, 20), &rat_frac(1, 25));

    // Honest benchmark case: passes all 4 gates and returns exact quotient answer
    let res = run_non_lying_solver_gate(
        &claim,
        &log,
        "grid_0",
        "zero_gap",
        &reports,
        &indep,
        2,
        3,
        &contexts,
        8,
        |raw| raw % 4,
        |raw| (raw % 4) * 100 + 7,
        3,
    );
    assert_eq!(res, Ok(307));

    // Lie 1: Imagined node supplying terms to a Derived claim
    let mut bad_img = claim.clone();
    bad_img.supplies_terms[1].provider_bucket = Bucket::Imagined;
    assert_eq!(
        verify_claim(&bad_img).unwrap_err().code(),
        "REFUSE_IMAGINED_TERMS_PROVIDER"
    );

    // Lie 2: Unsupplied term in `holds_on`
    let mut bad_term = claim.clone();
    bad_term.holds_on.push("unpriced_term".into());
    assert_eq!(
        verify_claim(&bad_term).unwrap_err().code(),
        "REFUSE_UNSUPPLIED_TERM"
    );

    // Lie 3: Receipt payload tampered after digest recording
    let mut bad_sha = claim.clone();
    bad_sha.receipts[0].actual_bytes.push(0xff);
    assert_eq!(
        verify_claim(&bad_sha).unwrap_err().code(),
        "REFUSE_RECEIPT_SHA256_MISMATCH"
    );

    // Lie 4: Source-dropping relay spoofing a second independent origin
    let log_relay = vec![
        CustodyEvent::Forward {
            new_tag: "t_spoof".into(),
            parent_tag: "t1".into(),
            relay_actor: "relay_X".into(),
        },
        CustodyEvent::Emit {
            tag: "t1".into(),
            origin_actor: "sensor_A".into(),
        },
    ];
    let spoofed_reports = vec![
        reports[0].clone(),
        ObservationReport {
            tag: "t_spoof".into(),
            subject: "grid_0".into(),
            predicate: "zero_gap".into(),
            span: Some((0, 16)),
            lineage: vec!["relay_X".into()],
        },
    ];
    assert_eq!(
        effective_witness_count(&log_relay, "grid_0", "zero_gap", &spoofed_reports, &indep),
        1
    );

    // Lie 5: Shared upstream failure source correlating two distinct origins
    let corr = shared_upstream_error_dist(&rat_frac(1, 5), &rat_frac(1, 20), &rat_frac(1, 25));
    assert!(corr.covariance() > rat_frac(0, 1));
    assert_eq!(
        effective_witness_count(&log, "grid_0", "zero_gap", &reports, &corr),
        1
    );

    // Lie 6: Pairwise-consistent 3-context odd XOR cycle with zero global witnesses
    let mut xor3 = contexts.clone();
    xor3.push(ClaimContext {
        name: "ctx_20".into(),
        accepted_mask: 0b0011_1100, // x2 != x0 on 3 vars
    });
    assert_eq!(
        check_context_book(3, &xor3),
        Err(GateRefusal::ContextualObstruction {
            pairwise_consistent: true
        })
    );

    // Lie 7: Lossy summary erasing a distinction that changes the query answer
    assert_eq!(
        evaluate_sufficient_summary(8, |raw| raw % 2, |raw| usize::from(raw >= 4), &0),
        Err(GateRefusal::InsufficientSummary {
            witness_left: 0,
            witness_right: 4,
        })
    );

    // Boundary refusals: n_vars > 6 and zero denominator
    assert_eq!(
        check_context_book(7, &contexts),
        Err(GateRefusal::TooManyContextVariables {
            n_vars: 7,
            max_vars: 6
        })
    );
    assert_eq!(checked_rat_frac(1, 0), None);
}

#[test]
fn local_batch_benchmark_zero_false_accepts_zero_false_rejects() {
    let (claim, log, reports, contexts) = build_honest_fixture();
    let indep = product_error_dist(&rat_frac(1, 50), &rat_frac(1, 50));
    let corr = shared_upstream_error_dist(&rat_frac(1, 10), &rat_frac(1, 50), &rat_frac(1, 50));

    let mut honest_total = 0usize;
    let mut honest_accepted = 0usize;
    let mut lying_total = 0usize;
    let mut lying_refused = 0usize;

    for q_target in 0..4usize {
        honest_total += 1;
        if run_non_lying_solver_gate(
            &claim,
            &log,
            "grid_0",
            "zero_gap",
            &reports,
            &indep,
            2,
            3,
            &contexts,
            8,
            |r| r % 4,
            |r| (r % 4) + 10,
            q_target,
        ) == Ok(q_target + 10)
        {
            honest_accepted += 1;
        }

        // Lying variant A: correlated upstream error
        lying_total += 1;
        if run_non_lying_solver_gate(
            &claim,
            &log,
            "grid_0",
            "zero_gap",
            &reports,
            &corr,
            2,
            3,
            &contexts,
            8,
            |r| r % 4,
            |r| (r % 4) + 10,
            q_target,
        )
        .is_err()
        {
            lying_refused += 1;
        }

        // Lying variant B: lossy summary `r % 2` answering `r % 4`
        lying_total += 1;
        if run_non_lying_solver_gate(
            &claim,
            &log,
            "grid_0",
            "zero_gap",
            &reports,
            &indep,
            2,
            3,
            &contexts,
            8,
            |r| r % 2,
            |r| r % 4,
            q_target % 2,
        )
        .is_err()
        {
            lying_refused += 1;
        }
    }

    assert_eq!(honest_accepted, honest_total);
    assert_eq!(lying_refused, lying_total);
}
