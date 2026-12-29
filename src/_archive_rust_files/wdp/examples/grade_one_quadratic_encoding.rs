//! Replay the finite question-preserving quadratic encoding in the locked TFQM workspace.
fn main() {
    let report = engine_wdp::question_preserving_encoding::experiment().unwrap();
    assert_eq!(report["candidate_count"], 125);
    assert_eq!(report["task_count"], 225);
    assert_eq!(report["audit_task_candidate_pairs"], 28_125);
    assert_eq!(report["satisfiable_tasks"], 125);
    assert_eq!(report["controls"]["same_unanchored_report"], true);
    assert_eq!(report["controls"]["coherent_wrong_rejected"], true);
    assert_eq!(report["closure_only_colliding_tasks"], 125);
    for row in report["tasks"].as_array().unwrap() {
        assert_eq!(row["direct_reconstruction_checker_calls"], row["cochain_reconstruction_checker_calls"]);
    }
}

#[test]
fn quadratic_encoding_checks_all_declared_pairs() {
    main();
}
