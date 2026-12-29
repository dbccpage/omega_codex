//! Tests for the One Way of Seeing integer checks and the five Lean receipts they sit beside.
use checks_g08::one_way_of_seeing as check;
use checks_g08::pyjson::J;
use codex_check_common::{read_json, repo_path};

#[test]
fn test_stdlib_checks_pass() {
    let summary = check::run_all_checks().unwrap();
    let ints = |v: &[i64]| J::Arr(v.iter().map(|x| J::from(*x)).collect());
    assert_eq!(summary["checked"], J::Bool(true));
    assert_eq!(summary["chsh_ceiling_numerator"].as_i64(), Some(16));
    assert_eq!(summary["counting_defect"].as_i64(), Some(4));
    assert_eq!(summary["quartic_before_scaled"].as_i64(), Some(1348));
    assert_eq!(summary["quartic_after"].as_i64(), Some(2402));
    assert_eq!(summary["qs2_w1"], ints(&[137, 48]));
    assert_eq!(summary["qs2_w2"], ints(&[152, -48]));
    assert_eq!(summary["l1_isometry_count_2d"].as_i64(), Some(8));
}

/// Reads the receipts as recorded; it does not rerun Lean.
#[test]
fn test_five_receipts_exist_and_restrict_axioms() {
    let receipt_files = [
        "dag/derivations/06_wdp/evidence/lean_receipts/wdp_counting_cost_verification.json",
        "dag/derivations/06_wdp/evidence/lean_receipts/wdp_counting_failure_verification.json",
        "dag/derivations/06_wdp/evidence/lean_receipts/wdp_readout_plurality_verification.json",
        "dag/derivations/06_wdp/evidence/lean_receipts/wdp_bookkeeping_obstruction_verification.json",
        "dag/derivations/06_wdp/evidence/lean_receipts/wdp_two_moves_verification.json",
    ];
    let allowed = ["Quot.sound", "propext"];
    let mut total_theorems = 0;
    for rel in receipt_files {
        assert!(repo_path(rel).is_file(), "Missing receipt {rel}");
        let data = read_json(rel).unwrap();
        assert_eq!(data["verified"], true, "{rel}");
        let mut declared: Vec<&str> =
            data["allowed_axioms"].as_array().unwrap().iter().map(|a| a.as_str().unwrap()).collect();
        declared.sort();
        declared.dedup();
        assert_eq!(declared, allowed, "{rel}");
        let deps = data["dependencies"].as_object().unwrap();
        assert_eq!(data["theorems_checked"].as_u64(), Some(deps.len() as u64), "{rel}");
        for (thm, axioms) in deps {
            for a in axioms.as_array().unwrap() {
                assert!(allowed.contains(&a.as_str().unwrap()), "Unexpected axioms on {thm}: {axioms}");
            }
        }
        total_theorems += deps.len();
    }
    assert_eq!(total_theorems, 64);
}
