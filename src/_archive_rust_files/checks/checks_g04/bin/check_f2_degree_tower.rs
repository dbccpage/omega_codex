//! Replaces `scripts/check_f2_degree_tower.py` (`[--json]`). Exit status 0 exactly when every valid
//! control is accepted and every adversarial control is refused by its own guard.

fn main() {
    std::process::exit(checks_g04::cli::case_main(
        "check_f2_degree_tower",
        "Exact F2 check of the degree-tower repair cost, the witness trichotomy on gauge boards,",
        checks_g04::f2_degree_tower::run_cases,
    ));
}
