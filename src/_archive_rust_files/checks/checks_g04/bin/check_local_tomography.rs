//! Replaces `scripts/check_local_tomography.py` (`[--json]`). Exit status 0 exactly when every valid
//! control is accepted and every adversarial control is refused by its own guard.

fn main() {
    std::process::exit(checks_g04::cli::case_main(
        "check_local_tomography",
        "Exact checks for local tomography and tensor composition (the census and count",
        checks_g04::local_tomography::run_cases,
    ));
}
