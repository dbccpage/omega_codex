//! `check_claim_scope_receipts`: see `checks_g05::claim_scope_receipts`.
#[cfg(feature = "grp_d")]
fn main() {
    std::process::exit(checks_g05::claim_scope_receipts::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_d"))]
fn main() {
    eprintln!("check_claim_scope_receipts: built without feature grp_d");
    std::process::exit(2);
}
