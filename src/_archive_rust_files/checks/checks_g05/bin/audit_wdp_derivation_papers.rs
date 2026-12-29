//! `audit_wdp_derivation_papers`: see `checks_g05::audit_wdp_derivation_papers`.
#[cfg(feature = "grp_d")]
fn main() {
    std::process::exit(checks_g05::audit_wdp_derivation_papers::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_d"))]
fn main() {
    eprintln!("audit_wdp_derivation_papers: built without feature grp_d");
    std::process::exit(2);
}
