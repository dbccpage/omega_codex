//! `check_snf_certificates`: see `checks_g05::snf_certificates`.
#[cfg(feature = "grp_a")]
fn main() {
    std::process::exit(checks_g05::snf_certificates::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_a"))]
fn main() {
    eprintln!("check_snf_certificates: built without feature grp_a");
    std::process::exit(2);
}
