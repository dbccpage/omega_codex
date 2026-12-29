//! `check_relative_phase_witness`: see `checks_g05::relative_phase_witness`.
#[cfg(feature = "grp_c")]
fn main() {
    std::process::exit(checks_g05::relative_phase_witness::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_c"))]
fn main() {
    eprintln!("check_relative_phase_witness: built without feature grp_c");
    std::process::exit(2);
}
