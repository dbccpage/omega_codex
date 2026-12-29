//! `check_no_cloning_storage`: see `checks_g05::no_cloning_storage`.
#[cfg(feature = "grp_b")]
fn main() {
    std::process::exit(checks_g05::no_cloning_storage::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_b"))]
fn main() {
    eprintln!("check_no_cloning_storage: built without feature grp_b");
    std::process::exit(2);
}
