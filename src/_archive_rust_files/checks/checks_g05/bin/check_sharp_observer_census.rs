//! `check_sharp_observer_census`: see `checks_g05::sharp_observer_census`.
#[cfg(feature = "grp_c")]
fn main() {
    std::process::exit(checks_g05::sharp_observer_census::main(&checks_g05::cli_args()));
}

#[cfg(not(feature = "grp_c"))]
fn main() {
    eprintln!("check_sharp_observer_census: built without feature grp_c");
    std::process::exit(2);
}
