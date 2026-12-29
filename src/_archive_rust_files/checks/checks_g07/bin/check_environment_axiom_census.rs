//! Binary for the check of the same name; see the library module.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::check_environment_axiom_census::main(&args));
}
