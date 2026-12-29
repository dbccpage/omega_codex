//! Command line of `checks_g07::select_checks`.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::select_checks::main(&args));
}
