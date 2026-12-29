//! Command line of `checks_g07::gated_execution`.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::gated_execution::main(&args));
}
