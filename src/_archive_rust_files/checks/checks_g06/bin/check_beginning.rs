//! Finite computation on carriers of size at most 3: support, re-housing, the one-occurrence
//! object, the bill, and steps. Prints the report as one JSON line, then PASS or FAIL; exits 1
//! on a mismatch.

fn main() {
    let code = checks_g06::beginning::main_with(&checks_g06::beginning::Standard, &mut std::io::stdout());
    std::process::exit(code);
}
