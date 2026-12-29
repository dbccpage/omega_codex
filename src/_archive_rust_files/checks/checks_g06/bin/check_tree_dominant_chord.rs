//! Exact finite check of chord-only repair under tree-dominant weights on K4, K3,3, Q3, K5 and
//! the Petersen graph. Prints the report as one JSON line, then PASS or FAIL; exits 1 on a
//! mismatch.

fn main() {
    let code = checks_g06::tree_dominant_chord::main_with(&mut std::io::stdout());
    std::process::exit(code);
}
