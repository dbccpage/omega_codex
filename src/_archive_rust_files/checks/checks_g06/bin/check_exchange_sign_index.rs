//! Two-occupant exchange sign index on the 1,098 labelled graphs with 2 to 5
//! sites: prints the counts as one JSON line (sorted keys) and PASS or FAIL;
//! exits 0 exactly when every count agrees with the expected ones.

fn main() {
    let code = checks_g06::exchange_sign_index::main_with(&mut std::io::stdout());
    std::process::exit(code);
}
