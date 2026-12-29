//! Brute-force replay of the retention (64 -> 19) and functional (32 -> 20)
//! signature censuses. Usage: `check_signature_census [--json]`.
//! Exit status 0 exactly when every case passes; 1 when a case fails or cannot
//! be evaluated; 2 for an unknown argument.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match checks_g06::signature_census::main_output(&args) {
        Ok((code, text)) => {
            print!("{text}");
            std::process::exit(code);
        }
        Err((code, text)) => {
            eprintln!("{text}");
            std::process::exit(code);
        }
    }
}
