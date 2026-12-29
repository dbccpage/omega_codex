//! Exact check of contextual fraction against minimal negative mass on Bell-type tables
//! (see `checks_g03::cf_negative_mass`). FINITE_COMPUTATION; quantum realisability is not
//! checked.
//!
//! Usage: check_cf_negative_mass [--write-fixture] [--full] [--fixture PATH]
//! Exit status 0 exactly when every pinned value, certificate, negative control and the
//! stored fixture agree.

use checks_g03::cf_negative_mass::{parse_args, run, USAGE};
use std::process::ExitCode;

fn main() -> ExitCode {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    if argv.iter().any(|a| a == "-h" || a == "--help") {
        println!("{USAGE}\n");
        println!("Exact check of contextual fraction (CF) against minimal negative mass (N_min)\n");
        println!("options:");
        println!("  --write-fixture    (re)write the fixture JSON; the five-setting entry is carried over");
        println!("                     from the committed fixture after exact verification unless --full");
        println!("  --full             also solve the five-setting LPs from scratch");
        println!("  --fixture FIXTURE  fixture path to write or compare");
        return ExitCode::SUCCESS;
    }
    let args = match parse_args(&argv) {
        Ok(a) => a,
        Err(msg) => {
            eprintln!("{USAGE}\ncheck_cf_negative_mass: error: {msg}");
            return ExitCode::from(2);
        }
    };
    match run(&args, &mut std::io::stdout().lock()) {
        Ok(code) => ExitCode::from(code as u8),
        Err(e) => {
            eprintln!("check_cf_negative_mass: {e}");
            ExitCode::from(1)
        }
    }
}
