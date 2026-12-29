//! Operational check: negative controls for the Omega axiom gate, on Lean 4.33.
//!
//! Usage: check_gate_mutation_controls [--report PATH] [--gate GATE_EXECUTABLE]
//!        [--gate-source PATH] [--gate-table PATH]
//!
//! Prints the report as JSON (indent 1, sorted keys), then PASS or REFUSED. Exit code 0 on
//! PASS, 1 on REFUSED, 2 on a usage error. Without a built `.lake` the report is the
//! single refusal BUILD_MISSING and no process is run.
//!
//! A copy of this executable named `lake`, started with the stand-in's environment, acts
//! as the `lake` stand-in the gate is run against (see the library module).

use checks_g06::gate_mutation_controls::{invoked_as_lake_shim, lake_shim, main_with_args};

fn main() {
    let mut argv = std::env::args();
    let program = argv.next().unwrap_or_default();
    let args: Vec<String> = argv.collect();
    if invoked_as_lake_shim(&program) {
        std::process::exit(lake_shim(&args));
    }
    let self_exe = std::env::current_exe().unwrap_or_else(|_| std::path::PathBuf::from(&program));
    std::process::exit(main_with_args(&args, &self_exe));
}
