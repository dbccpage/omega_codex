//! Local CI container entry point: `ci_entry plan ...` or `ci_entry run ...`
//! on the container layout (/src, /work/repo, /out). See the module
//! `checks_g06::ci_entry` for the flags, exit codes and what is still Python.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let paths = checks_g06::ci_entry::Paths::default();
    std::process::exit(checks_g06::ci_entry::main_with(&args, &paths));
}
