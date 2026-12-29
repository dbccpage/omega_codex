//! Orbit counts of two-relation excess tables (seeds 22, 23) and the census of
//! deciding triple sets (seed 25), at the bounds given by the flags.  Exits 0
//! exactly when every comparison agrees.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let code = checks_g06::pair_excess_counts::main_with(&args, &mut std::io::stdout());
    std::process::exit(code);
}
