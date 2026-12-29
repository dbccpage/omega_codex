//! `--write` or `--check` the statement digests of the PricedObservation module.
//! Needs the pinned Lean toolchain; see `checks_g09::priced_observation_digests`.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g09::priced_observation_digests::main(&args));
}
