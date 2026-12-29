//! Binary for the check of the same name; the computation is in the library module
//! `checks_g07::check_succession_naturals`.
//!
//! DAG id: DER-500. Lean mirrored: fm/lean/Math/WitnessedDifference/SuccessionNaturals.lean
//! (`iter_bijective_iff`, `iter_unique`, `corr_bijective`, the `plus_*` laws,
//! `plus_unique_law`, `nat_plus_iff`, the `boolRho` / `cycle` / `twoChain` / `loopSwap`
//! countermodels, `count_unique`). A finite check, not a proof. Bounds: carriers of 1..4
//! elements (laws forced by the step on 1..3), naturals window 0..5, cycles 0..5, twoChain
//! window 4, histories of length at most 4, count maps on length at most 2 into 0..4.
//! Ported from scripts/check_succession_naturals.py at c4247148381623c7006717dd558b4b81ae74f9e1.

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(checks_g07::check_succession_naturals::main(&args));
}
