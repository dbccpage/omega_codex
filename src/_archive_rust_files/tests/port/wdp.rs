//! Port of the code/python tests that exercise `wdp` core modules and chapters.
//! Python float/bool firewall tests have no runtime counterpart: the Rust API takes
//! exact types, so those inputs do not compile.

#[path = "wdp/common.rs"]
mod common;
#[path = "wdp/core_witness.rs"]
mod core_witness;
#[path = "wdp/cochains_obstruction.rs"]
mod cochains_obstruction;
#[path = "wdp/modules.rs"]
mod modules;
#[path = "wdp/chapters.rs"]
mod chapters;
#[path = "wdp/clock_comparison.rs"]
mod clock_comparison;
#[path = "wdp/mutations.rs"]
mod mutations;
