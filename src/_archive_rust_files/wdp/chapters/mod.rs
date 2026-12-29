//! Canonical chapters 1 through 22: one module per chapter, each with its checks and an
//! `evaluate_chNN` that runs the chapter's fixtures and returns a [`ChapterReport`].
//!
//! Port of `code/python/src/wdp/chapters/` (reconstructed from the Python). Each
//! chapter module's doc comment lists what was changed or dropped and why. A report
//! records the outcomes of that chapter's finite fixtures; it does not establish the
//! chapter's general claims. AuthorityEffect: None.

use std::collections::BTreeMap;

use super::core_types::Value;

/// Key-value record of one chapter evaluation (Python `dict[str, Any]`).
pub type ChapterReport = BTreeMap<&'static str, Value>;

pub(crate) fn report<const N: usize>(entries: [(&'static str, Value); N]) -> ChapterReport {
    let mut m: ChapterReport = entries.into_iter().collect();
    m.insert("authority_effect", Value::from("None"));
    m
}

pub mod ch01_admitted_cut;
pub mod ch02_residuals_witness;
pub mod ch03_symmetry_retention;
pub mod ch04_cochains_quotients;
pub mod ch05_quantum_carriers;
pub mod ch06_succession_order;
pub mod ch07_duration_clocks;
pub mod ch08_multiplicity_weight;
pub mod ch09_probability_fences;
pub mod ch10_layered_observer;
pub mod ch11_intersubjective_descent;
pub mod ch12_observation_ladder;
pub mod ch13_measurement_extension;
pub mod ch14_self_reference;
pub mod ch15_authority_isolation;
pub mod ch16_spatial_curvature;
pub mod ch17_weighted_histories;
pub mod ch18_quantum_audit;
pub mod ch19_unpaid_interfaces;
pub mod ch20_relative_completeness;
pub mod ch21_open_obligations;
pub mod ch22_synthesis_calculus;

pub use ch01_admitted_cut::*;
pub use ch02_residuals_witness::*;
pub use ch03_symmetry_retention::*;
pub use ch04_cochains_quotients::*;
pub use ch05_quantum_carriers::*;
pub use ch06_succession_order::*;
pub use ch07_duration_clocks::*;
pub use ch08_multiplicity_weight::*;
pub use ch09_probability_fences::*;
pub use ch10_layered_observer::*;
pub use ch11_intersubjective_descent::*;
pub use ch12_observation_ladder::*;
pub use ch13_measurement_extension::*;
pub use ch14_self_reference::*;
pub use ch15_authority_isolation::*;
pub use ch16_spatial_curvature::*;
pub use ch17_weighted_histories::*;
pub use ch18_quantum_audit::*;
pub use ch19_unpaid_interfaces::*;
pub use ch20_relative_completeness::*;
pub use ch21_open_obligations::*;
pub use ch22_synthesis_calculus::*;
