//! Port of `code/python/src/wdp/standalone_calculi/` (2026-11-12).
//!
//! Exact arithmetic throughout (`BigInt`, `BigRational`); no `f64` in any API.
//! Accept/refuse is `Result<T, Refused>` (see `outcome.rs`).
//!
//! Modules:
//! - `prime_triad_router`: `prime_triad_router.py`.
//! - `dual_witness_lps`: `dual_witness_lps.py`.
//! - `receipt_verifiers` (+ `lean_text`, `pyjson`, `sha256`): `receipt_verifiers.py`.
//! - `axiom_auditor`: `axiom_auditor.py`.
//! - `witnessed_reasoning`: `witnessed_reasoning.py`.
//! - `calculi`: the one-function modules that compute or check something.
//!
//! Reuse: `pyjson.rs` adapts the string escaping of
//! `anomalon/omega_engine/crates_rs/omega_lifts/src/level_engine/pyjson.rs`
//! (anomalon `cdbd787a9f`). Everything else is reconstructed from the Python
//! and the cited Lean modules; no matching ancestor was found in the legacy
//! Rust sources (anomalon `cdbd787a9f`, theory_of_finite_quantum_mechanics
//! `e45ed2e13`).
//!
//! Refusal and digest helpers are unified with `crate::wdp::core_types` and
//! `crate::wdp::digest`.
//!
//! Python functions not ported, with the reason:
//! - `additive_tensor.verify_interchange_law`, `generative_history.verify_path_monoid_assoc`:
//!   integer addition / tuple concatenation identities; the refusal branch can never run.
//! - `cochain_transport.composed_repair_square`, `complex_balancing.twice_project_square`,
//!   `exact_progress.exact_quotient_exists_iff`, `faithful_rep.solution_iff_certificate`,
//!   `observer_descent.glued_report_unique`, `process_comp.verify_process_composition`,
//!   `relational_retention.verify_bisimulation_step`: return the boolean argument(s)
//!   they are given; nothing is computed.
//! - `context_reflection.reflection_monoid_identity`, `finite_routing.fixed_point_stationary`,
//!   `retention_choices.word_forward_compatibility`: return the input (or a concatenation of it).
//! - `dagger_pairing.verify_signed_dagger`, `finite_constraint.glue_restrict`:
//!   return `True` without reading the input.
//! - `distinct_image.quotient_row_kernel_defect`: returns the number of rows, labelled a kernel defect.
//! - `future_compression`: re-exports two `genesis_bridges` functions; they belong to that port.

pub mod axiom_auditor;
pub mod calculi;
pub mod dual_witness_lps;
pub mod lean_text;
pub mod outcome {
    pub use crate::wdp::core_types::{Outcome, RefusalCode, Refused};
    pub(crate) use crate::wdp::core_types::refuse;
}
pub mod prime_triad_router;
pub mod pyjson;
pub mod receipt_verifiers;
pub mod sha256 {
    pub use crate::wdp::digest::{is_hex64, sha256, sha256_hex};
}
pub mod witnessed_reasoning;

pub use outcome::{Outcome, RefusalCode, Refused};
