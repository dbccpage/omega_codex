//! Finite executable mirror of the canonical Aleph core.
//!
//! `AuthorityEffect: None`. Reuses the exact Lean 4 names and structures from
//! `fm/lean/Aleph/0.0.0.0.*` and `fm/lean/Aleph/Core/1.0.Core.lean`
//! without introducing new vocabulary.

pub mod auth;
pub mod chapter_controls;
pub mod cochain_obstruction;
pub mod dual;
pub mod error;
pub mod exact_linear_algebra;
pub mod exact_rational;
pub mod fence;
pub mod finite_algebra;
pub mod finite_models;
pub mod genesis_controls;
pub mod grammar_codec;
pub mod mark;
pub mod minus_one;
pub mod observation_construction;
pub mod obstruction;
pub mod quantum_state_transfer;
pub mod refinement;
pub mod relation;
pub mod sheaf_hott_regge_controls;
pub mod simplicial_gauge_gravity;
pub mod sn_kernel;
pub mod stage024;
pub mod wire;

pub use error::AlephError;

