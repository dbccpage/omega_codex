//! Finite executable mirror of the canonical Aleph core.
//!
//! `AuthorityEffect: None`. Reuses the exact Lean 4 names and structures from
//! `fm/lean/Aleph/0.0.0.0.*` and `atlas/ANA-000-ALEPH/lean4/AlephCore/1.0.Core.lean`
//! without introducing new vocabulary.

pub mod auth;
pub mod dual;
pub mod error;
pub mod fence;
pub mod finite_models;
pub mod mark;
pub mod minus_one;
pub mod obstruction;
pub mod refinement;
pub mod relation;
pub mod wire;

pub use error::AlephError;

