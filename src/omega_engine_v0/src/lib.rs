//! Omega Engine v0. One crate.
//!
//! The white barn admits a prompt. The compressed UROS tower index is compiled
//! beside it. The signed-graph code is the 2×2 repair fixture in the same crate.
//! That grid is not the tower. AuthorityEffect is None.
//! Phi, epsilon, and operation cost are different quantities.

pub mod app;
pub mod domain;
mod experiments;
pub mod finite;
pub mod kan;
pub mod symbol_wire;
mod measure;
mod signed;
pub mod uros_tower;
pub mod white_barn;

pub use experiments::*;
pub use measure::*;
pub use signed::*;

/// No authority is conferred by a run of this crate.
pub const AUTHORITY_EFFECT: Option<&'static str> = None;

pub fn authority_effect() -> Option<&'static str> {
    AUTHORITY_EFFECT
}
