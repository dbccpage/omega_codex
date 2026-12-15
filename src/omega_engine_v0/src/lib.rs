//! Finite signed-graph experiment. A 2×2 repair grid and one GF(2) repair.
//!
//! AuthorityEffect is None. This crate is not the Omega Engine and not a tower.
//! Phi, epsilon, and operation cost are different quantities.

mod experiments;
mod measure;
mod signed;

pub use experiments::*;
pub use measure::*;
pub use signed::*;

/// No authority is conferred by a run of this crate.
pub const AUTHORITY_EFFECT: Option<&'static str> = None;

pub fn authority_effect() -> Option<&'static str> {
    AUTHORITY_EFFECT
}
