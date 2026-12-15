//! Omega Engine V0*. Finite signed graphs, a 2×2 lift grid, and one repair generator.
//!
//! AuthorityEffect is None. A residual epsilon is not a cohomology group.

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
