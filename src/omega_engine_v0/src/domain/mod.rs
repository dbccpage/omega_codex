//! Layer 1 (Domain): pure types, invariants, and laws for Omega Engine v0.
//!
//! Zero external dependencies, zero filesystem/network I/O, zero `macro_rules!`.
//! AuthorityEffect is always None.

pub mod budget;
pub mod gate;
pub mod roster;
pub mod stage_graph;
pub mod state;
pub mod status;

pub const AUTHORITY_EFFECT: Option<&'static str> = None;
