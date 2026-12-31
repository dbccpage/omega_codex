//! Layer 1 (Domain): pure types, invariants, and laws for Omega Engine v0.
//!
//! Zero external dependencies, zero filesystem/network I/O, zero `macro_rules!`.
//! AuthorityEffect is always None.

pub mod antibody;
pub mod evaluation;
pub mod budget;
pub mod gate;
pub mod opposition;
pub mod prompt_geometry_v2;
pub mod quip;
pub mod retinue;
pub mod roster;
pub mod stage_graph;
pub mod state;
pub mod status;
pub mod template;
pub mod trace;
pub mod verification;
pub mod witness;

pub const AUTHORITY_EFFECT: Option<&'static str> = None;
