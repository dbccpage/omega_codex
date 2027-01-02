//! Omega Engine v0. One crate.
//!
//! The white barn admits a prompt. The compressed UROS tower index is compiled
//! beside it. The signed-graph code is the 2×2 repair fixture in the same crate.
//! That grid is not the tower. AuthorityEffect is None.
//! Phi, epsilon, and operation cost are different quantities.
//!
//! Governing principle (RN-030): new structure is introduced only when a
//! concrete obstruction demonstrates the inadequacy of the existing
//! structure. The rule is enforced prospectively by the contract test
//! `new_structure_requires_a_named_obstruction`: a `pub struct`, `pub enum`
//! or `pub trait` outside the pinned adoption baseline must have a row in
//! the ACCOUNT.md structure admission ledger naming its obstruction, or
//! the test fails. The baseline is the adoption record, not a quota.

pub mod app;
pub mod domain;
mod experiments;
pub mod finite;
pub mod kan;
pub mod ops;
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
