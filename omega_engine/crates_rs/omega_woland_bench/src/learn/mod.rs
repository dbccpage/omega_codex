//! The learning loop: mine a W failure into an operand, screen it against a
//! sealed self panel, admit it under rule A, slot admitted operands into later
//! prompts.
//!
//! AuthorityEffect: None. The miner proposes; the thymus screens; rule A is
//! the only admission path and stays shut until Jeremy pins its digest in
//! `manifest::ADMISSION_RULE_A_SHA256`. Admission here is bench-local; any
//! promotion to the main estate is his act by hand.
pub mod formulary;
pub mod mine;
pub mod reuse;
pub mod transport;
pub mod warm;

pub use crate::arms::OperandText;
pub use formulary::{select_from, BenchFormulary, ADMISSION_ISSUER};
pub use reuse::{ReuseEntry, ReuseIndex};
pub use transport::{transport, RELATION_ROLES};
pub use mine::{mine, reproduce_twice, CandidateItem, PRODUCER_ID};
pub use warm::{self_panel, WarmLearner};
