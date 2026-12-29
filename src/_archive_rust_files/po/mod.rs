//! Projection Obstruction (PO): exact rational kernels ported from
//! `code/python/src/po/` (omega_codex, 2026-11-12).
//!
//! Each submodule's documentation states its Python source, what was reused
//! from legacy Rust (if anything), what it checks, and where the port differs
//! from the Python. Arithmetic is `num_rational::BigRational` /
//! `num_bigint::BigInt`; no API takes or returns a float.
//!
//! AuthorityEffect: None. Passing checks here are finite computations, not
//! proofs of general statements.

pub mod caqd;
pub mod core_types;
pub mod covering_edge;
pub mod dual_certifier;
pub mod finite_signature;
pub mod higher_cell;
pub mod lggr_l1;
pub mod receipts;
pub mod relational_spacetime;
pub mod simplicial;
