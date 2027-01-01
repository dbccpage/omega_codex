//! # L097_3 — Fermion Sign Problem
//!
//! Meron cluster algorithm, Fock space compression, fermionic operators,
//! sign resolution, stable norms, FSP program logic.
//!
//! Extracted from L097 (mega-lambda decomposition).
//!
//! ## Tower bridges
//!
//! - `l097::sbe` — density matrix operations
//! - `l097::linear::Parity` — shared parity type

pub mod fermionic;
pub mod fermionic_complex;
pub mod fock_compress;
pub mod fsp_program;
pub mod meron_cluster;
pub mod sign_resolution;
pub mod stable_norm;
