//! Production Rust for the Aleph IR application in `omega_engine/alephir`.
//!
//! AuthorityEffect: None.
//!
//! Clean Architecture layout:
//! - `domain/`: pure AST/DAG, IR keys, component-boundary witness, and inventory graph logic.
//! - `application/`: use-case orchestration (`dag_ops`, `corpus_ops`, `inventory_ops`).
//! - `infrastructure/`: JSONL bounded streaming, isolated `sqlite_ffi` (`#[allow(unsafe_code)]`),
//!   SQLite store, and Git tree scanner.
//!
//! This crate does not score an MDL proxy and does not read Mathlib.

#![deny(unsafe_code)]

pub mod application;
pub mod domain;
pub mod infrastructure;
pub mod outcome;

pub use domain::{component_boundary::*, expr, inventory, ir_keys};
pub use infrastructure::store;
