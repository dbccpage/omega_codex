//! # L037_1 - Cryptographic One-Way Function Analysis
//!
//! Maps cryptographic hash functions to computational chain complexes
//! for homological hardness analysis per Conjecture 10.7:
//!
//! > A function f is one-way if and only if its inversion problem L_f
//! > has homological complexity h(L_f) > 0.
//!
//! Tower bridges:
//!   down -> L037 (number theory primitives)
//!   up   -> L028 (chain complex, Betti numbers)
//!   up   -> L070 (complexity classes)
//!   up   -> L092 (modern crypto)

pub mod oneway;

pub use oneway::*;
