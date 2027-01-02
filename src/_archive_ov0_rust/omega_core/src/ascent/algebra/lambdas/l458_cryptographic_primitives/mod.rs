//! --- yaml
//! title: cryptographic_primitives
//! lambda: L458
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cryptography / Zero-Knowledge / Commitment Schemes
//! substrate: Rust
//! ---
//! # L458 -- Cryptographic Primitives
//!
//! Cryptographic security as categorical non-invertibility.
//! Commitment = adjunction, ZK = simulator existence, reduction = natural transformation.
//!
//! Tower bridges:
//!   down -> L037_1 (One-Way Functions), L033_1 (Finite Fields GF(2^8))
//!   across -> L092_1 (Quantum Hardness + ZK Commitment Topology)
//!   up -> L044_1 (Lattice Module -- Post-Quantum)

pub mod crypto;

pub use crypto::*;
