//! # L059_2 — QCD: SU(3) Color Algebra and Confinement
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Non-Abelian Gauge Theory — SU(3) Color Category
//! substrate: Rust
//!
//! Models Quantum Chromodynamics as a non-abelian gauge theory where
//! asymptotic freedom emerges from the negative beta function and
//! confinement is diagnosed via Wilson loop area law.
//!
//! ## Categorical Structure
//!
//! Category **Color(QCD)**:
//!   Objects = color states (representations of SU(3))
//!   Morphisms = gluon exchanges (adjoint representation)
//!   Tensor product = color tensor product
//!   Confinement = only color-singlet objects are physical
//!
//! ## H1 Obstruction
//!
//! H1 = |alpha_s - alpha_s_target| — coupling divergence measures
//! the distance from the confining regime. H1 = 0 when the coupling
//! matches the expected running value at the given scale.
//!
//! ## Tower
//!
//! down -> l059 (QFT basics: propagator, path integral)
//! down -> l064 (renormalization group: beta function, fixed points)
//! side -> l059_1 (Feynman-QED: contrast abelian vs non-abelian)
//! up   -> l068 (string theory: flux tubes as confining strings)

pub mod qcd;
