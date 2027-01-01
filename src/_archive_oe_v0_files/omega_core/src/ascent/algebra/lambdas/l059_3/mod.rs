//! # L059_3 — Quantum Optics: Coherent States, Squeezing, and Cavity QED
//! status: Coal
//! invariance_level: Tier 6
//! logic_system: Bosonic Fock Space — SU(2) Beam Splitter Category
//! substrate: Rust
//!
//! Models quantum optics phenomena: coherent and squeezed states as
//! displaced vacuum in Fock space, beam splitter as SU(2) transformation,
//! Hong-Ou-Mandel bunching, and Jaynes-Cummings atom-cavity interaction.
//!
//! ## Categorical Structure
//!
//! Category **QOpt**:
//!   Objects = Fock space states |n> (photon number states)
//!   Morphisms = unitary optical elements (beam splitters, phase shifters)
//!   Tensor product = multi-mode Fock space
//!   Functor Mandel: QOpt -> R maps states to Q parameter
//!
//! ## H1 Obstruction
//!
//! H1 = |Mandel Q| — deviation from classical coherent light.
//! Q = 0 for coherent (Poissonian), Q < 0 for sub-Poissonian (quantum),
//! Q > 0 for super-Poissonian (thermal/bunched).
//!
//! ## Tower
//!
//! down -> l058 (quantum mechanics: Fock space, creation/annihilation)
//! down -> l059 (QFT basics: field quantization)
//! side -> l059_1 (QED: photon as gauge boson)
//! up   -> l074 (quantum error correction: bosonic codes)

pub mod quantum_optics;
