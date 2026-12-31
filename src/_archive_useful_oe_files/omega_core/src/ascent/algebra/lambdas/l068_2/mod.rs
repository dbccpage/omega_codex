//! # L068_2 — Superstring Types: Five Consistent Theories
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Superstring Theory — Duality Web Category
//! substrate: Rust
//!
//! Implements the five consistent superstring theories in 10D:
//! Type IIA, Type IIB, Heterotic E8xE8, Heterotic SO(32), and Type I,
//! connected by S-duality and T-duality. Green-Schwarz anomaly
//! cancellation constrains the gauge groups.
//!
//! ## Categorical Structure
//!
//! Category **SString**:
//!   Objects = superstring theories (5 vertices)
//!   Morphisms = dualities (S: g_s <-> 1/g_s, T: R <-> alpha'/R)
//!   Composition = duality chains
//!   Terminal object = M-theory (all 5 are limits of M-theory)
//!
//! ## H1 Obstruction
//!
//! H1 = |c_matter - 15| — central charge deviation from the
//! superstring critical value (c_matter = 15 for d=10 superstrings).
//! H1 = 0 for consistent superstring backgrounds.
//!
//! ## Tower
//!
//! down -> l068 (string theory: bosonic string, critical dimensions)
//! side -> l068_1 (M-theory: 11D unification of all 5 theories)
//! side -> l059_1 (QED: anomaly cancellation analogy)
//! up   -> l069 (AdS/CFT: string theory on AdS backgrounds)

pub mod superstrings;
