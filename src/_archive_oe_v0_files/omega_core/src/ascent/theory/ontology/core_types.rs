// --- yaml
// title: l000_core_types
// file_name: core_types.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/core_types.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Core Types (Re-exported from `crate::types`)
//!
//! The fundamental ground field types the entire algebra is built over.
//! Canonical definitions live in `crate::types::*`. L000 re-exports them
//! so any consumer can import the full ground field from one path:
//!
//! ```rust
//! use crate::ascent::lambdas::l000::*;
//! ```
//!
//! ## Contents
//!
//! | Source | Types |
//! |--------|-------|
//! | `types::C64` | Complex number with full arithmetic |
//! | `types::category` | `Obj`, `Mor`, `FiniteCategory` |
//! | `types::ir` | `LiteralKind`, `Node`, `IR` |
//! | `types::quarantine` | `EpistemicState`, `PassiveState`, `ActiveState`, `Quarantine` |
//! | `types::topos` | `Functor`, `Presheaf`, `Adjunction` traits |

// Complex number — the scalar field
pub use crate::types::C64;

// Category theory primitives — objects and morphisms
pub use crate::types::category::{FiniteCategory, Mor, Obj};

// Intermediate representation — AST ground types
pub use crate::types::ir::{LiteralKind, Node, IR};

// Epistemic quarantine — type-level state separation
pub use crate::types::quarantine::{ActiveState, EpistemicState, PassiveState, Quarantine};

// Topos / Presheaf traits — categorical algebra
pub use crate::types::topos::{Adjunction, Functor, Presheaf};
