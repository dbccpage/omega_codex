//! L098 — Synthetic Differential Geometry (refactored)
//!
//! After decomposition audit:
//!   - graded_modal  → re-exported from l098_2 (Graded Comonad)
//!   - effect_system → re-exported from l098_1 (Effect Row Algebra)
//!   - quantum_info_geometry REMOVED — duplicate of l050 (Information Geometry)
//!     and l022_1 (Quantum Fisher Information). Nobody imported it externally.

// Re-exports for backward compatibility — existing `l098::graded_modal::*`
// and `l098::effect_system::*` paths continue to resolve.
pub use crate::ascent::lambdas::l098_1::effect_system;
pub use crate::ascent::lambdas::l098_2::graded_modal;
