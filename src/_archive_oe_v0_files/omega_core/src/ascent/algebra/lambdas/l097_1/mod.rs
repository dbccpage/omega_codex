//! # L097_1 — DGLA / BV / BRST Cohomological Algebra
//!
//! Differential Graded Lie Algebra, Batalin-Vilkovisky formalism,
//! BRST presheaf cohomology, homotopy transfer, and derived moduli.
//!
//! Extracted from L097 (mega-lambda decomposition).
//!
//! ## Tower bridges
//!
//! - `l097::linear::Parity` — shared parity type (stays in L097)
//! - `l097_2::tqft` — TQFT uses DGLA differentials

pub mod brst_presheaf;
pub mod bv_algebra;
pub mod derived_moduli;
pub mod dgla;
pub mod homotopy_transfer;
pub mod l_infinity_operad;
