//! Canonical Normal Forms crate (`ANA-057-NORMAL-FORMS`).
//!
//! Consolidates `contracts/` (envelope validation, 16 canonical terminals,
//! authority fence, quadrilateral checks, catalog audit) and `cochain/`
//! (BQNF slice, multigraph exactness, extrema/quantile routing, sign packets,
//! F2 spanning-forest switching, C4 orthogonality, and zero-float rationals).
//!
//! AuthorityEffect: None. `CERTIFIED_IMPLIES_AUTHORIZED = false`.

#![forbid(unsafe_code)]

pub mod ai;
pub mod cochain;
pub mod composition;
pub mod contracts;
pub mod domain;
pub mod ir;
pub mod relational;
pub mod rop;
pub mod tower;

/// Constant authority effect carried by this crate.
pub const AUTHORITY_EFFECT: contracts::AuthorityEffect = contracts::AuthorityEffect::None;

/// Certification never implies authorization.
pub const CERTIFIED_IMPLIES_AUTHORIZED: bool = false;
