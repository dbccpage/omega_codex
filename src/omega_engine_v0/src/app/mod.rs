//! Layer 2 (Application): outbound ports and the first four stages of the
//! White Barn pipeline (`barn` -> `entryway` -> `forge` -> `sieve`).
//!
//! Depends only on `crate::domain`, `crate::symbol_wire`, `crate::white_barn`,
//! and `crate::signed`. Zero external crates, zero network/disk I/O.
//! AuthorityEffect is always None.

pub mod barn;
pub mod entryway;
pub mod fake;
pub mod forge;
pub mod ports;
pub mod sieve;

pub const AUTHORITY_EFFECT: Option<&'static str> = None;
