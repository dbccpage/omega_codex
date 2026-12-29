//! Exact MUB(6) projector-polytope wall verifier — the Apache reproduction lane.
//!
//! Upstream: Apache-2.0 / Invariant Systems (c) 2026. See `public-export/` for the
//! original bundle and `PROVENANCE.md` for the quarantine boundary. This crate is a
//! line-by-line Rust port that reproduces/verifies the load-bearing two-sided wall
//! theorem `max f = W = (88 + 3*sqrt(6))/100`; it mints no authority.
//!
//! The `mub_d10_wall/` subtree is a shareable extension lane against that Zenodo
//! baseline: it reproduces Noah Erlwein's d=10 critical value, raises the
//! precision/PSLQ menu, and corrects the stabilizer mechanism to a `Z/2`
//! antiunitary real structure. It remains evidence only, not a MUB(10) theorem.
//!
//! The Omega-native reconstruction that used to live here (`omega_native`,
//! `deep_run`, `primitive_map`) was relocated to the `omega_mub` crate (2026-06-19)
//! to keep our IP out of this Apache-derived crate. `omega_mub` depends on this
//! crate for the exact cyclotomic arithmetic; this crate does NOT depend on
//! `omega_mub`.
//! The `finite_cover/` module is new, self-contained work in this lane: exact
//! finite-cover exclusion certificates for a fourth mutually unbiased vector,
//! built only on the exact arithmetic above. Its certificates are local and
//! vector-level; none of them bears on whether `MUB(6) = 3`.
#[path = "apache_verifier.rs"]
pub mod apache_verifier;
#[path = "artifact_manifest.rs"]
pub mod artifact_manifest;
#[path = "d10_extension.rs"]
pub mod d10_extension;
#[path = "comparison_exact.rs"]
pub mod exact;
#[path = "comparison_finite_cover.rs"]
pub mod finite_cover;
#[path = "comparison_wall.rs"]
pub mod wall;
