//! Rust:Python code-line census and the shrink-only Python budget gate.
//!
//! The 4:1 target counts live Rust against live Python, with the excluded
//! classes declared in `language_census_manifest.json` (decided by Jeremy on
//! 2026-10-27). The gate fails when live Python exceeds the budget, when a change
//! raises the budget, or when a change widens the exclusions.
//! AuthorityEffect: None.

pub mod census;
pub mod count;
pub mod manifest;

pub use census::{check, ratio_text, render, take, Census, Finding, MANIFEST_PATH};
pub use count::{code_lines, Language};
pub use manifest::{Manifest, ManifestError, Rule};
