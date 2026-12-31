//! --- yaml
//! title: topological_geology
//! file_name: topological_geology/mod.rs
//! status: Coal
//! invariance_level: Tier 4
//! logic_system: Topological Geology
//! substrate: Rust
//! version: 2
//! ---
//!
//! # Topological Geology
//!
//! ## Submodules:
//! - `seismic` - SeismicVoxel, SublevelSet, convection (Problems 16-17)
//! - `stress` - StressState, MohrCoulombEnvelope, FailureVerdict (Problem 21)
//! - `hydraulics` - HydraulicEdge, HydraulicNode, DarcyFlux (Problem 22)
//! - `stratigraphy` - WellLogEntry, WellLog, StratigraphicCorrelation, Regge calculus (Problems 23-24)
//! - `structural` - KnottedStratum, GeochemicalManifold (Problems 19-20)

pub mod hydraulics;
pub mod seismic;
pub mod stratigraphy;
pub mod stress;
pub mod structural;

// Re-export all public items for backward compatibility
pub use hydraulics::*;
pub use seismic::*;
pub use stratigraphy::*;
pub use stress::*;
pub use structural::*;
