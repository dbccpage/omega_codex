// --- yaml
// title: l000_tcl
// file_name: tcl.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/tcl.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Topological Constraint Language (TCL) Types
//!
//! RCC-8 spatial relations and topological constraints.
//! Used by the Guard faculty to enforce boundaries between
//! Lambda execution regions.
//!
//! L_c satisfiability is NEXPTIME-complete but fundamentally computable.

use serde::{Deserialize, Serialize};

// ============================================================================
// RCC-8 Spatial Relations
// ============================================================================

/// RCC-8 spatial relations between logical regions.
/// Used by the Guard to enforce boundaries between Lambda execution regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpatialRelation {
    /// Disconnected — no shared boundary or interior
    DC,
    /// Externally connected — share boundary but not interior
    EC,
    /// Partial overlap — share some interior
    PO,
    /// Tangential proper part — x ⊂ y, touches boundary
    TPP,
    /// Non-tangential proper part — x ⊂ y, fully interior
    NTPP,
    /// Inverse of TPP
    TPPi,
    /// Inverse of NTPP
    NTPPi,
    /// Equal regions
    EQ,
}

/// A topological constraint on a Lambda region.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalConstraint {
    /// Source region (Lambda or module name)
    pub region_a: String,
    /// Target region
    pub region_b: String,
    /// Required spatial relation
    pub relation: SpatialRelation,
    /// Component count bound: c(region_a) ≤ max_components
    /// If 1, the region must be connected (single piece of logic).
    pub max_components: Option<usize>,
}

/// Result of pre-compilation TCL satisfiability check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TclVerdict {
    /// The constraint formula φ is satisfiable — Lambda may be built.
    Satisfiable,
    /// Unsatisfiable — impossible geometry or logical paradox detected.
    Unsatisfiable { reason: String },
    /// Connectivity violation — region has too many components.
    FragmentationDetected {
        components: usize,
        max_allowed: usize,
    },
}

impl TopologicalConstraint {
    /// Shorthand: require region_a to be fully contained in region_b (sandboxed).
    pub fn sandbox(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::NTPP,
            max_components: Some(1),
        }
    }

    /// Shorthand: require region_a to be completely isolated from region_b.
    pub fn isolate(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::DC,
            max_components: None,
        }
    }

    /// Shorthand: require a region to be connected (single component).
    pub fn connected(region: &str) -> Self {
        Self {
            region_a: region.to_string(),
            region_b: region.to_string(),
            relation: SpatialRelation::EQ,
            max_components: Some(1),
        }
    }
}
