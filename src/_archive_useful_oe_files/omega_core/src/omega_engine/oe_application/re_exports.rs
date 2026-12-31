//! Consolidated re-exports for oe_application layer.
//!
//! Groups tower lambda shims by source: L108 (Self-Audit / Autopoietic).
//! Canonical paths updated by Phase 1 Location Repair.

// --- L108: Self-Audit / Autopoietic (canonical: ascent/algebra/lambdas/l108/) ---

pub mod omega_engine_antibody_system {
    pub use crate::ascent::algebra::lambdas::l108::antibody_system::*;
}
pub mod omega_engine_crystallizer {
    pub use crate::ascent::algebra::lambdas::l108::crystallizer::*;
}
pub mod omega_engine_diamond_audit {
    pub use crate::ascent::algebra::lambdas::l108::diamond_audit::*;
}
pub mod omega_engine_epistemic_immune {
    pub use crate::ascent::algebra::lambdas::l108::epistemic_immune::*;
}
pub mod omega_engine_bezdomny {
    pub use crate::ascent::algebra::lambdas::l108::bezdomny::*;
}
pub mod omega_engine_hamiltonian_antibody {
    pub use crate::ascent::algebra::lambdas::l108::hamiltonian_antibody::*;
}
pub mod omega_engine_abadonna {
    pub use crate::ascent::algebra::lambdas::l108::autopoietic_builder::*;
}
pub mod omega_engine_immune {
    pub use crate::ascent::algebra::lambdas::l108::immune::*;
}
pub mod omega_engine_obstruction_map {
    pub use crate::ascent::algebra::lambdas::l108::obstruction_map::*;
}
pub mod omega_engine_omphalos {
    pub use crate::ascent::engine::pontius_pilate::*;
}
pub mod lambda_discovery {
    pub use crate::ascent::algebra::lambdas::l108::lambda_discovery::*;
}
pub mod lambda_sandbox {
    pub use crate::ascent::algebra::lambdas::l108::lambda_sandbox::*;
}

// --- Special relocations (not l108) ---

pub mod omega_engine_trace {
    pub use crate::omega_engine::oe_domain::epistemic_trace::*;
}

// --- Relocated to ascent/engine/ (Phase 2 Procedural Repair) ---

pub mod omega_engine_hella {
    pub use crate::ascent::engine::pipeline::hygiene_gate::*;
}
pub mod omega_engine_intern {
    pub use crate::ascent::engine::runtime::intern::*;
}
pub mod omega_engine_motifs {
    pub use crate::ascent::engine::reasoning::motif_miner::*;
}
pub mod omega_engine_uns {
    pub use crate::ascent::engine::runtime::narrative_service::*;
}

// --- Remaining in adapters (not relocated) ---

pub mod omega_engine_lean4_sentinel {
    pub use crate::omega_engine::oe_adapters::lean4_bridge::sentinel::*;
}
