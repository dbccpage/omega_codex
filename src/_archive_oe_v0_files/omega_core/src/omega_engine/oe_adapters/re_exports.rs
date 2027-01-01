//! Consolidated re-exports for oe_adapters layer.
//!
//! Groups tower lambda shims by source: L040 (Frustration Transport),
//! L079 (Topos & Sheaf Theory).

pub mod omega_engine_sign_topology {
    pub use crate::ascent::lambdas::l028_1::sign_topology::*;
}

// --- L040: Frustration Transport ---

pub mod constructor_thermodynamics {
    pub use crate::ascent::lambdas::l040::constructor_thermodynamics::*;
}
pub mod omega_engine_embedding {
    pub use crate::ascent::engine::runtime::embedding::*;
}
pub mod omega_engine_energy_auditor {
    // Relocated from l040 to meta_09 (2026-03-22) — code analyzer, not domain lambda
    pub use crate::ascent::theory::metas::meta_09::energy_auditor::*;
}
pub mod omega_engine_frustration_transport {
    pub use crate::ascent::lambdas::l040::frustration_transport::*;
}

// --- L079: Topos & Sheaf Theory ---

pub mod first_cut {
    pub use crate::ascent::lambdas::l079::first_cut::*;
}
pub mod omega_engine_code_presheaf {
    pub use crate::ascent::theory::ontology::violation_presheaf::*;
}
pub mod omega_engine_m5_coherence {
    pub use crate::ascent::lambdas::l079::m5_coherence::*;
}
pub mod omega_engine_presheaf {
    pub use crate::ascent::theory::ontology::tier_presheaf::*;
}
pub mod omega_engine_prompt_geometry {
    pub use crate::ascent::theory::metas::meta_04::prompt_geometry::*;
}
pub mod omega_engine_topos {
    pub use crate::ascent::lambdas::l079::obstruction::*;
}
pub mod omega_engine_topos_quantum {
    pub use crate::ascent::lambdas::l079::topos_quantum::*;
}
