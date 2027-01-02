//! Consolidated re-exports for oe_infrastructure layer.
//!
//! Groups tower lambda shims by source: L097 (Quantum Computation),
//! L035 (Symmetry Analysis).

// --- L097: Quantum Computation ---

pub mod omega_engine_fsp_program {}
pub mod omega_engine_quantum {
    pub use crate::ascent::lambdas::l097::quantum_density::*;
}
pub mod omega_engine_quip {
    pub use crate::ascent::lambdas::l097::quip::*;
}
pub mod omega_engine_sbe {
    pub use crate::ascent::lambdas::l097::symmetry_breaking_engine::*;
}
pub mod omniversal_bridge {
    pub use crate::ascent::lambdas::l097_5::omniversal_bridge::*;
}
pub mod omega_engine_sign_resolution {
    pub use crate::ascent::lambdas::l097_3::sign_resolution::*;
}

// --- L035: Symmetry Analysis ---

pub mod omega_engine_symmetry_analysis {
    pub use crate::ascent::lambdas::l035::symmetry_analysis::*;
}
pub mod omega_engine_gauge_optimizer {
    pub use crate::ascent::lambdas::l035::gauge_optimizer::*;
}
