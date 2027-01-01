#![feature(generic_const_exprs)]
#![allow(incomplete_features)]
#![allow(
    clippy::needless_range_loop,       // Matrix/tensor indexing is clearer with explicit indices
    clippy::too_many_arguments,        // Physics/math functions naturally have many parameters
    clippy::type_complexity,           // Complex generic types are inherent to category theory
    clippy::should_implement_trait,    // from_str methods in domain types are intentional
    clippy::if_same_then_else,         // Some branches kept for clarity even when identical
)]
//! --- yaml
//! title: lib
//! file_name: lib.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/lib.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

pub mod compiler;
pub mod types;

pub mod auto_p;
pub mod auto_p_db;

pub mod omega_engine;

// Omniversal Ascent: the Tower of adjunctions
pub mod ascent;

use pyo3::prelude::*;

// ═══════════════════════════════════════════════════════════════
// Core types used across modules
// ═══════════════════════════════════════════════════════════════

#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct Violation {
    pub rule_id: String,
    pub msg: String,
    pub severity: u8,
}

#[macro_export]
macro_rules! define_atp_engine {
    (Name: $name:ident, Tier: $tier:ident, Contractibility: $cont:expr, DescentDimension: $dim:expr, Irreversible: $irr:expr) => {
        pub struct $name {
            pub tier: String,
            pub contractibility: bool,
            pub descent_dimension: f64,
            pub irreversible: bool,
        }
        impl $name {
            pub fn new() -> Self {
                Self {
                    tier: stringify!($tier).to_string(),
                    contractibility: $cont,
                    descent_dimension: $dim,
                    irreversible: $irr,
                }
            }
            pub fn check_contractibility(&self) -> bool {
                self.contractibility
            }
            pub fn measure_descent_dimension(&self) -> f64 {
                self.descent_dimension
            }
            pub fn is_irreversible(&self) -> bool {
                self.irreversible
            }
            pub fn validate_fundamental_group(&self) -> Result<(), String> {
                if self.contractibility {
                    Ok(())
                } else {
                    Err(format!(
                        "{} is torn and not contractible",
                        stringify!($name)
                    ))
                }
            }
        }
    };
}

// ═══════════════════════════════════════════════════════════════
// PyO3 Module Registration
// ═══════════════════════════════════════════════════════════════

#[pymodule]
fn anomalon_core(_py: Python<'_>, m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;

    // ── Unified Python Bridge (Compiler, Engine, Family) ──
    crate::omega_engine::oe_adapters::python_bridge::register(m)?;

    // ── Prompt Geometry: perceive, rs_out_prompt, types ──
    // Direct paths through ascent tower (re-exports only forward types, not #[pyfunction]s)
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::PromptClass>()?;
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::MorphismType>()?;
    m.add_class::<crate::ascent::theory::metas::meta_04::prompt_geometry::PromptGeometry>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::perceive,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::rs_out_prompt,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::theory::metas::meta_04::prompt_geometry::rs_out_prompt_verbose,
        m
    )?)?;

    // ── SBE (Symmetry-Breaking Engine) ──
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l097::symmetry_breaking_engine::sbe_density_matrix,
        m
    )?)?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l097::symmetry_breaking_engine::sbe_config_default,
        m
    )?)?;

    // ── Solve Router ──
    m.add_class::<crate::ascent::lambdas::l161::solve_router::SolvePath>()?;
    m.add_function(pyo3::wrap_pyfunction!(
        crate::ascent::lambdas::l161::solve_router::choose_solve_path,
        m
    )?)?;

    // ── MERA (Multiscale Entanglement Renormalization Ansatz) ──
    crate::ascent::lambdas::l166::mera::register(m)?;

    // ── Lefschetz Thimble Engine (contour deformation + semantic bridge) ──
    crate::ascent::algebra::lambdas::l023_1::lefschetz_thimble::register_pyo3(m)?;

    // ── Everett (Many-Worlds DAG + CDCL + Healing) ──
    crate::ascent::lambdas::l164::everett::register_pyo3(m)?;

    // ── Courage Solve Bridge ──
    crate::omega_engine::oe_adapters::python_bridge::courage_bridge::register_pyo3(m)?;
    crate::ascent::engine::reasoning::tower_projection::register_pyo3(m)?;

    Ok(())
}
