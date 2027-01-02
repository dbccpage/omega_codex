pub mod app_bridge;
pub mod ast_bridge;
pub mod compiler_bridge;
pub mod family_bridge;

// Relocated from oe_application/autopoietic/ (Phase 1 Location Repair)
pub mod courage_bridge;

pub use app_bridge::*;
pub use ast_bridge::*;
pub use compiler_bridge::*;
pub use family_bridge::*;

pub fn register(m: &pyo3::Bound<'_, pyo3::types::PyModule>) -> pyo3::PyResult<()> {
    app_bridge::register(m)?;
    compiler_bridge::register(m)?;
    family_bridge::register(m)?;
    Ok(())
}
