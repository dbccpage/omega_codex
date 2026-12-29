//! Non-emptiness of a report list.
//!
//! Port of `code/python/src/wdp/genesis_bridges/self_reference.py`
//! (omega_codex 7871113). No legacy code reused.

use super::core::{refuse, Outcome, RefusalCode};

/// Refuses (`NotRetained`) an empty list.
pub fn linked_report_available<T>(reports: &[T]) -> Outcome<bool> {
    if reports.is_empty() {
        return refuse(RefusalCode::NotRetained, "No linked reports available");
    }
    Ok(true)
}
