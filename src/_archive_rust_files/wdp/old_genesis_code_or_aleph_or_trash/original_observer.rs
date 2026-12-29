//! Concatenation of two histories.
//!
//! Port of `code/python/src/wdp/genesis_bridges/original_observer.py`
//! (omega_codex 7871113). No legacy code reused.

/// `h1 ++ h2`.
pub fn history_update_append<T: Clone>(h1: &[T], h2: &[T]) -> Vec<T> {
    h1.iter().chain(h2).cloned().collect()
}
