//! Number of distinct images of a finite map.
//!
//! Port of `code/python/src/wdp/genesis_bridges/adapter_completeness.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! The Python name `unique_factorization_iff` is kept for traceability. The
//! function only counts distinct values `f(x)`; it checks no factorization.

use std::collections::BTreeSet;

/// `|{ f(x) : x in domain }|`.
pub fn unique_factorization_iff<X, Y: Ord>(domain: &[X], f: impl Fn(&X) -> Y) -> usize {
    domain.iter().map(f).collect::<BTreeSet<_>>().len()
}
