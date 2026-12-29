//! Exact computation of `(v1 + v2) - v2` entrywise.
//!
//! Port of `code/python/src/wdp/genesis_bridges/guarded_chain.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! This returns `v1` whenever the lengths match; it is an exact-arithmetic
//! instance of the cancellation law, not a model of guarded chains.

use num_rational::BigRational;

use super::core::{refuse, Outcome, RefusalCode};

/// `((v1[i] + v2[i]) - v2[i])_i`; refuses a length mismatch.
pub fn add_vec_sub_vec_cancel(
    v1: &[BigRational],
    v2: &[BigRational],
) -> Outcome<Vec<BigRational>> {
    if v1.len() != v2.len() {
        return refuse(RefusalCode::InvalidInput, "Vector length mismatch");
    }
    Ok(v1.iter().zip(v2).map(|(a, b)| (a + b) - b).collect())
}
