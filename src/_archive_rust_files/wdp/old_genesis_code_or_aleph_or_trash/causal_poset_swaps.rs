//! Reachability and incomparability in a finite precedence relation, and an
//! equal-cost check on the two legs of a diamond.
//!
//! Port of `code/python/src/wdp/genesis_bridges/causal_poset_swaps.py`
//! (omega_codex 7871113). No legacy code reused: anomalon cdbd787a9f
//! `omega_wdp/src/genesis_guarded_history.rs` builds guarded schedules from a
//! declared Source-25 packet, which this module does not.
//!
//! What is checked and what is not:
//! - [`CausalSwapSystem`] does not check that the precedences are acyclic or that
//!   their endpoints are among `events`; reachability is taken in the relation
//!   as given.
//! - [`verify_swap_diamond`] compares two sums of four supplied prices. It does
//!   not check that the two middle events are incomparable.
//! - Dropped: the Python `check_star_shaped_simple_connectivity` read two
//!   caller-supplied booleans (`prefix_closed`, `pi1_trivial`) and returned them.
//!   It computed no prefix closure and no fundamental group.

use std::collections::{BTreeMap, BTreeSet};

use num_rational::BigRational;
use num_traits::Zero;

use super::core::{refuse, Outcome, RefusalCode};

/// Events and directed precedence pairs `(earlier, later)`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CausalSwapSystem {
    pub events: Vec<String>,
    pub precedences: Vec<(String, String)>,
}

impl CausalSwapSystem {
    pub fn new(events: &[&str], precedences: &[(&str, &str)]) -> Self {
        Self {
            events: events.iter().map(|e| e.to_string()).collect(),
            precedences: precedences
                .iter()
                .map(|(a, b)| (a.to_string(), b.to_string()))
                .collect(),
        }
    }

    /// True if `src == dst` or a directed precedence path leads from `src` to `dst`.
    pub fn can_reach(&self, src: &str, dst: &str) -> bool {
        if src == dst {
            return true;
        }
        let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (u, v) in &self.precedences {
            adj.entry(u.as_str()).or_default().push(v.as_str());
        }
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        let mut stack = vec![src];
        while let Some(curr) = stack.pop() {
            for &next in adj.get(curr).map(Vec::as_slice).unwrap_or(&[]) {
                if next == dst {
                    return true;
                }
                if visited.insert(next) {
                    stack.push(next);
                }
            }
        }
        false
    }

    /// True iff `e1 != e2` and neither reaches the other.
    pub fn is_incomparable(&self, e1: &str, e2: &str) -> bool {
        e1 != e2 && !self.can_reach(e1, e2) && !self.can_reach(e2, e1)
    }
}

/// Prices on the legs `u -> v1 -> w` and `u -> v2 -> w`. A missing price is
/// zero, as with the Python `dict.get(key, 0)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SwapDiamondReceipt {
    pub p_uv1: BigRational,
    pub p_v1w: BigRational,
    pub p_uv2: BigRational,
    pub p_v2w: BigRational,
}

impl Default for SwapDiamondReceipt {
    fn default() -> Self {
        Self {
            p_uv1: BigRational::zero(),
            p_v1w: BigRational::zero(),
            p_uv2: BigRational::zero(),
            p_v2w: BigRational::zero(),
        }
    }
}

/// Accepts iff `(p_uv1 + p_v1w) - (p_uv2 + p_v2w) == 0`.
pub fn verify_swap_diamond(receipt: &SwapDiamondReceipt) -> Outcome<bool> {
    let curl = (&receipt.p_uv1 + &receipt.p_v1w) - (&receipt.p_uv2 + &receipt.p_v2w);
    if !curl.is_zero() {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("Non-zero price curl on swap diamond: {curl}"),
        );
    }
    Ok(true)
}
