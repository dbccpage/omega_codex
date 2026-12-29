//! Local consistency vs global inconsistency across claim contexts (`DER-13003`, Milestone 10.4).
//!
//! Mirrors `fm/lean/Math/Reasoning/ContextualInconsistency.lean`:
//! - a `ClaimContext` constrains a subset of boolean variables `0..n_vars`;
//! - `locally_consistent`: every individual context has a satisfying global assignment;
//! - `pairwise_consistent`: every pair of contexts has a common global assignment;
//! - `globally_consistent`: one global assignment satisfies every context simultaneously;
//! - 3-context odd-XOR cycle (`x0 != x1`, `x1 != x2`, `x2 != x0` on `3` variables): locally and
//!   pairwise consistent, yet globally inconsistent across all `2^3 = 8` assignments, triggering
//!   `BookDecision::RefusedGlobalObstruction` instead of silent last-write-wins merging.
//! Exact boolean/integer logic only; zero floating point.

/// One context in a finite boolean claim book: a name and an exact boolean predicate over bitmasks `0..(1<<n_vars)`.
#[derive(Clone, Debug)]
pub struct ClaimContext {
    pub name: String,
    /// Bitmask of global assignments `a in 0..(1 << n_vars)` accepted by this context (`n_vars <= 6`).
    pub accepted_mask: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BookDecision {
    /// At least one global assignment satisfies every context; returns the lowest witness assignment.
    AdmittedGlobalWitness { witness_assignment: usize },
    /// A single context has zero satisfying assignments.
    RefusedEmptyContext { context_index: usize },
    /// Every individual context (and optionally every pair) is satisfiable, yet no global assignment
    /// satisfies all contexts simultaneously.
    RefusedGlobalObstruction { pairwise_consistent: bool },
}

impl BookDecision {
    pub fn code(&self) -> &'static str {
        match self {
            BookDecision::AdmittedGlobalWitness { .. } => "BOOK_GLOBALLY_CONSISTENT",
            BookDecision::RefusedEmptyContext { .. } => "BOOK_EMPTY_CONTEXT",
            BookDecision::RefusedGlobalObstruction { .. } => "BOOK_CONTEXTUAL_OBSTRUCTION",
        }
    }
}

pub fn universe_mask(n_vars: usize) -> u64 {
    assert!(n_vars <= 6, "n_vars <= 6 so 2^n_vars <= 64");
    if n_vars == 6 {
        u64::MAX
    } else {
        (1u64 << (1usize << n_vars)) - 1
    }
}

pub fn is_locally_consistent(n_vars: usize, contexts: &[ClaimContext]) -> bool {
    let u = universe_mask(n_vars);
    contexts.iter().all(|c| (c.accepted_mask & u) != 0)
}

pub fn is_pairwise_consistent(n_vars: usize, contexts: &[ClaimContext]) -> bool {
    let u = universe_mask(n_vars);
    for i in 0..contexts.len() {
        for j in (i + 1)..contexts.len() {
            if (contexts[i].accepted_mask & contexts[j].accepted_mask & u) == 0 {
                return false;
            }
        }
    }
    true
}

pub fn decide_claim_book(n_vars: usize, contexts: &[ClaimContext]) -> BookDecision {
    let u = universe_mask(n_vars);
    for (idx, c) in contexts.iter().enumerate() {
        if (c.accepted_mask & u) == 0 {
            return BookDecision::RefusedEmptyContext { context_index: idx };
        }
    }
    let mut inter = u;
    for c in contexts {
        inter &= c.accepted_mask;
    }
    if inter != 0 {
        BookDecision::AdmittedGlobalWitness {
            witness_assignment: inter.trailing_zeros() as usize,
        }
    } else {
        BookDecision::RefusedGlobalObstruction {
            pairwise_consistent: is_pairwise_consistent(n_vars, contexts),
        }
    }
}

/// Canonical 3-variable odd-XOR cycle (`x0 != x1`, `x1 != x2`, `x2 != x0`).
pub fn three_context_xor_cycle() -> Vec<ClaimContext> {
    let mk = |name: &str, i: usize, j: usize| -> ClaimContext {
        let mut mask = 0u64;
        for a in 0usize..8 {
            let bi = (a >> i) & 1;
            let bj = (a >> j) & 1;
            if bi != bj {
                mask |= 1u64 << a;
            }
        }
        ClaimContext {
            name: name.to_string(),
            accepted_mask: mask,
        }
    };
    vec![mk("c01", 0, 1), mk("c12", 1, 2), mk("c20", 2, 0)]
}
