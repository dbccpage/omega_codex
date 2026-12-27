//! Bounded finite NF-IR slice (to be replaced by the full modular `ir/`
//! migration in Phase 2).
//!
//! Includes the finite kernel-refinement decoder (`decode_from_finite`),
//! scalar lowering, subsumption reachability with dead-check elimination, and
//! the commutative 7-level terminal severity semilattice join (`NF-16`, `NF-34`).
//!
//! AuthorityEffect: None.

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;
use std::collections::{BTreeMap, BTreeSet};

/// Kernel specification: functional dependencies as column-index pairs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelSpec {
    pub fds: Vec<(Vec<usize>, usize)>,
}

/// Evaluates a kernel spec over string rows: returns witness row pairs that
/// violate an FD, in deterministic order.
pub fn evaluate_kernel(spec: &KernelSpec, rows: &[Vec<String>]) -> Vec<(usize, usize, usize)> {
    let mut witnesses = Vec::new();
    for (fd_idx, (det, dep)) in spec.fds.iter().enumerate() {
        for i in 0..rows.len() {
            for j in (i + 1)..rows.len() {
                if det.iter().all(|&c| rows[i].get(c) == rows[j].get(c))
                    && rows[i].get(*dep) != rows[j].get(*dep)
                {
                    witnesses.push((fd_idx, i, j));
                }
            }
        }
    }
    witnesses
}

/// Finite kernel-refinement decoder (`decode_from_finite`): given a coarse
/// projection `p` and a finer projection `q` over a finite carrier listed
/// explicitly, returns the decoder from `q`-values to `p`-values when `q`
/// refines `p` on every listed element; otherwise refuses.
pub fn decode_from_finite(
    carrier: &[String],
    p: &BTreeMap<String, String>,
    q: &BTreeMap<String, String>,
) -> Result<BTreeMap<String, String>, Refusal> {
    let mut decoder: BTreeMap<String, String> = BTreeMap::new();
    for x in carrier {
        let (Some(pv), Some(qv)) = (p.get(x), q.get(x)) else {
            return Err(Refusal::simple(
                "DECODE_INCOMPLETE",
                "projection missing for a carrier element",
                CanonicalTerminal::Refuse,
            ));
        };
        match decoder.get(qv) {
            Some(existing) if existing != pv => {
                return Err(Refusal::simple(
                    "DECODE_NOT_REFINEMENT",
                    "finer projection does not refine the coarser one",
                    CanonicalTerminal::Refuse,
                ));
            }
            _ => {
                decoder.insert(qv.clone(), pv.clone());
            }
        }
    }
    Ok(decoder)
}

/// Scalar lowering (`ir_lowering.py`): lowers a scalar term to its canonical
/// text form. Integer terms keep exact integer text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarTerm {
    Int(i64),
    Text(String),
    Bool(bool),
}

pub fn lower_scalar(term: &ScalarTerm) -> String {
    match term {
        ScalarTerm::Int(v) => v.to_string(),
        ScalarTerm::Text(s) => s.clone(),
        ScalarTerm::Bool(b) => b.to_string(),
    }
}

/// Parses an integer scalar strictly: any decimal point or exponent refuses.
pub fn parse_int_scalar(text: &str) -> Result<i64, Refusal> {
    if text.contains('.') || text.contains('e') || text.contains('E') {
        return Err(Refusal::simple(
            "LOWERING_NON_INTEGER",
            "integer scalar carries a fractional or exponent marker",
            CanonicalTerminal::Refuse,
        ));
    }
    text.parse::<i64>().map_err(|_| {
        Refusal::simple(
            "LOWERING_PARSE",
            "scalar is not an integer",
            CanonicalTerminal::Refuse,
        )
    })
}

/// Subsumption lattice (`ir_subsumption.py`): `edges` records
/// `a subsumes b` (a check for `a` makes the check for `b` redundant on terms).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SubsumptionLattice {
    pub edges: BTreeSet<(String, String)>,
}

impl SubsumptionLattice {
    /// Reflexive-transitive closure reachability.
    pub fn subsumes(&self, a: &str, b: &str) -> bool {
        if a == b {
            return true;
        }
        let mut seen = BTreeSet::new();
        let mut stack = vec![a.to_string()];
        while let Some(cur) = stack.pop() {
            if cur == b {
                return true;
            }
            if !seen.insert(cur.clone()) {
                continue;
            }
            for (x, y) in &self.edges {
                if *x == cur {
                    stack.push(y.clone());
                }
            }
        }
        false
    }

    /// Dead-check elimination: keeps only checks not subsumed by another kept
    /// check, preserving input order.
    pub fn eliminate_dead_checks(&self, checks: &[String]) -> Vec<String> {
        let mut kept: Vec<String> = Vec::new();
        for check in checks {
            if kept.iter().any(|k| self.subsumes(k, check)) {
                continue;
            }
            kept.retain(|k| !self.subsumes(check, k));
            kept.push(check.clone());
        }
        kept
    }

    /// Poset law check on the listed elements: antisymmetry fails when two
    /// distinct elements subsume each other.
    pub fn antisymmetry_violation(&self, elements: &[String]) -> Option<(String, String)> {
        for a in elements {
            for b in elements {
                if a != b && self.subsumes(a, b) && self.subsumes(b, a) {
                    return Some((a.clone(), b.clone()));
                }
            }
        }
        None
    }
}

/// Seven-level wiring terminal severity order (`ir_wiring.py`).
pub const TERMINAL_SEVERITY_ORDER: [CanonicalTerminal; 7] = [
    CanonicalTerminal::Preserve,
    CanonicalTerminal::Repair,
    CanonicalTerminal::Quarantine,
    CanonicalTerminal::Recompute,
    CanonicalTerminal::Invalidate,
    CanonicalTerminal::Reject,
    CanonicalTerminal::Refuse,
];

/// Severity rank of a canonical terminal in the 7-level wiring semilattice;
/// terminals outside the 7-level sequence fail closed at `Refuse` (6).
pub fn terminal_severity_rank(terminal: CanonicalTerminal) -> u8 {
    match terminal {
        CanonicalTerminal::Preserve => 0,
        CanonicalTerminal::Repair => 1,
        CanonicalTerminal::Quarantine => 2,
        CanonicalTerminal::Recompute => 3,
        CanonicalTerminal::Invalidate => 4,
        CanonicalTerminal::Reject => 5,
        _ => 6,
    }
}

/// True for the admitted wiring terminals `Preserve`, `Repair`, `Quarantine`.
pub fn is_admitted_terminal(terminal: CanonicalTerminal) -> bool {
    matches!(
        terminal,
        CanonicalTerminal::Preserve | CanonicalTerminal::Repair | CanonicalTerminal::Quarantine
    )
}

/// Commutative, associative, idempotent least upper bound over the 7-level
/// terminal severity semilattice (`Preserve` is the identity; unknown tokens
/// fail closed to `Refuse`).
pub fn join_canonical_terminals(terminals: &[CanonicalTerminal]) -> CanonicalTerminal {
    let mut best = CanonicalTerminal::Preserve;
    let mut best_rank = 0u8;
    for &t in terminals {
        let rank = terminal_severity_rank(t);
        if rank > best_rank {
            best_rank = rank;
            best = match rank {
                0 => CanonicalTerminal::Preserve,
                1 => CanonicalTerminal::Repair,
                2 => CanonicalTerminal::Quarantine,
                3 => CanonicalTerminal::Recompute,
                4 => CanonicalTerminal::Invalidate,
                5 => CanonicalTerminal::Reject,
                _ => CanonicalTerminal::Refuse,
            };
        }
    }
    best
}

/// One wiring node: a named pass with a typed [`CanonicalTerminal`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WiringNode {
    pub name: String,
    pub terminal: CanonicalTerminal,
}

/// Evaluates a sequential wiring composition using [`join_canonical_terminals`].
pub fn evaluate_wiring_sequence(nodes: &[WiringNode]) -> CanonicalTerminal {
    let terminals: Vec<CanonicalTerminal> = nodes.iter().map(|n| n.terminal).collect();
    join_canonical_terminals(&terminals)
}
