//! NF-IR compiler and micro-kernel ported from
//! `python/normal_forms/{ir_kernel,ir_lowering,ir_subsumption,ir_wiring}.py`.
//!
//! Includes the finite kernel-refinement decoder (`decode_from_finite`),
//! scalar lowering, the subsumption lattice with dead-check elimination, and
//! the operadic wiring compiler (`NF-16`).
//!
//! AuthorityEffect: None.

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;
use std::collections::{BTreeMap, BTreeSet};

/// Kernel specification: rows keyed by a field, with FDs as index pairs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelSpec {
    pub key_field: usize,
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
/// text form. Integer terms keep exact integer text; a decimal point in an
/// integer term refuses lowering.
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

    /// Poset law check on the listed elements: reflexivity holds by
    /// construction; antisymmetry fails when two distinct elements subsume
    /// each other.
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

/// Wiring compiler (`ir_wiring.py`): admitted terminals for wiring joins.
pub const WIRING_ADMITTED_TERMINALS: [&str; 3] = ["Preserve", "Repair", "Quarantine"];

pub fn is_admitted_terminal(terminal: &str) -> bool {
    WIRING_ADMITTED_TERMINALS.contains(&terminal)
}

/// Joins canonical terminals on terms: `Preserve` is the identity, `Repair`
/// dominates `Preserve`, and any non-admitted terminal refuses the join.
pub fn join_canonical_terminals(terminals: &[String]) -> Result<String, Refusal> {
    let mut acc = "Preserve".to_string();
    for t in terminals {
        if !is_admitted_terminal(t) {
            return Err(Refusal::simple(
                "WIRING_TERMINAL_NOT_ADMITTED",
                "terminal is not admitted for wiring",
                CanonicalTerminal::Refuse,
            ));
        }
        if t == "Repair" || t == "Quarantine" {
            acc = t.clone();
        }
    }
    Ok(acc)
}

/// One wiring node: a named pass with an output terminal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WiringNode {
    pub name: String,
    pub terminal: String,
}

/// Evaluates a sequential wiring composition; the joined terminal is the
/// composition result on terms.
pub fn evaluate_wiring_sequence(nodes: &[WiringNode]) -> Result<String, Refusal> {
    let terminals: Vec<String> = nodes.iter().map(|n| n.terminal.clone()).collect();
    join_canonical_terminals(&terminals)
}
