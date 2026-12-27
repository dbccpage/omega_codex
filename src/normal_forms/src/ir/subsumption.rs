//! Subsumption lattice and dead-check elimination (NF-IR layer 2).
//!
//! Ported from `atlas/ANA-057-NORMAL-FORMS/code/python/normal_forms/ir_subsumption.py`
//! and aligned with `code/rust/checks/normal_forms/ir/subsumption.rs`.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use std::collections::{BTreeMap, BTreeSet};

use super::kernel::{
    evaluate_nf_kernel, KernelEvaluationReceipt, LawMode, NFKernelSpec, Row,
};
use super::value::{str_list_repr, str_tuple_repr};

/// Directed refinement arrow `stronger_id <= weaker_id`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubsumptionArrow {
    pub stronger_id: String,
    pub weaker_id: String,
    pub family: String,
    pub condition: String,
}

impl SubsumptionArrow {
    pub fn new(stronger_id: &str, weaker_id: &str, family: &str, condition: &str) -> Self {
        Self {
            stronger_id: stronger_id.to_string(),
            weaker_id: weaker_id.to_string(),
            family: family.to_string(),
            condition: condition.to_string(),
        }
    }
}

/// Audit record for a pass elided through subsumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElidedCheckRecord {
    pub elided_index: usize,
    pub elided_contract_id: String,
    pub subsumed_by_index: usize,
    pub subsumed_by_contract_id: String,
    pub reason: String,
}

/// Receipt emitted by [`run_kernel_pipeline_with_dce`].
#[derive(Clone, Debug, PartialEq)]
pub struct SubsumptionOptimizationReceipt {
    pub input_pass_count: usize,
    pub executed_pass_count: usize,
    pub elided_pass_count: usize,
    pub elided_records: Vec<ElidedCheckRecord>,
    pub executed_receipts: Vec<KernelEvaluationReceipt>,
    pub final_terminal: String,
    pub admitted: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub certified_implies_authorized: bool,
}

const CANONICAL_ARROWS: &[(&str, &str, &str, &str)] = &[
    (
        "nf.classical.6nf",
        "nf.classical.5nf",
        "classical",
        "Shared relvar heading and join/key dependency cover",
    ),
    (
        "nf.classical.5nf",
        "nf.classical.4nf",
        "classical",
        "Shared relvar heading; every MVD is an implied JD",
    ),
    (
        "nf.classical.4nf",
        "nf.classical.bcnf",
        "classical",
        "Shared relvar heading; every FD is a single-valued MVD",
    ),
    (
        "nf.classical.bcnf",
        "nf.classical.3nf",
        "classical",
        "Shared relvar heading and functional dependency cover",
    ),
    (
        "nf.classical.3nf",
        "nf.classical.2nf",
        "classical",
        "Shared relvar heading and candidate key set",
    ),
    (
        "nf.classical.2nf",
        "nf.classical.1nf",
        "classical",
        "Shared relvar heading with atomic attribute domains",
    ),
    (
        "nf.classical.1nf",
        "nf.classical.0nf",
        "classical",
        "Every 1NF relation is a valid 0NF relation",
    ),
    (
        "nf.derivation.apnf",
        "nf.wdp.wdnf",
        "derivation_wdp",
        "Constructive apartness (irreflexive, symmetric, cotransitive) on |X| >= 2 implies witnessed irreflexive cut",
    ),
    (
        "nf.wdp.wdnf",
        "nf.derivation.pdnf",
        "derivation_wdp",
        "WDP Level 00 admitted cut satisfies PDNF witnessed irreflexive difference",
    ),
    (
        "nf.derivation.pdnf",
        "nf.derivation.obnf",
        "derivation_wdp",
        "Shared carrier and protected determinant law",
    ),
    (
        "nf.derivation.sernf",
        "nf.coda.mur_transport:TransportOk",
        "representation_transport",
        "Split extension-retraction (r_N o u_N = id) implies lossless representation transport",
    ),
    (
        "nf.coda.mur_transport:TransportOk",
        "nf.coda.mur_transport:DegradedTransportWithLoss",
        "representation_transport",
        "Lossless transport (zero erased fields) satisfies loss-ledgered transport",
    ),
    (
        "nf.derivation.sernf",
        "nf.coda.mur_transport",
        "representation_transport",
        "Split extension-retraction satisfies CODA_MUR representation transport",
    ),
];

/// Returns the thirteen canonical subsumption arrows in declared source order.
pub fn canonical_subsumption_arrows() -> Vec<SubsumptionArrow> {
    CANONICAL_ARROWS
        .iter()
        .map(|(s, w, f, c)| SubsumptionArrow::new(s, w, f, c))
        .collect()
}

fn reachability(arrows: &[SubsumptionArrow]) -> BTreeMap<String, BTreeSet<String>> {
    let mut adj: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for a in arrows {
        adj.entry(&a.stronger_id).or_default().insert(&a.weaker_id);
        adj.entry(&a.weaker_id).or_default();
    }
    let mut closure = BTreeMap::new();
    for &start in adj.keys() {
        let mut visited: BTreeSet<String> = BTreeSet::from([start.to_string()]);
        let mut stack = vec![start];
        while let Some(curr) = stack.pop() {
            for &nxt in adj.get(curr).into_iter().flatten() {
                if visited.insert(nxt.to_string()) {
                    stack.push(nxt);
                }
            }
        }
        closure.insert(start.to_string(), visited);
    }
    closure
}

fn active_arrows(arrows: Option<&[SubsumptionArrow]>) -> Vec<SubsumptionArrow> {
    arrows
        .map(<[_]>::to_vec)
        .unwrap_or_else(canonical_subsumption_arrows)
}

/// Checks reflexivity, antisymmetry (no cycles), and transitivity of the poset
/// generated by `arrows` (or the 13 canonical arrows when `None`).
pub fn verify_subsumption_poset_laws(arrows: Option<&[SubsumptionArrow]>) -> (bool, Vec<String>) {
    let arrows = active_arrows(arrows);
    let mut violations = Vec::new();
    for e in &arrows {
        if e.stronger_id == e.weaker_id {
            violations.push(format!(
                "Explicit self-loop edge not permitted: {} <= {}",
                e.stronger_id, e.weaker_id
            ));
        }
    }
    let closure = reachability(&arrows);
    for (node, reach) in &closure {
        if !reach.contains(node) {
            violations.push(format!("Reflexivity failed for node '{node}'"));
        }
    }
    let nodes: Vec<&String> = closure.keys().collect();
    for (i, a) in nodes.iter().enumerate() {
        for b in &nodes[i + 1..] {
            if closure[*a].contains(*b) && closure[*b].contains(*a) {
                violations.push(format!(
                    "Antisymmetry violation (cycle detected): '{a}' <= '{b}' and '{b}' <= '{a}'"
                ));
            }
        }
    }
    for a in &nodes {
        for b in &closure[*a] {
            for c in closure.get(b).into_iter().flatten() {
                if !closure[*a].contains(c) {
                    violations.push(format!(
                        "Transitivity violation: '{a}' <= '{b}' and '{b}' <= '{c}', but '{c}' not in reach('{a}')"
                    ));
                }
            }
        }
    }
    (violations.is_empty(), violations)
}

/// Returns true iff `stronger_id <= weaker_id` in the reflexive-transitive poset.
pub fn subsumes_contract(
    stronger_id: &str,
    weaker_id: &str,
    arrows: Option<&[SubsumptionArrow]>,
) -> bool {
    if stronger_id == weaker_id {
        return true;
    }
    reachability(&active_arrows(arrows))
        .get(stronger_id)
        .is_some_and(|r| r.contains(weaker_id))
}

/// Checks whether an admitted `stronger` kernel spec subsumes `weaker`.
pub fn subsumes_kernel_spec(
    stronger: &NFKernelSpec,
    weaker: &NFKernelSpec,
    arrows: Option<&[SubsumptionArrow]>,
) -> (bool, String) {
    if stronger.key_field != weaker.key_field {
        return (
            false,
            format!("Key field mismatch: {} != {}", stronger.key_field, weaker.key_field),
        );
    }
    if stronger.law_mode != weaker.law_mode {
        return (
            false,
            format!(
                "Law mode mismatch: {} != {}",
                stronger.law_mode.as_str(),
                weaker.law_mode.as_str()
            ),
        );
    }
    if weaker.require_support_floor && !stronger.require_support_floor {
        return (
            false,
            "Weaker spec requires support floor |X| >= 2, but stronger spec does not.".to_string(),
        );
    }
    if weaker.require_irreflexivity_declaration && !stronger.require_irreflexivity_declaration {
        return (
            false,
            "Weaker spec requires irreflexivity declaration, but stronger spec does not."
                .to_string(),
        );
    }
    if weaker.require_protected_law_declaration
        && (!stronger.require_protected_law_declaration || weaker.protected_law_fields.is_empty())
    {
        return (
            false,
            "Weaker spec requires protected law declaration that is absent.".to_string(),
        );
    }
    if !subsumes_contract(&stronger.contract_id, &weaker.contract_id, arrows) {
        return (
            false,
            format!(
                "Contract '{}' does not subsume '{}'.",
                stronger.contract_id, weaker.contract_id
            ),
        );
    }
    match &stronger.law_mode {
        LawMode::FunctionalDependency => {
            let as_set = |v: &[String]| v.iter().cloned().collect::<BTreeSet<String>>();
            let s_col = as_set(&stronger.collapse_fields);
            let w_col = as_set(&weaker.collapse_fields);
            let s_prot = as_set(&stronger.protected_law_fields);
            let w_prot = as_set(&weaker.protected_law_fields);
            let s_known: BTreeSet<String> = s_col.union(&s_prot).cloned().collect();
            if !s_col.is_subset(&w_col) {
                return (
                    false,
                    format!(
                        "Determinant {} is not a subset of {}.",
                        str_tuple_repr(&stronger.collapse_fields),
                        str_tuple_repr(&weaker.collapse_fields)
                    ),
                );
            }
            if !w_prot.is_subset(&s_prot) {
                return (
                    false,
                    format!(
                        "Dependent {} is not a subset of {}.",
                        str_tuple_repr(&weaker.protected_law_fields),
                        str_tuple_repr(&stronger.protected_law_fields)
                    ),
                );
            }
            if !w_col.is_subset(&s_known) {
                return (
                    false,
                    format!(
                        "Weaker determinant {} references attributes outside stronger checked set {}.",
                        str_tuple_repr(&weaker.collapse_fields),
                        str_list_repr(&s_known.into_iter().collect::<Vec<_>>())
                    ),
                );
            }
            (
                true,
                format!(
                    "{}({}->{}) subsumes {}({}->{}).",
                    stronger.contract_id,
                    str_list_repr(&stronger.collapse_fields),
                    str_list_repr(&stronger.protected_law_fields),
                    weaker.contract_id,
                    str_list_repr(&weaker.collapse_fields),
                    str_list_repr(&weaker.protected_law_fields)
                ),
            )
        }
        LawMode::RepresentationTransport => {
            if stronger.distinction_fields == weaker.distinction_fields
                && stronger.collapse_fields == weaker.collapse_fields
                && stronger.protected_law_fields == weaker.protected_law_fields
                && stronger.require_loss_ledger_on_admissible_collision
                    == weaker.require_loss_ledger_on_admissible_collision
            {
                (
                    true,
                    format!(
                        "{} subsumes identical transport spec {}.",
                        stronger.contract_id, weaker.contract_id
                    ),
                )
            } else {
                (
                    false,
                    "Representation transport specs differ on source, target, or protected fields."
                        .to_string(),
                )
            }
        }
        LawMode::Other(mode) => (
            false,
            format!("Unsupported law_mode for subsumption: {mode}"),
        ),
    }
}

fn pipeline_receipt(
    input: usize,
    elided: Vec<ElidedCheckRecord>,
    executed: Vec<KernelEvaluationReceipt>,
    final_terminal: String,
    ok: bool,
) -> SubsumptionOptimizationReceipt {
    SubsumptionOptimizationReceipt {
        input_pass_count: input,
        executed_pass_count: executed.len(),
        elided_pass_count: elided.len(),
        elided_records: elided,
        executed_receipts: executed,
        final_terminal,
        admitted: ok,
        certified: ok,
        authorized: false,
        authority_effect: "None".to_string(),
        certified_implies_authorized: false,
    }
}

/// Evaluates kernel passes sequentially; when `enable_dce` is true, any pass
/// subsumed by an earlier admitted pass is elided and logged. Fails closed on
/// the first rejected pass.
pub fn run_kernel_pipeline_with_dce(
    specs: &[NFKernelSpec],
    carrier_rows: &[Row],
    enable_dce: bool,
    arrows: Option<&[SubsumptionArrow]>,
) -> SubsumptionOptimizationReceipt {
    let mut admitted: Vec<(usize, &NFKernelSpec)> = Vec::new();
    let mut executed: Vec<KernelEvaluationReceipt> = Vec::new();
    let mut elided: Vec<ElidedCheckRecord> = Vec::new();
    for (idx, spec) in specs.iter().enumerate() {
        if enable_dce {
            let hit = admitted.iter().find_map(|(p_idx, p_spec)| {
                let (ok, reason) = subsumes_kernel_spec(p_spec, spec, arrows);
                ok.then_some((*p_idx, *p_spec, reason))
            });
            if let Some((p_idx, p_spec, reason)) = hit {
                elided.push(ElidedCheckRecord {
                    elided_index: idx,
                    elided_contract_id: spec.contract_id.clone(),
                    subsumed_by_index: p_idx,
                    subsumed_by_contract_id: p_spec.contract_id.clone(),
                    reason,
                });
                continue;
            }
        }
        let r = evaluate_nf_kernel(spec, carrier_rows);
        let ok = r.admitted;
        let terminal = r.canonical_terminal.clone();
        executed.push(r);
        if !ok {
            return pipeline_receipt(specs.len(), elided, executed, terminal, false);
        }
        admitted.push((idx, spec));
    }
    let quarantined = executed.iter().any(|r| r.canonical_terminal == "Quarantine");
    let final_terminal = if quarantined { "Quarantine" } else { "Preserve" };
    pipeline_receipt(specs.len(), elided, executed, final_terminal.to_string(), true)
}

/// Backwards-compatible minimal string-edge subsumption lattice.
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

    /// Dead-check elimination preserving input order.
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

    /// Reports a pair violating antisymmetry over the supplied elements, if any.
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
