//! Transitive axiom and safety census over export records (TARGET 007).
//!
//! AuthorityEffect: None.
//!
//! A syntactic dependency closure, not a kernel check. For every declaration
//! it reports which axioms are reachable through `deps_direct` (type, value
//! and recursor-rule constants of export-ir-v2), combined with Lean's own
//! `collectAxioms` result when the record carries one (`transitive_status =
//! collected`). Rules that keep false negatives at zero:
//!
//! * a declaration whose dependency list is incomplete (v1 record, omitted
//!   value with `deps_value_status` not `complete`/`not-applicable`, public
//!   stub) or that reaches a name absent from (or ambiguous in) the corpus is
//!   never reported `standard-only`; it is `incomplete` unless Lean's
//!   collected census covers it;
//! * axioms found are always reported, complete or not (positive evidence);
//!   the edges a record does list (`deps_direct`, `deps_type`) are followed
//!   even when its list is incomplete, so a partial record keeps the taint
//!   it is known to carry and is reported `incomplete`, never clean (review
//!   1872 F7);
//! * a collected census that disagrees with the closure is listed in
//!   `disagreements` and both sets are kept (union).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};
use serde_json::Value;

pub const CENSUS_SCHEMA: &str = "aleph_ir.axiom-census/v1";
pub const STANDARD_AXIOMS: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

/// Category of a non-standard axiom. Identity is the full name.
pub fn axiom_category(name: &str) -> &'static str {
    match name {
        "sorryAx" => "sorry",
        "Lean.ofReduceBool" | "Lean.ofReduceNat" => "native-decide",
        // Lean 4.35 `native_decide` adds an auxiliary axiom per use,
        // `<decl>._native.native_decide.ax_<i>_<j>`, instead of citing
        // `Lean.ofReduceBool`. The label is cosmetic: every non-standard
        // axiom is flagged whatever its category.
        n if n.contains("._native.native_decide.") => "native-decide",
        "Lean.trustCompiler" => "trust-compiler",
        n if STANDARD_AXIOMS.contains(&n) => "standard",
        _ => "custom",
    }
}

/// What the census needs from one export record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CensusInput {
    pub name: String,
    pub module: String,
    /// `Some(true)` axiom, `Some(false)` not an axiom, `None` unresolved stub.
    pub is_axiom: Option<bool>,
    pub safety: Option<String>,
    /// `None` when the record cannot give a complete direct dependency list.
    pub deps: Option<Vec<String>>,
    pub deps_incomplete_reason: Option<String>,
    /// Edges the record lists even when `deps` is `None` (a lower bound,
    /// followed for positive evidence only).
    pub known_deps: Vec<String>,
    /// Lean `collectAxioms` result, only when `transitive_status = collected`.
    pub collected: Option<Vec<String>>,
}

fn str_list(v: Option<&Value>) -> Option<Vec<String>> {
    v?.as_array()?
        .iter()
        .map(|x| x.as_str().filter(|s| !s.is_empty()).map(str::to_owned))
        .collect()
}

fn collected_of(record: &Value) -> Option<Vec<String>> {
    record
        .get("axiom_census")
        .filter(|c| c.get("transitive_status").and_then(Value::as_str) == Some("collected"))
        .and_then(|c| str_list(c.get("transitive_axioms")))
}

/// Every name a record lists as a dependency, whatever its completeness.
fn known_of(record: &Value) -> Vec<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    for k in ["deps_direct", "deps_type", "deps_value", "deps_rules"] {
        if let Some(a) = record.get(k).and_then(Value::as_array) {
            out.extend(a.iter().filter_map(Value::as_str).filter(|s| !s.is_empty()).map(str::to_owned));
        }
    }
    if record.get("kind").and_then(Value::as_str) == Some("inductive") {
        if let Some(a) = record.get("extra").and_then(|e| e.get("ctors")).and_then(Value::as_array) {
            out.extend(a.iter().filter_map(Value::as_str).map(str::to_owned));
        }
    }
    out.into_iter().collect()
}

impl CensusInput {
    pub fn from_record(record: &Value, module_fallback: &str) -> Option<Self> {
        let name = record.get("name")?.as_str()?.to_owned();
        let module = record
            .get("module")
            .and_then(Value::as_str)
            .unwrap_or(module_fallback)
            .to_owned();
        let kind = record.get("kind").and_then(Value::as_str).unwrap_or("");
        let is_v2 = record.get("schema").and_then(Value::as_str) == Some("export-ir-v2");
        let kind_status = record.get("kind_status").and_then(Value::as_str);
        let stub = kind_status == Some("public-stub-unresolved");
        let is_axiom = if stub { None } else { Some(kind == "axiom") };
        let safety = record
            .get("safety")
            .and_then(Value::as_str)
            .map(str::to_owned)
            .or_else(|| match record.get("is_unsafe").and_then(Value::as_bool) {
                Some(true) => Some("unsafe".to_owned()),
                Some(false) => Some("safe".to_owned()),
                None => None,
            });
        let (deps, reason) = if !is_v2 {
            (None, Some("v1-record-without-deps_direct".to_owned()))
        } else if stub {
            (None, Some("public-stub-unresolved".to_owned()))
        } else {
            let vstat = record.get("deps_value_status").and_then(Value::as_str);
            match (vstat, str_list(record.get("deps_direct"))) {
                (Some("complete" | "not-applicable"), Some(mut d)) => {
                    // Lean's collectAxioms follows an inductive's constructors.
                    if kind == "inductive" {
                        match str_list(record.get("extra").and_then(|e| e.get("ctors"))) {
                            Some(ctors) => d.extend(ctors),
                            None => {
                                return Some(Self {
                                    name,
                                    module,
                                    is_axiom,
                                    safety,
                                    deps: None,
                                    deps_incomplete_reason: Some(
                                        "inductive-without-extra.ctors".to_owned(),
                                    ),
                                    known_deps: known_of(record),
                                    collected: collected_of(record),
                                })
                            }
                        }
                    }
                    (Some(d), None)
                }
                (_, None) => (None, Some("deps_direct-missing-or-malformed".to_owned())),
                (other, Some(_)) => (
                    None,
                    Some(format!("deps_value_status={}", other.unwrap_or("absent"))),
                ),
            }
        };
        let collected = collected_of(record);
        Some(Self {
            name,
            module,
            is_axiom,
            safety,
            deps,
            deps_incomplete_reason: reason,
            known_deps: known_of(record),
            collected,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitnessPath {
    pub axiom: String,
    pub category: String,
    /// Declaration names from the tainted declaration to the axiom's origin.
    /// When the origin is not the axiom declaration itself (the axiom lies
    /// outside the corpus and is known from Lean's collected census),
    /// `via_collected` names the last declaration; `truncated` marks a search
    /// stopped by the node bound.
    pub path: Vec<String>,
    pub via_collected: Option<String>,
    /// The bounded search stopped (`witness_max_nodes`) before an origin.
    #[serde(default)]
    pub truncated: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CensusEntry {
    pub name: String,
    pub module: String,
    pub axiom_status: String,
    pub safety_status: String,
    pub nonstandard_axioms: Vec<String>,
    pub categories: Vec<String>,
    pub axioms_complete: bool,
    pub safety_complete: bool,
    pub partial_reachable: bool,
    pub dep_scc_size: usize,
    pub incomplete_reason: Option<String>,
    pub witnesses: Vec<WitnessPath>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Disagreement {
    pub name: String,
    pub only_in_closure: Vec<String>,
    pub only_in_collected: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CensusReport {
    pub schema: String,
    pub authority: String,
    pub declarations: usize,
    pub axiom_status_counts: BTreeMap<String, usize>,
    pub safety_status_counts: BTreeMap<String, usize>,
    pub category_counts: BTreeMap<String, usize>,
    pub standard_axioms: Vec<String>,
    pub ambiguous_names: Vec<String>,
    pub missing_dependency_names: usize,
    pub missing_dependency_sample: Vec<String>,
    pub max_scc_size: usize,
    pub disagreements: Vec<Disagreement>,
    /// Non-standard or unsafe declarations, at most `limit`, by name.
    pub flagged: Vec<CensusEntry>,
    pub flagged_total: usize,
    pub flagged_truncated: bool,
}

struct Node {
    deps: Vec<usize>,
    deps_known: bool,
    reason: Option<String>,
}

struct Computed {
    axioms: BTreeSet<String>,
    axioms_complete: bool,
    unsafe_reach: bool,
    partial_reach: bool,
    safety_complete: bool,
    scc: usize,
    reason: Option<String>,
}

/// Iterative Tarjan; SCCs come out sinks first (reverse topological order).
fn tarjan(nodes: &[Node]) -> Vec<Vec<usize>> {
    let n = nodes.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on = vec![false; n];
    let mut stack = Vec::new();
    let mut out = Vec::new();
    let mut next = 0usize;
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut call: Vec<(usize, usize)> = vec![(root, 0)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on[root] = true;
        while let Some(&mut (v, ref mut ei)) = call.last_mut() {
            if *ei < nodes[v].deps.len() {
                let w = nodes[v].deps[*ei];
                *ei += 1;
                if index[w] == usize::MAX {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on[w] = true;
                    call.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                call.pop();
                if let Some(&(p, _)) = call.last() {
                    low[p] = low[p].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(comp);
                }
            }
        }
    }
    out
}

pub struct CensusOptions {
    pub limit: usize,
    pub witness_max_nodes: usize,
}

/// Run the census. `inputs` are the corpus declarations (any order).
pub fn run_census(inputs: &[CensusInput], opts: &CensusOptions) -> CensusReport {
    let mut by_name: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, d) in inputs.iter().enumerate() {
        by_name.entry(d.name.as_str()).or_default().push(i);
    }
    let ambiguous: BTreeSet<&str> = by_name
        .iter()
        .filter(|(_, v)| v.len() > 1)
        .map(|(k, _)| *k)
        .collect();
    let mut missing: BTreeSet<String> = BTreeSet::new();
    let mut nodes: Vec<Node> = Vec::with_capacity(inputs.len());
    for d in inputs {
        let mut node = Node {
            deps: Vec::new(),
            deps_known: d.deps.is_some() && d.is_axiom.is_some(),
            reason: d.deps_incomplete_reason.clone(),
        };
        if d.is_axiom.is_none() && node.reason.is_none() {
            node.reason = Some("public-stub-unresolved".to_owned());
        }
        let listed: &[String] = d.deps.as_deref().unwrap_or(&d.known_deps);
        for dep in listed {
            if d.deps.is_none() {
                // lower bound only: follow known edges, completeness already false
                if let Some(ix) = by_name.get(dep.as_str()).filter(|ix| ix.len() == 1) {
                    node.deps.push(ix[0]);
                }
                continue;
            }
            match by_name.get(dep.as_str()) {
                Some(ix) if ix.len() == 1 => node.deps.push(ix[0]),
                Some(_) => {
                    node.deps_known = false;
                    node.reason.get_or_insert_with(|| format!("ambiguous-dependency:{dep}"));
                }
                None => {
                    node.deps_known = false;
                    missing.insert(dep.clone());
                    node.reason.get_or_insert_with(|| format!("missing-dependency:{dep}"));
                }
            }
        }
        node.deps.sort_unstable();
        node.deps.dedup();
        nodes.push(node);
    }

    let mut comp: Vec<Option<Computed>> = (0..inputs.len()).map(|_| None).collect();
    let mut disagreements = Vec::new();
    let mut max_scc = 0usize;
    for scc in tarjan(&nodes) {
        max_scc = max_scc.max(scc.len());
        let members: BTreeSet<usize> = scc.iter().copied().collect();
        let mut g: BTreeSet<String> = BTreeSet::new();
        let mut graph_complete = true;
        let mut safety_complete = true;
        let mut unsafe_reach = false;
        let mut partial_reach = false;
        let mut reason: Option<String> = None;
        for &m in &scc {
            let d = &inputs[m];
            if d.is_axiom == Some(true) {
                g.insert(d.name.clone());
            }
            if let Some(c) = &d.collected {
                g.extend(c.iter().cloned());
            }
            match d.safety.as_deref() {
                Some("unsafe") => unsafe_reach = true,
                Some("partial") => partial_reach = true,
                Some("safe") => {}
                _ => safety_complete = false,
            }
            if !nodes[m].deps_known {
                graph_complete = false;
                safety_complete = false;
                if reason.is_none() {
                    reason = nodes[m].reason.clone();
                }
            }
            for &e in &nodes[m].deps {
                if members.contains(&e) {
                    continue;
                }
                let ce = comp[e].as_ref().expect("sinks first");
                g.extend(ce.axioms.iter().cloned());
                unsafe_reach |= ce.unsafe_reach;
                partial_reach |= ce.partial_reach;
                if !ce.axioms_complete {
                    graph_complete = false;
                    if reason.is_none() {
                        reason = Some(format!(
                            "dependency-incomplete:{}",
                            inputs[e].name
                        ));
                    }
                }
                safety_complete &= ce.safety_complete;
            }
        }
        for &m in &scc {
            let d = &inputs[m];
            if let Some(c) = &d.collected {
                let cs: BTreeSet<String> = c.iter().cloned().collect();
                // closure without the collected sets of this SCC
                let mut closure: BTreeSet<String> = BTreeSet::new();
                for &x in &scc {
                    if inputs[x].is_axiom == Some(true) {
                        closure.insert(inputs[x].name.clone());
                    }
                    for &e in &nodes[x].deps {
                        if !members.contains(&e) {
                            closure.extend(comp[e].as_ref().unwrap().axioms.iter().cloned());
                        }
                    }
                }
                let only_closure: Vec<String> = closure.difference(&cs).cloned().collect();
                let only_collected: Vec<String> = if graph_complete {
                    cs.difference(&closure).cloned().collect()
                } else {
                    Vec::new()
                };
                if !only_closure.is_empty() || !only_collected.is_empty() {
                    disagreements.push(Disagreement {
                        name: d.name.clone(),
                        only_in_closure: only_closure,
                        only_in_collected: only_collected,
                    });
                }
            }
            comp[m] = Some(Computed {
                axioms: g.clone(),
                axioms_complete: graph_complete || d.collected.is_some(),
                unsafe_reach,
                partial_reach,
                safety_complete,
                scc: scc.len(),
                reason: if graph_complete { None } else { reason.clone() },
            });
        }
    }

    let mut axiom_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut safety_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut cat_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut flagged_ix: Vec<usize> = Vec::new();
    for (i, c) in comp.iter().enumerate() {
        let c = c.as_ref().expect("every node computed");
        let nonstd: Vec<&String> = c
            .axioms
            .iter()
            .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
            .collect();
        let a_status = axiom_status(&nonstd, c.axioms_complete);
        let s_status = safety_status(c);
        *axiom_counts.entry(a_status.to_owned()).or_default() += 1;
        *safety_counts.entry(s_status.to_owned()).or_default() += 1;
        let cats: BTreeSet<&str> = nonstd.iter().map(|a| axiom_category(a)).collect();
        for cat in cats {
            *cat_counts.entry(cat.to_owned()).or_default() += 1;
        }
        if !nonstd.is_empty() || c.unsafe_reach {
            flagged_ix.push(i);
        }
    }
    flagged_ix.sort_by(|a, b| inputs[*a].name.cmp(&inputs[*b].name).then(a.cmp(b)));
    let flagged_total = flagged_ix.len();
    let flagged: Vec<CensusEntry> = flagged_ix
        .iter()
        .take(opts.limit)
        .map(|&i| entry(i, inputs, &nodes, &comp, opts.witness_max_nodes))
        .collect();
    CensusReport {
        schema: CENSUS_SCHEMA.to_owned(),
        authority: "syntactic dependency closure over export records plus Lean collectAxioms where collected; not a kernel check".to_owned(),
        declarations: inputs.len(),
        axiom_status_counts: axiom_counts,
        safety_status_counts: safety_counts,
        category_counts: cat_counts,
        standard_axioms: STANDARD_AXIOMS.iter().map(|s| (*s).to_owned()).collect(),
        ambiguous_names: ambiguous.iter().map(|s| (*s).to_owned()).collect(),
        missing_dependency_names: missing.len(),
        missing_dependency_sample: missing.iter().take(20).cloned().collect(),
        max_scc_size: max_scc,
        disagreements,
        flagged_truncated: flagged_total > flagged.len(),
        flagged,
        flagged_total,
    }
}

/// `incomplete` whenever the axiom set is not known to be complete, even
/// when non-standard axioms were found (they are listed as a lower bound).
fn axiom_status(nonstd: &[&String], complete: bool) -> &'static str {
    if !complete {
        "incomplete"
    } else if !nonstd.is_empty() {
        "nonstandard"
    } else {
        "standard-only"
    }
}

fn safety_status(c: &Computed) -> &'static str {
    if c.unsafe_reach {
        "unsafe-reachable"
    } else if c.safety_complete {
        "safe"
    } else {
        "unknown"
    }
}

/// Per-declaration census entry (also used for single-name queries).
fn entry(
    i: usize,
    inputs: &[CensusInput],
    nodes: &[Node],
    comp: &[Option<Computed>],
    witness_max_nodes: usize,
) -> CensusEntry {
    let c = comp[i].as_ref().unwrap();
    let nonstd: Vec<String> = c
        .axioms
        .iter()
        .filter(|a| !STANDARD_AXIOMS.contains(&a.as_str()))
        .cloned()
        .collect();
    let refs: Vec<&String> = nonstd.iter().collect();
    let cats: BTreeSet<String> = nonstd.iter().map(|a| axiom_category(a).to_owned()).collect();
    let witnesses = nonstd
        .iter()
        .map(|a| witness(i, a, inputs, nodes, comp, witness_max_nodes))
        .collect();
    CensusEntry {
        name: inputs[i].name.clone(),
        module: inputs[i].module.clone(),
        axiom_status: axiom_status(&refs, c.axioms_complete).to_owned(),
        safety_status: safety_status(c).to_owned(),
        categories: cats.into_iter().collect(),
        nonstandard_axioms: nonstd,
        axioms_complete: c.axioms_complete,
        safety_complete: c.safety_complete,
        partial_reachable: c.partial_reach,
        dep_scc_size: c.scc,
        incomplete_reason: c.reason.clone(),
        witnesses,
    }
}

/// Shortest dependency path from `start` to an *origin* of `axiom`: a
/// declaration whose computed set contains `axiom` while none of its
/// resolved dependencies' sets do (the axiom itself, or the deepest corpus
/// declaration whose collected census or unresolved dependency carries it).
/// The search only walks declarations whose set contains `axiom`, so it is
/// bounded by the tainted region (and by `max_nodes`).
fn witness(
    start: usize,
    axiom: &str,
    inputs: &[CensusInput],
    nodes: &[Node],
    comp: &[Option<Computed>],
    max_nodes: usize,
) -> WitnessPath {
    let has = |v: usize| comp[v].as_ref().is_some_and(|c| c.axioms.contains(axiom));
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut q = VecDeque::new();
    q.push_back(start);
    seen.insert(start);
    let mut hit = start;
    let mut truncated = false;
    while let Some(v) = q.pop_front() {
        let next: Vec<usize> = nodes[v].deps.iter().copied().filter(|&w| has(w)).collect();
        if next.is_empty() {
            hit = v;
            break;
        }
        if seen.len() >= max_nodes {
            hit = v;
            truncated = true;
            break;
        }
        for w in next {
            if seen.insert(w) {
                parent.insert(w, v);
                q.push_back(w);
            }
        }
    }
    let mut path = vec![hit];
    let mut cur = hit;
    while let Some(&p) = parent.get(&cur) {
        path.push(p);
        cur = p;
    }
    path.reverse();
    let end = &inputs[hit];
    let is_axiom_node = end.name == axiom && end.is_axiom == Some(true);
    WitnessPath {
        axiom: axiom.to_owned(),
        category: axiom_category(axiom).to_owned(),
        path: path.iter().map(|&k| inputs[k].name.clone()).collect(),
        via_collected: (!is_axiom_node && !truncated).then(|| end.name.clone()),
        truncated,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn rec(name: &str, kind: &str, deps: &[&str]) -> Value {
        json!({
            "schema": "export-ir-v2", "name": name, "module": "M", "kind": kind,
            "kind_status": "extracted", "safety": "safe", "is_unsafe": false,
            "deps_direct": deps, "deps_value_status": "complete",
            "axiom_census": {"transitive_status": "not-collected-scan-mode", "transitive_axioms": null}
        })
    }

    fn inputs(rs: &[Value]) -> Vec<CensusInput> {
        rs.iter().map(|r| CensusInput::from_record(r, "M").unwrap()).collect()
    }

    fn opts() -> CensusOptions {
        CensusOptions {
            limit: 100,
            witness_max_nodes: 10_000,
        }
    }

    fn find<'a>(r: &'a CensusReport, n: &str) -> Option<&'a CensusEntry> {
        r.flagged.iter().find(|e| e.name == n)
    }

    /// TARGET 007 acceptance: 5-hop chains to sorryAx and Lean.ofReduceBool.
    #[test]
    fn five_hop_taint_detected_with_witness() {
        let rs = vec![
            rec("sorryAx", "axiom", &[]),
            rec("Lean.ofReduceBool", "axiom", &[]),
            rec("propext", "axiom", &[]),
            rec("h1", "theorem", &["sorryAx"]),
            rec("h2", "theorem", &["h1"]),
            rec("h3", "def", &["h2"]),
            rec("h4", "theorem", &["h3", "propext"]),
            rec("top", "theorem", &["h4"]),
            rec("n1", "theorem", &["Lean.ofReduceBool"]),
            rec("n2", "theorem", &["n1"]),
            rec("n3", "theorem", &["n2"]),
            rec("n4", "theorem", &["n3"]),
            rec("ntop", "theorem", &["n4"]),
            rec("clean", "theorem", &["propext"]),
        ];
        let r = run_census(&inputs(&rs), &opts());
        let top = find(&r, "top").expect("top flagged");
        assert_eq!(top.nonstandard_axioms, vec!["sorryAx"]);
        assert_eq!(top.categories, vec!["sorry"]);
        assert_eq!(top.witnesses[0].path, vec!["top", "h4", "h3", "h2", "h1", "sorryAx"]);
        let ntop = find(&r, "ntop").expect("ntop flagged");
        assert_eq!(ntop.categories, vec!["native-decide"]);
        assert_eq!(ntop.witnesses[0].path.len(), 6);
        assert!(find(&r, "clean").is_none());
        assert_eq!(r.axiom_status_counts["standard-only"], 2); // propext, clean
        // every declaration on the chains is flagged: zero false negatives
        for n in ["h1", "h2", "h3", "h4", "top", "n1", "n2", "n3", "n4", "ntop", "sorryAx", "Lean.ofReduceBool"] {
            assert!(find(&r, n).is_some(), "{n} not flagged");
        }
    }

    /// Exhaustive check against a naive closure on random DAGs with cycles.
    #[test]
    fn matches_naive_closure_on_random_graphs() {
        let mut seed: u64 = 3;
        let mut rnd = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed >> 33
        };
        let axioms = ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "propext", "My.ax"];
        for _ in 0..200 {
            let n = 3 + (rnd() % 25) as usize;
            let mut rs: Vec<Value> = axioms.iter().map(|a| rec(a, "axiom", &[])).collect();
            let mut deps: Vec<Vec<String>> = Vec::new();
            for i in 0..n {
                let k = rnd() % 4;
                let mut d = Vec::new();
                for _ in 0..k {
                    let t = rnd() % (n as u64 + 5);
                    if t < 5 {
                        d.push(axioms[t as usize].to_owned());
                    } else {
                        d.push(format!("d{}", t - 5)); // may point forward: cycles
                    }
                }
                let _ = i;
                deps.push(d);
            }
            for (i, d) in deps.iter().enumerate() {
                let refs: Vec<&str> = d.iter().map(String::as_str).collect();
                rs.push(rec(&format!("d{i}"), "theorem", &refs));
            }
            let r = run_census(&inputs(&rs), &CensusOptions { limit: usize::MAX, witness_max_nodes: 10_000 });
            // naive closure
            for i in 0..n {
                let mut seen = BTreeSet::new();
                let mut st = vec![format!("d{i}")];
                let mut axs = BTreeSet::new();
                while let Some(x) = st.pop() {
                    if !seen.insert(x.clone()) {
                        continue;
                    }
                    if axioms.contains(&x.as_str()) {
                        axs.insert(x.clone());
                        continue;
                    }
                    let j: usize = x[1..].parse().unwrap();
                    st.extend(deps[j].iter().cloned());
                }
                let nonstd: Vec<String> = axs.into_iter().filter(|a| a != "propext").collect();
                let name = format!("d{i}");
                match find(&r, &name) {
                    Some(e) => {
                        assert_eq!(e.nonstandard_axioms, nonstd, "{name}");
                        for w in &e.witnesses {
                            assert_eq!(w.path.first(), Some(&name));
                            assert_eq!(w.path.last(), Some(&w.axiom));
                        }
                    }
                    None => assert!(nonstd.is_empty(), "{name} missed {nonstd:?}"),
                }
            }
        }
    }

    #[test]
    fn incomplete_never_reported_clean() {
        let mut omitted = rec("t", "theorem", &[]);
        omitted["deps_value_status"] = json!("unavailable");
        let v1 = json!({"name": "old", "kind": "theorem", "deps_type": [], "deps_body": []});
        let rs = vec![
            omitted,
            v1,
            rec("u", "theorem", &["Missing.const"]),
            rec("w", "theorem", &["u"]),
        ];
        let r = run_census(&inputs(&rs), &opts());
        assert_eq!(r.axiom_status_counts["incomplete"], 4);
        assert!(r.axiom_status_counts.get("standard-only").is_none());
        assert_eq!(r.missing_dependency_sample, vec!["Missing.const"]);
    }

    #[test]
    fn stub_is_not_an_axiom_and_not_clean() {
        let mut stub = rec("hidden", "axiom", &[]);
        stub["kind_status"] = json!("public-stub-unresolved");
        let rs = vec![stub, rec("user", "theorem", &["hidden"])];
        let r = run_census(&inputs(&rs), &opts());
        assert!(r.flagged.is_empty());
        assert_eq!(r.axiom_status_counts["incomplete"], 2);
    }

    #[test]
    fn collected_census_covers_missing_deps_and_disagreement_is_reported() {
        let mut a = rec("a", "theorem", &["Init.thing"]);
        a["axiom_census"] = json!({"transitive_status": "collected", "transitive_axioms": ["propext"]});
        let mut b = rec("b", "theorem", &["Init.other"]);
        b["axiom_census"] = json!({"transitive_status": "collected", "transitive_axioms": ["Lean.trustCompiler"]});
        let rs = vec![a, b, rec("c", "theorem", &["a", "b"])];
        let r = run_census(&inputs(&rs), &opts());
        assert_eq!(r.axiom_status_counts["standard-only"], 1); // a
        let c = find(&r, "c").unwrap();
        assert_eq!(c.categories, vec!["trust-compiler"]);
        assert_eq!(c.witnesses[0].via_collected.as_deref(), Some("b"));
        // disagreement: closure finds sorryAx, Lean's census omits it
        let mut d = rec("d", "theorem", &["sorryAx"]);
        d["axiom_census"] = json!({"transitive_status": "collected", "transitive_axioms": []});
        let r2 = run_census(&inputs(&[rec("sorryAx", "axiom", &[]), d]), &opts());
        assert_eq!(r2.disagreements.len(), 1);
        assert_eq!(r2.disagreements[0].only_in_closure, vec!["sorryAx"]);
        assert!(find(&r2, "d").is_some());
    }

    #[test]
    fn unsafe_and_ambiguous() {
        let mut bad = rec("bad", "def", &[]);
        bad["safety"] = json!("unsafe");
        let rs = vec![bad, rec("user", "def", &["bad"]), rec("dup", "def", &[]), rec("dup", "def", &[]), rec("x", "def", &["dup"])];
        let r = run_census(&inputs(&rs), &opts());
        assert_eq!(find(&r, "user").unwrap().safety_status, "unsafe-reachable");
        assert_eq!(r.ambiguous_names, vec!["dup"]);
        assert_eq!(r.axiom_status_counts["incomplete"], 1); // x
    }

    /// collectAxioms follows inductive constructors; so must the closure.
    #[test]
    fn inductive_reaches_axioms_through_constructors() {
        let mut ind = rec("Foo", "inductive", &[]);
        ind["extra"] = json!({"ctors": ["Foo.mk"]});
        let mut ind_no_ctors = rec("Bar", "inductive", &[]);
        ind_no_ctors["extra"] = json!({});
        let rs = vec![
            rec("sorryAx", "axiom", &[]),
            rec("Tainted", "def", &["sorryAx"]),
            ind,
            rec("Foo.mk", "ctor", &["Tainted", "Foo"]),
            rec("useFoo", "theorem", &["Foo"]),
            ind_no_ctors,
        ];
        let r = run_census(&inputs(&rs), &opts());
        let u = find(&r, "useFoo").expect("taint through ctor");
        assert_eq!(u.witnesses[0].path, vec!["useFoo", "Foo", "Foo.mk", "Tainted", "sorryAx"]);
        assert_eq!(r.axiom_status_counts["incomplete"], 1); // Bar
    }

    #[test]
    fn mutual_cycle_shares_taint() {
        let rs = vec![
            rec("sorryAx", "axiom", &[]),
            rec("p", "def", &["q"]),
            rec("q", "def", &["p", "sorryAx"]),
        ];
        let r = run_census(&inputs(&rs), &opts());
        let small = run_census(&inputs(&rs), &CensusOptions { limit: 10, witness_max_nodes: 1 });
        assert!(find(&small, "p").unwrap().witnesses[0].truncated);
        assert!(find(&small, "p").unwrap().witnesses[0].via_collected.is_none());
        assert_eq!(find(&r, "p").unwrap().dep_scc_size, 2);
        assert_eq!(find(&r, "p").unwrap().witnesses[0].path, vec!["p", "q", "sorryAx"]);
        assert_eq!(r.max_scc_size, 2);
    }
}
