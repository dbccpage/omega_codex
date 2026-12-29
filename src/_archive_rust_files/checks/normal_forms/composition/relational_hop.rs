//! Hop 1 of the multi-hop pipeline: 3NF and BCNF synthesis with a concrete
//! projection-join check, plus the row helpers the later hops share.
//!
//! Ports `encode_composite_group_key`, `decode_composite_group_key`,
//! `check_instance_satisfies_fds`, `project_and_rejoin`,
//! `RelationalSynthesisStageReceipt` and `evaluate_stage1_relational_synthesis`
//! from `normal_forms/multi_hop_composition.py`.
//!
//! Rows are `dict`s of decoded JSON values ([`Row`]). Python compares row
//! values with `==` and hashes them into sets; here they are compared with
//! [`py_eq`], so `1 == 1.0` holds as in Python. Two renderings differ from
//! Python: a row printed in a message lists its keys in sorted order (Python
//! prints insertion order), and when several dependencies fail, the first one
//! reported is the first in sorted order (Python walks a `frozenset` in hash
//! order, which changes between processes).

use std::collections::BTreeSet;

use serde_json::{Map, Value};

use crate::cochain::pyval::{py_eq, py_str, PyError};
use crate::domain::pyfmt::list_repr_str;
use crate::domain::relational::{
    check_1nf, check_3nf, check_bcnf, check_dependency_preservation, check_lossless_decomposition,
    evaluate_join_dependency_on_relation, AttrSet, FunctionalDependency, JoinDependency, RelationalSchema,
};
use crate::domain::relational_advanced::{decompose_bcnf_tree, project_functional_dependencies, synthesize_3nf_bernstein};

use super::ledger::Row;
use super::pyhelp::{from_domain, item, str_tuple_repr, value_tuple_repr};

/// Canonical `|`-joined encoding of a single- or multi-column group key (`str()` of each value).
pub fn encode_composite_group_key<S: AsRef<str>>(row: &Row, group_attributes: &[S]) -> Result<String, PyError> {
    if group_attributes.is_empty() {
        return Err(PyError::value_error("group_attributes must be non-empty"));
    }
    let parts: Vec<String> =
        group_attributes.iter().map(|a| item(row, a.as_ref()).map(py_str)).collect::<Result<_, _>>()?;
    Ok(parts.join("|"))
}

/// Inverse of [`encode_composite_group_key`]: attribute-value pairs in `group_attributes` order.
///
/// A repeated attribute keeps its first position and its last value, as a Python `dict(zip(...))` does.
pub fn decode_composite_group_key<S: AsRef<str>>(
    encoded_key: &str,
    group_attributes: &[S],
) -> Result<Vec<(String, String)>, PyError> {
    let parts: Vec<&str> = encoded_key.split('|').collect();
    if parts.len() != group_attributes.len() {
        return Err(PyError::value_error(format!(
            "Composite key '{encoded_key}' has {} parts, expected {} for {}",
            parts.len(),
            group_attributes.len(),
            str_tuple_repr(group_attributes)
        )));
    }
    let mut out: Vec<(String, String)> = Vec::new();
    for (attr, part) in group_attributes.iter().zip(parts) {
        match out.iter_mut().find(|(k, _)| k == attr.as_ref()) {
            Some(slot) => slot.1 = part.to_string(),
            None => out.push((attr.as_ref().to_string(), part.to_string())),
        }
    }
    Ok(out)
}

fn row_repr(row: &Row) -> String {
    py_str(&Value::Object(row.clone()))
}

/// Does the relation instance satisfy every functional dependency X -> Y?
///
/// Returns `(false, reason)` at the first row missing an attribute an FD needs,
/// or at the first determinant value mapped to two dependent values.
pub fn check_instance_satisfies_fds<'a, I>(rows: &[Row], dependencies: I) -> (bool, Option<String>)
where
    I: IntoIterator<Item = &'a FunctionalDependency>,
{
    for fd in dependencies {
        let det_cols: Vec<&String> = fd.determinant.iter().collect();
        let dep_cols: Vec<&String> = fd.dependent.iter().collect();
        let mut seen: Vec<(Vec<Value>, Vec<Value>)> = Vec::new();
        for row in rows {
            if det_cols.iter().chain(&dep_cols).any(|c| !row.contains_key(c.as_str())) {
                return (false, Some(format!("Row missing attribute required by FD {fd}: {}", row_repr(row))));
            }
            let det_val: Vec<Value> = det_cols.iter().map(|c| row[c.as_str()].clone()).collect();
            let dep_val: Vec<Value> = dep_cols.iter().map(|c| row[c.as_str()].clone()).collect();
            match seen.iter_mut().find(|(d, _)| tuple_eq(d, &det_val)) {
                Some((_, prior)) => {
                    if !tuple_eq(prior, &dep_val) {
                        return (
                            false,
                            Some(format!(
                                "Instance FD violation on {fd}: key {} maps to both {} and {}",
                                value_tuple_repr(&det_val),
                                value_tuple_repr(prior),
                                value_tuple_repr(&dep_val)
                            )),
                        );
                    }
                    *prior = dep_val;
                }
                None => seen.push((det_val, dep_val)),
            }
        }
    }
    (true, None)
}

fn tuple_eq(a: &[Value], b: &[Value]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| py_eq(x, y))
}

/// A row value compared with Python `==`.
#[derive(Clone, Debug)]
struct PyCell(Value);

impl PartialEq for PyCell {
    fn eq(&self, other: &Self) -> bool {
        py_eq(&self.0, &other.0)
    }
}

fn dedup_on_heading(rows: &[Row], sorted_heading: &[String]) -> Vec<Row> {
    let mut seen: Vec<Vec<Value>> = Vec::new();
    let mut out = Vec::new();
    for r in rows {
        let t: Vec<Value> = sorted_heading.iter().map(|a| r.get(a).cloned().unwrap_or(Value::Null)).collect();
        if !seen.iter().any(|s| tuple_eq(s, &t)) {
            out.push(sorted_heading.iter().cloned().zip(t.iter().cloned()).collect::<Map<_, _>>());
            seen.push(t);
        }
    }
    out
}

/// Project a relation onto the components and natural-join them back.
///
/// Returns `(is_lossless, reconstructed, spurious)`: `reconstructed` is the
/// instance restricted to `heading` without duplicates, `spurious` the joined
/// rows that were not in the instance.
pub fn project_and_rejoin(
    rows: &[Row],
    heading: &AttrSet,
    components: &[AttrSet],
) -> Result<(bool, Vec<Row>, Vec<Row>), PyError> {
    let sorted_h: Vec<String> = heading.iter().cloned().collect();
    if components.len() == 1 && &components[0] == heading {
        return Ok((true, dedup_on_heading(rows, &sorted_h), Vec::new()));
    }
    let jd = JoinDependency::new(heading.clone(), components.to_vec()).map_err(from_domain)?;
    let relation: Vec<std::collections::BTreeMap<String, PyCell>> =
        rows.iter().map(|r| r.iter().map(|(k, v)| (k.clone(), PyCell(v.clone()))).collect()).collect();
    let (is_lossless, _, spurious) = evaluate_join_dependency_on_relation(&relation, &jd);
    let spurious: Vec<Row> = spurious
        .into_iter()
        .map(|r| r.into_iter().map(|(k, v)| (k, v.map(|c| c.0).unwrap_or(Value::Null))).collect())
        .collect();
    Ok((is_lossless, dedup_on_heading(rows, &sorted_h), spurious))
}

/// Receipt of Hop 1 (3NF Bernstein synthesis and BCNF tree decomposition).
#[derive(Clone, Debug, PartialEq)]
pub struct RelationalSynthesisStageReceipt {
    pub terminal_route: String,
    pub canonical_terminal: String,
    pub nf3_components: Vec<Vec<String>>,
    pub bcnf_components: Vec<Vec<String>>,
    pub nf3_lossless: bool,
    pub nf3_dependency_preserving: bool,
    pub bcnf_lossless: bool,
    pub bcnf_dependency_preserving: bool,
    pub instance_fd_satisfied: bool,
    pub instance_reconstructed_exact: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub reason: Option<String>,
}

impl RelationalSynthesisStageReceipt {
    fn refused(route: &str, reason: Option<String>) -> Self {
        RelationalSynthesisStageReceipt {
            terminal_route: route.to_string(),
            canonical_terminal: "Refuse".to_string(),
            nf3_components: Vec::new(),
            bcnf_components: Vec::new(),
            nf3_lossless: false,
            nf3_dependency_preserving: false,
            bcnf_lossless: false,
            bcnf_dependency_preserving: false,
            instance_fd_satisfied: false,
            instance_reconstructed_exact: false,
            certified: false,
            authorized: false,
            authority_effect: "None".to_string(),
            reason,
        }
    }

    /// The 3NF components as attribute sets, for the later hops.
    pub fn nf3_component_sets(&self) -> Vec<AttrSet> {
        self.nf3_components.iter().map(|c| c.iter().cloned().collect()).collect()
    }
}

fn sorted_components(sets: &[AttrSet]) -> Vec<Vec<String>> {
    sets.iter().map(|s| s.iter().cloned().collect()).collect()
}

/// Hop 1: validate the schema and instance, synthesize 3NF and BCNF decompositions,
/// and check that both rejoin the instance losslessly.
///
/// Returns the receipt and the rejoined instance (empty on refusal).
pub fn evaluate_stage1_relational_synthesis(
    schema: &RelationalSchema,
    instance_rows: &[Row],
) -> Result<(RelationalSynthesisStageReceipt, Vec<Row>), PyError> {
    let (ok_1nf, err_1nf) = check_1nf(schema, None);
    if !ok_1nf {
        return Ok((RelationalSynthesisStageReceipt::refused("SchemaMutationRefusal", err_1nf), Vec::new()));
    }
    for fd in &schema.dependencies {
        let undeclared: Vec<String> =
            fd.determinant.union(&fd.dependent).filter(|a| !schema.attributes.contains(*a)).cloned().collect();
        if !undeclared.is_empty() {
            let reason =
                format!("FD {fd} references attributes outside declared heading: {}", list_repr_str(&undeclared));
            return Ok((RelationalSynthesisStageReceipt::refused("SchemaMutationRefusal", Some(reason)), Vec::new()));
        }
    }
    for row in instance_rows {
        let missing: Vec<String> = schema.attributes.iter().filter(|a| !row.contains_key(a.as_str())).cloned().collect();
        if !missing.is_empty() {
            let reason = format!("Instance row missing declared schema attributes: {}", list_repr_str(&missing));
            return Ok((RelationalSynthesisStageReceipt::refused("SchemaMutationRefusal", Some(reason)), Vec::new()));
        }
    }
    let (fd_ok, fd_err) = check_instance_satisfies_fds(instance_rows, &schema.dependencies);
    if !fd_ok {
        return Ok((RelationalSynthesisStageReceipt::refused("InstanceFdViolationRefusal", fd_err), Vec::new()));
    }

    let deps = schema.dependency_list();
    let nf3 = synthesize_3nf_bernstein(schema);
    for sub in &nf3 {
        let proj: BTreeSet<FunctionalDependency> = project_functional_dependencies(&deps, sub).into_iter().collect();
        let (ok_3, err_3) = check_3nf(&RelationalSchema::new(sub.clone(), proj));
        if !ok_3 {
            let mut r = RelationalSynthesisStageReceipt::refused("SynthesisFailure", err_3);
            r.nf3_components = sorted_components(&nf3);
            r.instance_fd_satisfied = true;
            return Ok((r, Vec::new()));
        }
    }
    let (nf3_lossless, _) = check_lossless_decomposition(schema, &nf3).map_err(from_domain)?;
    let (nf3_dep, _) = check_dependency_preservation(schema, &nf3);

    let bcnf_rels = decompose_bcnf_tree(schema);
    let bcnf: Vec<AttrSet> = bcnf_rels.iter().map(|r| r.attributes.clone()).collect();
    for r_sub in &bcnf_rels {
        let (ok_b, err_b) = check_bcnf(r_sub);
        if !ok_b {
            let mut r = RelationalSynthesisStageReceipt::refused("BcnfDecompositionFailure", err_b);
            r.nf3_components = sorted_components(&nf3);
            r.bcnf_components = sorted_components(&bcnf);
            r.nf3_lossless = nf3_lossless;
            r.nf3_dependency_preserving = nf3_dep;
            r.instance_fd_satisfied = true;
            return Ok((r, Vec::new()));
        }
    }
    let (bcnf_lossless, _) = check_lossless_decomposition(schema, &bcnf).map_err(from_domain)?;
    let (bcnf_dep, _) = check_dependency_preservation(schema, &bcnf);

    let (nf3_inst_ok, rejoined, _) = project_and_rejoin(instance_rows, &schema.attributes, &nf3)?;
    let (bcnf_inst_ok, _, _) = project_and_rejoin(instance_rows, &schema.attributes, &bcnf)?;
    let exact = nf3_inst_ok && bcnf_inst_ok && nf3_lossless && bcnf_lossless;
    let receipt = RelationalSynthesisStageReceipt {
        terminal_route: if exact { "SynthesizedAndVerified" } else { "ClosureFailure" }.to_string(),
        canonical_terminal: if exact { "Preserve" } else { "ClosureFailure" }.to_string(),
        nf3_components: sorted_components(&nf3),
        bcnf_components: sorted_components(&bcnf),
        nf3_lossless,
        nf3_dependency_preserving: nf3_dep,
        bcnf_lossless,
        bcnf_dependency_preserving: bcnf_dep,
        instance_fd_satisfied: true,
        instance_reconstructed_exact: exact,
        certified: exact,
        authorized: false,
        authority_effect: "None".to_string(),
        reason: if exact { None } else { Some("Projection-join failed lossless recovery".to_string()) },
    };
    Ok((receipt, rejoined))
}
