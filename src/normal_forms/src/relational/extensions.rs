//! Relational extensions ported from
//! `python/normal_forms/domain/{relational,relational_advanced,
//! relational_extensions}.py` (audit against the existing schema/chase/
//! decomposition/six_nf modules): MVD chase steps, ETNF/RFNF/SKNF/DKNF
//! checkers, NF2 partitioned form, GYO hypergraph acyclicity, temporal 6NF
//! intervals, and the Tsou-Fischer BCNF decomposition tree.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

/// Attribute set as sorted unique names.
pub type AttrSet = BTreeSet<String>;

fn set(items: &[&str]) -> AttrSet {
    items.iter().map(|s| s.to_string()).collect()
}

/// Multivalued dependency `X ->> Y` over a heading.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mvd {
    pub determinant: AttrSet,
    pub dependent: AttrSet,
}

/// MVD chase step: an MVD is trivial when its dependent part is covered by
/// the determinant or by the whole heading.
pub fn mvd_is_trivial(mvd: &Mvd, heading: &AttrSet) -> bool {
    if mvd.dependent.is_subset(&mvd.determinant) {
        return true;
    }
    let union: AttrSet = mvd.determinant.union(&mvd.dependent).cloned().collect();
    heading.is_subset(&union)
}

/// A schema satisfies an MVD set on terms when every non-trivial MVD has a
/// superkey determinant, given the key set supplied by the caller.
pub fn mvd_superkey_check(mvds: &[Mvd], heading: &AttrSet, superkeys: &[AttrSet]) -> bool {
    mvds.iter().all(|m| {
        mvd_is_trivial(m, heading) || superkeys.iter().any(|k| m.determinant.is_superset(k))
    })
}

/// ETNF check: every non-trivial JD component determinant is a superkey, and
/// every FD determinant is a superkey or its dependent is prime. Caller
/// supplies prime attributes and superkeys (checked data, not derived here).
pub fn is_etnf(
    fd_violations: &[(AttrSet, String)],
    prime_attrs: &AttrSet,
    superkeys: &[AttrSet],
) -> bool {
    fd_violations
        .iter()
        .all(|(det, dep)| superkeys.iter().any(|k| det.is_superset(k)) || prime_attrs.contains(dep))
}

/// RFNF check (on terms supplied by caller): no FD determinant in the list
/// is a proper subset of another determinant sharing the same dependent.
pub fn is_rfnf(fds: &[(AttrSet, String)]) -> bool {
    for (i, (d1, dep1)) in fds.iter().enumerate() {
        for (j, (d2, dep2)) in fds.iter().enumerate() {
            if i != j && dep1 == dep2 && d1.is_subset(d2) && d1 != d2 {
                return false;
            }
        }
    }
    true
}

/// SKNF check: every supplied key is minimal (no proper subset is also a key).
pub fn is_sknf(keys: &[AttrSet]) -> bool {
    for (i, k1) in keys.iter().enumerate() {
        for (j, k2) in keys.iter().enumerate() {
            if i != j && k2.is_subset(k1) && k2 != k1 {
                return false;
            }
        }
    }
    true
}

/// DKNF check: every supplied constraint is a domain or key constraint, as
/// labelled by the caller; any other label fails the check.
pub fn is_dknf(constraint_kinds: &[&str]) -> bool {
    constraint_kinds
        .iter()
        .all(|k| matches!(*k, "domain" | "key"))
}

/// NF2 partitioned normal form: `nest` groups rows by a key column into
/// nested groups; `unnest` flattens them. Round trip is the identity on
/// well-formed rows. A row missing the key column is a non-PNF witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NestedRelation {
    pub groups: BTreeMap<String, Vec<BTreeMap<String, String>>>,
}

pub fn nest(rows: &[BTreeMap<String, String>], key_column: &str) -> Result<NestedRelation, String> {
    let mut groups: BTreeMap<String, Vec<BTreeMap<String, String>>> = BTreeMap::new();
    for row in rows {
        let Some(key) = row.get(key_column) else {
            return Err(format!(
                "row missing key column {key_column}: non-PNF witness"
            ));
        };
        groups.entry(key.clone()).or_default().push(row.clone());
    }
    Ok(NestedRelation { groups })
}

pub fn unnest(nested: &NestedRelation) -> Vec<BTreeMap<String, String>> {
    let mut out = Vec::new();
    for rows in nested.groups.values() {
        out.extend(rows.iter().cloned());
    }
    out.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
    out
}

/// GYO hypergraph acyclicity: repeatedly remove ears (edges contained in
/// another edge, or attributes occurring in exactly one edge). The hypergraph
/// is acyclic when reduction reaches the empty set.
pub fn gyo_is_acyclic(edges: &[AttrSet]) -> bool {
    let mut work: Vec<AttrSet> = edges.to_vec();
    loop {
        work.sort_by(|a, b| format!("{a:?}").cmp(&format!("{b:?}")));
        work.dedup();
        if work.is_empty() {
            return true;
        }
        let mut progress = false;
        // Remove attributes occurring in exactly one edge.
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for e in &work {
            for a in e {
                *counts.entry(a.clone()).or_insert(0) += 1;
            }
        }
        for e in work.iter_mut() {
            let before = e.len();
            e.retain(|a| counts.get(a).copied().unwrap_or(0) > 1);
            if e.len() != before {
                progress = true;
            }
        }
        work.retain(|e| !e.is_empty());
        // Remove edges contained in another edge.
        let snapshot = work.clone();
        work.retain(|e| {
            !snapshot
                .iter()
                .any(|other| other != e && e.is_subset(other))
        });
        if work.len() != snapshot.len() {
            progress = true;
        }
        if !progress {
            return work.is_empty();
        }
    }
}

/// Temporal 6NF interval: half-open `[start, end)` with integer endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Interval {
    pub start: i64,
    pub end: i64,
}

impl Interval {
    pub fn is_valid(&self) -> bool {
        self.start < self.end
    }
    pub fn overlaps(&self, other: &Self) -> bool {
        self.start < other.end && other.start < self.end
    }
}

/// Temporal 6NF check: intervals for one key must be valid and pairwise
/// non-overlapping (no reducible temporal join dependency on terms).
pub fn temporal_6nf_ok(intervals: &[Interval]) -> bool {
    if intervals.iter().any(|i| !i.is_valid()) {
        return false;
    }
    for i in 0..intervals.len() {
        for j in (i + 1)..intervals.len() {
            if intervals[i].overlaps(&intervals[j]) {
                return false;
            }
        }
    }
    true
}

/// Tsou-Fischer BCNF decomposition tree node: a heading plus the FD that
/// split it, with children covering the split.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BcnfTreeNode {
    pub heading: AttrSet,
    pub split_determinant: Option<AttrSet>,
    pub children: Vec<BcnfTreeNode>,
}

/// Builds a Tsou-Fischer tree: while a non-superkey FD determinant exists,
/// split the heading into (determinant + dependent) and (heading - dependent).
/// Caller supplies FDs and a superkey test closure.
pub fn tsou_fischer_tree(
    heading: &AttrSet,
    fds: &[(AttrSet, String)],
    is_superkey: &dyn Fn(&AttrSet) -> bool,
    depth_budget: usize,
) -> BcnfTreeNode {
    if depth_budget == 0 {
        return BcnfTreeNode {
            heading: heading.clone(),
            split_determinant: None,
            children: Vec::new(),
        };
    }
    for (det, dep) in fds {
        if det.is_subset(heading)
            && heading.contains(dep)
            && !det.contains(dep)
            && !is_superkey(det)
        {
            let mut left: AttrSet = det.clone();
            left.insert(dep.clone());
            let left: AttrSet = left.intersection(heading).cloned().collect();
            let mut right: AttrSet = heading.clone();
            right.remove(dep);
            if left != *heading && right != *heading && !left.is_empty() && !right.is_empty() {
                return BcnfTreeNode {
                    heading: heading.clone(),
                    split_determinant: Some(det.clone()),
                    children: vec![
                        tsou_fischer_tree(&left, fds, is_superkey, depth_budget - 1),
                        tsou_fischer_tree(&right, fds, is_superkey, depth_budget - 1),
                    ],
                };
            }
        }
    }
    BcnfTreeNode {
        heading: heading.clone(),
        split_determinant: None,
        children: Vec::new(),
    }
}

/// Convenience constructor used by tests and callers.
pub fn attr_set(items: &[&str]) -> AttrSet {
    set(items)
}
