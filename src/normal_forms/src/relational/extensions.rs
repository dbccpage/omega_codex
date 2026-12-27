//! Bounded finite relational extension checkers related to
//! `python/normal_forms/domain/{relational,relational_advanced,
//! relational_extensions}.py`.
//!
//! Covers triviality/superkey MVD checks, caller-supplied ETNF/SKNF join
//! dependency screens, RFNF minimality, syntactic DKNF constraint-kind
//! screening, NF2 partitioned nest/unnest round-trip, GYO hypergraph
//! acyclicity, temporal 6NF intervals, and a local-superkey Tsou-Fischer
//! BCNF decomposition tree. Full MVD chase remains outside this slice.
//!
//! AuthorityEffect: None.

pub use crate::relational::schema::{attr_set, AttrSet};
use crate::relational::schema::{compute_attribute_closure, FunctionalDependency};
use std::collections::{BTreeMap, BTreeSet};

/// Multivalued dependency `X ->> Y` over a heading.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mvd {
    pub determinant: AttrSet,
    pub dependent: AttrSet,
}

/// Constraint kind used by the syntactic DKNF screen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstraintKind {
    Domain,
    Key,
    Other(String),
}

/// An MVD is trivial when its dependent part is covered by the determinant or
/// by the whole heading.
pub fn mvd_is_trivial(mvd: &Mvd, heading: &AttrSet) -> bool {
    if mvd.dependent.is_subset(&mvd.determinant) {
        return true;
    }
    let union: AttrSet = mvd.determinant.union(&mvd.dependent).cloned().collect();
    heading.is_subset(&union)
}

/// Checks that every non-trivial MVD in `mvds` has a superkey determinant,
/// given the superkey set supplied by the caller.
pub fn mvd_superkey_check(mvds: &[Mvd], heading: &AttrSet, superkeys: &[AttrSet]) -> bool {
    mvds.iter().all(|m| {
        mvd_is_trivial(m, heading) || superkeys.iter().any(|k| m.determinant.is_superset(k))
    })
}

fn jd_is_trivial(components: &[AttrSet], heading: &AttrSet) -> bool {
    components.iter().any(|c| heading.is_subset(c))
}

/// SKNF check over caller-supplied join dependencies: every non-trivial JD
/// must contain at least one component that is a superset of a superkey.
pub fn is_sknf(jds: &[Vec<AttrSet>], heading: &AttrSet, superkeys: &[AttrSet]) -> bool {
    jds.iter().all(|jd| {
        jd_is_trivial(jd, heading)
            || jd
                .iter()
                .any(|comp| superkeys.iter().any(|k| comp.is_superset(k)))
    })
}

/// Checks that every supplied key in `keys` is minimal (no proper subset is
/// also present).
pub fn keys_are_minimal(keys: &[AttrSet]) -> bool {
    for (i, k1) in keys.iter().enumerate() {
        for (j, k2) in keys.iter().enumerate() {
            if i != j && k2.is_subset(k1) && k2 != k1 {
                return false;
            }
        }
    }
    true
}

/// ETNF finite check over caller-supplied JDs and FDs: requires both the
/// superkey-component JD condition ([`is_sknf`]) and the 3NF FD condition
/// (every FD determinant is a superkey or its dependent attribute is prime).
pub fn is_etnf(
    jds: &[Vec<AttrSet>],
    fds: &[(AttrSet, String)],
    heading: &AttrSet,
    prime_attrs: &AttrSet,
    superkeys: &[AttrSet],
) -> bool {
    is_sknf(jds, heading, superkeys)
        && fds
            .iter()
            .all(|(det, dep)| superkeys.iter().any(|k| det.is_superset(k)) || prime_attrs.contains(dep))
}

/// RFNF check on caller-supplied FDs: no determinant is a proper subset of
/// another determinant sharing the same dependent.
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

/// Syntactic DKNF constraint-kind screen: returns `true` only when every
/// declared constraint is labelled `Domain` or `Key`. General DKNF membership
/// for arbitrary constraint languages is not decided by this function.
pub fn is_dknf(constraints: &[ConstraintKind]) -> bool {
    constraints
        .iter()
        .all(|k| matches!(k, ConstraintKind::Domain | ConstraintKind::Key))
}

/// NF2 partitioned normal form: groups non-key attributes by `key_column`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NestedRelation {
    pub key_column: String,
    pub groups: BTreeMap<String, Vec<BTreeMap<String, String>>>,
}

/// Projects each row onto its non-key columns and groups them under
/// `key_column`. Missing `key_column` or duplicate identical nested tuples
/// under the same key refuse as non-PNF witnesses.
pub fn nest(
    rows: &[BTreeMap<String, String>],
    key_column: &str,
) -> Result<NestedRelation, String> {
    let mut groups: BTreeMap<String, Vec<BTreeMap<String, String>>> = BTreeMap::new();
    let mut seen: BTreeMap<String, BTreeSet<BTreeMap<String, String>>> = BTreeMap::new();
    for row in rows {
        let Some(key) = row.get(key_column) else {
            return Err(format!(
                "row missing key column {key_column}: non-PNF witness"
            ));
        };
        let mut payload = row.clone();
        payload.remove(key_column);
        if !seen.entry(key.clone()).or_default().insert(payload.clone()) {
            return Err(format!(
                "duplicate nested tuple under key {key_column}={key}: non-PNF witness"
            ));
        }
        groups.entry(key.clone()).or_default().push(payload);
    }
    for payloads in groups.values_mut() {
        payloads.sort();
    }
    Ok(NestedRelation {
        key_column: key_column.to_string(),
        groups,
    })
}

/// Reconstructs flat rows by reinserting `(key_column, key)` into every nested
/// tuple and sorting using `BTreeMap`'s native deterministic ordering.
pub fn unnest(nested: &NestedRelation) -> Vec<BTreeMap<String, String>> {
    let mut out = Vec::new();
    for (key, payloads) in &nested.groups {
        for payload in payloads {
            let mut row = payload.clone();
            row.insert(nested.key_column.clone(), key.clone());
            out.push(row);
        }
    }
    out.sort();
    out
}

/// GYO hypergraph acyclicity: repeatedly remove attributes occurring in one
/// edge and edges contained in another edge. The hypergraph is acyclic when
/// reduction reaches the empty set.
pub fn gyo_is_acyclic(edges: &[AttrSet]) -> bool {
    let mut work: Vec<AttrSet> = edges.to_vec();
    loop {
        work.sort();
        work.dedup();
        if work.is_empty() {
            return true;
        }
        let mut progress = false;
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for e in &work {
            for a in e {
                *counts.entry(a.clone()).or_insert(0) += 1;
            }
        }
        for e in &mut work {
            let before = e.len();
            e.retain(|a| counts.get(a).copied().unwrap_or(0) > 1);
            if e.len() != before {
                progress = true;
            }
        }
        work.retain(|e| !e.is_empty());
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

fn is_local_superkey(det: &AttrSet, heading: &AttrSet, fds: &[FunctionalDependency]) -> bool {
    let closure = compute_attribute_closure(det.iter(), fds);
    heading.is_subset(&closure)
}

/// Builds a Tsou-Fischer BCNF decomposition tree, computing superkey status
/// locally on each recursive heading from the FDs projected onto that heading.
pub fn tsou_fischer_tree(
    heading: &AttrSet,
    fds: &[(AttrSet, String)],
    depth_budget: usize,
) -> BcnfTreeNode {
    if depth_budget == 0 {
        return BcnfTreeNode {
            heading: heading.clone(),
            split_determinant: None,
            children: Vec::new(),
        };
    }
    let projected: Vec<FunctionalDependency> = fds
        .iter()
        .filter(|(det, dep)| det.is_subset(heading) && heading.contains(dep))
        .map(|(det, dep)| {
            let mut rhs = AttrSet::new();
            rhs.insert(dep.clone());
            FunctionalDependency {
                determinant: det.clone(),
                dependent: rhs,
            }
        })
        .collect();
    for (det, dep) in fds {
        if det.is_subset(heading)
            && heading.contains(dep)
            && !det.contains(dep)
            && !is_local_superkey(det, heading, &projected)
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
                        tsou_fischer_tree(&left, fds, depth_budget - 1),
                        tsou_fischer_tree(&right, fds, depth_budget - 1),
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
