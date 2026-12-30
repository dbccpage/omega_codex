//! Bounded finite relational extension checkers related to
//! `python/normal_forms/domain/{relational,relational_advanced,
//! relational_extensions}.py`.
//!
//! Covers MVD triviality and superkey checks, ETNF, RFNF, SKNF and the DKNF
//! screen as the `nf.classical.*` contracts state them, NF2 nest/unnest, GYO
//! acyclicity, temporal 6NF intervals, and BCNF decomposition. Not ported:
//! the FD-plus-MVD chase, the closure-axiom and key-antichain audits, ZFNF
//! scaling, the 2D complex, 6NF decomposition and the interval join.
//!
//! AuthorityEffect: None.

pub use crate::relational::schema::{attr_set, AttrSet};
use crate::relational::decomposition::project_functional_dependencies;
use crate::relational::schema::{
    check_bcnf, union_all, JoinDependency, RelationalError, RelationalSchema,
};
use std::collections::{BTreeMap, BTreeSet};

/// Multivalued dependency `X ->> Y` over a heading.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mvd {
    pub determinant: AttrSet,
    pub dependent: AttrSet,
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

/// Outcome of a check over a declared dependency theory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NfDecision {
    /// The declared theory satisfies the membership test.
    Holds,
    /// A witness against membership.
    Violated(String),
    /// The declarations do not settle membership.
    Undecided(String),
}

fn require_heading(schema: &RelationalSchema, jds: &[JoinDependency]) -> Result<(), RelationalError> {
    match jds.iter().find(|jd| jd.heading != schema.attributes) {
        Some(jd) => Err(RelationalError::HeadingMismatch {
            declared: jd.heading.clone(),
            expected: schema.attributes.clone(),
        }),
        None => Ok(()),
    }
}

fn bcnf_violation(schema: &RelationalSchema, form: &str) -> Option<NfDecision> {
    let verdict = check_bcnf(schema);
    (!verdict.holds).then(|| {
        NfDecision::Violated(format!(
            "{form} requires BCNF: {}",
            verdict.reason.unwrap_or_default()
        ))
    })
}

/// ETNF (Darwen, Date, Fagin 2012): BCNF, and every declared non-trivial JD
/// has at least one superkey component (`nf.classical.etnf`).
pub fn check_etnf(
    schema: &RelationalSchema,
    jds: &[JoinDependency],
) -> Result<NfDecision, RelationalError> {
    require_heading(schema, jds)?;
    if let Some(violation) = bcnf_violation(schema, "ETNF") {
        return Ok(violation);
    }
    Ok(jds
        .iter()
        .find(|jd| !jd.is_trivial() && !jd.components.iter().any(|c| schema.is_superkey(c)))
        .map_or(NfDecision::Holds, |jd| {
            NfDecision::Violated(format!(
                "join dependency {:?} has no superkey component",
                jd.components
            ))
        }))
}

/// RFNF: BCNF, and the superkey components of every declared JD cover the
/// heading (`nf.classical.rfnf`). `None` declares no JD theory, so it is not
/// a decision; `Some(&[])` declares that there are no JDs.
pub fn check_rfnf(
    schema: &RelationalSchema,
    jds: Option<&[JoinDependency]>,
) -> Result<NfDecision, RelationalError> {
    let declared = jds.unwrap_or_default();
    require_heading(schema, declared)?;
    if let Some(violation) = bcnf_violation(schema, "RFNF") {
        return Ok(violation);
    }
    if jds.is_none() {
        return Ok(NfDecision::Undecided(
            "no join dependency theory was declared".to_string(),
        ));
    }
    let covers = |jd: &JoinDependency| {
        union_all(jd.components.iter().filter(|c| schema.is_superkey(*c))) == schema.attributes
    };
    Ok(declared
        .iter()
        .find(|jd| !covers(jd))
        .map_or(NfDecision::Holds, |jd| {
            NfDecision::Violated(format!(
                "superkey components of {:?} do not cover the heading",
                jd.components
            ))
        }))
}

/// SKNF: every component of every irreducible implied JD is a superkey
/// (`nf.classical.sknf`).
///
/// `None` declares the FDs to be the whole theory. Then BCNF decides: a chase
/// row whose component is not a superkey never takes part in a substitution,
/// so its component can be dropped and the JD was reducible. With declared
/// JDs, a component that is not a superkey refutes SKNF only when the JD is
/// irreducible, which is not checked here, so the result is `Undecided`.
pub fn check_sknf(
    schema: &RelationalSchema,
    jds: Option<&[JoinDependency]>,
) -> Result<NfDecision, RelationalError> {
    require_heading(schema, jds.unwrap_or_default())?;
    if let Some(violation) = bcnf_violation(schema, "SKNF") {
        return Ok(violation);
    }
    Ok(match jds {
        None => NfDecision::Holds,
        Some(_) => NfDecision::Undecided(
            "declared join dependencies need implication closure and irreducibility checks"
                .to_string(),
        ),
    })
}

/// Keywords that mark a declared constraint as outside domains and keys.
const DKNF_SCREENED_TERMS: [&str; 5] =
    ["cross_table", "inter_row", "aggregate", "cyclic", "non_key"];

/// DKNF screen (`nf.classical.dknf`). It can refute membership and never
/// returns `Holds`: DKNF membership has no general decision procedure.
pub fn screen_dknf(schema: &RelationalSchema, general_constraints: &[&str]) -> NfDecision {
    if let Some(c) = general_constraints.iter().find(|c| {
        let lowered = c.to_lowercase();
        DKNF_SCREENED_TERMS.iter().any(|t| lowered.contains(t))
    }) {
        return NfDecision::Violated(format!(
            "general constraint {c:?} exceeds domain and key constraints"
        ));
    }
    bcnf_violation(schema, "DKNF").unwrap_or_else(|| {
        NfDecision::Undecided("the screen found no violation and is not a decision".to_string())
    })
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

/// BCNF decomposition (Tsou and Fischer 1982): split on the first violating
/// FD `X -> Y` into `X+` and `heading - (X+ - X)`, project the FDs onto each
/// part through attribute closure, and recurse. Returns the leaves.
pub fn decompose_bcnf_tree(schema: &RelationalSchema) -> Vec<RelationalSchema> {
    let Some(fd) = schema
        .dependencies
        .iter()
        .find(|fd| !fd.is_trivial() && !schema.is_superkey(&fd.determinant))
    else {
        return vec![schema.clone()];
    };
    let closure = schema.attribute_closure(&fd.determinant);
    let left: AttrSet = closure.intersection(&schema.attributes).cloned().collect();
    let right: AttrSet = schema
        .attributes
        .iter()
        .filter(|a| !closure.contains(*a) || fd.determinant.contains(*a))
        .cloned()
        .collect();
    if left == schema.attributes || right == schema.attributes {
        return vec![schema.clone()];
    }
    let deps = schema.dependency_list();
    [left, right]
        .into_iter()
        .flat_map(|part| {
            let fds = project_functional_dependencies(&deps, &part);
            decompose_bcnf_tree(&RelationalSchema::new(part, fds.into_iter().collect()))
        })
        .collect()
}
