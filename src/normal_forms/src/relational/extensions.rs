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
    check_1nf, check_bcnf, union_all, JoinDependency, RelationalError, RelationalSchema,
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

/// Largest heading for which every determinant is chased.
const MAX_THEORY_ATTRIBUTES: usize = 12;

/// FDs and non-trivial JDs of one heading, with attributes as bits.
///
/// An FD and a JD can imply an FD that the FDs alone do not: with
/// `AB -> CD` and `*(ABC, CD)`, two tuples that share C must share D.
struct CombinedTheory {
    names: Vec<String>,
    fds: Vec<(u32, u32)>,
    jds: Vec<Vec<u32>>,
}

impl CombinedTheory {
    fn new(schema: &RelationalSchema, jds: &[&JoinDependency]) -> Result<Self, RelationalError> {
        let names: Vec<String> = schema.attributes.iter().cloned().collect();
        let mask = |set: &AttrSet| {
            names
                .iter()
                .enumerate()
                .filter(|(_, n)| set.contains(*n))
                .fold(0, |acc, (i, _)| acc | 1 << i)
        };
        let mut fds = Vec::new();
        for fd in &schema.dependencies {
            let used = union_all([&fd.determinant, &fd.dependent]);
            if !used.is_subset(&schema.attributes) {
                return Err(RelationalError::OutOfHeadingAttributes {
                    attrs: used.difference(&schema.attributes).cloned().collect(),
                    heading: schema.attributes.clone(),
                });
            }
            fds.push((mask(&fd.determinant), mask(&fd.dependent)));
        }
        let jds = jds
            .iter()
            .map(|jd| jd.components.iter().map(mask).collect())
            .collect();
        Ok(Self { names, fds, jds })
    }

    fn heading(&self) -> u32 {
        (1 << self.names.len()) - 1
    }

    fn describe(&self, mask: u32) -> AttrSet {
        self.names
            .iter()
            .enumerate()
            .filter(|(i, _)| mask >> i & 1 == 1)
            .map(|(_, n)| n.clone())
            .collect()
    }

    /// Every attribute on which two tuples that agree on `start` must agree.
    ///
    /// Chases two rows. A row is the set of columns taken from the second
    /// tuple; a column on which the tuples agree is cleared in every row. At
    /// most `2^n` rows exist, so the chase stops, and for FDs and JDs it
    /// decides FD implication (Maier, Mendelzon and Sagiv 1979).
    fn closure(&self, start: u32) -> u32 {
        let mut agree = start;
        let mut rows = BTreeSet::from([0, self.heading() & !agree]);
        loop {
            let mut merged = 0;
            for (determinant, dependent) in &self.fds {
                let mut first: BTreeMap<u32, u32> = BTreeMap::new();
                for row in &rows {
                    let other = *first.entry(row & determinant).or_insert(*row);
                    merged |= (row ^ other) & dependent;
                }
            }
            if merged != 0 {
                agree |= merged;
                rows = rows.into_iter().map(|row| row & !agree).collect();
                continue;
            }
            let before = rows.len();
            for components in &self.jds {
                let parts: Vec<(u32, BTreeSet<u32>)> = components
                    .iter()
                    .map(|c| (*c, rows.iter().map(|row| row & c).collect()))
                    .collect();
                rows.extend((0..=self.heading()).filter(|row| {
                    row & agree == 0 && parts.iter().all(|(c, seen)| seen.contains(&(row & c)))
                }));
            }
            if rows.len() == before {
                return agree;
            }
        }
    }

    fn is_superkey(&self, attributes: &AttrSet) -> bool {
        let start = self
            .names
            .iter()
            .enumerate()
            .filter(|(_, n)| attributes.contains(*n))
            .fold(0, |acc, (i, _)| acc | 1 << i);
        self.closure(start) == self.heading()
    }

    /// A determinant of a non-trivial implied FD that is not a superkey.
    fn bcnf_violation(&self, form: &str) -> Option<NfDecision> {
        (0..=self.heading()).find_map(|x| {
            let closure = self.closure(x);
            (closure != x && closure != self.heading()).then(|| {
                NfDecision::Violated(format!(
                    "{form} requires BCNF: the declared dependencies together imply {:?} -> {:?}, \
                     and the determinant is not a superkey",
                    self.describe(x),
                    self.describe(closure & !x)
                ))
            })
        })
    }
}

/// What the BCNF part of a form leaves to check.
enum BcnfPart {
    Settled(NfDecision),
    /// BCNF holds and no non-trivial JD is declared.
    NoJds,
    /// BCNF holds under the FDs and JDs together.
    Combined(CombinedTheory),
}

fn bcnf_part(
    schema: &RelationalSchema,
    jds: &[JoinDependency],
    form: &str,
) -> Result<BcnfPart, RelationalError> {
    require_heading(schema, jds)?;
    let jds: Vec<&JoinDependency> = jds.iter().filter(|jd| !jd.is_trivial()).collect();
    if jds.is_empty() {
        return Ok(bcnf_violation(schema, form).map_or(BcnfPart::NoJds, BcnfPart::Settled));
    }
    let first = check_1nf(schema, None);
    if !first.holds {
        return Ok(BcnfPart::Settled(NfDecision::Violated(format!(
            "{form} requires BCNF: {}",
            first.reason.unwrap_or_default()
        ))));
    }
    if schema.attributes.len() > MAX_THEORY_ATTRIBUTES {
        return Ok(BcnfPart::Settled(NfDecision::Undecided(format!(
            "BCNF under the declared FDs and join dependencies is checked up to \
             {MAX_THEORY_ATTRIBUTES} attributes, and the heading has {}",
            schema.attributes.len()
        ))));
    }
    let theory = CombinedTheory::new(schema, &jds)?;
    Ok(match theory.bcnf_violation(form) {
        Some(violation) => BcnfPart::Settled(violation),
        None => BcnfPart::Combined(theory),
    })
}

/// ETNF (Darwen, Date, Fagin 2012): BCNF, and every non-trivial implied JD
/// has at least one superkey component (`nf.classical.etnf`). BCNF and
/// superkeys are read from the FDs and JDs together.
///
/// Checking the declared JDs is enough. If each has a superkey component, a
/// tuple it generates inside a legal relation agrees with an existing tuple
/// on a superkey, so it is that tuple, and no tuple is redundant.
pub fn check_etnf(
    schema: &RelationalSchema,
    jds: &[JoinDependency],
) -> Result<NfDecision, RelationalError> {
    let theory = match bcnf_part(schema, jds, "ETNF")? {
        BcnfPart::Settled(decision) => return Ok(decision),
        BcnfPart::NoJds => return Ok(NfDecision::Holds),
        BcnfPart::Combined(theory) => theory,
    };
    Ok(jds
        .iter()
        .find(|jd| !jd.is_trivial() && !jd.components.iter().any(|c| theory.is_superkey(c)))
        .map_or(NfDecision::Holds, |jd| {
            NfDecision::Violated(format!(
                "join dependency {:?} has no superkey component",
                jd.components
            ))
        }))
}

/// RFNF: BCNF, and the superkey components of every implied JD cover the
/// heading (`nf.classical.rfnf`). BCNF and superkeys are read from the FDs
/// and JDs together. `None` declares no JD theory, so it is not a decision
/// beyond BCNF of the FDs; `Some(&[])` declares that there are no JDs.
///
/// Checking the declared JDs is enough. If the superkey components of each
/// cover the heading, replacing one value of a legal relation by a new value
/// keeps every dependency, so no value is redundant.
pub fn check_rfnf(
    schema: &RelationalSchema,
    jds: Option<&[JoinDependency]>,
) -> Result<NfDecision, RelationalError> {
    let declared = jds.unwrap_or_default();
    let theory = match bcnf_part(schema, declared, "RFNF")? {
        BcnfPart::Settled(decision) => return Ok(decision),
        BcnfPart::NoJds if jds.is_none() => {
            return Ok(NfDecision::Undecided(
                "no join dependency theory was declared".to_string(),
            ))
        }
        BcnfPart::NoJds => return Ok(NfDecision::Holds),
        BcnfPart::Combined(theory) => theory,
    };
    let covers = |jd: &JoinDependency| {
        union_all(jd.components.iter().filter(|c| theory.is_superkey(c))) == schema.attributes
    };
    Ok(declared
        .iter()
        .find(|jd| !jd.is_trivial() && !covers(jd))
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
/// JDs, BCNF is read from the FDs and JDs together. A component that is not a
/// superkey refutes SKNF only when the JD is irreducible, which is not checked
/// here, so the result is `Undecided`.
pub fn check_sknf(
    schema: &RelationalSchema,
    jds: Option<&[JoinDependency]>,
) -> Result<NfDecision, RelationalError> {
    Ok(match bcnf_part(schema, jds.unwrap_or_default(), "SKNF")? {
        BcnfPart::Settled(decision) => decision,
        BcnfPart::NoJds => NfDecision::Holds,
        BcnfPart::Combined(_) => NfDecision::Undecided(
            "declared join dependencies need implication closure and irreducibility checks"
                .to_string(),
        ),
    })
}

/// Keywords that suggest a constraint is outside domains and keys. A hit is
/// not evidence: `aggregate_count >= 0` can restate a declared domain.
const DKNF_SCREENED_TERMS: [&str; 5] =
    ["cross_table", "inter_row", "aggregate", "cyclic", "non_key"];

/// DKNF screen (`nf.classical.dknf`). Only a BCNF violation refutes
/// membership. A keyword hit names a constraint to review, and the screen
/// never returns `Holds`: DKNF membership has no general decision procedure.
pub fn screen_dknf(schema: &RelationalSchema, general_constraints: &[&str]) -> NfDecision {
    if let Some(violation) = bcnf_violation(schema, "DKNF") {
        return violation;
    }
    let flagged = general_constraints.iter().find(|c| {
        let lowered = c.to_lowercase();
        DKNF_SCREENED_TERMS.iter().any(|t| lowered.contains(t))
    });
    NfDecision::Undecided(match flagged {
        Some(c) => format!("general constraint {c:?} needs a proof from domains and keys"),
        None => "the screen found no violation and is not a decision".to_string(),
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
/// part through attribute closure, keep the declared domains, and recurse.
/// Returns the leaves.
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
            let attribute_domains = schema.attribute_domains.as_ref().map(|domains| {
                domains
                    .iter()
                    .filter(|(attribute, _)| part.contains(*attribute))
                    .map(|(attribute, domain)| (attribute.clone(), domain.clone()))
                    .collect()
            });
            decompose_bcnf_tree(&RelationalSchema {
                attributes: part,
                dependencies: fds.into_iter().collect(),
                attribute_domains,
            })
        })
        .collect()
}
