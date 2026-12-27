//! Classical relational schema, dependencies, closures, minimal cover, and
//! 1NF–5NF / EKNF / BCNF checkers (`NF-03`, `NF-07`, `NF-27`).
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fmt;

use super::chase::{chase_join_dependency, ChaseOptions, ChaseStatus};

/// Deterministic sorted attribute set.
pub type AttrSet = BTreeSet<String>;

/// Builds an `AttrSet` from attribute names.
pub fn attr_set<I, S>(names: I) -> AttrSet
where
    I: IntoIterator<Item = S>,
    S: Into<String>,
{
    names.into_iter().map(Into::into).collect()
}

/// Typed errors for relational schema and dependency operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelationalError {
    EmptyDeterminant,
    EmptyDependent,
    EmptyHeading,
    TooFewComponents,
    ComponentUnionMismatch {
        union: AttrSet,
        heading: AttrSet,
    },
    HeadingMismatch {
        declared: AttrSet,
        expected: AttrSet,
    },
    OutOfHeadingAttributes {
        attrs: AttrSet,
        heading: AttrSet,
    },
    TrivialDependency,
    BudgetExhausted,
}

impl fmt::Display for RelationalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for RelationalError {}

pub(crate) fn union_all<'a, I: IntoIterator<Item = &'a AttrSet>>(sets: I) -> AttrSet {
    let mut out = AttrSet::new();
    for s in sets {
        out.extend(s.iter().cloned());
    }
    out
}

fn split_names(text: &str) -> AttrSet {
    text.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect()
}

pub(crate) fn combinations<T: Clone>(items: &[T], size: usize) -> Vec<Vec<T>> {
    let n = items.len();
    let mut out = Vec::new();
    if size == 0 || size > n {
        return out;
    }
    let mut idx: Vec<usize> = (0..size).collect();
    out.push(idx.iter().map(|&i| items[i].clone()).collect());
    loop {
        let Some(i) = (0..size).rev().find(|&i| idx[i] != i + n - size) else {
            return out;
        };
        idx[i] += 1;
        for j in (i + 1)..size {
            idx[j] = idx[j - 1] + 1;
        }
        out.push(idx.iter().map(|&i| items[i].clone()).collect());
    }
}

/// Functional dependency `X -> Y`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FunctionalDependency {
    pub determinant: AttrSet,
    pub dependent: AttrSet,
}

impl FunctionalDependency {
    pub fn new(determinant: AttrSet, dependent: AttrSet) -> Result<Self, RelationalError> {
        if determinant.is_empty() {
            return Err(RelationalError::EmptyDeterminant);
        }
        if dependent.is_empty() {
            return Err(RelationalError::EmptyDependent);
        }
        Ok(Self {
            determinant,
            dependent,
        })
    }

    pub fn from_str(det: &str, dep: &str) -> Result<Self, RelationalError> {
        Self::new(split_names(det), split_names(dep))
    }

    pub fn is_trivial(&self) -> bool {
        self.dependent.is_subset(&self.determinant)
    }
}

impl fmt::Display for FunctionalDependency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let lhs = self.determinant.iter().cloned().collect::<Vec<_>>().join(",");
        let rhs = self.dependent.iter().cloned().collect::<Vec<_>>().join(",");
        write!(f, "{lhs} -> {rhs}")
    }
}

/// Multivalued dependency `X ->> Y`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MultivaluedDependency {
    pub determinant: AttrSet,
    pub dependent: AttrSet,
}

impl MultivaluedDependency {
    pub fn new(determinant: AttrSet, dependent: AttrSet) -> Result<Self, RelationalError> {
        if determinant.is_empty() {
            return Err(RelationalError::EmptyDeterminant);
        }
        if dependent.is_empty() {
            return Err(RelationalError::EmptyDependent);
        }
        Ok(Self {
            determinant,
            dependent,
        })
    }

    pub fn from_str(det: &str, dep: &str) -> Result<Self, RelationalError> {
        Self::new(split_names(det), split_names(dep))
    }

    pub fn is_trivial(&self, heading: &AttrSet) -> bool {
        let xy: AttrSet = self.determinant.union(&self.dependent).cloned().collect();
        self.dependent.is_subset(&self.determinant) || &xy == heading
    }
}

/// Join dependency `*(R1, ..., Rk)` with `k >= 2` and `∪ Ri == heading`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct JoinDependency {
    pub heading: AttrSet,
    pub components: Vec<AttrSet>,
}

impl JoinDependency {
    pub fn new(heading: AttrSet, components: Vec<AttrSet>) -> Result<Self, RelationalError> {
        if heading.is_empty() {
            return Err(RelationalError::EmptyHeading);
        }
        if components.len() < 2 {
            return Err(RelationalError::TooFewComponents);
        }
        let union = union_all(&components);
        if union != heading {
            return Err(RelationalError::ComponentUnionMismatch { union, heading });
        }
        Ok(Self {
            heading,
            components,
        })
    }

    pub fn is_trivial(&self) -> bool {
        self.components.iter().any(|c| c == &self.heading)
    }
}

/// Attribute closure `X+` under Armstrong's axioms.
pub fn compute_attribute_closure<'a, I>(
    attributes: I,
    dependencies: &[FunctionalDependency],
) -> AttrSet
where
    I: IntoIterator<Item = &'a String>,
{
    let mut closure: AttrSet = attributes.into_iter().cloned().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for fd in dependencies {
            if fd.determinant.is_subset(&closure) {
                let before = closure.len();
                closure.extend(fd.dependent.iter().cloned());
                if closure.len() > before {
                    changed = true;
                }
            }
        }
    }
    closure
}

/// Canonical minimal (irreducible) cover of a functional dependency list:
/// 1. Split right-hand sides into singletons, dropping trivial FDs.
/// 2. Remove extraneous determinant attributes.
/// 3. Remove redundant FDs in sorted order.
pub fn compute_minimal_cover(dependencies: &[FunctionalDependency]) -> Vec<FunctionalDependency> {
    let mut singletons: Vec<FunctionalDependency> = Vec::new();
    for fd in dependencies {
        for a in &fd.dependent {
            if !fd.determinant.contains(a) {
                let mut dep = AttrSet::new();
                dep.insert(a.clone());
                let cand = FunctionalDependency {
                    determinant: fd.determinant.clone(),
                    dependent: dep,
                };
                if !singletons.contains(&cand) {
                    singletons.push(cand);
                }
            }
        }
    }
    singletons.sort();

    // Remove extraneous attributes from determinants.
    let mut reduced: Vec<FunctionalDependency> = Vec::with_capacity(singletons.len());
    for fd in &singletons {
        let mut det = fd.determinant.clone();
        let det_items: Vec<String> = det.iter().cloned().collect();
        for a in det_items {
            if det.len() <= 1 {
                break;
            }
            let mut trial = det.clone();
            trial.remove(&a);
            let trial_cl = compute_attribute_closure(&trial, &singletons);
            if fd.dependent.is_subset(&trial_cl) {
                det = trial;
            }
        }
        let cand = FunctionalDependency {
            determinant: det,
            dependent: fd.dependent.clone(),
        };
        if !reduced.contains(&cand) {
            reduced.push(cand);
        }
    }
    reduced.sort();

    // Remove redundant FDs.
    let mut i = 0;
    while i < reduced.len() {
        let mut others = reduced.clone();
        let removed = others.remove(i);
        let cl = compute_attribute_closure(&removed.determinant, &others);
        if removed.dependent.is_subset(&cl) {
            reduced = others;
        } else {
            i += 1;
        }
    }

    reduced
}

/// Classical relational schema: heading, functional dependencies, optional domain map.
#[derive(Debug, Clone)]
pub struct RelationalSchema {
    pub attributes: AttrSet,
    pub dependencies: BTreeSet<FunctionalDependency>,
    pub attribute_domains: Option<BTreeMap<String, String>>,
}

impl PartialEq for RelationalSchema {
    fn eq(&self, other: &Self) -> bool {
        self.attributes == other.attributes && self.dependencies == other.dependencies
    }
}

impl Eq for RelationalSchema {}

impl RelationalSchema {
    pub fn new(attributes: AttrSet, dependencies: BTreeSet<FunctionalDependency>) -> Self {
        Self {
            attributes,
            dependencies,
            attribute_domains: None,
        }
    }

    pub fn with_domains(
        attributes: AttrSet,
        dependencies: BTreeSet<FunctionalDependency>,
        domains: BTreeMap<String, String>,
    ) -> Self {
        Self {
            attributes,
            dependencies,
            attribute_domains: Some(domains),
        }
    }

    pub fn dependency_list(&self) -> Vec<FunctionalDependency> {
        self.dependencies.iter().cloned().collect()
    }

    pub fn attribute_closure<'a, I: IntoIterator<Item = &'a String>>(&self, attrs: I) -> AttrSet {
        compute_attribute_closure(attrs, &self.dependency_list())
    }

    pub fn is_superkey<'a, I: IntoIterator<Item = &'a String>>(&self, attrs: I) -> bool {
        self.attributes.is_subset(&self.attribute_closure(attrs))
    }

    pub fn candidate_keys(&self) -> Vec<AttrSet> {
        let all: Vec<String> = self.attributes.iter().cloned().collect();
        let deps = self.dependency_list();
        let mut keys: Vec<AttrSet> = Vec::new();
        for size in 1..=all.len() {
            for comb in combinations(&all, size) {
                let set: AttrSet = comb.into_iter().collect();
                let is_sk = self
                    .attributes
                    .is_subset(&compute_attribute_closure(&set, &deps));
                if is_sk && !keys.iter().any(|k| k.is_subset(&set)) {
                    keys.push(set);
                }
            }
        }
        keys
    }

    pub fn prime_attributes(&self) -> AttrSet {
        union_all(&self.candidate_keys())
    }
}

pub fn find_candidate_keys(schema: &RelationalSchema) -> Vec<AttrSet> {
    schema.candidate_keys()
}

/// Normal-form verdict.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Verdict {
    pub holds: bool,
    pub reason: Option<String>,
}

impl Verdict {
    pub fn pass() -> Self {
        Self {
            holds: true,
            reason: None,
        }
    }

    pub fn fail(reason: impl Into<String>) -> Self {
        Self {
            holds: false,
            reason: Some(reason.into()),
        }
    }
}

const NON_ATOMIC_DOMAIN_TOKENS: [&str; 18] = [
    "array",
    "bag",
    "collection",
    "dict",
    "json_array",
    "list",
    "map",
    "multiset",
    "nested",
    "record",
    "relation",
    "relvar",
    "repeating",
    "repeating_group",
    "set",
    "struct",
    "table",
    "tuple",
];

fn has_bracket(s: &str) -> bool {
    s.chars()
        .any(|c| matches!(c, '[' | ']' | '{' | '}' | '<' | '>'))
}

fn is_atomic_domain_declaration(domain: &str) -> bool {
    let cleaned = domain.trim();
    if cleaned.is_empty() || has_bracket(cleaned) {
        return false;
    }
    let lowered = cleaned.to_lowercase();
    let tokens: Vec<&str> = lowered
        .split(|c: char| !(c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'))
        .filter(|t| !t.is_empty())
        .collect();
    !tokens.is_empty()
        && !tokens
            .iter()
            .any(|t| NON_ATOMIC_DOMAIN_TOKENS.contains(t))
}

/// 1NF: nonblank atomic attribute names and, when supplied, atomic domain declarations.
pub fn check_1nf(
    schema: &RelationalSchema,
    attribute_domains: Option<&BTreeMap<String, String>>,
) -> Verdict {
    if schema.attributes.is_empty() {
        return Verdict::fail("schema has no declared attributes");
    }
    for attr in &schema.attributes {
        if attr.trim().is_empty() {
            return Verdict::fail(format!("1NF violation: blank attribute name {attr:?}"));
        }
        if has_bracket(attr) {
            return Verdict::fail(format!(
                "1NF violation: nested/collection attribute name {attr:?}"
            ));
        }
    }
    if let Some(domains) = attribute_domains.or(schema.attribute_domains.as_ref()) {
        let keys: AttrSet = domains.keys().cloned().collect();
        let missing: Vec<_> = schema.attributes.difference(&keys).cloned().collect();
        if !missing.is_empty() {
            return Verdict::fail(format!("1NF violation: missing domain(s) {missing:?}"));
        }
        let extra: Vec<_> = keys.difference(&schema.attributes).cloned().collect();
        if !extra.is_empty() {
            return Verdict::fail(format!(
                "1NF violation: domain declared for undeclared attribute(s) {extra:?}"
            ));
        }
        for attr in &schema.attributes {
            let dom = &domains[attr];
            if !is_atomic_domain_declaration(dom) {
                return Verdict::fail(format!(
                    "1NF violation: attribute {attr:?} has non-atomic domain {dom:?}"
                ));
            }
        }
    }
    Verdict::pass()
}

/// 2NF: 1NF and no non-prime attribute depends on a proper subset of a candidate key.
pub fn check_2nf(schema: &RelationalSchema) -> Verdict {
    let v1 = check_1nf(schema, None);
    if !v1.holds {
        return v1;
    }
    let keys = schema.candidate_keys();
    let primes = union_all(&keys);
    let non_primes: AttrSet = schema.attributes.difference(&primes).cloned().collect();
    let deps = schema.dependency_list();
    for key in &keys {
        let members: Vec<String> = key.iter().cloned().collect();
        for size in 1..members.len() {
            for comb in combinations(&members, size) {
                let subset: AttrSet = comb.into_iter().collect();
                let closure = compute_attribute_closure(&subset, &deps);
                let dependent: AttrSet = closure
                    .intersection(&non_primes)
                    .filter(|a| !subset.contains(*a))
                    .cloned()
                    .collect();
                if !dependent.is_empty() {
                    return Verdict::fail(format!(
                        "2NF partial dependency violation: {subset:?} -> {dependent:?}"
                    ));
                }
            }
        }
    }
    Verdict::pass()
}

/// 3NF (Zaniolo condition): 2NF and every non-trivial `X -> A` has `X` a superkey or `A` prime.
pub fn check_3nf(schema: &RelationalSchema) -> Verdict {
    let v2 = check_2nf(schema);
    if !v2.holds {
        return v2;
    }
    let primes = schema.prime_attributes();
    for fd in &schema.dependencies {
        for a in fd.dependent.difference(&fd.determinant) {
            if !schema.is_superkey(&fd.determinant) && !primes.contains(a) {
                return Verdict::fail(format!(
                    "3NF violation: {:?} -> {a} (determinant not superkey, attribute not prime)",
                    fd.determinant
                ));
            }
        }
    }
    Verdict::pass()
}

/// BCNF: 1NF and every non-trivial `X -> Y` has `X` a superkey.
pub fn check_bcnf(schema: &RelationalSchema) -> Verdict {
    let v1 = check_1nf(schema, None);
    if !v1.holds {
        return v1;
    }
    for fd in &schema.dependencies {
        if !fd.is_trivial() && !schema.is_superkey(&fd.determinant) {
            return Verdict::fail(format!(
                "BCNF violation: determinant {:?} is not a superkey",
                fd.determinant
            ));
        }
    }
    Verdict::pass()
}

fn is_elementary_key(schema: &RelationalSchema, key: &AttrSet) -> bool {
    let others: AttrSet = schema.attributes.difference(key).cloned().collect();
    if others.is_empty() {
        return true;
    }
    others.iter().any(|attr| {
        !key.iter().any(|member| {
            let mut reduced = key.clone();
            reduced.remove(member);
            schema.attribute_closure(&reduced).contains(attr)
        })
    })
}

/// EKNF (Zaniolo 1982): every non-trivial `X -> A` has `X` a superkey or `A` in an elementary key.
pub fn check_eknf(schema: &RelationalSchema) -> Verdict {
    let keys = schema.candidate_keys();
    if keys.is_empty() {
        return Verdict::fail("EKNF violation: no candidate keys found");
    }
    let mut elementary = AttrSet::new();
    for key in &keys {
        if is_elementary_key(schema, key) {
            elementary.extend(key.iter().cloned());
        }
    }
    for fd in &schema.dependencies {
        if fd.is_trivial() || schema.is_superkey(&fd.determinant) {
            continue;
        }
        if let Some(attr) = fd
            .dependent
            .difference(&fd.determinant)
            .find(|a| !elementary.contains(*a))
        {
            return Verdict::fail(format!(
                "EKNF violation: {:?} -> {attr} (not superkey and not elementary key attribute)",
                fd.determinant
            ));
        }
    }
    Verdict::pass()
}

/// 4NF: BCNF and every non-trivial declared MVD has a superkey determinant.
pub fn check_4nf(
    schema: &RelationalSchema,
    mvds: &[MultivaluedDependency],
) -> Result<Verdict, RelationalError> {
    for mvd in mvds {
        let mut extra = AttrSet::new();
        for a in mvd.determinant.union(&mvd.dependent) {
            if !schema.attributes.contains(a) {
                extra.insert(a.clone());
            }
        }
        if !extra.is_empty() {
            return Err(RelationalError::OutOfHeadingAttributes {
                attrs: extra,
                heading: schema.attributes.clone(),
            });
        }
    }
    let vb = check_bcnf(schema);
    if !vb.holds {
        return Ok(vb);
    }
    for mvd in mvds {
        if !mvd.is_trivial(&schema.attributes) && !schema.is_superkey(&mvd.determinant) {
            return Ok(Verdict::fail(format!(
                "4NF violation: non-trivial MVD {:?} ->> {:?} has non-superkey determinant",
                mvd.determinant, mvd.dependent
            )));
        }
    }
    Ok(Verdict::pass())
}

/// 5NF: every non-trivial declared JD over `schema.attributes` is implied by candidate keys
/// (checked via full fixpoint chase with `early_exit = false`).
pub fn check_5nf(
    schema: &RelationalSchema,
    jds: &[JoinDependency],
) -> Result<Verdict, RelationalError> {
    for jd in jds {
        if jd.heading != schema.attributes {
            return Err(RelationalError::HeadingMismatch {
                declared: jd.heading.clone(),
                expected: schema.attributes.clone(),
            });
        }
    }
    let keys = schema.candidate_keys();
    let options = ChaseOptions {
        candidate_keys: Some(keys),
        max_iterations: 1000,
        early_exit: false,
    };
    for jd in jds {
        if jd.is_trivial() {
            continue;
        }
        let result = chase_join_dependency(&schema.attributes, &[], &jd.components, &options)?;
        match result.status {
            ChaseStatus::Accept => {}
            ChaseStatus::Reject => {
                return Ok(Verdict::fail(format!(
                    "5NF violation: join dependency {:?} is not implied by candidate keys",
                    jd.components
                )));
            }
            ChaseStatus::BudgetUnknown => return Err(RelationalError::BudgetExhausted),
        }
    }
    Ok(Verdict::pass())
}

