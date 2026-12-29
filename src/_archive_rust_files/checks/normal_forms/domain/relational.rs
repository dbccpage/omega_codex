//! Classical relational dependency algebra and normal forms.
//!
//! Ports `normal_forms/domain/relational.py`: functional and join
//! dependencies, attribute closure, candidate keys, the 1NF through 6NF,
//! SKNF, ETNF, RFNF and DKNF checks, the relational chase, minimal covers,
//! 5NF projection synthesis, lossless-join and dependency-preservation tests.
//!
//! Attribute sets are [`BTreeSet`]s, so every iteration is in sorted order.
//! Where Python iterates a `frozenset` (hash order, randomised per process) to
//! pick the first violation, this port picks the first in sorted order; the
//! verdict is the same, and only which violation is named can differ. The
//! chase takes its dependencies as a slice and applies them in slice order.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::error::{DomainError, DomainResult};
use super::pyfmt;
use super::relational_extensions::{chase_tableau_cell_partition, check_4nf, CellPartition, MultivaluedDependency};

/// A set of attribute names.
pub type AttrSet = BTreeSet<String>;

/// One chase tableau row: attribute name to symbol.
pub type TableauRow = BTreeMap<String, String>;

/// Build an attribute set from names.
pub fn attr_set<I, S>(names: I) -> AttrSet
where
    I: IntoIterator<Item = S>,
    S: Into<String>,
{
    names.into_iter().map(Into::into).collect()
}

fn split_names(text: &str) -> AttrSet {
    text.split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect()
}

/// Every `size`-subset of `items`, in `itertools.combinations` order.
pub(crate) fn combinations<T: Clone>(items: &[T], size: usize) -> Vec<Vec<T>> {
    let n = items.len();
    let mut out = Vec::new();
    if size > n {
        return out;
    }
    let mut idx: Vec<usize> = (0..size).collect();
    out.push(idx.iter().map(|&i| items[i].clone()).collect());
    loop {
        let Some(i) = (0..size).rev().find(|&i| idx[i] != i + n - size) else {
            return out;
        };
        idx[i] += 1;
        for j in i + 1..size {
            idx[j] = idx[j - 1] + 1;
        }
        out.push(idx.iter().map(|&i| items[i].clone()).collect());
    }
}

fn union_all<'a, I: IntoIterator<Item = &'a AttrSet>>(sets: I) -> AttrSet {
    let mut out = AttrSet::new();
    for s in sets {
        out.extend(s.iter().cloned());
    }
    out
}

fn csv(set: &AttrSet) -> String {
    set.iter().cloned().collect::<Vec<_>>().join(",")
}

/// A functional dependency X -> Y over attribute names.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FunctionalDependency {
    /// X.
    pub determinant: AttrSet,
    /// Y.
    pub dependent: AttrSet,
}

impl FunctionalDependency {
    /// Build X -> Y, refusing an empty side.
    pub fn new(determinant: AttrSet, dependent: AttrSet) -> DomainResult<Self> {
        if determinant.is_empty() {
            return Err(DomainError::value("Determinant of functional dependency cannot be empty"));
        }
        if dependent.is_empty() {
            return Err(DomainError::value("Dependent of functional dependency cannot be empty"));
        }
        Ok(Self { determinant, dependent })
    }

    /// Parse comma-separated sides, e.g. `from_str("A,B", "C")`.
    pub fn from_str(det: &str, dep: &str) -> DomainResult<Self> {
        Self::new(split_names(det), split_names(dep))
    }

    /// Y is a subset of X.
    pub fn is_trivial(&self) -> bool {
        self.dependent.is_subset(&self.determinant)
    }
}

impl fmt::Display for FunctionalDependency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} -> {}", csv(&self.determinant), csv(&self.dependent))
    }
}

/// The attribute closure X+ under Armstrong's axioms.
pub fn compute_attribute_closure<'a, I>(attributes: I, dependencies: &[FunctionalDependency]) -> AttrSet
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
                changed = changed || closure.len() > before;
            }
        }
    }
    closure
}

const NON_ATOMIC_DOMAIN_TOKENS: [&str; 18] = [
    "array", "bag", "collection", "dict", "json_array", "list", "map", "multiset", "nested", "record",
    "relation", "relvar", "repeating", "repeating_group", "set", "struct", "table", "tuple",
];

fn has_bracket(s: &str) -> bool {
    s.chars().any(|c| matches!(c, '[' | ']' | '{' | '}' | '<' | '>'))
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
    if tokens.is_empty() {
        return false;
    }
    !tokens.iter().any(|t| NON_ATOMIC_DOMAIN_TOKENS.contains(t))
}

/// A relational schema: attributes, functional dependencies, optional attribute domains.
///
/// Equality ignores the attribute domains, as the Python dataclass does.
#[derive(Debug, Clone)]
pub struct RelationalSchema {
    /// The heading.
    pub attributes: AttrSet,
    /// The declared functional dependencies.
    pub dependencies: BTreeSet<FunctionalDependency>,
    /// Declared attribute domains, when given.
    pub attribute_domains: Option<BTreeMap<String, String>>,
}

impl PartialEq for RelationalSchema {
    fn eq(&self, other: &Self) -> bool {
        self.attributes == other.attributes && self.dependencies == other.dependencies
    }
}

impl Eq for RelationalSchema {}

impl RelationalSchema {
    /// A schema without attribute domains.
    pub fn new(attributes: AttrSet, dependencies: BTreeSet<FunctionalDependency>) -> Self {
        Self { attributes, dependencies, attribute_domains: None }
    }

    /// A schema with declared attribute domains.
    pub fn with_domains(
        attributes: AttrSet,
        dependencies: BTreeSet<FunctionalDependency>,
        domains: BTreeMap<String, String>,
    ) -> Self {
        Self { attributes, dependencies, attribute_domains: Some(domains) }
    }

    /// The dependencies as a slice-ready vector, in sorted order.
    pub fn dependency_list(&self) -> Vec<FunctionalDependency> {
        self.dependencies.iter().cloned().collect()
    }

    /// X+ for this schema.
    pub fn attribute_closure<'a, I: IntoIterator<Item = &'a String>>(&self, attrs: I) -> AttrSet {
        compute_attribute_closure(attrs, &self.dependency_list())
    }

    /// X+ covers the heading.
    pub fn is_superkey<'a, I: IntoIterator<Item = &'a String>>(&self, attrs: I) -> bool {
        self.attributes.is_subset(&self.attribute_closure(attrs))
    }

    /// All minimal candidate keys, by increasing size.
    pub fn candidate_keys(&self) -> Vec<AttrSet> {
        let all: Vec<String> = self.attributes.iter().cloned().collect();
        let deps = self.dependency_list();
        let mut keys: Vec<AttrSet> = Vec::new();
        for size in 1..=all.len() {
            for comb in combinations(&all, size) {
                let set: AttrSet = comb.into_iter().collect();
                let superkey = self.attributes.is_subset(&compute_attribute_closure(&set, &deps));
                if superkey && !keys.iter().any(|k| k.is_subset(&set)) {
                    keys.push(set);
                }
            }
        }
        keys
    }

    /// The union of the candidate keys.
    pub fn prime_attributes(&self) -> AttrSet {
        union_all(&self.candidate_keys())
    }
}

/// All minimal candidate keys of the schema.
pub fn find_candidate_keys(schema: &RelationalSchema) -> Vec<AttrSet> {
    schema.candidate_keys()
}

/// A normal form verdict: `(holds, reason)`.
pub type Verdict = (bool, Option<String>);

fn fail(msg: String) -> Verdict {
    (false, Some(msg))
}

/// 1NF: nonblank atomic attribute names and, when declared, atomic domains for exactly the heading.
///
/// `attribute_domains` overrides the schema's own domains when given.
pub fn check_1nf(schema: &RelationalSchema, attribute_domains: Option<&BTreeMap<String, String>>) -> Verdict {
    if schema.attributes.is_empty() {
        return fail("Schema has no declared attributes".to_string());
    }
    for attr in &schema.attributes {
        if attr.trim().is_empty() {
            return fail(format!("1NF Violation: invalid or blank attribute name {}", pyfmt::repr_str(attr)));
        }
        if has_bracket(attr) {
            return fail(format!(
                "1NF Non-Atomic Attribute Violation: attribute {} declares nested/collection structure",
                pyfmt::repr_str(attr)
            ));
        }
    }
    let domains = attribute_domains.or(schema.attribute_domains.as_ref());
    if let Some(domains) = domains {
        let keys: AttrSet = domains.keys().cloned().collect();
        let missing: Vec<String> = schema.attributes.difference(&keys).cloned().collect();
        if !missing.is_empty() {
            return fail(format!(
                "1NF Violation: missing domain declaration for attribute(s) {}",
                pyfmt::list_repr_str(&missing)
            ));
        }
        let extra: Vec<String> = keys.difference(&schema.attributes).cloned().collect();
        if !extra.is_empty() {
            return fail(format!(
                "1NF Violation: domain declared for undeclared attribute(s) {}",
                pyfmt::list_repr_str(&extra)
            ));
        }
        for attr in &schema.attributes {
            let dom = &domains[attr];
            if !is_atomic_domain_declaration(dom) {
                return fail(format!(
                    "1NF Non-Atomic Domain Violation: attribute {} has non-atomic domain {}",
                    pyfmt::repr_str(attr),
                    pyfmt::repr_str(dom)
                ));
            }
        }
    }
    (true, None)
}

fn partial_dependency_violation(
    schema: &RelationalSchema,
    key: &AttrSet,
    non_primes: &AttrSet,
) -> Option<(AttrSet, AttrSet)> {
    let members: Vec<String> = key.iter().cloned().collect();
    let deps = schema.dependency_list();
    for size in 1..members.len() {
        for subset in combinations(&members, size) {
            let subset: AttrSet = subset.into_iter().collect();
            let closure = compute_attribute_closure(&subset, &deps);
            let dependent: AttrSet =
                closure.intersection(non_primes).filter(|a| !subset.contains(*a)).cloned().collect();
            if !dependent.is_empty() {
                return Some((subset, dependent));
            }
        }
    }
    None
}

/// 2NF: 1NF and no non-prime attribute depends on a proper subset of a candidate key.
pub fn check_2nf(schema: &RelationalSchema) -> Verdict {
    let (ok, err) = check_1nf(schema, None);
    if !ok {
        return (false, err);
    }
    let keys = schema.candidate_keys();
    let primes = union_all(&keys);
    let non_primes: AttrSet = schema.attributes.difference(&primes).cloned().collect();
    for key in &keys {
        if let Some((subset, dependent)) = partial_dependency_violation(schema, key, &non_primes) {
            return fail(format!(
                "2NF Partial Dependency Violation: {} -> {}",
                pyfmt::set_repr(&subset),
                pyfmt::set_repr(&dependent)
            ));
        }
    }
    (true, None)
}

/// 3NF: 2NF and every non-trivial X -> A has X a superkey or A prime.
pub fn check_3nf(schema: &RelationalSchema) -> Verdict {
    let (ok, err) = check_2nf(schema);
    if !ok {
        return (false, err);
    }
    let primes = schema.prime_attributes();
    for fd in &schema.dependencies {
        for a in fd.dependent.difference(&fd.determinant) {
            if schema.is_superkey(&fd.determinant) || primes.contains(a) {
                continue;
            }
            return fail(format!(
                "3NF Transitive Dependency Violation: {} -> {a} (not superkey and attribute not prime)",
                pyfmt::set_repr(&fd.determinant)
            ));
        }
    }
    (true, None)
}

/// BCNF: 1NF and every non-trivial X -> Y has X a superkey.
pub fn check_bcnf(schema: &RelationalSchema) -> Verdict {
    let (ok, err) = check_1nf(schema, None);
    if !ok {
        return (false, err);
    }
    for fd in &schema.dependencies {
        if !fd.is_trivial() && !schema.is_superkey(&fd.determinant) {
            return fail(format!(
                "BCNF Violation: determinant {} is not a candidate superkey",
                pyfmt::set_repr(&fd.determinant)
            ));
        }
    }
    (true, None)
}

/// A join dependency over a declared heading.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct JoinDependency {
    /// The heading.
    pub heading: AttrSet,
    /// The components, in declared order.
    pub components: Vec<AttrSet>,
}

impl JoinDependency {
    /// Build a join dependency; the components must number at least two and cover exactly the heading.
    pub fn new(heading: AttrSet, components: Vec<AttrSet>) -> DomainResult<Self> {
        if heading.is_empty() {
            return Err(DomainError::value("Join dependency heading cannot be empty"));
        }
        if components.len() < 2 {
            return Err(DomainError::value("Join dependency must have at least two components"));
        }
        let union = union_all(&components);
        if union != heading {
            return Err(DomainError::value(format!(
                "Union of components {} does not equal declared heading {}",
                pyfmt::set_repr(&union),
                pyfmt::set_repr(&heading)
            )));
        }
        Ok(Self { heading, components })
    }

    /// Same as [`JoinDependency::new`].
    pub fn from_sub_schemas(heading: AttrSet, components: Vec<AttrSet>) -> DomainResult<Self> {
        Self::new(heading, components)
    }

    /// Parse e.g. `*(SP, PJ, JS)` or `⋈([S, P], [P, J], [J, S])`.
    pub fn from_str(text: &str, heading: Option<AttrSet>) -> DomainResult<Self> {
        let mut cleaned = text.trim().to_string();
        for pfx in ["*⋈", "⋈", "*"] {
            if let Some(rest) = cleaned.strip_prefix(pfx) {
                cleaned = rest.trim().to_string();
            }
        }
        if cleaned.starts_with('(') && cleaned.ends_with(')') && cleaned.len() >= 2 {
            cleaned = cleaned[1..cleaned.len() - 1].trim().to_string();
        }
        let comps: Vec<AttrSet> = split_join_components(&cleaned).iter().map(|r| parse_join_component(r)).collect();
        let heading = heading.unwrap_or_else(|| union_all(&comps));
        Self::new(heading, comps)
    }

    /// Some component equals the heading (the given one, else the declared one).
    pub fn is_trivial(&self, heading: Option<&AttrSet>) -> bool {
        let target = heading.unwrap_or(&self.heading);
        self.components.iter().any(|c| c == target)
    }
}

impl fmt::Display for JoinDependency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let comps: Vec<String> = self.components.iter().map(|c| format!("[{}]", csv(c))).collect();
        write!(f, "⋈({})", comps.join(", "))
    }
}

/// `re.findall(r"\[(.*?)\]", text)`: `.` does not cross a newline.
fn findall_bracketed(text: &str) -> Vec<String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < chars.len() {
        if chars[pos] == '[' {
            let mut end = pos + 1;
            while end < chars.len() && chars[end] != ']' && chars[end] != '\n' {
                end += 1;
            }
            if end < chars.len() && chars[end] == ']' {
                out.push(chars[pos + 1..end].iter().collect());
                pos = end + 1;
                continue;
            }
        }
        pos += 1;
    }
    out
}

fn split_join_components(cleaned: &str) -> Vec<String> {
    if cleaned.contains(';') {
        return cleaned.split(';').map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect();
    }
    if cleaned.contains('[') {
        return findall_bracketed(cleaned);
    }
    if cleaned.contains(',') {
        return cleaned.split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect();
    }
    vec![cleaned.to_string()]
}

fn python_isupper(s: &str) -> bool {
    s.chars().any(|c| c.is_uppercase()) && !s.chars().any(|c| c.is_lowercase())
}

fn parse_join_component(raw: &str) -> AttrSet {
    let cleaned = raw.trim_matches(|c| matches!(c, '[' | ']' | '(' | ')' | ' '));
    if cleaned.contains(',') {
        return split_names(cleaned);
    }
    if cleaned.contains(' ') {
        return cleaned.split_whitespace().map(str::to_string).collect();
    }
    if cleaned.chars().count() > 1 && python_isupper(cleaned) && cleaned.chars().all(char::is_alphabetic) {
        return cleaned.chars().map(|c| c.to_string()).collect();
    }
    std::iter::once(cleaned.to_string()).collect()
}

/// One substitution step of the relational chase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseStep {
    /// 1-based step number.
    pub step_number: usize,
    /// The dependency applied.
    pub fd_applied: FunctionalDependency,
    /// The two tableau rows that agreed on the determinant.
    pub rows_matched: (usize, usize),
    /// The attribute whose symbols were equated.
    pub attribute_equated: String,
    /// The symbol replaced.
    pub old_symbol: String,
    /// The symbol kept.
    pub new_symbol: String,
}

/// Result of the chase test of join dependency entailment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseResult {
    /// `Some(true)` implied, `Some(false)` not implied, `None` budget exhausted.
    pub is_implied: Option<bool>,
    /// The sorted heading.
    pub heading: Vec<String>,
    /// The sorted components.
    pub components: Vec<Vec<String>>,
    /// The substitution steps in order.
    pub steps: Vec<ChaseStep>,
    /// The tableau before the chase.
    pub initial_tableau: Vec<TableauRow>,
    /// The tableau after the chase.
    pub final_tableau: Vec<TableauRow>,
    /// Index of the all-distinguished row, when one was reached.
    pub distinguished_row_index: Option<usize>,
    /// The distinguished tuple missing from the chased instance, when not implied.
    pub spurious_tuple_witness: Option<TableauRow>,
    /// `Accept`, `Reject` or `BudgetUnknown`.
    pub status: String,
}

impl fmt::Display for ChaseResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let res = match self.is_implied {
            Some(true) => "IMPLIED",
            Some(false) => "NOT_IMPLIED",
            None => "BUDGET_UNKNOWN",
        };
        let dist = self.distinguished_row_index.map(|d| d.to_string()).unwrap_or_else(|| "None".to_string());
        write!(f, "ChaseResult({res}, status={}, steps={}, dist_row={dist})", self.status, self.steps.len())
    }
}

pub(crate) fn find_distinguished_tableau_row(tableau: &[TableauRow], heading: &[String]) -> Option<usize> {
    tableau.iter().position(|r| heading.iter().all(|a| r[a] == format!("a_{a}")))
}

pub(crate) fn choose_canonical_symbol(v1: &str, v2: &str) -> (String, String) {
    if v1.starts_with("a_") {
        return (v1.to_string(), v2.to_string());
    }
    if v2.starts_with("a_") {
        return (v2.to_string(), v1.to_string());
    }
    if v1 <= v2 {
        (v1.to_string(), v2.to_string())
    } else {
        (v2.to_string(), v1.to_string())
    }
}

pub(crate) fn substitute_tableau_symbol(tableau: &mut [TableauRow], heading: &[String], old: &str, new: &str) {
    for row in tableau.iter_mut() {
        for col in heading {
            if let Some(cell) = row.get_mut(col) {
                if cell == old {
                    *cell = new.to_string();
                }
            }
        }
    }
}

/// Initial tableau setup shared by the FD chase and the MVD chase.
pub(crate) struct TableauSeed {
    pub(crate) heading: Vec<String>,
    pub(crate) components: Vec<Vec<String>>,
    pub(crate) heading_set: AttrSet,
    pub(crate) dependencies: Vec<FunctionalDependency>,
    pub(crate) tableau: Vec<TableauRow>,
}

pub(crate) fn seed_tableau(
    heading: &AttrSet,
    components: &[AttrSet],
    dependencies: &[FunctionalDependency],
    candidate_keys: Option<&[AttrSet]>,
) -> DomainResult<TableauSeed> {
    let sorted_attrs: Vec<String> = heading.iter().cloned().collect();
    let comps: Vec<Vec<String>> = components.iter().map(|c| c.iter().cloned().collect()).collect();
    let mut all_fds = dependencies.to_vec();
    if let Some(keys) = candidate_keys {
        for k in keys {
            let dep: AttrSet = heading.difference(k).cloned().collect();
            if !dep.is_empty() {
                all_fds.push(FunctionalDependency::new(k.clone(), dep)?);
            }
        }
    }
    let mut tableau = Vec::with_capacity(comps.len());
    for (i, comp) in components.iter().enumerate() {
        let row: TableauRow = sorted_attrs
            .iter()
            .map(|a| {
                let sym = if comp.contains(a) { format!("a_{a}") } else { format!("b_{i}_{a}") };
                (a.clone(), sym)
            })
            .collect();
        tableau.push(row);
    }
    Ok(TableauSeed { heading: sorted_attrs, components: comps, heading_set: heading.clone(), dependencies: all_fds, tableau })
}

/// Options for [`chase_join_dependency`].
#[derive(Debug, Clone)]
pub struct ChaseOptions {
    /// Candidate keys, each added as the dependency K -> (heading minus K).
    pub candidate_keys: Option<Vec<AttrSet>>,
    /// Iteration budget.
    pub max_iterations: i64,
    /// Stop as soon as a distinguished row appears.
    pub early_exit: bool,
}

impl Default for ChaseOptions {
    fn default() -> Self {
        Self { candidate_keys: None, max_iterations: 1000, early_exit: true }
    }
}

impl ChaseOptions {
    /// Default options with the given candidate keys.
    pub fn with_keys(keys: Vec<AttrSet>) -> Self {
        Self { candidate_keys: Some(keys), ..Self::default() }
    }

    /// Default options with early exit switched off (chase to the fixpoint).
    pub fn full() -> Self {
        Self { early_exit: false, ..Self::default() }
    }
}

struct ChaseState {
    seed: TableauSeed,
    initial: Vec<TableauRow>,
    steps: Vec<ChaseStep>,
    early_exit: bool,
}

fn apply_fd_chase_pair(state: &mut ChaseState, r1: usize, r2: usize, fd: &FunctionalDependency) -> bool {
    let seed = &mut state.seed;
    let agree = fd
        .determinant
        .iter()
        .filter(|a| seed.heading_set.contains(*a))
        .all(|a| seed.tableau[r1][a] == seed.tableau[r2][a]);
    if !agree {
        return false;
    }
    let mut applied = false;
    let targets: Vec<String> = fd.dependent.intersection(&seed.heading_set).cloned().collect();
    for dep_attr in targets {
        let v1 = seed.tableau[r1][&dep_attr].clone();
        let v2 = seed.tableau[r2][&dep_attr].clone();
        if v1 == v2 {
            continue;
        }
        let (new_sym, old_sym) = choose_canonical_symbol(&v1, &v2);
        substitute_tableau_symbol(&mut seed.tableau, &seed.heading, &old_sym, &new_sym);
        let step_number = state.steps.len() + 1;
        state.steps.push(ChaseStep {
            step_number,
            fd_applied: fd.clone(),
            rows_matched: (r1, r2),
            attribute_equated: dep_attr,
            old_symbol: old_sym,
            new_symbol: new_sym,
        });
        applied = true;
    }
    applied
}

fn run_chase_fd_iteration(state: &mut ChaseState) -> (bool, Option<usize>) {
    let mut changed = false;
    let deps = state.seed.dependencies.clone();
    let n = state.seed.components.len();
    for fd in &deps {
        for r1 in 0..n {
            for r2 in r1 + 1..n {
                if !apply_fd_chase_pair(state, r1, r2, fd) {
                    continue;
                }
                changed = true;
                let dist = find_distinguished_tableau_row(&state.seed.tableau, &state.seed.heading);
                if state.early_exit && dist.is_some() {
                    return (true, dist);
                }
            }
        }
    }
    (changed, find_distinguished_tableau_row(&state.seed.tableau, &state.seed.heading))
}

fn chase_result(state: &ChaseState, implied: Option<bool>, status: &str, dist: Option<usize>, witness: Option<TableauRow>) -> ChaseResult {
    ChaseResult {
        is_implied: implied,
        heading: state.seed.heading.clone(),
        components: state.seed.components.clone(),
        steps: state.steps.clone(),
        initial_tableau: state.initial.clone(),
        final_tableau: state.seed.tableau.clone(),
        distinguished_row_index: dist,
        spurious_tuple_witness: witness,
        status: status.to_string(),
    }
}

/// Decide FD and key entailment of a join dependency by the exact relational chase.
///
/// Budget exhaustion stays `BudgetUnknown`, never a false non-implication.
pub fn chase_join_dependency(
    heading: &AttrSet,
    dependencies: &[FunctionalDependency],
    components: &[AttrSet],
    options: &ChaseOptions,
) -> DomainResult<ChaseResult> {
    let union = union_all(components);
    if &union != heading {
        return Err(DomainError::value(format!(
            "Component union {} does not match heading {}",
            pyfmt::set_repr(&union),
            pyfmt::set_repr(heading)
        )));
    }
    let keys = options.candidate_keys.as_deref().filter(|k| !k.is_empty());
    let seed = seed_tableau(heading, components, dependencies, keys)?;
    let initial = seed.tableau.clone();
    let mut state = ChaseState { seed, initial, steps: Vec::new(), early_exit: options.early_exit };
    if let Some(d) = find_distinguished_tableau_row(&state.seed.tableau, &state.seed.heading) {
        return Ok(chase_result(&state, Some(true), "Accept", Some(d), None));
    }
    let mut iteration: i64 = 0;
    let mut changed = true;
    while changed && iteration < options.max_iterations {
        iteration += 1;
        let (c, dist) = run_chase_fd_iteration(&mut state);
        changed = c;
        if options.early_exit && dist.is_some() {
            break;
        }
    }
    if let Some(d) = find_distinguished_tableau_row(&state.seed.tableau, &state.seed.heading) {
        return Ok(chase_result(&state, Some(true), "Accept", Some(d), None));
    }
    if changed || options.max_iterations <= 0 {
        return Ok(chase_result(&state, None, "BudgetUnknown", None, None));
    }
    let witness: TableauRow = state.seed.heading.iter().map(|a| (a.clone(), format!("a_{a}"))).collect();
    Ok(chase_result(&state, Some(false), "Reject", None, Some(witness)))
}

/// Is the join dependency implied by the candidate keys alone? (`None`: budget exhausted.)
pub fn is_5nf_implied_by_keys(
    heading: &AttrSet,
    candidate_keys: &[AttrSet],
    components: &[AttrSet],
) -> DomainResult<Option<bool>> {
    let res = chase_join_dependency(heading, &[], components, &ChaseOptions::with_keys(candidate_keys.to_vec()))?;
    Ok(res.is_implied)
}

fn keys_repr(keys: &[AttrSet]) -> String {
    let parts: Vec<String> = keys.iter().map(pyfmt::frozenset_repr).collect();
    format!("[{}]", parts.join(", "))
}

/// Result of checking the supplied join dependencies for 5NF key implication.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FiveNfDecision {
    /// 4NF passed and every supplied non-trivial JD follows from the candidate keys.
    DeclaredJdsImplied,
    /// The 4NF prerequisite failed.
    Requires4nf(String),
    /// A supplied JD does not follow from the candidate keys.
    JoinDependencyViolation { dependency: JoinDependency, chase: ChaseResult },
    /// The chase exhausted its budget before deciding the supplied JD.
    BudgetUnknown { dependency: JoinDependency, chase: ChaseResult },
}

/// Check key implication for a supplied JD cover with a per-JD chase budget.
///
/// A positive result covers the supplied JDs. Schema membership additionally
/// requires that these declarations cover the schema's dependency theory.
pub fn check_5nf_with_budget(
    schema: &RelationalSchema,
    join_dependencies: &[JoinDependency],
    mvds: &[MultivaluedDependency],
    max_iterations: i64,
) -> DomainResult<FiveNfDecision> {
    let (ok, err) = check_4nf(schema, mvds);
    if !ok {
        return Ok(FiveNfDecision::Requires4nf(err.unwrap_or_else(|| "None".to_string())));
    }
    let options = ChaseOptions {
        max_iterations,
        ..ChaseOptions::with_keys(schema.candidate_keys())
    };
    for jd in join_dependencies {
        if jd.is_trivial(None) {
            continue;
        }
        let chase = chase_join_dependency(&schema.attributes, &[], &jd.components, &options)?;
        match chase.is_implied {
            Some(true) => {}
            Some(false) => {
                return Ok(FiveNfDecision::JoinDependencyViolation { dependency: jd.clone(), chase });
            }
            None => {
                return Ok(FiveNfDecision::BudgetUnknown { dependency: jd.clone(), chase });
            }
        }
    }
    Ok(FiveNfDecision::DeclaredJdsImplied)
}

/// Compatibility verdict for 4NF and key implication of the supplied JDs.
pub fn check_5nf(
    schema: &RelationalSchema,
    join_dependencies: &[JoinDependency],
    mvds: &[MultivaluedDependency],
) -> DomainResult<Verdict> {
    let decision = check_5nf_with_budget(
        schema, join_dependencies, mvds, ChaseOptions::default().max_iterations,
    )?;
    match decision {
        FiveNfDecision::DeclaredJdsImplied => Ok((true, None)),
        FiveNfDecision::Requires4nf(reason) => Ok(fail(format!("5NF requires 4NF: {reason}"))),
        FiveNfDecision::JoinDependencyViolation { dependency, .. } => {
            let comps: Vec<String> = dependency.components.iter().map(|c| format!("[{}]", csv(c))).collect();
            Ok(fail(format!(
                "5NF Join Dependency Violation: JD ⋈({}) is not logically implied by candidate keys {}",
                comps.join(", "),
                keys_repr(&schema.candidate_keys())
            )))
        }
        FiveNfDecision::BudgetUnknown { dependency, .. } => {
            Ok(fail(format!("5NF BudgetUnknown: key-implication chase exhausted its budget for {dependency}")))
        }
    }
}


/// Coverage of the dependency declarations supplied to the SKNF check.
#[derive(Debug, Clone, Copy)]
pub enum SknfTheory<'a> {
    /// The schema's functional dependencies are the complete declared theory.
    FunctionalDependenciesOnly,
    /// Asserted join dependencies whose consequence closure and irreducibility are unchecked.
    PartialJoinDependencies(&'a [JoinDependency]),
}

/// SKNF result on the supported dependency theories.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SknfDecision {
    /// The complete FD-only theory satisfies the BCNF prerequisite and SKNF.
    Holds,
    /// The schema fails the BCNF prerequisite, with its diagnostic.
    RequiresBcnf(String),
    /// The mixed dependency theory needs consequence closure and irreducibility checks.
    IncompleteTheory,
}

/// Check SKNF for a complete FD-only theory, or screen a partial mixed theory.
///
/// In a BCNF FD-only theory, each non-trivial FD follows from a key. In the
/// FD chase, a row containing no superkey cannot match a non-trivial FD with
/// another row, so it cannot participate in any substitution. Such a row is
/// redundant in an implied JD and cannot be a component of an irreducible JD.
/// Mixed theories remain incomplete until their closure and irreducibility
/// evidence can be checked. See `normal_forms/nf.classical.sknf.yaml`.
pub fn check_sknf_with_theory(
    schema: &RelationalSchema,
    theory: SknfTheory<'_>,
) -> DomainResult<SknfDecision> {
    let heading = &schema.attributes;
    if heading.is_empty() {
        return Err(DomainError::value("SKNF requires a nonempty heading"));
    }
    for fd in &schema.dependencies {
        if fd.determinant.is_empty()
            || fd.dependent.is_empty()
            || !fd.determinant.is_subset(heading)
            || !fd.dependent.is_subset(heading)
        {
            return Err(DomainError::value(format!("Invalid SKNF functional dependency: {fd}")));
        }
    }
    if let SknfTheory::PartialJoinDependencies(declared) = theory {
        for jd in declared {
            if &jd.heading != heading
                || jd.components.len() < 2
                || union_all(&jd.components) != *heading
            {
                return Err(DomainError::value(format!("Invalid SKNF join dependency: {jd}")));
            }
        }
    }

    let (bcnf, reason) = check_bcnf(schema);
    if !bcnf {
        return Ok(SknfDecision::RequiresBcnf(reason.unwrap_or_default()));
    }
    match theory {
        SknfTheory::FunctionalDependenciesOnly => Ok(SknfDecision::Holds),
        SknfTheory::PartialJoinDependencies(_) => Ok(SknfDecision::IncompleteTheory),
    }
}

/// Screen a legacy JD list with unchecked completeness and irreducibility.
pub fn check_sknf(schema: &RelationalSchema, join_dependencies: &[JoinDependency]) -> Verdict {
    match check_sknf_with_theory(schema, SknfTheory::PartialJoinDependencies(join_dependencies)) {
        Ok(SknfDecision::Holds) => (true, None),
        Ok(SknfDecision::RequiresBcnf(reason)) => fail(format!("SKNF requires BCNF: {reason}")),
        Ok(SknfDecision::IncompleteTheory) => fail(
            "SKNF_SCREEN_NOT_DECISION: join dependencies require consequence closure and irreducibility checks"
                .to_string(),
        ),
        Err(err) => fail(err.message),
    }
}

/// ETNF: BCNF, and every non-trivial join dependency has a superkey component.
pub fn check_etnf(schema: &RelationalSchema, join_dependencies: &[JoinDependency]) -> Verdict {
    let (ok, err) = check_bcnf(schema);
    if !ok {
        return fail(format!("ETNF requires BCNF: {}", err.unwrap_or_default()));
    }
    for jd in join_dependencies {
        if !jd.is_trivial(Some(&schema.attributes)) && !jd.components.iter().any(|c| schema.is_superkey(c)) {
            return fail(format!("ETNF Violation: join dependency {jd} has no superkey component"));
        }
    }
    (true, None)
}

fn superkey_components_cover(schema: &RelationalSchema, jd: &JoinDependency) -> bool {
    let mut covered = AttrSet::new();
    for c in &jd.components {
        if schema.is_superkey(c) {
            covered.extend(c.iter().cloned());
        }
    }
    covered == schema.attributes
}

/// RFNF for one explicit join-dependency theory; `None` is a screen, not a decision.
pub fn check_rfnf(schema: &RelationalSchema, join_dependencies: Option<&[JoinDependency]>) -> Verdict {
    let (ok, err) = check_bcnf(schema);
    if !ok {
        return fail(format!("RFNF requires BCNF: {}", err.unwrap_or_default()));
    }
    let jds = match join_dependencies {
        None => {
            return fail(
                "RFNF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not an RFNF decision".to_string(),
            )
        }
        Some(j) => j,
    };
    for jd in jds {
        if !superkey_components_cover(schema, jd) {
            return fail(format!(
                "RFNF Join Dependency Violation: {jd} superkey components do not cover the heading"
            ));
        }
    }
    (true, None)
}

/// Coverage of the dependency declarations supplied to the 6NF check.
#[derive(Debug, Clone, Copy)]
pub enum SixNfTheory<'a> {
    /// The schema's functional dependencies are the complete declared theory.
    FunctionalDependenciesOnly,
    /// Asserted join dependencies with no completeness claim.
    PartialJoinDependencies(&'a [JoinDependency]),
}

/// 6NF verdict for the declared dependency theory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SixNfDecision {
    /// The complete FD-only theory implies no non-trivial join dependency.
    Holds,
    /// A non-trivial join dependency that was declared or derived.
    Violated(JoinDependency),
    /// The available declarations do not exhaust the theory.
    IncompleteTheory,
    /// The FD chase did not reach a decision within its budget.
    BudgetUnknown,
}

/// Check 6NF on a nonempty heading with well-formed dependencies.
/// A positive result requires an explicitly complete FD-only theory.
pub fn check_6nf_with_theory(
    schema: &RelationalSchema,
    theory: SixNfTheory<'_>,
    max_iterations: i64,
) -> DomainResult<SixNfDecision> {
    let heading = &schema.attributes;
    if heading.is_empty() {
        return Err(DomainError::value("6NF requires a nonempty heading"));
    }
    for fd in &schema.dependencies {
        if fd.determinant.is_empty()
            || fd.dependent.is_empty()
            || !fd.determinant.is_subset(heading)
            || !fd.dependent.is_subset(heading)
        {
            return Err(DomainError::value(format!("Invalid 6NF functional dependency: {fd}")));
        }
    }

    let no_fd_violation = match theory {
        SixNfTheory::FunctionalDependenciesOnly => SixNfDecision::Holds,
        SixNfTheory::PartialJoinDependencies(declared) => {
            for jd in declared {
                if &jd.heading != heading
                    || jd.components.len() < 2
                    || union_all(&jd.components) != *heading
                {
                    return Err(DomainError::value(format!("Invalid 6NF join dependency: {jd}")));
                }
            }
            if let Some(jd) = declared.iter().find(|jd| !jd.is_trivial(Some(heading))) {
                return Ok(SixNfDecision::Violated(jd.clone()));
            }
            SixNfDecision::IncompleteTheory
        }
    };

    if heading.len() == 1 {
        return Ok(no_fd_violation);
    }
    // Every proper component is contained in a maximal proper component.
    // Joining all maximal proper projections yields a subset of the join for
    // any non-trivial JD. Therefore any implied non-trivial JD entails this one.
    let components: Vec<AttrSet> = heading
        .iter()
        .map(|attr| heading.iter().filter(|other| *other != attr).cloned().collect())
        .collect();
    let options = ChaseOptions { max_iterations, ..ChaseOptions::default() };
    let chase = chase_join_dependency(heading, &schema.dependency_list(), &components, &options)?;

    match chase.is_implied {
        Some(true) => {
            // The first chase step matches two original rows on its determinant.
            // Its dependent attribute and determinant lie in a proper projection,
            // so Heath gives a smaller, binary witness.
            let witness = match chase.steps.first() {
                Some(step) => {
                    let mut projected = step.fd_applied.determinant.clone();
                    projected.insert(step.attribute_equated.clone());
                    let mut remaining = heading.clone();
                    remaining.remove(&step.attribute_equated);
                    vec![projected, remaining]
                }
                None => components,
            };
            Ok(SixNfDecision::Violated(JoinDependency::new(heading.clone(), witness)?))
        }
        Some(false) => Ok(no_fd_violation),
        None => Ok(SixNfDecision::BudgetUnknown),
    }
}

/// Screen a legacy JD list, with no completeness claim.
pub fn check_6nf(schema: &RelationalSchema, join_dependencies: Option<&[JoinDependency]>) -> Verdict {
    if schema.attributes.is_empty() {
        return fail("No candidate keys found".to_string());
    }
    let screen = "6NF_SCREEN_NOT_DECISION: absence of a join-dependency theory is not a 6NF decision";
    let declared = match join_dependencies {
        None | Some([]) => return fail(screen.to_string()),
        Some(d) => d,
    };
    match check_6nf_with_theory(
        schema,
        SixNfTheory::PartialJoinDependencies(declared),
        ChaseOptions::default().max_iterations,
    ) {
        Ok(SixNfDecision::Holds) => (true, None),
        Ok(SixNfDecision::Violated(jd)) => fail(format!("6NF Violation: non-trivial join dependency {jd}")),
        Ok(SixNfDecision::IncompleteTheory) => {
            fail("6NF_SCREEN_NOT_DECISION: supplied join dependencies do not establish a complete theory".to_string())
        }
        Ok(SixNfDecision::BudgetUnknown) => fail("6NF BudgetUnknown: FD chase budget exhausted".to_string()),
        Err(err) => fail(err.message),
    }
}

/// Screen declared constraints; never a DKNF decision (the pass path still answers false).
pub fn check_dknf(schema: &RelationalSchema, general_constraints: Option<&[String]>) -> Verdict {
    if let Some(constraints) = general_constraints {
        for c in constraints {
            let lower = c.to_lowercase();
            if ["cross_table", "inter_row", "aggregate", "cyclic", "non_key"].iter().any(|t| lower.contains(t)) {
                return fail(format!(
                    "DKNF Violation: General constraint '{c}' exceeds domain and key boundaries"
                ));
            }
        }
    }
    let (ok, err) = check_bcnf(schema);
    if !ok {
        return fail(format!(
            "DKNF requires all functional dependencies to be key consequences: {}",
            err.unwrap_or_default()
        ));
    }
    fail("DKNF_SCREEN_NOT_DECISION: absence of the five screened keywords and a BCNF pass are not a DKNF decision".to_string())
}

fn first_attr(set: &AttrSet) -> &String {
    set.iter().next().expect("dependent sides are nonempty")
}

/// A minimal (canonical) cover: singleton right sides, no extraneous left attributes, no redundant dependency.
pub fn compute_minimal_cover(dependencies: &[FunctionalDependency]) -> Vec<FunctionalDependency> {
    let singletons = singleton_dependencies(dependencies);
    let simplified: Vec<FunctionalDependency> =
        singletons.iter().map(|fd| remove_extraneous_determinants(fd, &singletons)).collect();
    let mut curr = deduplicate_dependencies(simplified);
    let mut idx = 0;
    while idx < curr.len() {
        let fd = curr[idx].clone();
        let others: Vec<FunctionalDependency> =
            curr.iter().enumerate().filter(|(i, _)| *i != idx).map(|(_, f)| f.clone()).collect();
        let target = first_attr(&fd.dependent);
        if compute_attribute_closure(&fd.determinant, &others).contains(target) {
            curr.remove(idx);
        } else {
            idx += 1;
        }
    }
    curr.sort();
    curr
}

fn singleton_dependencies(dependencies: &[FunctionalDependency]) -> Vec<FunctionalDependency> {
    let mut sorted = dependencies.to_vec();
    sorted.sort();
    let mut out = Vec::new();
    for fd in &sorted {
        for attr in &fd.dependent {
            if !fd.determinant.contains(attr) {
                out.push(FunctionalDependency {
                    determinant: fd.determinant.clone(),
                    dependent: std::iter::once(attr.clone()).collect(),
                });
            }
        }
    }
    out
}

fn remove_extraneous_determinants(fd: &FunctionalDependency, deps: &[FunctionalDependency]) -> FunctionalDependency {
    let mut determinant = fd.determinant.clone();
    let target = first_attr(&fd.dependent).clone();
    let order: Vec<String> = determinant.iter().cloned().collect();
    for attr in order {
        if determinant.len() > 1 {
            let mut reduced = determinant.clone();
            reduced.remove(&attr);
            if compute_attribute_closure(&reduced, deps).contains(&target) {
                determinant.remove(&attr);
            }
        }
    }
    FunctionalDependency { determinant, dependent: fd.dependent.clone() }
}

fn deduplicate_dependencies(deps: Vec<FunctionalDependency>) -> Vec<FunctionalDependency> {
    let set: BTreeSet<FunctionalDependency> = deps.into_iter().collect();
    set.into_iter().collect()
}

/// A join dependency given either as a [`JoinDependency`] or as bare components.
#[derive(Debug, Clone)]
pub enum JoinDependencyInput {
    /// A validated join dependency.
    Declared(JoinDependency),
    /// Bare components.
    Components(Vec<AttrSet>),
}

impl JoinDependencyInput {
    fn components(&self) -> &[AttrSet] {
        match self {
            JoinDependencyInput::Declared(jd) => &jd.components,
            JoinDependencyInput::Components(c) => c,
        }
    }
}

/// Synthesize the projections that remove cyclic join anomalies (PJNF / 5NF).
pub fn synthesize_5nf_projections(
    heading: &AttrSet,
    candidate_keys: &[AttrSet],
    join_dependencies: Option<&[JoinDependencyInput]>,
    dependencies: Option<&[FunctionalDependency]>,
) -> DomainResult<Vec<AttrSet>> {
    let fds: Vec<FunctionalDependency> = dependencies.map(|d| d.to_vec()).unwrap_or_default();
    let keys = candidate_keys.to_vec();
    let no_jds = join_dependencies.map(|j| j.is_empty()).unwrap_or(true);
    if keys.is_empty() || heading.len() <= 2 {
        return Ok(vec![heading.clone()]);
    }
    if keys.contains(heading) && no_jds {
        return Ok(vec![heading.clone()]);
    }
    let mut projections = anomalous_5nf_projections(heading, &keys, join_dependencies)?;
    if projections.is_empty() {
        return Ok(vec![heading.clone()]);
    }
    cover_missing_attributes(&mut projections, heading, &keys, &fds);
    let mut minimal = maximal_unique_projections(&projections);
    for p in minimal.clone() {
        if minimal.len() <= 2 {
            break;
        }
        let test_subset: Vec<AttrSet> = minimal.iter().filter(|x| **x != p).cloned().collect();
        if &union_all(&test_subset) != heading {
            continue;
        }
        let res = chase_join_dependency(heading, &fds, &test_subset, &ChaseOptions::with_keys(keys.clone()))?;
        if res.is_implied == Some(true) {
            if let Some(pos) = minimal.iter().position(|x| *x == p) {
                minimal.remove(pos);
            }
        }
    }
    minimal.sort();
    Ok(minimal)
}

fn anomalous_5nf_projections(
    heading: &AttrSet,
    keys: &[AttrSet],
    join_dependencies: Option<&[JoinDependencyInput]>,
) -> DomainResult<Vec<AttrSet>> {
    let mut projections: Vec<AttrSet> = Vec::new();
    let cyclic = &union_all(keys) == heading && keys.len() >= 3 && keys.iter().all(|k| k.len() < heading.len());
    if cyclic && is_5nf_implied_by_keys(heading, keys, keys)? != Some(true) {
        projections.extend(keys.iter().cloned());
    }
    for entry in join_dependencies.unwrap_or(&[]) {
        let comps = entry.components();
        if comps.iter().any(|c| c == heading) {
            continue;
        }
        if is_5nf_implied_by_keys(heading, keys, comps)? != Some(true) {
            for c in comps {
                if !projections.contains(c) {
                    projections.push(c.clone());
                }
            }
        }
    }
    Ok(projections)
}

fn cover_missing_attributes(
    projections: &mut Vec<AttrSet>,
    heading: &AttrSet,
    keys: &[AttrSet],
    deps: &[FunctionalDependency],
) {
    let mut uncovered: AttrSet = heading.difference(&union_all(projections.iter())).cloned().collect();
    for key in keys {
        let covered: AttrSet = compute_attribute_closure(key, deps).intersection(&uncovered).cloned().collect();
        if !covered.is_empty() {
            projections.push(key.union(&covered).cloned().collect());
            uncovered = uncovered.difference(&covered).cloned().collect();
        }
    }
}

fn maximal_unique_projections(projections: &[AttrSet]) -> Vec<AttrSet> {
    let mut out: Vec<AttrSet> = Vec::new();
    for p in projections {
        let dominated = projections.iter().any(|o| p.is_subset(o) && p != o);
        if !dominated && !out.contains(p) {
            out.push(p.clone());
        }
    }
    out
}

/// A relation row whose missing attributes read as `None`.
pub type ProjectedRow<V> = BTreeMap<String, Option<V>>;

fn deduplicate_rows<V: Clone + PartialEq>(rows: &[ProjectedRow<V>], attributes: &[String]) -> Vec<ProjectedRow<V>> {
    let mut seen: Vec<Vec<Option<V>>> = Vec::new();
    let mut unique = Vec::new();
    for row in rows {
        let values: Vec<Option<V>> = attributes.iter().map(|a| row.get(a).cloned().flatten()).collect();
        if !seen.contains(&values) {
            seen.push(values.clone());
            unique.push(attributes.iter().cloned().zip(values).collect());
        }
    }
    unique
}

fn natural_join<V: Clone + PartialEq>(left: &[ProjectedRow<V>], right: &[ProjectedRow<V>]) -> Vec<ProjectedRow<V>> {
    let mut out = Vec::new();
    for l in left {
        for r in right {
            if l.keys().filter(|k| r.contains_key(*k)).all(|k| l[k] == r[k]) {
                let mut merged = l.clone();
                for (k, v) in r {
                    merged.insert(k.clone(), v.clone());
                }
                out.push(merged);
            }
        }
    }
    out
}

/// Does a concrete relation satisfy the join dependency losslessly?
///
/// Returns `(is_lossless, spurious_count, spurious_rows)`.
pub fn evaluate_join_dependency_on_relation<V: Clone + PartialEq>(
    relation: &[BTreeMap<String, V>],
    join_dependency: &JoinDependency,
) -> (bool, usize, Vec<ProjectedRow<V>>) {
    if relation.is_empty() {
        return (true, 0, Vec::new());
    }
    let heading: Vec<String> = join_dependency.heading.iter().cloned().collect();
    let rows: Vec<ProjectedRow<V>> =
        relation.iter().map(|r| r.iter().map(|(k, v)| (k.clone(), Some(v.clone()))).collect()).collect();
    let projections: Vec<Vec<ProjectedRow<V>>> = join_dependency
        .components
        .iter()
        .map(|c| deduplicate_rows(&rows, &c.iter().cloned().collect::<Vec<_>>()))
        .collect();
    let mut joined = projections[0].clone();
    for p in &projections[1..] {
        joined = natural_join(&joined, p);
    }
    let unique_join = deduplicate_rows(&joined, &heading);
    let key = |r: &ProjectedRow<V>| -> Vec<Option<V>> { heading.iter().map(|a| r.get(a).cloned().flatten()).collect() };
    let mut originals: Vec<Vec<Option<V>>> = Vec::new();
    for r in &rows {
        let k = key(r);
        if !originals.contains(&k) {
            originals.push(k);
        }
    }
    let spurious: Vec<ProjectedRow<V>> = unique_join.iter().filter(|r| !originals.contains(&key(r))).cloned().collect();
    let lossless = spurious.is_empty() && unique_join.len() == originals.len();
    (lossless, spurious.len(), spurious)
}

/// Do all orders of applying the dependencies give the same verdict and the same final cell partition?
///
/// `permutations` defaults to every ordering of the dependencies.
pub fn chase_join_dependency_confluence(
    heading: &AttrSet,
    dependencies: &[FunctionalDependency],
    components: &[AttrSet],
    candidate_keys: Option<&[AttrSet]>,
    permutations: Option<&[Vec<usize>]>,
) -> DomainResult<(bool, usize, Vec<CellPartition>)> {
    let perms: Vec<Vec<usize>> = match permutations {
        Some(p) if !p.is_empty() => p.to_vec(),
        _ => all_permutations(dependencies.len()),
    };
    let heading_list: Vec<String> = heading.iter().cloned().collect();
    let mut verdicts = Vec::new();
    let mut partitions = Vec::new();
    for p in &perms {
        let mut ordered = Vec::with_capacity(p.len());
        for &i in p {
            ordered.push(dependencies.get(i).cloned().ok_or_else(|| DomainError::index("list index out of range"))?);
        }
        let options = ChaseOptions {
            candidate_keys: candidate_keys.map(|k| k.to_vec()),
            max_iterations: 1000,
            early_exit: false,
        };
        let res = chase_join_dependency(heading, &ordered, components, &options)?;
        verdicts.push(res.is_implied);
        partitions.push(chase_tableau_cell_partition(&res.final_tableau, &heading_list)?);
    }
    let confluent = verdicts.iter().all(|v| *v == verdicts[0]) && partitions.iter().all(|p| *p == partitions[0]);
    Ok((confluent, perms.len(), partitions))
}

/// Every permutation of `0..n`, in `itertools.permutations` (lexicographic) order.
pub fn all_permutations(n: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut current: Vec<usize> = (0..n).collect();
    loop {
        out.push(current.clone());
        // next lexicographic permutation
        let mut i = n;
        loop {
            if i < 2 {
                return out;
            }
            i -= 1;
            if current[i - 1] < current[i] {
                break;
            }
        }
        let pivot = i - 1;
        let mut j = n - 1;
        while current[j] <= current[pivot] {
            j -= 1;
        }
        current.swap(pivot, j);
        current[i..].reverse();
    }
}

/// Lossless join of the sub-schemas, decided by the chase.
pub fn check_lossless_decomposition(schema: &RelationalSchema, sub_schemas: &[AttrSet]) -> DomainResult<Verdict> {
    if sub_schemas.len() < 2 {
        return Ok((true, None));
    }
    let res = chase_join_dependency(&schema.attributes, &schema.dependency_list(), sub_schemas, &ChaseOptions::default())?;
    if res.is_implied == Some(true) {
        return Ok((true, None));
    }
    Ok(fail("Chase algorithm found no row with complete attribute recovery".to_string()))
}

fn projected_dependencies(schema: &RelationalSchema, sub_schema: &AttrSet) -> Vec<FunctionalDependency> {
    let members: Vec<String> = sub_schema.iter().cloned().collect();
    let deps = schema.dependency_list();
    let mut out = Vec::new();
    for size in 1..members.len() {
        for comb in combinations(&members, size) {
            let det: AttrSet = comb.into_iter().collect();
            let dependent: AttrSet = compute_attribute_closure(&det, &deps)
                .intersection(sub_schema)
                .filter(|a| !det.contains(*a))
                .cloned()
                .collect();
            if !dependent.is_empty() {
                out.push(FunctionalDependency { determinant: det, dependent });
            }
        }
    }
    out
}

/// Is every original dependency implied by the dependencies projected onto the sub-schemas?
pub fn check_dependency_preservation(schema: &RelationalSchema, sub_schemas: &[AttrSet]) -> Verdict {
    let projected: Vec<FunctionalDependency> =
        sub_schemas.iter().flat_map(|s| projected_dependencies(schema, s)).collect();
    for fd in &schema.dependencies {
        if !fd.dependent.is_subset(&compute_attribute_closure(&fd.determinant, &projected)) {
            return fail(format!(
                "Dependency Preservation Violation: original dependency {fd} is not implied by projections"
            ));
        }
    }
    (true, None)
}
