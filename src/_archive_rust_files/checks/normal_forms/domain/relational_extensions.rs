//! Multivalued dependencies, exact relational invariants, and simplicial DHNF.
//!
//! Ports `normal_forms/domain/relational_extensions.py`: the FD-plus-MVD
//! chase, 4NF, the tableau cell partition, the Armstrong and Kuratowski
//! closure axioms, the candidate-key antichain check, ZFNF scaling invariance,
//! and the coboundary checks on an oriented 2D simplicial complex.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_rational::BigRational;
use num_traits::{Signed, Zero};

use super::error::{DomainError, DomainResult};
use super::pyfmt;
use super::relational::{
    combinations, compute_attribute_closure, choose_canonical_symbol, find_distinguished_tableau_row, seed_tableau,
    substitute_tableau_symbol, AttrSet, FunctionalDependency, RelationalSchema, TableauRow, Verdict,
    check_bcnf,
};
use super::scalar::Scalar;
use super::tower_forms::{verify_zfnf, ZfnfOptions, ZfnfResult};

fn csv(set: &AttrSet) -> String {
    set.iter().cloned().collect::<Vec<_>>().join(",")
}

/// A multivalued dependency X ->> Y.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct MultivaluedDependency {
    /// X.
    pub determinant: AttrSet,
    /// Y.
    pub dependent: AttrSet,
}

impl MultivaluedDependency {
    /// Build X ->> Y (no emptiness check, as in the source).
    pub fn new(determinant: AttrSet, dependent: AttrSet) -> Self {
        Self { determinant, dependent }
    }

    /// Parse comma-separated sides.
    pub fn from_str(determinant: &str, dependent: &str) -> Self {
        let split = |t: &str| -> AttrSet {
            t.split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::to_string).collect()
        };
        Self::new(split(determinant), split(dependent))
    }

    /// Trivial: Y within X, or X union Y is the heading.
    pub fn is_trivial(&self, heading: &AttrSet) -> bool {
        self.dependent.is_subset(&self.determinant)
            || &self.determinant.union(&self.dependent).cloned().collect::<AttrSet>() == heading
    }
}

impl fmt::Display for MultivaluedDependency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ->> {}", csv(&self.determinant), csv(&self.dependent))
    }
}

/// Result of the chase with both FDs and MVDs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseMvdResult {
    /// A distinguished row was reached.
    pub is_implied: bool,
    /// Sorted heading.
    pub heading: Vec<String>,
    /// Sorted components.
    pub components: Vec<Vec<String>>,
    /// Number of FD substitutions.
    pub fd_steps: usize,
    /// Number of rows added by MVDs.
    pub mvd_tuples_generated: usize,
    /// Rows in the final tableau.
    pub final_row_count: usize,
    /// Index of the distinguished row.
    pub distinguished_row_index: Option<usize>,
    /// The final tableau.
    pub final_tableau: Vec<TableauRow>,
}

struct MvdState {
    heading: Vec<String>,
    components: Vec<Vec<String>>,
    heading_set: AttrSet,
    dependencies: Vec<FunctionalDependency>,
    mvds: Vec<MultivaluedDependency>,
    tableau: Vec<TableauRow>,
    fd_steps: usize,
    mvd_tuples_generated: usize,
}

impl MvdState {
    fn dist(&self) -> Option<usize> {
        find_distinguished_tableau_row(&self.tableau, &self.heading)
    }

    fn result(&self, dist: Option<usize>) -> ChaseMvdResult {
        ChaseMvdResult {
            is_implied: dist.is_some(),
            heading: self.heading.clone(),
            components: self.components.clone(),
            fd_steps: self.fd_steps,
            mvd_tuples_generated: self.mvd_tuples_generated,
            final_row_count: self.tableau.len(),
            distinguished_row_index: dist,
            final_tableau: self.tableau.clone(),
        }
    }
}

/// Options for [`chase_mvd`].
#[derive(Debug, Clone)]
pub struct MvdChaseOptions {
    /// The components of the decomposition under test.
    pub components: Vec<AttrSet>,
    /// Candidate keys, each added as K -> (heading minus K).
    pub candidate_keys: Option<Vec<AttrSet>>,
    /// Iteration budget.
    pub max_iterations: i64,
}

impl MvdChaseOptions {
    /// Options for the given components with the default budget.
    pub fn new(components: Vec<AttrSet>) -> Self {
        Self { components, candidate_keys: None, max_iterations: 1000 }
    }
}

fn apply_fd_to_pair(state: &mut MvdState, r1: usize, r2: usize, fd: &FunctionalDependency) -> bool {
    let agree = fd
        .determinant
        .iter()
        .filter(|a| state.heading_set.contains(*a))
        .all(|a| state.tableau[r1][a] == state.tableau[r2][a]);
    if !agree {
        return false;
    }
    let targets: Vec<String> = fd.dependent.intersection(&state.heading_set).cloned().collect();
    for dep_attr in targets {
        let v1 = state.tableau[r1][&dep_attr].clone();
        let v2 = state.tableau[r2][&dep_attr].clone();
        if v1 != v2 {
            let (new_sym, old_sym) = choose_canonical_symbol(&v1, &v2);
            substitute_tableau_symbol(&mut state.tableau, &state.heading, &old_sym, &new_sym);
            return true;
        }
    }
    false
}

fn apply_fds_fixpoint_step(state: &mut MvdState) -> usize {
    let mut steps = 0;
    let deps = state.dependencies.clone();
    for fd in &deps {
        let n = state.tableau.len();
        for r1 in 0..n {
            for r2 in r1 + 1..n {
                if !apply_fd_to_pair(state, r1, r2, fd) {
                    continue;
                }
                steps += 1;
                if state.dist().is_some() {
                    return steps;
                }
            }
        }
    }
    steps
}

fn apply_mvd_to_pair(state: &mut MvdState, r1: usize, r2: usize, mvd: &MultivaluedDependency) -> bool {
    let det: AttrSet = mvd.determinant.intersection(&state.heading_set).cloned().collect();
    let dep: AttrSet = mvd.dependent.intersection(&state.heading_set).cloned().collect();
    let both: AttrSet = det.union(&dep).cloned().collect();
    if !det.iter().all(|a| state.tableau[r1][a] == state.tableau[r2][a]) {
        return false;
    }
    let mut new_row = TableauRow::new();
    for a in &state.heading_set {
        let source = if both.contains(a) { r1 } else { r2 };
        new_row.insert(a.clone(), state.tableau[source][a].clone());
    }
    if state.tableau.iter().any(|existing| state.heading.iter().all(|a| existing[a] == new_row[a])) {
        return false;
    }
    state.tableau.push(new_row);
    true
}

fn apply_mvds_round(state: &mut MvdState) -> usize {
    let mut generated = 0;
    let row_count = state.tableau.len();
    let mvds = state.mvds.clone();
    for mvd in &mvds {
        for r1 in 0..row_count {
            for r2 in 0..row_count {
                if r1 == r2 || !apply_mvd_to_pair(state, r1, r2, mvd) {
                    continue;
                }
                generated += 1;
                if state.dist().is_some() {
                    return generated;
                }
            }
        }
    }
    generated
}

// As in the Python, the iteration guard is fixed for this phase; the loop ends
// when the FD fixpoint step applies nothing, which it must on a finite tableau.
#[allow(clippy::while_immutable_condition)]
fn run_fd_phase(state: &mut MvdState, max_iterations: i64, iteration: i64) -> (bool, Option<ChaseMvdResult>) {
    let mut changed = false;
    while iteration < max_iterations {
        let steps = apply_fds_fixpoint_step(state);
        if steps == 0 {
            break;
        }
        state.fd_steps += steps;
        changed = true;
        if let Some(d) = state.dist() {
            return (true, Some(state.result(Some(d))));
        }
    }
    (changed, None)
}

fn run_mvd_phase(state: &mut MvdState) -> (bool, Option<ChaseMvdResult>) {
    let generated = apply_mvds_round(state);
    if generated == 0 {
        return (false, None);
    }
    state.mvd_tuples_generated += generated;
    let dist = state.dist();
    (true, dist.map(|d| state.result(Some(d))))
}

/// Do the FDs and MVDs entail a lossless decomposition? FDs equate symbols, MVDs add rows.
pub fn chase_mvd(
    heading: &AttrSet,
    dependencies: &[FunctionalDependency],
    mvds: &[MultivaluedDependency],
    options: &MvdChaseOptions,
) -> DomainResult<ChaseMvdResult> {
    let keys = options.candidate_keys.as_deref().filter(|k| !k.is_empty());
    let seed = seed_tableau(heading, &options.components, dependencies, keys)?;
    let mut state = MvdState {
        heading: seed.heading,
        components: seed.components,
        heading_set: seed.heading_set,
        dependencies: seed.dependencies,
        mvds: mvds.to_vec(),
        tableau: seed.tableau,
        fd_steps: 0,
        mvd_tuples_generated: 0,
    };
    if let Some(d) = state.dist() {
        return Ok(state.result(Some(d)));
    }
    let mut iteration: i64 = 0;
    let mut changed = true;
    while changed && iteration < options.max_iterations {
        iteration += 1;
        let (fd_changed, result) = run_fd_phase(&mut state, options.max_iterations, iteration);
        if let Some(r) = result {
            return Ok(r);
        }
        let (mvd_changed, result) = run_mvd_phase(&mut state);
        if let Some(r) = result {
            return Ok(r);
        }
        changed = fd_changed || mvd_changed;
    }
    let dist = state.dist();
    Ok(state.result(dist))
}

/// 4NF: BCNF, and every non-trivial MVD has a superkey determinant.
pub fn check_4nf(schema: &RelationalSchema, mvds: &[MultivaluedDependency]) -> Verdict {
    let (ok, err) = check_bcnf(schema);
    if !ok {
        return (false, Some(format!("4NF requires BCNF: {}", err.unwrap_or_default())));
    }
    for mvd in mvds {
        if mvd.is_trivial(&schema.attributes) {
            continue;
        }
        if !schema.is_superkey(&mvd.determinant) {
            return (
                false,
                Some(format!(
                    "4NF MVD Violation: {} ->> {} is non-trivial but determinant is not a superkey",
                    csv(&mvd.determinant),
                    csv(&mvd.dependent)
                )),
            );
        }
    }
    (true, None)
}

/// Equivalence classes of tableau cells `(row, column)` that carry the same symbol.
pub type CellPartition = BTreeSet<BTreeSet<(usize, String)>>;

/// The cell partition of a tableau over the given heading.
pub fn chase_tableau_cell_partition(tableau: &[TableauRow], heading: &[String]) -> DomainResult<CellPartition> {
    let mut by_symbol: BTreeMap<String, BTreeSet<(usize, String)>> = BTreeMap::new();
    for (r, row) in tableau.iter().enumerate() {
        for col in heading {
            let sym = row.get(col).ok_or_else(|| DomainError::key(pyfmt::repr_str(col)))?;
            by_symbol.entry(sym.clone()).or_default().insert((r, col.clone()));
        }
    }
    Ok(by_symbol.into_values().collect())
}

/// Which closure axioms the attribute closure satisfies over every subset of the heading.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ClosureAxioms {
    /// X within X+.
    pub reflexivity: bool,
    /// (X+)+ = X+.
    pub idempotence: bool,
    /// X within Y implies X+ within Y+.
    pub monotonicity: bool,
    /// Y within X+ implies (Y union Z) within (X union Z)+.
    pub augmentation: bool,
    /// Y within X+ and Z within Y+ imply Z within X+.
    pub transitivity: bool,
    /// All five hold.
    pub all_satisfied: bool,
}

/// Check the Armstrong and Kuratowski closure axioms exhaustively.
pub fn verify_armstrong_closure_axioms(heading: &AttrSet, dependencies: &[FunctionalDependency]) -> ClosureAxioms {
    let list: Vec<String> = heading.iter().cloned().collect();
    let mut subsets: Vec<AttrSet> = Vec::new();
    for r in 0..=list.len() {
        for c in combinations(&list, r) {
            subsets.push(c.into_iter().collect());
        }
    }
    let closures: BTreeMap<AttrSet, AttrSet> =
        subsets.iter().map(|s| (s.clone(), compute_attribute_closure(s, dependencies))).collect();
    let cl = |s: &AttrSet| -> AttrSet {
        closures.get(s).cloned().unwrap_or_else(|| compute_attribute_closure(s, dependencies))
    };
    let union = |a: &AttrSet, b: &AttrSet| -> AttrSet { a.union(b).cloned().collect() };
    let reflexivity = subsets.iter().all(|s| s.is_subset(&closures[s]));
    let idempotence = subsets.iter().all(|s| compute_attribute_closure(&closures[s], dependencies) == closures[s]);
    let monotonicity = subsets
        .iter()
        .all(|l| subsets.iter().all(|r| !l.is_subset(r) || closures[l].is_subset(&closures[r])));
    let augmentation = subsets.iter().all(|x| {
        subsets.iter().all(|y| {
            subsets.iter().all(|z| !y.is_subset(&closures[x]) || union(y, z).is_subset(&cl(&union(x, z))))
        })
    });
    let transitivity = subsets.iter().all(|x| {
        subsets.iter().all(|y| {
            subsets
                .iter()
                .all(|z| !y.is_subset(&closures[x]) || !z.is_subset(&closures[y]) || z.is_subset(&closures[x]))
        })
    });
    ClosureAxioms {
        reflexivity,
        idempotence,
        monotonicity,
        augmentation,
        transitivity,
        all_satisfied: reflexivity && idempotence && monotonicity && augmentation && transitivity,
    }
}

/// Do the candidate keys form an antichain of minimal superkeys? Returns the defects found.
pub fn verify_candidate_keys_antichain(schema: &RelationalSchema) -> (bool, Vec<String>) {
    let keys = schema.candidate_keys();
    let mut defects = Vec::new();
    for k in &keys {
        if !schema.is_superkey(k) {
            defects.push(format!("Key {} is not a superkey", pyfmt::set_repr(k)));
        }
    }
    for (i, k1) in keys.iter().enumerate() {
        for (j, k2) in keys.iter().enumerate() {
            if i != j && k1.is_subset(k2) && k1 != k2 {
                defects.push(format!(
                    "Key {} contains candidate key {} (not minimal)",
                    pyfmt::set_repr(k2),
                    pyfmt::set_repr(k1)
                ));
            }
        }
    }
    for k in &keys {
        for attr in k {
            let mut sub = k.clone();
            sub.remove(attr);
            if schema.is_superkey(&sub) {
                defects.push(format!(
                    "Key {} is not minimal: proper subset {} is a superkey",
                    pyfmt::set_repr(k),
                    pyfmt::set_repr(&sub)
                ));
            }
        }
    }
    (defects.is_empty(), defects)
}

/// Scalar-only compatibility entry point. ZFNF verification requires complete LP witnesses.
pub fn verify_zfnf_scaling_invariance(
    primal_obj: &Scalar,
    dual_obj: &Scalar,
    scale: &Scalar,
) -> DomainResult<(bool, ZfnfResult, ZfnfResult)> {
    let scale_q = scale.to_rational()?;
    if !scale_q.is_positive() {
        return Err(DomainError::value("Scaling factor must be strictly positive rational"));
    }
    let base = verify_zfnf(primal_obj, dual_obj, &ZfnfOptions::default())?;
    let sp = Scalar::Rational(primal_obj.to_rational()? * &scale_q);
    let sd = Scalar::Rational(dual_obj.to_rational()? * &scale_q);
    let scaled = verify_zfnf(&sp, &sd, &ZfnfOptions::default())?;
    Ok((base.terminal == scaled.terminal, base, scaled))
}

fn py_index<T>(items: &[T], i: i64) -> DomainResult<&T> {
    let n = items.len() as i64;
    let k = if i < 0 { i + n } else { i };
    if k < 0 || k >= n {
        return Err(DomainError::index("list index out of range"));
    }
    Ok(&items[k as usize])
}

/// An oriented 2D simplicial complex with vertex, arrow and face incidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Simplicial2DComplex {
    /// Number of vertices.
    pub num_vertices: usize,
    /// Oriented 1-cells `(u, v)`.
    pub arrows: Vec<(i64, i64)>,
    /// Oriented 2-cells `(u, v, w)`.
    pub faces: Vec<(i64, i64, i64)>,
}

impl Simplicial2DComplex {
    /// d0: (d0 alpha)(u, v) = alpha[v] - alpha[u]. Negative indices count from the end, as in Python.
    pub fn coboundary_d0(&self, alpha: &[BigRational]) -> DomainResult<Vec<BigRational>> {
        self.arrows.iter().map(|&(u, v)| Ok(py_index(alpha, v)? - py_index(alpha, u)?)).collect()
    }

    /// d1: (d1 beta)(u, v, w) = beta(u, v) + beta(v, w) + beta(w, u), reversed cells counting negatively.
    pub fn coboundary_d1(&self, beta: &[BigRational]) -> DomainResult<Vec<BigRational>> {
        let index: BTreeMap<(i64, i64), usize> = self.arrows.iter().enumerate().map(|(i, e)| (*e, i)).collect();
        let mut out = Vec::with_capacity(self.faces.len());
        for &(u, v, w) in &self.faces {
            let mut total = BigRational::zero();
            for cell in [(u, v), (v, w), (w, u)] {
                total += oriented_value(beta, &index, cell)?;
            }
            out.push(total);
        }
        Ok(out)
    }

    /// The standard inner product on 1-cochains; lengths must agree (`zip(strict=True)`).
    pub fn inner_product_arrows(&self, beta1: &[BigRational], beta2: &[BigRational]) -> DomainResult<BigRational> {
        if beta1.len() != beta2.len() {
            let msg = if beta2.len() < beta1.len() {
                "zip() argument 2 is shorter than argument 1"
            } else {
                "zip() argument 2 is longer than argument 1"
            };
            return Err(DomainError::value(msg));
        }
        Ok(beta1.iter().zip(beta2).fold(BigRational::zero(), |acc, (a, b)| acc + a * b))
    }
}

fn oriented_value(
    beta: &[BigRational],
    index: &BTreeMap<(i64, i64), usize>,
    cell: (i64, i64),
) -> DomainResult<BigRational> {
    if let Some(&i) = index.get(&cell) {
        return Ok(py_index(beta, i as i64)?.clone());
    }
    if let Some(&i) = index.get(&(cell.1, cell.0)) {
        return Ok(-py_index(beta, i as i64)?.clone());
    }
    Err(DomainError::value(format!("Face edge ({}, {}) not declared in edges", cell.0, cell.1)))
}

/// DHNF on a 2D complex: d1(d0 alpha) = 0, and d0 alpha is orthogonal to the harmonic cochain.
///
/// Returns `(both hold, <d0 alpha, h>, d1(d0 alpha))`.
pub fn verify_simplicial_dhnf(
    complex_2d: &Simplicial2DComplex,
    potential: &[BigRational],
    harmonic: &[BigRational],
) -> DomainResult<(bool, BigRational, Vec<BigRational>)> {
    let exact = complex_2d.coboundary_d0(potential)?;
    let curl = complex_2d.coboundary_d1(&exact)?;
    let nilpotent = curl.iter().all(Zero::is_zero);
    let dot = complex_2d.inner_product_arrows(&exact, harmonic)?;
    let orthogonal = dot.is_zero();
    Ok((nilpotent && orthogonal, dot, curl))
}
