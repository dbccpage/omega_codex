//! Lambda 436: Recursive Initial Algebras (Unified)
//!
//! --- yaml
//! title: recursive_initial_algebras (unified)
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l436/mod.rs
//! status: Liquid
//! invariance_level: Tier 0
//! logic_system: "Mathematics -- The Relational Algebra"
//! substrate: Rust
//! description: >
//!   Unified Lambdas 593 and 621. Proves that recursive CTE queries
//!   (WITH RECURSIVE) define the least fixed point of a query endofunctor,
//!   and that termination is guaranteed iff the endofunctor is finitary
//!   (bounded fan-in). F(X) = base UNION step(X). The initial algebra is
//!   the least fixed point mu F computed by the Kleene chain.
//!   Lambda 593: focuses on catamorphism evaluation (fold uniqueness).
//!   Lambda 621: focuses on TERMINATION condition (finitariness).
//!   Python forges: recursive_queries_initial_algebras.py, recursive_cte_initial_algebra.py
//! source_files:
//!   - recursive_queries_initial_algebras.rs (Lambda 621, ~1474 lines)
//!   - recursive_cte_initial_algebra.rs (Lambda 593, ~792 lines)
//! ---

use pyo3::prelude::*;

use crate::define_atp_engine;

// ---------------------------------------------------------------------------
// ATP Engine Definitions (both original engines preserved)
// ---------------------------------------------------------------------------

define_atp_engine!(
    Name: RecursiveQueriesInitialAlgebras,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

define_atp_engine!(
    Name: RecursiveCteInitialAlgebra,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use std::collections::{BTreeMap, BTreeSet, HashSet};

// ===========================================================================
// 1. UNIFIED Row and Relation -- Objects of the category FinRel
// ===========================================================================

/// A single tuple in a relation. Immutable key-value pairs (column -> int).
/// Unified from both Lambda 593 and Lambda 621 Row types.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Row {
    /// Sorted key-value pairs for deterministic hashing and equality.
    pub values: Vec<(String, i64)>,
}

impl Row {
    /// Construct a Row from a BTreeMap, sorting entries for canonical form.
    /// (From Lambda 621)
    pub fn from_map(d: &BTreeMap<String, i64>) -> Self {
        Self {
            values: d.iter().map(|(k, v)| (k.clone(), *v)).collect(),
        }
    }

    /// Construct a Row from pairs of (&str, i64), sorting for canonical form.
    /// (From Lambda 593)
    pub fn from_pairs(pairs: Vec<(&str, i64)>) -> Self {
        let mut values: Vec<(String, i64)> =
            pairs.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
        values.sort_by(|a, b| a.0.cmp(&b.0));
        Row { values }
    }

    /// Look up a column value. Returns None if column not present.
    pub fn get(&self, col: &str) -> Option<i64> {
        for (k, v) in &self.values {
            if k == col {
                return Some(*v);
            }
        }
        None
    }
}

/// A finite relation over a fixed schema. Objects of FinRel.
/// Unified from both Lambda 593 and Lambda 621 Relation types.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Relation {
    pub columns: Vec<String>,
    pub rows: BTreeSet<Row>,
}

impl Relation {
    /// Number of tuples in the relation.
    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }

    /// Set union of two relations with identical schemas.
    /// Returns Result for schema validation. (From Lambda 621)
    pub fn union(&self, other: &Relation) -> Result<Relation, String> {
        if self.columns != other.columns {
            return Err(format!(
                "Union requires identical schemas: {:?} vs {:?}",
                self.columns, other.columns
            ));
        }
        let mut merged = self.rows.clone();
        for r in &other.rows {
            merged.insert(r.clone());
        }
        Ok(Relation {
            columns: self.columns.clone(),
            rows: merged,
        })
    }

    /// Set union of two union-compatible relations.
    /// Infallible version that assumes schema compatibility. (From Lambda 593)
    pub fn union_infallible(&self, other: &Relation) -> Relation {
        let merged: BTreeSet<Row> = self.rows.union(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: merged,
        }
    }

    /// Construct an empty relation with the given columns (Vec<String>).
    /// (From Lambda 621)
    pub fn empty(columns: Vec<String>) -> Self {
        Self {
            columns,
            rows: BTreeSet::new(),
        }
    }

    /// Construct an empty relation from string slices.
    /// (From Lambda 593)
    pub fn empty_from_strs(columns: Vec<&str>) -> Self {
        Relation {
            columns: columns.into_iter().map(|s| s.to_string()).collect(),
            rows: BTreeSet::new(),
        }
    }

    /// Set difference: self - other. (From Lambda 593)
    pub fn difference(&self, other: &Relation) -> Relation {
        let diff: BTreeSet<Row> = self.rows.difference(&other.rows).cloned().collect();
        Relation {
            columns: self.columns.clone(),
            rows: diff,
        }
    }

    /// Check if self is a subset of other. (From Lambda 593)
    pub fn is_subset_of(&self, other: &Relation) -> bool {
        self.rows.is_subset(&other.rows)
    }
}

// ===========================================================================
// LAMBDA 621: Recursive Queries Initial Algebras (Termination Focus)
// ===========================================================================

// ---------------------------------------------------------------------------
// 2. Query Endofunctor -- F(X) = base UNION step(X)
// ---------------------------------------------------------------------------

/// The step function type: given an input Relation, produce output Relation.
/// In Rust we represent concrete step functions as enum variants rather than
/// closures, to enable cloning, equality, and serialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepKind {
    /// Graph reachability: JOIN on dst = src from a fixed edge set.
    GraphReachability { edges: BTreeSet<Row> },
    /// Ancestor query: JOIN on ancestor = person from a fixed parent_of set.
    AncestorQuery { parent_of: BTreeSet<Row> },
    /// Non-finitary: each new row depends on COUNT(*) of all input rows.
    NonFinitaryAggregation,
}

impl StepKind {
    /// Apply the step function to an input relation.
    pub fn apply(&self, x: &Relation) -> Relation {
        match self {
            StepKind::GraphReachability { edges } => {
                let cols = vec!["src".to_string(), "dst".to_string()];
                let mut new_rows = BTreeSet::new();
                for r in &x.rows {
                    let r_dst = r.get("dst");
                    for e in edges {
                        if r_dst == e.get("src") {
                            let src = r.get("src").unwrap_or(0);
                            let dst = e.get("dst").unwrap_or(0);
                            let mut m = BTreeMap::new();
                            m.insert("src".to_string(), src);
                            m.insert("dst".to_string(), dst);
                            new_rows.insert(Row::from_map(&m));
                        }
                    }
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
            StepKind::AncestorQuery { parent_of } => {
                let cols = vec!["person".to_string(), "ancestor".to_string()];
                let mut new_rows = BTreeSet::new();
                for a in &x.rows {
                    let a_ancestor = a.get("ancestor");
                    for p in parent_of {
                        if a_ancestor == p.get("person") {
                            let person = a.get("person").unwrap_or(0);
                            let ancestor = p.get("ancestor").unwrap_or(0);
                            let mut m = BTreeMap::new();
                            m.insert("person".to_string(), person);
                            m.insert("ancestor".to_string(), ancestor);
                            new_rows.insert(Row::from_map(&m));
                        }
                    }
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
            StepKind::NonFinitaryAggregation => {
                let cols = vec!["n".to_string(), "running_count".to_string()];
                if x.cardinality() == 0 {
                    return Relation::empty(cols);
                }
                let max_n = x.rows.iter().filter_map(|r| r.get("n")).max().unwrap_or(0);
                let total_count = x.cardinality() as i64;
                let mut new_rows = BTreeSet::new();
                for offset in 0..total_count {
                    let mut m = BTreeMap::new();
                    m.insert("n".to_string(), max_n + 1 + offset);
                    m.insert("running_count".to_string(), total_count);
                    new_rows.insert(Row::from_map(&m));
                }
                Relation {
                    columns: cols,
                    rows: new_rows,
                }
            }
        }
    }
}

/// Endofunctor F: FinRel -> FinRel defined by a recursive CTE.
/// F(X) = base UNION step(X).
#[derive(Clone, Debug)]
pub struct QueryEndofunctor {
    pub base: Relation,
    pub step: StepKind,
    pub step_label: String,
}

impl QueryEndofunctor {
    /// Apply the endofunctor: F(X) = base UNION step(X).
    pub fn apply(&self, x: &Relation) -> Result<Relation, String> {
        let step_result = self.step.apply(x);
        self.base.union(&step_result)
    }
}

// ---------------------------------------------------------------------------
// 3. Finitariness -- The termination criterion (Lambda 621)
// ---------------------------------------------------------------------------

/// Classification of the endofunctor's finitariness.
#[pyclass]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FinitaryStatus {
    Finitary = 0,
    NonFinitary = 1,
    Inconclusive = 2,
}

/// Records how many input rows a single output row depends on.
#[pyclass]
#[derive(Clone, Debug)]
pub struct DependencyWitness {
    #[pyo3(get)]
    pub input_cardinality: usize,
    #[pyo3(get)]
    pub output_row_count: usize,
    #[pyo3(get)]
    pub max_dependency_fan_in: usize,
    #[pyo3(get)]
    pub dependency_grows_with_input: bool,
}

#[pymethods]
impl DependencyWitness {
    #[new]
    fn new(
        input_cardinality: usize,
        output_row_count: usize,
        max_dependency_fan_in: usize,
        dependency_grows_with_input: bool,
    ) -> Self {
        Self {
            input_cardinality,
            output_row_count,
            max_dependency_fan_in,
            dependency_grows_with_input,
        }
    }
}

/// Verdict on whether the endofunctor is finitary.
#[pyclass]
#[derive(Clone, Debug)]
pub struct FinitaryVerdict {
    #[pyo3(get)]
    pub status: FinitaryStatus,
    #[pyo3(get)]
    pub witnesses: Vec<DependencyWitness>,
    #[pyo3(get)]
    pub bound_estimate: Option<usize>,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl FinitaryVerdict {
    #[new]
    fn new(
        status: FinitaryStatus,
        witnesses: Vec<DependencyWitness>,
        bound_estimate: Option<usize>,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            status,
            witnesses,
            bound_estimate,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "FinitaryVerdict(status={:?}, bound={:?}, h1_tear={:.6})",
            self.status, self.bound_estimate, self.h1_tear,
        )
    }
}

/// Estimate the maximum fan-in of the step function on a test input.
///
/// For each row r in step(X), count how many rows of X contributed to r
/// by removing rows one at a time and checking if r disappears.
/// O(|X| * |step(X)|) -- acceptable for small test inputs.
fn estimate_dependency_fan_in(step: &StepKind, test_input: &Relation) -> DependencyWitness {
    let full_output = step.apply(test_input);
    let mut max_fan_in: usize = 0;

    for out_row in &full_output.rows {
        let mut dependency_count: usize = 0;
        for in_row in &test_input.rows {
            let mut reduced_rows = test_input.rows.clone();
            reduced_rows.remove(in_row);
            let reduced_input = Relation {
                columns: test_input.columns.clone(),
                rows: reduced_rows,
            };
            let reduced_output = step.apply(&reduced_input);
            if !reduced_output.rows.contains(out_row) {
                dependency_count += 1;
            }
        }
        if dependency_count > max_fan_in {
            max_fan_in = dependency_count;
        }
    }

    DependencyWitness {
        input_cardinality: test_input.cardinality(),
        output_row_count: full_output.cardinality(),
        max_dependency_fan_in: max_fan_in,
        dependency_grows_with_input: false, // set by caller after comparison
    }
}

/// Determine whether the endofunctor is finitary by probing test inputs.
///
/// Evaluate step on relations of increasing size. If the max dependency
/// fan-in per output row grows with |X|, the endofunctor is non-finitary.
fn check_finitary(functor: &QueryEndofunctor, test_inputs: &[Relation]) -> FinitaryVerdict {
    if test_inputs.is_empty() {
        return FinitaryVerdict {
            status: FinitaryStatus::Inconclusive,
            witnesses: Vec::new(),
            bound_estimate: None,
            detail: "No test inputs provided.".to_string(),
            h1_tear: 1.0,
        };
    }

    let mut witnesses: Vec<DependencyWitness> = Vec::new();
    for test_input in test_inputs {
        let w = estimate_dependency_fan_in(&functor.step, test_input);
        witnesses.push(w);
    }

    let fan_ins: Vec<usize> = witnesses.iter().map(|w| w.max_dependency_fan_in).collect();
    let input_sizes: Vec<usize> = witnesses.iter().map(|w| w.input_cardinality).collect();

    // Mark growth flags
    let mut updated: Vec<DependencyWitness> = Vec::with_capacity(witnesses.len());
    for (i, w) in witnesses.iter().enumerate() {
        let grows = if i > 0 && input_sizes[i] > input_sizes[i - 1] {
            fan_ins[i] > fan_ins[i - 1]
        } else {
            false
        };
        updated.push(DependencyWitness {
            input_cardinality: w.input_cardinality,
            output_row_count: w.output_row_count,
            max_dependency_fan_in: w.max_dependency_fan_in,
            dependency_grows_with_input: grows,
        });
    }

    let any_growth = updated.iter().any(|w| w.dependency_grows_with_input);

    if any_growth {
        FinitaryVerdict {
            status: FinitaryStatus::NonFinitary,
            witnesses: updated,
            bound_estimate: None,
            detail: format!(
                "Dependency fan-in grows with input size. \
                 The endofunctor is non-finitary: it does not preserve directed colimits. \
                 The Kleene chain may never stabilize. \
                 Fan-in progression: {:?} for input sizes {:?}.",
                fan_ins, input_sizes,
            ),
            h1_tear: 1.0,
        }
    } else {
        let max_observed = fan_ins.iter().copied().max().unwrap_or(0);
        FinitaryVerdict {
            status: FinitaryStatus::Finitary,
            witnesses: updated,
            bound_estimate: Some(max_observed),
            detail: format!(
                "Dependency fan-in bounded by {} across all test inputs. \
                 The endofunctor is finitary: each output row depends on at most \
                 {} input row(s). \
                 The Kleene chain is guaranteed to stabilize. \
                 Fan-in progression: {:?} for input sizes {:?}.",
                max_observed, max_observed, fan_ins, input_sizes,
            ),
            h1_tear: 0.0,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Kleene Chain -- Iterative construction of the least fixed point
// ---------------------------------------------------------------------------

/// Result of iterating the Kleene chain F^0(bot), F^1(bot), F^2(bot), ...
#[pyclass]
#[derive(Clone, Debug)]
pub struct KleeneChainResult {
    #[pyo3(get)]
    pub stabilized: bool,
    #[pyo3(get)]
    pub iterations: usize,
    #[pyo3(get)]
    pub chain_cardinalities: Vec<usize>,
    #[pyo3(get)]
    pub strictly_increasing: bool,
    #[pyo3(get)]
    pub fixed_point_cardinality: usize,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl KleeneChainResult {
    #[new]
    fn new(
        stabilized: bool,
        iterations: usize,
        chain_cardinalities: Vec<usize>,
        strictly_increasing: bool,
        fixed_point_cardinality: usize,
        h1_tear: f64,
    ) -> Self {
        Self {
            stabilized,
            iterations,
            chain_cardinalities,
            strictly_increasing,
            fixed_point_cardinality,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "KleeneChainResult(stabilized={}, iters={}, fp_card={}, h1_tear={:.6})",
            self.stabilized, self.iterations, self.fixed_point_cardinality, self.h1_tear,
        )
    }
}

/// Internal chain result that keeps the full fixed-point Relation.
struct KleeneChainInternal {
    fixed_point: Relation,
    stabilized: bool,
    iterations: usize,
    chain_cardinalities: Vec<usize>,
    strictly_increasing: bool,
}

/// Compute the Kleene chain and detect stabilization.
///
/// The Kleene chain is: bot, F(bot), F^2(bot), ...
/// Stabilization: F^n(bot) = F^{n+1}(bot) => mu F = F^n(bot).
fn compute_kleene_chain(
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_iterations: usize,
) -> Result<KleeneChainInternal, String> {
    let mut current = empty.clone();
    let mut cardinalities: Vec<usize> = vec![current.cardinality()];
    let mut strictly_inc = true;

    for i in 0..max_iterations {
        let next_rel = functor.apply(&current)?;
        cardinalities.push(next_rel.cardinality());

        if next_rel.rows == current.rows {
            return Ok(KleeneChainInternal {
                fixed_point: current,
                stabilized: true,
                iterations: i + 1,
                chain_cardinalities: cardinalities,
                strictly_increasing: strictly_inc,
            });
        }

        if next_rel.cardinality() <= current.cardinality() {
            strictly_inc = false;
        }

        current = next_rel;
    }

    Ok(KleeneChainInternal {
        fixed_point: current,
        stabilized: false,
        iterations: max_iterations,
        chain_cardinalities: cardinalities,
        strictly_increasing: strictly_inc,
    })
}

// ---------------------------------------------------------------------------
// 5. Least Fixed Point Verification
// ---------------------------------------------------------------------------

/// Proof that the Kleene chain computes the LEAST fixed point.
#[pyclass]
#[derive(Clone, Debug)]
pub struct LeastFixedPointVerdict {
    #[pyo3(get)]
    pub hypothesis: String,
    #[pyo3(get)]
    pub is_least: bool,
    #[pyo3(get)]
    pub rows_tested: usize,
    #[pyo3(get)]
    pub removable_rows: usize,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl LeastFixedPointVerdict {
    #[new]
    fn new(
        hypothesis: String,
        is_least: bool,
        rows_tested: usize,
        removable_rows: usize,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            hypothesis,
            is_least,
            rows_tested,
            removable_rows,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "LeastFixedPointVerdict(is_least={}, tested={}, removable={}, h1_tear={:.6})",
            self.is_least, self.rows_tested, self.removable_rows, self.h1_tear,
        )
    }
}

/// Verify that no proper subset of the fixed point is also a fixed point.
fn verify_least_fixed_point(
    functor: &QueryEndofunctor,
    fixed_point: &Relation,
) -> Result<LeastFixedPointVerdict, String> {
    let mut removable: usize = 0;
    let mut tested: usize = 0;

    for row in &fixed_point.rows {
        tested += 1;
        let mut reduced_rows = fixed_point.rows.clone();
        reduced_rows.remove(row);
        let reduced = Relation {
            columns: fixed_point.columns.clone(),
            rows: reduced_rows,
        };
        let image = functor.apply(&reduced)?;
        if image.rows == reduced.rows {
            removable += 1;
        }
    }

    let is_least = removable == 0;
    let h1_tear = if is_least { 0.0 } else { removable as f64 };

    let detail = if is_least {
        "CONFIRMED: No row can be removed while preserving the fixed-point property. \
         The Kleene chain computes the least fixed point (initial algebra)."
            .to_string()
    } else {
        format!(
            "FALSIFIED: {} row(s) can be removed and the result remains \
             a fixed point. The computed relation is NOT the least fixed point.",
            removable,
        )
    };

    Ok(LeastFixedPointVerdict {
        hypothesis: "mu F is the LEAST fixed point: no proper subset of the \
                     Kleene chain result is itself a fixed point of F"
            .to_string(),
        is_least,
        rows_tested: tested,
        removable_rows: removable,
        detail,
        h1_tear,
    })
}

// ---------------------------------------------------------------------------
// 6. Termination Equivalence -- Finitary iff terminates
// ---------------------------------------------------------------------------

/// The central theorem of Lambda 621.
/// THEOREM: WITH RECURSIVE terminates iff its query endofunctor is finitary.
#[pyclass]
#[derive(Clone, Debug)]
pub struct TerminationEquivalenceVerdict {
    #[pyo3(get)]
    pub finitary_status: FinitaryStatus,
    #[pyo3(get)]
    pub chain_stabilized: bool,
    #[pyo3(get)]
    pub equivalence_holds: bool,
    #[pyo3(get)]
    pub direction_forward: String,
    #[pyo3(get)]
    pub direction_backward: String,
    #[pyo3(get)]
    pub detail: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl TerminationEquivalenceVerdict {
    #[new]
    #[allow(clippy::too_many_arguments)]
    fn new(
        finitary_status: FinitaryStatus,
        chain_stabilized: bool,
        equivalence_holds: bool,
        direction_forward: String,
        direction_backward: String,
        detail: String,
        h1_tear: f64,
    ) -> Self {
        Self {
            finitary_status,
            chain_stabilized,
            equivalence_holds,
            direction_forward,
            direction_backward,
            detail,
            h1_tear,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "TerminationEquivalenceVerdict(equiv={}, finitary={:?}, stabilized={}, h1_tear={:.6})",
            self.equivalence_holds, self.finitary_status, self.chain_stabilized, self.h1_tear,
        )
    }
}

/// Check the biconditional: finitary <=> terminates.
fn verify_termination_equivalence(
    finitary_verdict: &FinitaryVerdict,
    chain_stabilized: bool,
    chain_iterations: usize,
) -> TerminationEquivalenceVerdict {
    let is_finitary = finitary_verdict.status == FinitaryStatus::Finitary;
    let equivalence_holds = is_finitary == chain_stabilized;

    let (fwd, bwd, detail) = match (is_finitary, chain_stabilized) {
        (true, true) => (
            format!(
                "CONFIRMED: Endofunctor is finitary (bounded fan-in) \
                 and Kleene chain stabilized in {} iterations.",
                chain_iterations,
            ),
            "CONFIRMED: Kleene chain stabilized, consistent with finitary classification."
                .to_string(),
            "Both directions of the biconditional hold. \
             The endofunctor is finitary, the active domain is finite, \
             therefore the Kleene chain must stabilize (and it did)."
                .to_string(),
        ),
        (false, false) => (
            format!(
                "CONFIRMED: Endofunctor is non-finitary \
                 and Kleene chain did NOT stabilize in {} iterations.",
                chain_iterations,
            ),
            "CONFIRMED: Kleene chain did not stabilize, consistent with non-finitary classification."
                .to_string(),
            "Both directions of the biconditional hold (contrapositive). \
             The endofunctor is non-finitary, so the Kleene chain has no \
             guaranteed stabilization point -- and indeed it did not stabilize."
                .to_string(),
        ),
        (true, false) => (
            format!(
                "ANOMALY: Endofunctor classified as finitary but Kleene chain \
                 did not stabilize in {} iterations. \
                 Either the max_iterations bound is too low or the finitary \
                 classification is wrong.",
                chain_iterations,
            ),
            "N/A -- chain did not stabilize.".to_string(),
            "The forward direction (finitary => terminates) appears violated. \
             Possible causes: insufficient iteration bound, or the finitary \
             test did not probe enough inputs to detect growth."
                .to_string(),
        ),
        (false, true) => (
            "N/A -- endofunctor is non-finitary.".to_string(),
            "ANOMALY: Kleene chain stabilized despite non-finitary classification. \
             The specific input domain may be too small to exhibit divergence."
                .to_string(),
            "The backward direction (terminates => finitary) appears violated. \
             The endofunctor was classified as non-finitary, yet the chain \
             stabilized on this particular input. The finite domain may mask \
             the non-finitary behavior."
                .to_string(),
        ),
    };

    let h1_tear = if equivalence_holds { 0.0 } else { 1.0 };

    TerminationEquivalenceVerdict {
        finitary_status: finitary_verdict.status,
        chain_stabilized,
        equivalence_holds,
        direction_forward: fwd,
        direction_backward: bwd,
        detail,
        h1_tear,
    }
}

// ---------------------------------------------------------------------------
// 7. Example Verdict and Engine Verdict -- top-level aggregation (Lambda 621)
// ---------------------------------------------------------------------------

/// Verdict for a single concrete example.
#[pyclass]
#[derive(Clone, Debug)]
pub struct ExampleVerdict {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub endofunctor_label: String,
    #[pyo3(get)]
    pub finitary_verdict: FinitaryVerdict,
    #[pyo3(get)]
    pub chain_result: KleeneChainResult,
    #[pyo3(get)]
    pub least_fp_verdict: Option<LeastFixedPointVerdict>,
    #[pyo3(get)]
    pub termination_equiv: TerminationEquivalenceVerdict,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl ExampleVerdict {
    fn __repr__(&self) -> String {
        format!(
            "ExampleVerdict(name={}, finitary={:?}, stabilized={}, h1_tear={:.6})",
            self.name, self.finitary_verdict.status, self.chain_result.stabilized, self.h1_tear,
        )
    }
}

/// Top-level verdict for Lambda 621.
#[pyclass]
#[derive(Clone, Debug)]
pub struct RecursiveQueryVerdict {
    #[pyo3(get)]
    pub lambda_id: String,
    #[pyo3(get)]
    pub system: String,
    #[pyo3(get)]
    pub theorem: String,
    #[pyo3(get)]
    pub examples: Vec<ExampleVerdict>,
    #[pyo3(get)]
    pub all_equivalences_hold: bool,
    #[pyo3(get)]
    pub all_least_fp_confirmed: bool,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub h1_tear: f64,
}

#[pymethods]
impl RecursiveQueryVerdict {
    fn __repr__(&self) -> String {
        format!(
            "RecursiveQueryVerdict(equiv={}, least_fp={}, examples={}, h1_tear={:.6})",
            self.all_equivalences_hold,
            self.all_least_fp_confirmed,
            self.examples.len(),
            self.h1_tear,
        )
    }
}

// ---------------------------------------------------------------------------
// 8. Concrete Example Builders (Lambda 621)
// ---------------------------------------------------------------------------

fn make_row(pairs: &[(&str, i64)]) -> Row {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert(k.to_string(), *v);
    }
    Row::from_map(&m)
}

/// Graph reachability (transitive closure) -- finitary, terminates.
/// Graph: 1->2, 2->3, 3->4, 1->5, 4->5. Fan-in = 1.
fn build_graph_reachability() -> (QueryEndofunctor, Relation) {
    let cols = vec!["src".to_string(), "dst".to_string()];

    let edge_rows: BTreeSet<Row> = [
        make_row(&[("src", 1), ("dst", 2)]),
        make_row(&[("src", 2), ("dst", 3)]),
        make_row(&[("src", 3), ("dst", 4)]),
        make_row(&[("src", 1), ("dst", 5)]),
        make_row(&[("src", 4), ("dst", 5)]),
    ]
    .into_iter()
    .collect();

    let base = Relation {
        columns: cols.clone(),
        rows: edge_rows.clone(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::GraphReachability { edges: edge_rows },
        step_label: "JOIN reachable.dst = edges.src -- fan-in=1 per output row".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Ancestor query -- finitary, terminates.
/// Family tree: Alice(1)<-Bob(2)<-Carol(3)<-Dave(4). Fan-in = 1.
fn build_ancestor_query() -> (QueryEndofunctor, Relation) {
    let cols = vec!["person".to_string(), "ancestor".to_string()];

    let parent_rows: BTreeSet<Row> = [
        make_row(&[("person", 2), ("ancestor", 1)]),
        make_row(&[("person", 3), ("ancestor", 2)]),
        make_row(&[("person", 4), ("ancestor", 3)]),
    ]
    .into_iter()
    .collect();

    let base = Relation {
        columns: cols.clone(),
        rows: parent_rows.clone(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::AncestorQuery {
            parent_of: parent_rows,
        },
        step_label: "JOIN ancestor.ancestor = parent_of.person -- fan-in=1".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Non-finitary: step depends on ALL prior rows (unbounded aggregation).
/// Fan-in = |X|. Non-finitary.
fn build_non_finitary_example() -> (QueryEndofunctor, Relation) {
    let cols = vec!["n".to_string(), "running_count".to_string()];

    let base = Relation {
        columns: cols.clone(),
        rows: [make_row(&[("n", 1), ("running_count", 1)])]
            .into_iter()
            .collect(),
    };

    let functor = QueryEndofunctor {
        base,
        step: StepKind::NonFinitaryAggregation,
        step_label: "SELECT n+1+offset, COUNT(*) FROM t -- fan-in=|X|, non-finitary".to_string(),
    };

    let empty = Relation::empty(cols);
    (functor, empty)
}

/// Build test inputs of increasing size by iterating the Kleene chain.
fn build_finitary_test_inputs(
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_steps: usize,
) -> Result<Vec<Relation>, String> {
    let mut results: Vec<Relation> = Vec::new();
    let mut current = empty.clone();
    let mut collected_sizes: BTreeSet<usize> = BTreeSet::new();

    for _ in 0..(max_steps + 20) {
        let next_rel = functor.apply(&current)?;
        if current.cardinality() > 0 && !collected_sizes.contains(&current.cardinality()) {
            results.push(current.clone());
            collected_sizes.insert(current.cardinality());
        }
        if next_rel.rows == current.rows {
            break;
        }
        current = next_rel;
    }

    if current.cardinality() > 0 && !collected_sizes.contains(&current.cardinality()) {
        results.push(current);
    }

    Ok(results)
}

// ---------------------------------------------------------------------------
// 9. Engine -- Full evaluation (Lambda 621)
// ---------------------------------------------------------------------------

/// Evaluate one concrete example through the full proof pipeline.
fn evaluate_example(
    name: &str,
    functor: &QueryEndofunctor,
    empty: &Relation,
    max_chain_iterations: usize,
) -> Result<(ExampleVerdict, KleeneChainInternal), String> {
    // Step 1: Compute the Kleene chain
    let chain_internal = compute_kleene_chain(functor, empty, max_chain_iterations)?;

    // Step 2: Build test inputs for finitary check
    let test_inputs = build_finitary_test_inputs(functor, empty, 8)?;

    // Step 3: Check finitariness
    let finitary_verdict = check_finitary(functor, &test_inputs);

    // Step 4: Verify least fixed point (only if chain stabilized)
    let least_fp: Option<LeastFixedPointVerdict> = if chain_internal.stabilized {
        Some(verify_least_fixed_point(
            functor,
            &chain_internal.fixed_point,
        )?)
    } else {
        None
    };

    // Step 5: Verify termination equivalence
    let term_equiv = verify_termination_equivalence(
        &finitary_verdict,
        chain_internal.stabilized,
        chain_internal.iterations,
    );

    let h1_tear = finitary_verdict.h1_tear
        + term_equiv.h1_tear
        + least_fp.as_ref().map_or(0.0, |v| v.h1_tear);

    let chain_result = KleeneChainResult {
        stabilized: chain_internal.stabilized,
        iterations: chain_internal.iterations,
        chain_cardinalities: chain_internal.chain_cardinalities.clone(),
        strictly_increasing: chain_internal.strictly_increasing,
        fixed_point_cardinality: chain_internal.fixed_point.cardinality(),
        h1_tear: if chain_internal.stabilized { 0.0 } else { 0.0 },
    };

    let verdict = ExampleVerdict {
        name: name.to_string(),
        endofunctor_label: functor.step_label.clone(),
        finitary_verdict,
        chain_result,
        least_fp_verdict: least_fp,
        termination_equiv: term_equiv,
        h1_tear,
    };

    Ok((verdict, chain_internal))
}

/// Full evaluation across all three concrete examples.
fn run_full_evaluation_621() -> Result<RecursiveQueryVerdict, String> {
    let mut examples: Vec<ExampleVerdict> = Vec::new();

    // --- Example 1: Graph reachability ---
    let (reach_functor, reach_empty) = build_graph_reachability();
    let (reach_verdict, reach_internal) =
        evaluate_example("graph_reachability", &reach_functor, &reach_empty, 100)?;

    if !reach_internal.stabilized {
        return Err("Graph reachability Kleene chain did not stabilize -- \
             this violates the expected finitary behavior."
            .to_string());
    }
    if reach_internal.fixed_point.cardinality() < 5 {
        return Err(format!(
            "Graph reachability fixed point too small: {} rows (expected at least 5 direct edges).",
            reach_internal.fixed_point.cardinality(),
        ));
    }
    examples.push(reach_verdict);

    // --- Example 2: Ancestor query ---
    let (anc_functor, anc_empty) = build_ancestor_query();
    let (anc_verdict, anc_internal) =
        evaluate_example("ancestor_query", &anc_functor, &anc_empty, 100)?;

    if !anc_internal.stabilized {
        return Err("Ancestor query Kleene chain did not stabilize -- \
             this violates the expected finitary behavior."
            .to_string());
    }
    let expected_ancestor_count = 6;
    if anc_internal.fixed_point.cardinality() != expected_ancestor_count {
        return Err(format!(
            "Ancestor query fixed point cardinality mismatch: expected {}, got {}.",
            expected_ancestor_count,
            anc_internal.fixed_point.cardinality(),
        ));
    }
    examples.push(anc_verdict);

    // --- Example 3: Non-finitary (unbounded aggregation) ---
    let (nf_functor, nf_empty) = build_non_finitary_example();
    let (nf_verdict, nf_internal) =
        evaluate_example("non_finitary_aggregation", &nf_functor, &nf_empty, 15)?;

    if nf_internal.stabilized {
        return Err("Non-finitary example unexpectedly stabilized. \
             The test is too small to exhibit divergence, or \
             the step function is actually finitary."
            .to_string());
    }
    examples.push(nf_verdict);

    // --- Aggregate verdicts ---
    let all_equiv = examples
        .iter()
        .all(|e| e.termination_equiv.equivalence_holds);
    let all_least = examples
        .iter()
        .filter(|e| e.chain_result.stabilized)
        .all(|e| e.least_fp_verdict.as_ref().is_some_and(|v| v.is_least));

    let h1_tear = if all_equiv && all_least { 0.0 } else { 1.0 };

    Ok(RecursiveQueryVerdict {
        lambda_id: "recursive_queries_initial_algebras".to_string(),
        system: "Mathematics -- The Relational Algebra".to_string(),
        theorem: "A recursive CTE WITH RECURSIVE T AS (base UNION ALL step(T)) \
                  defines a query endofunctor F: FinRel -> FinRel by \
                  F(X) = base UNION step(X). The Kleene chain \
                  bot, F(bot), F^2(bot), ... converges to the least fixed point \
                  mu F, which is the initial F-algebra. TERMINATION THEOREM: \
                  the Kleene chain stabilizes (WITH RECURSIVE terminates) if and \
                  only if F is finitary -- i.e., each output row of step(X) depends \
                  on a bounded finite subset of X, independent of |X|. \
                  Equivalently, F preserves directed colimits of finite objects."
            .to_string(),
        examples,
        all_equivalences_hold: all_equiv,
        all_least_fp_confirmed: all_least,
        invariant: "The query endofunctor F(X) = base UNION step(X) fully \
                    characterizes a recursive CTE. Its least fixed point mu F, \
                    computed by the Kleene chain, is the initial F-algebra. \
                    Termination of WITH RECURSIVE is equivalent to F being finitary. \
                    Finitary means bounded dependency fan-in: each output row depends \
                    on at most K input rows for some constant K. JOIN-based steps \
                    (graph reachability, ancestor queries) have fan-in 1 and always \
                    terminate over finite domains. Aggregation-based steps (COUNT, SUM \
                    over the recursive table) have fan-in |X| and may diverge. \
                    This is the categorical boundary between decidable and undecidable \
                    recursive queries."
            .to_string(),
        h1_tear,
    })
}

// ===========================================================================
// LAMBDA 593: Recursive CTE Initial Algebra (Catamorphism Focus)
// ===========================================================================

// ---------------------------------------------------------------------------
// 10. Omega-Continuity Status (Lambda 593)
// ---------------------------------------------------------------------------

/// Whether the endofunctor is omega-continuous.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContinuityStatus {
    OmegaContinuous,
    NonMonotone,
}

impl ContinuityStatus {
    fn name(&self) -> &'static str {
        match self {
            ContinuityStatus::OmegaContinuous => "OMEGA_CONTINUOUS",
            ContinuityStatus::NonMonotone => "NON_MONOTONE",
        }
    }
}

// ---------------------------------------------------------------------------
// 11. Continuity Verdict (Lambda 593)
// ---------------------------------------------------------------------------

/// Verdict on whether an endofunctor admits an initial algebra.
#[derive(Clone, Debug)]
pub struct ContinuityVerdict {
    pub status: ContinuityStatus,
    pub chain_length: usize,
    pub monotonicity_violations: usize,
}

/// Verify omega-continuity by checking monotonicity along a chain.
/// For finite relations, omega-continuity reduces to monotonicity:
/// if X_0 <= X_1 <= ... <= X_n, then F(X_0) <= F(X_1) <= ... <= F(X_n).
pub fn check_omega_continuity<F>(functor_apply: &F, chain: &[Relation]) -> ContinuityVerdict
where
    F: Fn(&Relation) -> Relation,
{
    let mut violations = 0;

    for i in 0..chain.len().saturating_sub(1) {
        let x_i = &chain[i];
        let x_next = &chain[i + 1];

        if !x_i.is_subset_of(x_next) {
            continue; // Not a valid chain link, skip
        }

        let f_i = functor_apply(x_i);
        let f_next = functor_apply(x_next);

        if !f_i.is_subset_of(&f_next) {
            violations += 1;
        }
    }

    ContinuityVerdict {
        status: if violations > 0 {
            ContinuityStatus::NonMonotone
        } else {
            ContinuityStatus::OmegaContinuous
        },
        chain_length: chain.len(),
        monotonicity_violations: violations,
    }
}

// ---------------------------------------------------------------------------
// 12. Initial Algebra -- Least fixed point via iterative construction (Lambda 593)
// ---------------------------------------------------------------------------

/// The initial F-algebra (mu F, in: F(mu F) -> mu F).
/// Constructed as the colimit of the omega-chain.
#[derive(Clone, Debug)]
pub struct InitialAlgebra {
    pub carrier: Relation,
    pub iterations: usize,
    pub chain_cardinalities: Vec<usize>,
    pub is_fixed_point: bool,
}

/// Compute mu F by iterating F from the empty relation.
/// Terminates when two consecutive iterations produce the same relation.
/// Returns Ok(InitialAlgebra) on convergence, Err(message) on timeout.
pub fn compute_initial_algebra<F>(
    functor_apply: &F,
    empty: Relation,
    max_iterations: usize,
) -> Result<InitialAlgebra, String>
where
    F: Fn(&Relation) -> Relation,
{
    let mut current = empty;
    let mut cardinalities: Vec<usize> = vec![current.cardinality()];

    for i in 0..max_iterations {
        let next_rel = functor_apply(&current);
        cardinalities.push(next_rel.cardinality());

        if next_rel.rows == current.rows {
            return Ok(InitialAlgebra {
                carrier: current,
                iterations: i + 1,
                chain_cardinalities: cardinalities,
                is_fixed_point: true,
            });
        }

        current = next_rel;
    }

    Err(format!(
        "Initial algebra computation did not converge in {} iterations",
        max_iterations
    ))
}

// ---------------------------------------------------------------------------
// 13. Catamorphism -- The universal fold (Lambda 593)
// ---------------------------------------------------------------------------

/// Result of applying a catamorphism to the initial algebra.
#[derive(Clone, Debug)]
pub struct CatamorphismResult {
    pub source_cardinality: usize,
    pub result_cardinality: usize,
    pub consuming_label: String,
}

/// Apply the catamorphism: fold the initial algebra through a consuming algebra.
pub fn apply_catamorphism<C>(
    initial: &InitialAlgebra,
    consuming_algebra: &C,
    label: &str,
) -> CatamorphismResult
where
    C: Fn(&Relation) -> Relation,
{
    let result = consuming_algebra(&initial.carrier);
    CatamorphismResult {
        source_cardinality: initial.carrier.cardinality(),
        result_cardinality: result.cardinality(),
        consuming_label: label.to_string(),
    }
}

// ---------------------------------------------------------------------------
// 14. Catamorphism Hypothesis Verification (Lambda 593)
// ---------------------------------------------------------------------------

/// Verify that cata(alpha)(mu F) equals the incremental computation.
/// The incremental computation applies alpha at each iteration delta
/// and unions the results. If results differ, the hypothesis is falsified.
pub fn verify_catamorphism_hypothesis<F, C>(
    functor_apply: &F,
    consuming_algebra: &C,
    empty: &Relation,
    initial: &InitialAlgebra,
    cata_result_rel: &Relation,
) -> bool
where
    F: Fn(&Relation) -> Relation,
    C: Fn(&Relation) -> Relation,
{
    let mut current = empty.clone();
    let mut incremental_rows: BTreeSet<Row> = BTreeSet::new();

    for _ in 0..initial.iterations + 1 {
        let next_rel = functor_apply(&current);
        let delta = next_rel.difference(&current);
        let consumed_delta = consuming_algebra(&delta);
        incremental_rows.extend(consumed_delta.rows);

        if next_rel.rows == current.rows {
            break;
        }
        current = next_rel;
    }

    let incremental_result = Relation {
        columns: cata_result_rel.columns.clone(),
        rows: incremental_rows,
    };

    cata_result_rel.rows == incremental_result.rows
}

// ---------------------------------------------------------------------------
// 15. PyO3 Verdict (Lambda 593)
// ---------------------------------------------------------------------------

/// The result of evaluating the recursive CTE initial algebra theorem.
#[pyclass]
#[derive(Clone, Debug)]
pub struct RecursiveCTEVerdict {
    #[pyo3(get)]
    pub theorem_holds: bool,
    #[pyo3(get)]
    pub continuity_status: String,
    #[pyo3(get)]
    pub monotonicity_violations: usize,
    #[pyo3(get)]
    pub initial_algebra_iterations: usize,
    #[pyo3(get)]
    pub initial_algebra_cardinality: usize,
    #[pyo3(get)]
    pub all_hypotheses_confirmed: bool,
    #[pyo3(get)]
    pub obstruction_detected: bool,
}

#[pymethods]
impl RecursiveCTEVerdict {
    #[new]
    fn new(
        theorem_holds: bool,
        continuity_status: String,
        monotonicity_violations: usize,
        initial_algebra_iterations: usize,
        initial_algebra_cardinality: usize,
        all_hypotheses_confirmed: bool,
        obstruction_detected: bool,
    ) -> Self {
        RecursiveCTEVerdict {
            theorem_holds,
            continuity_status,
            monotonicity_violations,
            initial_algebra_iterations,
            initial_algebra_cardinality,
            all_hypotheses_confirmed,
            obstruction_detected,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "RecursiveCTEVerdict(theorem={}, continuity={}, violations={}, iters={}, card={}, confirmed={}, obstruction={})",
            self.theorem_holds,
            self.continuity_status,
            self.monotonicity_violations,
            self.initial_algebra_iterations,
            self.initial_algebra_cardinality,
            self.all_hypotheses_confirmed,
            self.obstruction_detected,
        )
    }
}

// ---------------------------------------------------------------------------
// 16. Concrete Examples (Lambda 593)
// ---------------------------------------------------------------------------

/// Build the graph reachability (transitive closure) endofunctor.
/// Graph edges: 1->2, 2->3, 3->4, 1->5
/// F(X) = edges UNION (X join edges projected to (src, dst)).
fn build_reachability_functor() -> (impl Fn(&Relation) -> Relation, Relation) {
    let cols = ["dst", "src"];

    let edges = Relation {
        columns: cols.iter().map(|s| s.to_string()).collect(),
        rows: {
            let mut s = BTreeSet::new();
            s.insert(Row::from_pairs(vec![("src", 1), ("dst", 2)]));
            s.insert(Row::from_pairs(vec![("src", 2), ("dst", 3)]));
            s.insert(Row::from_pairs(vec![("src", 3), ("dst", 4)]));
            s.insert(Row::from_pairs(vec![("src", 1), ("dst", 5)]));
            s
        },
    };

    let base = edges.clone();
    let edge_rows: BTreeSet<Row> = edges.rows.clone();

    let functor_apply = move |x: &Relation| -> Relation {
        // Step: join x.dst = edges.src, project (x.src, edges.dst)
        let mut new_rows: BTreeSet<Row> = BTreeSet::new();
        for r in &x.rows {
            if let Some(r_dst) = r.get("dst") {
                for e in &edge_rows {
                    if let (Some(e_src), Some(e_dst)) = (e.get("src"), e.get("dst")) {
                        if r_dst == e_src {
                            if let Some(r_src) = r.get("src") {
                                new_rows
                                    .insert(Row::from_pairs(vec![("src", r_src), ("dst", e_dst)]));
                            }
                        }
                    }
                }
            }
        }
        let step_result = Relation {
            columns: base.columns.clone(),
            rows: new_rows,
        };
        base.union_infallible(&step_result)
    };

    let empty = Relation::empty_from_strs(vec!["dst", "src"]);
    (functor_apply, empty)
}

/// Build the non-monotone example endofunctor (negation in step).
/// Step: x+1 WHERE x NOT IN (SELECT x FROM t WHERE x > 3).
fn build_non_monotone_functor() -> (impl Fn(&Relation) -> Relation, Relation) {
    let base_row = Row::from_pairs(vec![("x", 1)]);
    let base = Relation {
        columns: vec!["x".to_string()],
        rows: {
            let mut s = BTreeSet::new();
            s.insert(base_row);
            s
        },
    };

    let base_clone = base.clone();

    let functor_apply = move |x: &Relation| -> Relation {
        let excluded: HashSet<i64> = x.rows.iter().filter_map(|r| r.get("x")).collect();

        let mut new_rows: BTreeSet<Row> = BTreeSet::new();
        for r in &x.rows {
            if let Some(val) = r.get("x") {
                let next_val = val + 1;
                if !excluded.contains(&next_val) && val < 8 {
                    new_rows.insert(Row::from_pairs(vec![("x", next_val)]));
                }
            }
        }
        let step_result = Relation {
            columns: vec!["x".to_string()],
            rows: new_rows,
        };
        base_clone.union_infallible(&step_result)
    };

    let empty = Relation::empty_from_strs(vec!["x"]);
    (functor_apply, empty)
}

// ===========================================================================
// PyO3 Entry Points (Combined from both files)
// ===========================================================================

// ---------------------------------------------------------------------------
// Lambda 621 PyO3 Entry Points
// ---------------------------------------------------------------------------

/// Evaluate the full Lambda 621 pipeline: graph reachability, ancestor query,
/// and non-finitary aggregation. Returns a `RecursiveQueryVerdict` with
/// all sub-verdicts, or raises on engine failure.
#[pyfunction]
pub fn evaluate_recursive_query_initial_algebras() -> PyResult<RecursiveQueryVerdict> {
    run_full_evaluation_621()
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Engine failure: {}", e)))
}

/// Quick check: does the graph reachability example terminate with a
/// finitary endofunctor? Returns (stabilized, fixed_point_cardinality, fan_in_bound).
#[pyfunction]
pub fn check_graph_reachability_terminates() -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_graph_reachability();
    let chain = compute_kleene_chain(&functor, &empty, 100)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((
        chain.stabilized,
        chain.fixed_point.cardinality(),
        finitary.bound_estimate,
    ))
}

/// Quick check: does the ancestor query example terminate? Returns
/// (stabilized, fixed_point_cardinality, fan_in_bound).
#[pyfunction]
pub fn check_ancestor_query_terminates() -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_ancestor_query();
    let chain = compute_kleene_chain(&functor, &empty, 100)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((
        chain.stabilized,
        chain.fixed_point.cardinality(),
        finitary.bound_estimate,
    ))
}

/// Quick check: does the non-finitary example fail to terminate within
/// a bounded iteration count? Returns (stabilized, iterations_used, fan_in_bound).
#[pyfunction]
pub fn check_non_finitary_diverges(
    max_iterations: usize,
) -> PyResult<(bool, usize, Option<usize>)> {
    let (functor, empty) = build_non_finitary_example();
    let chain = compute_kleene_chain(&functor, &empty, max_iterations)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("Chain error: {}", e)))?;
    let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Test input error: {}", e))
    })?;
    let finitary = check_finitary(&functor, &test_inputs);
    Ok((chain.stabilized, chain.iterations, finitary.bound_estimate))
}

// ---------------------------------------------------------------------------
// Lambda 593 PyO3 Entry Points
// ---------------------------------------------------------------------------

/// Checks whether an endofunctor's iterative chain converges to a fixed point.
/// Accepts a JSON array of cardinalities and returns (converged, iteration_index).
#[pyfunction]
pub fn check_fixed_point_convergence(chain_cardinalities_json: &str) -> (bool, usize) {
    let cardinalities: Vec<usize> = match serde_json::from_str(chain_cardinalities_json) {
        Ok(v) => v,
        Err(_) => return (false, 0),
    };

    for i in 1..cardinalities.len() {
        if cardinalities[i] == cardinalities[i - 1] {
            return (true, i);
        }
    }

    (false, cardinalities.len())
}

/// Full evaluation: prove recursive CTE = initial algebra of query endofunctor.
///
/// Test 1: Graph reachability (transitive closure) -- canonical recursive CTE,
///   omega-continuous, initial algebra exists with 7 rows.
/// Test 2: Non-monotone step (negation) -- obstruction detected.
/// Catamorphism hypothesis verified via incremental vs fold comparison.
#[pyfunction]
pub fn evaluate_recursive_cte_initial_algebra() -> RecursiveCTEVerdict {
    // --- Test 1: Reachability ---
    let (reach_functor, reach_empty) = build_reachability_functor();

    // Build omega-chain for continuity check
    let mut reach_chain: Vec<Relation> = vec![reach_empty.clone()];
    let mut current = reach_empty.clone();
    for _ in 0..5 {
        current = reach_functor(&current);
        reach_chain.push(current.clone());
    }

    let continuity = check_omega_continuity(&reach_functor, &reach_chain);

    if continuity.status != ContinuityStatus::OmegaContinuous {
        return RecursiveCTEVerdict {
            theorem_holds: false,
            continuity_status: continuity.status.name().to_string(),
            monotonicity_violations: continuity.monotonicity_violations,
            initial_algebra_iterations: 0,
            initial_algebra_cardinality: 0,
            all_hypotheses_confirmed: false,
            obstruction_detected: false,
        };
    }

    // Compute initial algebra (least fixed point)
    let initial = match compute_initial_algebra(&reach_functor, reach_empty.clone(), 100) {
        Ok(ia) => ia,
        Err(_) => {
            return RecursiveCTEVerdict {
                theorem_holds: false,
                continuity_status: "OMEGA_CONTINUOUS".into(),
                monotonicity_violations: 0,
                initial_algebra_iterations: 0,
                initial_algebra_cardinality: 0,
                all_hypotheses_confirmed: false,
                obstruction_detected: false,
            };
        }
    };

    // Verify: transitive closure of {1->2, 2->3, 3->4, 1->5} = 7 paths
    let expected_cardinality = 7;
    let cardinality_correct = initial.carrier.cardinality() == expected_cardinality;

    // Consuming algebra 1: filter paths starting from node 1
    let filter_src_1 = |rel: &Relation| -> Relation {
        let rows: BTreeSet<Row> = rel
            .rows
            .iter()
            .filter(|r| r.get("src") == Some(1))
            .cloned()
            .collect();
        Relation {
            columns: rel.columns.clone(),
            rows,
        }
    };

    let cata_1_result_rel = filter_src_1(&initial.carrier);

    // Consuming algebra 2: project distinct destinations
    let project_dst = |rel: &Relation| -> Relation {
        let mut seen: HashSet<i64> = HashSet::new();
        let mut rows = BTreeSet::new();
        for r in &rel.rows {
            if let Some(dst) = r.get("dst") {
                if seen.insert(dst) {
                    rows.insert(Row::from_pairs(vec![("dst", dst)]));
                }
            }
        }
        Relation {
            columns: vec!["dst".to_string()],
            rows,
        }
    };

    let cata_2_result_rel = project_dst(&initial.carrier);

    // Verify catamorphism hypotheses
    let hyp_1 = verify_catamorphism_hypothesis(
        &reach_functor,
        &filter_src_1,
        &reach_empty,
        &initial,
        &cata_1_result_rel,
    );
    let hyp_2 = verify_catamorphism_hypothesis(
        &reach_functor,
        &project_dst,
        &reach_empty,
        &initial,
        &cata_2_result_rel,
    );

    // --- Test 2: Non-monotone obstruction ---
    let (nm_functor, nm_empty) = build_non_monotone_functor();
    let mut nm_chain: Vec<Relation> = vec![nm_empty.clone()];
    let mut nm_current = nm_empty;
    for _ in 0..5 {
        nm_current = nm_functor(&nm_current);
        nm_chain.push(nm_current.clone());
    }

    let nm_continuity = check_omega_continuity(&nm_functor, &nm_chain);
    let obstruction_detected = nm_continuity.status == ContinuityStatus::NonMonotone;

    let all_confirmed = cardinality_correct && hyp_1 && hyp_2;

    RecursiveCTEVerdict {
        theorem_holds: all_confirmed,
        continuity_status: continuity.status.name().to_string(),
        monotonicity_violations: continuity.monotonicity_violations,
        initial_algebra_iterations: initial.iterations,
        initial_algebra_cardinality: initial.carrier.cardinality(),
        all_hypotheses_confirmed: all_confirmed,
        obstruction_detected,
    }
}

// ===========================================================================
// TESTS (Combined from both files)
// ===========================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // =========================================================================
    // Lambda 621 Tests
    // =========================================================================

    // -- Row / Relation basics (Lambda 621) --

    #[test]
    fn test_row_from_map_and_get() {
        let row = make_row(&[("src", 1), ("dst", 2)]);
        assert_eq!(row.get("src"), Some(1));
        assert_eq!(row.get("dst"), Some(2));
        assert_eq!(row.get("missing"), None);
    }

    #[test]
    fn test_relation_union() {
        let cols = vec!["a".to_string()];
        let r1 = Relation {
            columns: cols.clone(),
            rows: [make_row(&[("a", 1)])].into_iter().collect(),
        };
        let r2 = Relation {
            columns: cols.clone(),
            rows: [make_row(&[("a", 2)])].into_iter().collect(),
        };
        let u = r1.union(&r2).expect("union should succeed");
        assert_eq!(u.cardinality(), 2);
    }

    #[test]
    fn test_relation_union_schema_mismatch() {
        let r1 = Relation::empty(vec!["a".to_string()]);
        let r2 = Relation::empty(vec!["b".to_string()]);
        assert!(r1.union(&r2).is_err());
    }

    // -- Graph reachability (Lambda 621) --

    #[test]
    fn test_graph_reachability_terminates() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");

        assert!(chain.stabilized, "Graph reachability must terminate");
        // 5 direct edges + transitive: 1->3, 1->4, 2->4, 2->5, 3->5 = 10 total
        assert_eq!(
            chain.fixed_point.cardinality(),
            10,
            "Expected 10 reachable pairs"
        );
    }

    #[test]
    fn test_graph_reachability_is_finitary() {
        let (functor, empty) = build_graph_reachability();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(verdict.status, FinitaryStatus::Finitary);
        // Fan-in should be 1 (each output depends on exactly one input row)
        assert!(
            verdict.bound_estimate.unwrap_or(0) <= 1,
            "Graph reachability fan-in should be <= 1, got {:?}",
            verdict.bound_estimate,
        );
    }

    #[test]
    fn test_graph_reachability_least_fixed_point() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");
        assert!(chain.stabilized);
        let lfp = verify_least_fixed_point(&functor, &chain.fixed_point)
            .expect("lfp check should succeed");
        assert!(
            lfp.is_least,
            "The Kleene chain result must be the least fixed point"
        );
        assert_eq!(lfp.removable_rows, 0);
    }

    // -- Ancestor query (Lambda 621) --

    #[test]
    fn test_ancestor_query_terminates() {
        let (functor, empty) = build_ancestor_query();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");

        assert!(chain.stabilized, "Ancestor query must terminate");
        // Direct: (2,1), (3,2), (4,3). Transitive: (3,1), (4,2), (4,1). Total: 6
        assert_eq!(
            chain.fixed_point.cardinality(),
            6,
            "Expected 6 ancestor pairs"
        );
    }

    #[test]
    fn test_ancestor_query_is_finitary() {
        let (functor, empty) = build_ancestor_query();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(verdict.status, FinitaryStatus::Finitary);
    }

    #[test]
    fn test_ancestor_least_fixed_point() {
        let (functor, empty) = build_ancestor_query();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain should succeed");
        assert!(chain.stabilized);
        let lfp = verify_least_fixed_point(&functor, &chain.fixed_point)
            .expect("lfp check should succeed");
        assert!(lfp.is_least);
    }

    // -- Non-finitary example (Lambda 621) --

    #[test]
    fn test_non_finitary_does_not_stabilize() {
        let (functor, empty) = build_non_finitary_example();
        let chain = compute_kleene_chain(&functor, &empty, 15).expect("chain should succeed");

        assert!(
            !chain.stabilized,
            "Non-finitary example should NOT stabilize within 15 iterations"
        );
        assert_eq!(chain.iterations, 15);
    }

    #[test]
    fn test_non_finitary_classified_correctly() {
        let (functor, empty) = build_non_finitary_example();
        let test_inputs =
            build_finitary_test_inputs(&functor, &empty, 8).expect("test inputs should build");
        let verdict = check_finitary(&functor, &test_inputs);
        assert_eq!(
            verdict.status,
            FinitaryStatus::NonFinitary,
            "Aggregation-based step must be classified as non-finitary"
        );
        assert!(verdict.bound_estimate.is_none());
    }

    // -- Termination equivalence (Lambda 621) --

    #[test]
    fn test_termination_equivalence_finitary_case() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain ok");
        let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).expect("inputs ok");
        let fin_verdict = check_finitary(&functor, &test_inputs);
        let term = verify_termination_equivalence(&fin_verdict, chain.stabilized, chain.iterations);

        assert!(
            term.equivalence_holds,
            "finitary + stabilized => equivalence holds"
        );
        assert_eq!(term.h1_tear, 0.0);
    }

    #[test]
    fn test_termination_equivalence_non_finitary_case() {
        let (functor, empty) = build_non_finitary_example();
        let chain = compute_kleene_chain(&functor, &empty, 15).expect("chain ok");
        let test_inputs = build_finitary_test_inputs(&functor, &empty, 8).expect("inputs ok");
        let fin_verdict = check_finitary(&functor, &test_inputs);
        let term = verify_termination_equivalence(&fin_verdict, chain.stabilized, chain.iterations);

        assert!(
            term.equivalence_holds,
            "non-finitary + non-stabilized => equivalence holds (contrapositive)"
        );
        assert_eq!(term.h1_tear, 0.0);
    }

    // -- Full engine evaluation (Lambda 621) --

    #[test]
    fn test_full_evaluation_621_succeeds() {
        let verdict = run_full_evaluation_621().expect("Full evaluation should succeed");

        assert!(verdict.all_equivalences_hold, "All equivalences must hold");
        assert!(
            verdict.all_least_fp_confirmed,
            "All least FP must be confirmed"
        );
        assert_eq!(verdict.examples.len(), 3);
        assert_eq!(verdict.h1_tear, 0.0);
    }

    #[test]
    fn test_full_evaluation_example_names() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let names: Vec<&str> = verdict.examples.iter().map(|e| e.name.as_str()).collect();
        assert_eq!(
            names,
            vec![
                "graph_reachability",
                "ancestor_query",
                "non_finitary_aggregation"
            ],
        );
    }

    #[test]
    fn test_full_evaluation_chain_cardinalities_reachability() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let reach = &verdict.examples[0];
        // Chain: 0 (empty), 5 (base edges), then growing toward 10
        assert!(
            reach.chain_result.chain_cardinalities.len() >= 2,
            "Chain should have at least 2 entries"
        );
        // First entry is 0 (empty), last stabilized entry should be 10
        assert_eq!(reach.chain_result.chain_cardinalities[0], 0);
        assert_eq!(reach.chain_result.fixed_point_cardinality, 10);
    }

    #[test]
    fn test_full_evaluation_chain_cardinalities_ancestor() {
        let verdict = run_full_evaluation_621().expect("evaluation ok");
        let anc = &verdict.examples[1];
        assert_eq!(anc.chain_result.fixed_point_cardinality, 6);
    }

    // -- Kleene chain monotonicity (Lambda 621) --

    #[test]
    fn test_kleene_chain_monotone_reachability() {
        let (functor, empty) = build_graph_reachability();
        let chain = compute_kleene_chain(&functor, &empty, 100).expect("chain ok");
        // Cardinalities should be non-decreasing
        for i in 1..chain.chain_cardinalities.len() {
            assert!(
                chain.chain_cardinalities[i] >= chain.chain_cardinalities[i - 1],
                "Kleene chain must be monotone: step {} ({}) >= step {} ({})",
                i,
                chain.chain_cardinalities[i],
                i - 1,
                chain.chain_cardinalities[i - 1],
            );
        }
    }

    // -- Edge cases (Lambda 621) --

    #[test]
    fn test_empty_relation_cardinality() {
        let r = Relation::empty(vec!["x".to_string()]);
        assert_eq!(r.cardinality(), 0);
    }

    #[test]
    fn test_finitary_check_no_inputs() {
        let (functor, _) = build_graph_reachability();
        let verdict = check_finitary(&functor, &[]);
        assert_eq!(verdict.status, FinitaryStatus::Inconclusive);
    }

    // -- PyO3 entry point smoke tests (Lambda 621) --

    #[test]
    fn test_pyfunction_graph_reachability() {
        let (stabilized, fp_card, bound) =
            check_graph_reachability_terminates().expect("pyfunction ok");
        assert!(stabilized);
        assert_eq!(fp_card, 10);
        assert!(bound.unwrap_or(0) <= 1);
    }

    #[test]
    fn test_pyfunction_ancestor_query() {
        let (stabilized, fp_card, bound) =
            check_ancestor_query_terminates().expect("pyfunction ok");
        assert!(stabilized);
        assert_eq!(fp_card, 6);
        assert!(bound.unwrap_or(0) <= 1);
    }

    #[test]
    fn test_pyfunction_non_finitary() {
        let (stabilized, iters, bound) = check_non_finitary_diverges(15).expect("pyfunction ok");
        assert!(!stabilized);
        assert_eq!(iters, 15);
        assert!(bound.is_none());
    }

    #[test]
    fn test_pyfunction_full_evaluation_621() {
        let verdict = evaluate_recursive_query_initial_algebras().expect("pyfunction ok");
        assert!(verdict.all_equivalences_hold);
        assert!(verdict.all_least_fp_confirmed);
        assert_eq!(verdict.h1_tear, 0.0);
    }

    // =========================================================================
    // Lambda 593 Tests
    // =========================================================================

    #[test]
    fn row_construction_and_lookup() {
        let r = Row::from_pairs(vec![("src", 1), ("dst", 2)]);
        assert_eq!(r.get("src"), Some(1));
        assert_eq!(r.get("dst"), Some(2));
        assert_eq!(r.get("missing"), None);
    }

    #[test]
    fn relation_union_593() {
        let r1 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 1)]));
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s
            },
        };
        let r2 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s.insert(Row::from_pairs(vec![("x", 3)]));
                s
            },
        };
        let u = r1.union_infallible(&r2);
        assert_eq!(u.cardinality(), 3);
    }

    #[test]
    fn relation_difference() {
        let r1 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 1)]));
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s.insert(Row::from_pairs(vec![("x", 3)]));
                s
            },
        };
        let r2 = Relation {
            columns: vec!["x".into()],
            rows: {
                let mut s = BTreeSet::new();
                s.insert(Row::from_pairs(vec![("x", 2)]));
                s
            },
        };
        let d = r1.difference(&r2);
        assert_eq!(d.cardinality(), 2);
    }

    #[test]
    fn reachability_fixed_point() {
        let (functor, empty) = build_reachability_functor();
        let result = compute_initial_algebra(&functor, empty, 100);
        assert!(result.is_ok(), "Reachability must converge");
        let ia = result.unwrap();
        assert!(ia.is_fixed_point);
        // Transitive closure of {1->2, 2->3, 3->4, 1->5}:
        // Direct: 1->2, 2->3, 3->4, 1->5
        // Two-hop: 1->3, 2->4
        // Three-hop: 1->4
        // Total: 7
        assert_eq!(
            ia.carrier.cardinality(),
            7,
            "Transitive closure must have 7 paths"
        );
    }

    #[test]
    fn reachability_omega_continuous() {
        let (functor, empty) = build_reachability_functor();
        let mut chain = vec![empty.clone()];
        let mut current = empty;
        for _ in 0..5 {
            current = functor(&current);
            chain.push(current.clone());
        }
        let verdict = check_omega_continuity(&functor, &chain);
        assert_eq!(verdict.status, ContinuityStatus::OmegaContinuous);
        assert_eq!(verdict.monotonicity_violations, 0);
    }

    #[test]
    fn non_monotone_obstruction() {
        let (functor, empty) = build_non_monotone_functor();
        let mut chain = vec![empty.clone()];
        let mut current = empty;
        for _ in 0..5 {
            current = functor(&current);
            chain.push(current.clone());
        }
        let verdict = check_omega_continuity(&functor, &chain);
        assert_eq!(
            verdict.status,
            ContinuityStatus::NonMonotone,
            "Non-monotone step must fail omega-continuity check"
        );
        assert!(verdict.monotonicity_violations > 0);
    }

    #[test]
    fn catamorphism_filter_src_1() {
        let (functor, empty) = build_reachability_functor();
        let ia = compute_initial_algebra(&functor, empty, 100).unwrap();

        let filter = |rel: &Relation| -> Relation {
            let rows: BTreeSet<Row> = rel
                .rows
                .iter()
                .filter(|r| r.get("src") == Some(1))
                .cloned()
                .collect();
            Relation {
                columns: rel.columns.clone(),
                rows,
            }
        };

        let result = filter(&ia.carrier);
        // Paths from node 1: 1->2, 1->3, 1->4, 1->5
        assert_eq!(result.cardinality(), 4, "Node 1 reaches 4 destinations");
    }

    #[test]
    fn catamorphism_project_dst() {
        let (functor, empty) = build_reachability_functor();
        let ia = compute_initial_algebra(&functor, empty, 100).unwrap();

        let mut seen = HashSet::new();
        let mut rows = BTreeSet::new();
        for r in &ia.carrier.rows {
            if let Some(dst) = r.get("dst") {
                if seen.insert(dst) {
                    rows.insert(Row::from_pairs(vec![("dst", dst)]));
                }
            }
        }
        // Distinct destinations: 2, 3, 4, 5
        assert_eq!(rows.len(), 4, "There are 4 distinct destinations");
    }

    #[test]
    fn fixed_point_convergence_check() {
        let (converged, iters) = check_fixed_point_convergence("[0, 4, 6, 7, 7]");
        assert!(converged, "Chain must converge");
        assert_eq!(iters, 4, "Converges at index 4");
    }

    #[test]
    fn fixed_point_no_convergence() {
        let (converged, _) = check_fixed_point_convergence("[0, 1, 2, 3, 4]");
        assert!(!converged, "Strictly increasing chain does not converge");
    }

    #[test]
    fn full_evaluation_593_theorem_holds() {
        let verdict = evaluate_recursive_cte_initial_algebra();
        assert!(
            verdict.theorem_holds,
            "Theorem must hold: recursive CTE is the initial algebra catamorphism"
        );
        assert!(verdict.all_hypotheses_confirmed);
        assert_eq!(verdict.continuity_status, "OMEGA_CONTINUOUS");
        assert_eq!(verdict.monotonicity_violations, 0);
        assert_eq!(verdict.initial_algebra_cardinality, 7);
        assert!(
            verdict.obstruction_detected,
            "Non-monotone obstruction must be detected"
        );
    }

    #[test]
    fn empty_relation_properties() {
        let empty = Relation::empty_from_strs(vec!["a", "b"]);
        assert_eq!(empty.cardinality(), 0);
        assert!(empty.is_subset_of(&empty));
    }
}
