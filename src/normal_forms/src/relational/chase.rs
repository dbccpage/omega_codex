//! Relational FD chase with full fixpoint option (`early_exit = false`) and
//! canonical cell-partition comparison (`NF-04`).
//!
//! Enforces `RULE_NORMAL_FORMS_CHASE_001`: confluence comparisons run to full
//! fixpoint (`ChaseOptions::full()`, `early_exit: false`). Budget exhaustion
//! emits `ChaseStatus::BudgetUnknown` (`is_implied = None`), never a false
//! non-implication.
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use super::schema::{union_all, AttrSet, FunctionalDependency, RelationalError};

/// One row of the chase tableau: attribute name to symbolic value.
pub type TableauRow = BTreeMap<String, String>;

/// Terminal status of the chase.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChaseStatus {
    Accept,
    Reject,
    BudgetUnknown,
}

/// One substitution step performed by the chase.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseStep {
    pub step_number: usize,
    pub fd_applied: FunctionalDependency,
    pub rows_matched: (usize, usize),
    pub attribute_equated: String,
    pub old_symbol: String,
    pub new_symbol: String,
}

/// Configuration for [`chase_join_dependency`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseOptions {
    pub candidate_keys: Option<Vec<AttrSet>>,
    pub max_iterations: usize,
    pub early_exit: bool,
}

impl Default for ChaseOptions {
    fn default() -> Self {
        Self {
            candidate_keys: None,
            max_iterations: 1000,
            early_exit: false,
        }
    }
}

impl ChaseOptions {
    /// Full fixpoint chase (`early_exit = false`).
    pub fn full() -> Self {
        Self {
            early_exit: false,
            ..Self::default()
        }
    }
}

/// Result of running the chase tableau on a decomposition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseResult {
    pub is_implied: Option<bool>,
    pub status: ChaseStatus,
    pub heading: Vec<String>,
    pub components: Vec<Vec<String>>,
    pub steps: Vec<ChaseStep>,
    pub initial_tableau: Vec<TableauRow>,
    pub final_tableau: Vec<TableauRow>,
    pub distinguished_row_index: Option<usize>,
    pub spurious_tuple_witness: Option<TableauRow>,
}

fn find_distinguished_row(tableau: &[TableauRow], heading: &[String]) -> Option<usize> {
    tableau
        .iter()
        .position(|r| heading.iter().all(|a| r.get(a).map(String::as_str) == Some(&format!("a_{a}"))))
}

fn choose_canonical_symbol(v1: &str, v2: &str) -> (String, String) {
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

fn substitute_symbol(tableau: &mut [TableauRow], heading: &[String], old: &str, new: &str) {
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

struct TableauSeed {
    sorted_attrs: Vec<String>,
    comps: Vec<Vec<String>>,
    all_fds: Vec<FunctionalDependency>,
    tableau: Vec<TableauRow>,
}

fn seed_tableau(
    heading: &AttrSet,
    components: &[AttrSet],
    dependencies: &[FunctionalDependency],
    candidate_keys: Option<&[AttrSet]>,
) -> Result<TableauSeed, RelationalError> {
    let sorted_attrs: Vec<String> = heading.iter().cloned().collect();
    let comps: Vec<Vec<String>> = components
        .iter()
        .map(|c| c.iter().cloned().collect())
        .collect();
    let mut all_fds = dependencies.to_vec();
    if let Some(keys) = candidate_keys {
        for k in keys {
            let dep: AttrSet = heading.difference(k).cloned().collect();
            if !dep.is_empty() {
                all_fds.push(FunctionalDependency::new(k.clone(), dep)?);
            }
        }
    }
    let mut tableau = Vec::with_capacity(components.len());
    for (i, comp) in components.iter().enumerate() {
        let row: TableauRow = sorted_attrs
            .iter()
            .map(|a| {
                let sym = if comp.contains(a) {
                    format!("a_{a}")
                } else {
                    format!("b_{i}_{a}")
                };
                (a.clone(), sym)
            })
            .collect();
        tableau.push(row);
    }
    Ok(TableauSeed {
        sorted_attrs,
        comps,
        all_fds,
        tableau,
    })
}

fn apply_fd_pair(
    tableau: &mut [TableauRow],
    heading: &[String],
    heading_set: &AttrSet,
    r1: usize,
    r2: usize,
    fd: &FunctionalDependency,
    steps: &mut Vec<ChaseStep>,
) -> bool {
    let agree = fd
        .determinant
        .iter()
        .filter(|a| heading_set.contains(*a))
        .all(|a| tableau[r1].get(a) == tableau[r2].get(a));
    if !agree {
        return false;
    }
    let mut applied = false;
    let targets: Vec<String> = fd.dependent.intersection(heading_set).cloned().collect();
    for dep_attr in targets {
        let v1 = tableau[r1].get(&dep_attr).cloned().unwrap_or_default();
        let v2 = tableau[r2].get(&dep_attr).cloned().unwrap_or_default();
        if v1 == v2 {
            continue;
        }
        let (new_sym, old_sym) = choose_canonical_symbol(&v1, &v2);
        substitute_symbol(tableau, heading, &old_sym, &new_sym);
        steps.push(ChaseStep {
            step_number: steps.len() + 1,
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

/// Runs the relational FD chase on `(heading, components)` under `dependencies`.
pub fn chase_join_dependency(
    heading: &AttrSet,
    dependencies: &[FunctionalDependency],
    components: &[AttrSet],
    options: &ChaseOptions,
) -> Result<ChaseResult, RelationalError> {
    if heading.is_empty() {
        return Err(RelationalError::EmptyHeading);
    }
    if components.len() < 2 {
        return Err(RelationalError::TooFewComponents);
    }
    let union = union_all(components);
    if &union != heading {
        return Err(RelationalError::ComponentUnionMismatch {
            union,
            heading: heading.clone(),
        });
    }

    let keys = options.candidate_keys.as_deref().filter(|k| !k.is_empty());
    let TableauSeed {
        sorted_attrs,
        comps,
        all_fds,
        mut tableau,
    } = seed_tableau(heading, components, dependencies, keys)?;
    let initial_tableau = tableau.clone();
    let mut steps = Vec::new();

    if let Some(d) = find_distinguished_row(&tableau, &sorted_attrs) {
        if options.early_exit || all_fds.is_empty() {
            return Ok(ChaseResult {
                is_implied: Some(true),
                status: ChaseStatus::Accept,
                heading: sorted_attrs,
                components: comps,
                steps,
                initial_tableau,
                final_tableau: tableau,
                distinguished_row_index: Some(d),
                spurious_tuple_witness: None,
            });
        }
    }

    if options.max_iterations == 0 {
        return Ok(ChaseResult {
            is_implied: None,
            status: ChaseStatus::BudgetUnknown,
            heading: sorted_attrs,
            components: comps,
            steps,
            initial_tableau,
            final_tableau: tableau,
            distinguished_row_index: None,
            spurious_tuple_witness: None,
        });
    }

    let mut iterations = 0usize;
    let mut changed = true;
    while changed && iterations < options.max_iterations {
        iterations += 1;
        changed = false;
        let row_count = tableau.len();
        for fd in &all_fds {
            for r1 in 0..row_count {
                for r2 in (r1 + 1)..row_count {
                    if apply_fd_pair(
                        &mut tableau,
                        &sorted_attrs,
                        heading,
                        r1,
                        r2,
                        fd,
                        &mut steps,
                    ) {
                        changed = true;
                        if options.early_exit
                            && find_distinguished_row(&tableau, &sorted_attrs).is_some()
                        {
                            changed = false;
                            break;
                        }
                    }
                }
                if options.early_exit
                    && find_distinguished_row(&tableau, &sorted_attrs).is_some()
                {
                    break;
                }
            }
            if options.early_exit && find_distinguished_row(&tableau, &sorted_attrs).is_some() {
                break;
            }
        }
    }

    if let Some(d) = find_distinguished_row(&tableau, &sorted_attrs) {
        return Ok(ChaseResult {
            is_implied: Some(true),
            status: ChaseStatus::Accept,
            heading: sorted_attrs,
            components: comps,
            steps,
            initial_tableau,
            final_tableau: tableau,
            distinguished_row_index: Some(d),
            spurious_tuple_witness: None,
        });
    }

    if changed {
        return Ok(ChaseResult {
            is_implied: None,
            status: ChaseStatus::BudgetUnknown,
            heading: sorted_attrs,
            components: comps,
            steps,
            initial_tableau,
            final_tableau: tableau,
            distinguished_row_index: None,
            spurious_tuple_witness: None,
        });
    }

    let witness: TableauRow = sorted_attrs
        .iter()
        .map(|a| (a.clone(), format!("a_{a}")))
        .collect();
    Ok(ChaseResult {
        is_implied: Some(false),
        status: ChaseStatus::Reject,
        heading: sorted_attrs,
        components: comps,
        steps,
        initial_tableau,
        final_tableau: tableau,
        distinguished_row_index: None,
        spurious_tuple_witness: Some(witness),
    })
}

/// Canonical cell-coordinate equivalence partition of a chase tableau (symbol-name invariant).
pub fn tableau_cell_partition(
    tableau: &[TableauRow],
    heading: &[String],
) -> BTreeSet<BTreeSet<(usize, String)>> {
    let mut by_sym: BTreeMap<String, BTreeSet<(usize, String)>> = BTreeMap::new();
    for (r, row) in tableau.iter().enumerate() {
        for col in heading {
            if let Some(sym) = row.get(col) {
                by_sym
                    .entry(sym.clone())
                    .or_default()
                    .insert((r, col.clone()));
            }
        }
    }
    by_sym.into_values().collect()
}
