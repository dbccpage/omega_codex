//! The FD chase for join-dependency implication, lossless-join checks and
//! chase confluence over rule orders. AuthorityEffect: None.
//!
//! Budget exhaustion stays `BudgetUnknown`, never a proof of non-implication.

use super::pyrepr::set_repr;
use super::relational::{Attrs, Fd, Schema};
use super::{Outcome, Refusal};
use std::collections::{BTreeMap, BTreeSet};

/// Rule orders the confluence check enumerates at most (8! orders).
pub const MAX_CONFLUENCE_RULES: usize = 8;

pub type Row = BTreeMap<String, String>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseStep {
    pub step_number: usize,
    pub fd_applied: Fd,
    pub rows_matched: (usize, usize),
    pub attribute_equated: String,
    pub old_symbol: String,
    pub new_symbol: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChaseResult {
    pub is_implied: Option<bool>,
    pub heading: Vec<String>,
    pub components: Vec<Vec<String>>,
    pub steps: Vec<ChaseStep>,
    pub initial_tableau: Vec<Row>,
    pub final_tableau: Vec<Row>,
    pub distinguished_row_index: Option<usize>,
    pub spurious_tuple_witness: Option<Row>,
    pub status: &'static str,
}

#[derive(Debug, Clone)]
pub struct ChaseOptions {
    pub candidate_keys: Option<Vec<Attrs>>,
    pub max_iterations: i64,
    pub early_exit: bool,
}

impl Default for ChaseOptions {
    fn default() -> Self {
        Self {
            candidate_keys: None,
            max_iterations: 1000,
            early_exit: true,
        }
    }
}

struct State {
    heading: Vec<String>,
    heading_set: Attrs,
    components: Vec<Vec<String>>,
    dependencies: Vec<Fd>,
    tableau: Vec<Row>,
    steps: Vec<ChaseStep>,
}

fn distinguished(tableau: &[Row], heading: &[String]) -> Option<usize> {
    tableau
        .iter()
        .position(|r| heading.iter().all(|a| r[a] == format!("a_{a}")))
}

fn canonical(v1: &str, v2: &str) -> (String, String) {
    if v1.starts_with("a_") {
        return (v1.to_owned(), v2.to_owned());
    }
    if v2.starts_with("a_") {
        return (v2.to_owned(), v1.to_owned());
    }
    if v1 <= v2 {
        (v1.to_owned(), v2.to_owned())
    } else {
        (v2.to_owned(), v1.to_owned())
    }
}

fn apply_pair(state: &mut State, r1: usize, r2: usize, fd_index: usize) -> bool {
    let fd = state.dependencies[fd_index].clone();
    let agrees = fd
        .determinant
        .iter()
        .filter(|a| state.heading_set.contains(*a))
        .all(|a| state.tableau[r1][a] == state.tableau[r2][a]);
    if !agrees {
        return false;
    }
    let mut applied = false;
    for attr in fd
        .dependent
        .iter()
        .filter(|a| state.heading_set.contains(*a))
    {
        let (v1, v2) = (
            state.tableau[r1][attr].clone(),
            state.tableau[r2][attr].clone(),
        );
        if v1 == v2 {
            continue;
        }
        let (new_sym, old_sym) = canonical(&v1, &v2);
        for row in state.tableau.iter_mut() {
            for col in &state.heading {
                if row[col] == old_sym {
                    row.insert(col.clone(), new_sym.clone());
                }
            }
        }
        state.steps.push(ChaseStep {
            step_number: state.steps.len() + 1,
            fd_applied: fd.clone(),
            rows_matched: (r1, r2),
            attribute_equated: attr.clone(),
            old_symbol: old_sym,
            new_symbol: new_sym,
        });
        applied = true;
    }
    applied
}

fn iterate(state: &mut State, early_exit: bool) -> (bool, Option<usize>) {
    let mut changed = false;
    let rows = state.components.len();
    for fd_index in 0..state.dependencies.len() {
        for r1 in 0..rows {
            for r2 in r1 + 1..rows {
                if !apply_pair(state, r1, r2, fd_index) {
                    continue;
                }
                changed = true;
                let dist = distinguished(&state.tableau, &state.heading);
                if early_exit && dist.is_some() {
                    return (true, dist);
                }
            }
        }
    }
    (changed, distinguished(&state.tableau, &state.heading))
}

fn result(
    state: State,
    initial: Vec<Row>,
    implied: Option<bool>,
    status: &'static str,
    dist: Option<usize>,
) -> ChaseResult {
    let witness = (status == "Reject").then(|| {
        state
            .heading
            .iter()
            .map(|a| (a.clone(), format!("a_{a}")))
            .collect()
    });
    ChaseResult {
        is_implied: implied,
        heading: state.heading,
        components: state.components,
        steps: state.steps,
        initial_tableau: initial,
        final_tableau: state.tableau,
        distinguished_row_index: dist,
        spurious_tuple_witness: witness,
        status,
    }
}

pub fn chase_join_dependency(
    heading: &Attrs,
    dependencies: &[Fd],
    components: &[Attrs],
    options: &ChaseOptions,
) -> Outcome<ChaseResult> {
    let sorted: Vec<String> = heading.iter().cloned().collect();
    let union: Attrs = components.iter().flatten().cloned().collect();
    if &union != heading {
        return Err(Refusal::new(
            "CHASE_COMPONENT_UNION",
            format!(
                "Component union {} does not match heading {}",
                set_repr(&union),
                set_repr(heading)
            ),
        ));
    }
    let mut all: Vec<Fd> = dependencies.to_vec();
    for key in options.candidate_keys.iter().flatten() {
        let dep: Attrs = heading.difference(key).cloned().collect();
        if !dep.is_empty() {
            all.push(Fd::new(key.clone(), dep)?);
        }
    }
    let tableau: Vec<Row> = components
        .iter()
        .enumerate()
        .map(|(i, comp)| {
            sorted
                .iter()
                .map(|a| {
                    let sym = if comp.contains(a) {
                        format!("a_{a}")
                    } else {
                        format!("b_{i}_{a}")
                    };
                    (a.clone(), sym)
                })
                .collect()
        })
        .collect();
    let initial = tableau.clone();
    let mut state = State {
        heading_set: heading.clone(),
        components: components
            .iter()
            .map(|c| c.iter().cloned().collect())
            .collect(),
        heading: sorted,
        dependencies: all,
        tableau,
        steps: Vec::new(),
    };
    if options.early_exit {
        if let Some(dist) = distinguished(&state.tableau, &state.heading) {
            return Ok(result(state, initial, Some(true), "Accept", Some(dist)));
        }
    }
    let mut iteration: i64 = 0;
    let mut changed = true;
    while changed && iteration < options.max_iterations {
        iteration += 1;
        let (c, dist) = iterate(&mut state, options.early_exit);
        changed = c;
        if options.early_exit && dist.is_some() {
            break;
        }
    }
    if let Some(dist) = distinguished(&state.tableau, &state.heading) {
        return Ok(result(state, initial, Some(true), "Accept", Some(dist)));
    }
    if changed || options.max_iterations <= 0 {
        return Ok(result(state, initial, None, "BudgetUnknown", None));
    }
    Ok(result(state, initial, Some(false), "Reject", None))
}

pub fn check_lossless_decomposition(
    schema: &Schema,
    subs: &[Attrs],
) -> Outcome<(bool, Option<String>)> {
    if subs.len() < 2 {
        return Ok((true, None));
    }
    let res = chase_join_dependency(
        &schema.attributes,
        &schema.dependencies,
        subs,
        &ChaseOptions::default(),
    )?;
    if res.is_implied == Some(true) {
        return Ok((true, None));
    }
    Ok((
        false,
        Some("Chase algorithm found no row with complete attribute recovery".to_owned()),
    ))
}

/// Equivalence classes of tableau cells by their symbol, sorted.
pub fn cell_partition(tableau: &[Row], heading: &Attrs) -> BTreeSet<BTreeSet<(usize, String)>> {
    let mut by_symbol: BTreeMap<&str, BTreeSet<(usize, String)>> = BTreeMap::new();
    for (r, row) in tableau.iter().enumerate() {
        for col in heading {
            by_symbol
                .entry(row[col].as_str())
                .or_default()
                .insert((r, col.clone()));
        }
    }
    by_symbol.into_values().collect()
}

fn all_orders(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![Vec::new()];
    }
    let mut out = Vec::new();
    for first in 0..n {
        for rest in all_orders(n - 1) {
            let mut order = vec![first];
            order.extend(rest.into_iter().map(|i| if i >= first { i + 1 } else { i }));
            out.push(order);
        }
    }
    out
}

pub struct Confluence {
    pub confluent: bool,
    pub orders: usize,
    pub partitions: Vec<BTreeSet<BTreeSet<(usize, String)>>>,
}

pub fn chase_confluence(
    heading: &Attrs,
    dependencies: &[Fd],
    components: &[Attrs],
    candidate_keys: Option<Vec<Attrs>>,
    permutations: Option<Vec<Vec<usize>>>,
) -> Outcome<Confluence> {
    let orders = match permutations.filter(|p| !p.is_empty()) {
        Some(given) => given,
        None => {
            if dependencies.len() > MAX_CONFLUENCE_RULES {
                return Err(Refusal::new(
                    "CHASE_PERMUTATION_BOUND",
                    format!("confluence enumerates at most {MAX_CONFLUENCE_RULES} rules"),
                ));
            }
            all_orders(dependencies.len())
        }
    };
    let options = ChaseOptions {
        candidate_keys,
        max_iterations: 1000,
        early_exit: false,
    };
    let mut verdicts = Vec::new();
    let mut partitions = Vec::new();
    for order in &orders {
        let mut ordered = Vec::with_capacity(order.len());
        for &i in order {
            let Some(fd) = dependencies.get(i) else {
                return Err(Refusal::new(
                    "CHASE_PERMUTATION_INDEX",
                    "list index out of range",
                ));
            };
            ordered.push(fd.clone());
        }
        let res = chase_join_dependency(heading, &ordered, components, &options)?;
        verdicts.push(res.is_implied);
        partitions.push(cell_partition(&res.final_tableau, heading));
    }
    let confluent = verdicts.iter().all(|v| *v == verdicts[0])
        && partitions.iter().all(|p| *p == partitions[0]);
    Ok(Confluence {
        confluent,
        orders: orders.len(),
        partitions,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn attrs(items: &[&str]) -> Attrs {
        items.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn lossless_split_is_implied() {
        let fd = Fd::new(attrs(&["B"]), attrs(&["C"])).unwrap();
        let res = chase_join_dependency(
            &attrs(&["A", "B", "C"]),
            &[fd],
            &[attrs(&["A", "B"]), attrs(&["B", "C"])],
            &ChaseOptions::default(),
        )
        .unwrap();
        assert_eq!(res.is_implied, Some(true));
        assert_eq!(res.status, "Accept");
        assert_eq!(res.steps.len(), 1);
        assert_eq!(res.steps[0].old_symbol, "b_0_C");
    }

    #[test]
    fn initially_distinguished_row_quick_exit_is_optional() {
        let heading = attrs(&["A", "B"]);
        let parts = [heading.clone(), attrs(&["A"])];
        let dependencies = [Fd::new(attrs(&["A"]), attrs(&["B"])).unwrap()];
        let early =
            chase_join_dependency(&heading, &dependencies, &parts, &ChaseOptions::default())
                .unwrap();
        assert_eq!(early.is_implied, Some(true));
        assert!(early.steps.is_empty());
        assert_eq!(early.final_tableau[1]["B"], "b_1_B");

        let full = chase_join_dependency(
            &heading,
            &dependencies,
            &parts,
            &ChaseOptions {
                early_exit: false,
                ..ChaseOptions::default()
            },
        )
        .unwrap();
        assert_eq!(full.is_implied, Some(true));
        assert_eq!(full.distinguished_row_index, Some(0));
        assert_eq!(full.final_tableau[1]["B"], "a_B");
    }

    #[test]
    fn lossy_split_is_rejected() {
        let res = chase_join_dependency(
            &attrs(&["A", "B", "C"]),
            &[],
            &[attrs(&["A", "B"]), attrs(&["B", "C"])],
            &ChaseOptions::default(),
        )
        .unwrap();
        assert_eq!(res.is_implied, Some(false));
        assert!(res.spurious_tuple_witness.is_some());
    }

    #[test]
    fn union_mismatch_refuses() {
        let err = chase_join_dependency(
            &attrs(&["A", "B"]),
            &[],
            &[attrs(&["A"])],
            &ChaseOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, "CHASE_COMPONENT_UNION");
    }

    #[test]
    fn orders_match_itertools() {
        assert_eq!(
            all_orders(3),
            vec![
                vec![0, 1, 2],
                vec![0, 2, 1],
                vec![1, 0, 2],
                vec![1, 2, 0],
                vec![2, 0, 1],
                vec![2, 1, 0]
            ]
        );
    }
}
