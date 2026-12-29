//! DER-37, TFQ-0628 — `fm/lean/WitnessedDifference/Source25PairTransport.lean`.
//! Mirrors `sumOn`, `incidence`, `fiberPush`, `matrixPush`, `State`,
//! `Relation`, `Change`, `wayRound`, `tripleLE`, `normalize`, `enabled`,
//! `identificationMap`, `carry`, `changeCount`, `stepWith`, `sourceStep`,
//! `nativeFormulaStep`, `additionPrice`, `Execution`, `execute`, and
//! `sum_congr`, `sum_zero`, `sum_add`, `sum_mul_right`, `sum_swap`,
//! `incidence_entry`, `matrix_push_is_source_fiber_sum`,
//! `matrix_operator_equals_fiber_operator`,
//! `all_declared_steps_preserved_and_reflected`,
//! `every_partial_run_and_paid_trace_preserved`.
//!
//! Provenance: new, following the Lean definitions. TFQM@e45ed2e
//! `code/rust/src/wdp/genesis_future_compression.rs` (the `Source25Change`
//! action alphabet) was consulted for the shape of the five edit cases; no
//! code is carried.
//!
//! Adaptation: Lean count tables are total functions `Nat -> Nat -> Nat`;
//! here a table is a dense `n x n` matrix read as zero outside its range, so
//! a state is represented faithfully only while its tables vanish outside
//! `n x n` (true of every state reached from such a state by these steps).
//! Counts are `u64` with checked arithmetic; an overflow is `Err`, a refused
//! event is `Ok(None)`. This is pair transport, not repair-quotient descent.

use super::finite::Res;

pub type Table = Vec<Vec<u64>>;
pub type Triple = (usize, usize, usize);

/// Lean `sumOn`, checked.
pub fn sum_on(xs: &[usize], f: impl Fn(usize) -> Res<u64>) -> Res<u64> {
    let mut total: u64 = 0;
    for &x in xs {
        total = total.checked_add(f(x)?).ok_or("sum overflow refused")?;
    }
    Ok(total)
}

fn entry(table: &Table, x: usize, y: usize) -> u64 {
    table.get(x).and_then(|row| row.get(y)).copied().unwrap_or(0)
}

/// Lean `incidence q target source`.
pub fn incidence(q: &dyn Fn(usize) -> usize, target: usize, source: usize) -> u64 {
    u64::from(q(source) == target)
}

/// Lean `fiberPush`: the source loop summing counts over endpoint fibres.
pub fn fiber_push(vertices: &[usize], q: &dyn Fn(usize) -> usize, table: &Table, i: usize, j: usize) -> Res<u64> {
    sum_on(vertices, |x| {
        sum_on(vertices, |y| Ok(if q(x) == i && q(y) == j { entry(table, x, y) } else { 0 }))
    })
}

/// Lean `matrixPush`: the entry of `(P M) P^T` in that product order.
pub fn matrix_push(vertices: &[usize], q: &dyn Fn(usize) -> usize, table: &Table, i: usize, j: usize) -> Res<u64> {
    sum_on(vertices, |y| {
        let inner = sum_on(vertices, |x| {
            incidence(q, i, x).checked_mul(entry(table, x, y)).ok_or("product overflow refused")
        })?;
        inner.checked_mul(incidence(q, j, y)).ok_or("product overflow refused")
    })
}

pub type Push = fn(&[usize], &dyn Fn(usize) -> usize, &Table, usize, usize) -> Res<u64>;

fn push_table(push: Push, old_n: usize, q: &dyn Fn(usize) -> usize, table: &Table, new_n: usize) -> Res<Table> {
    let vertices: Vec<usize> = (0..old_n).collect();
    (0..new_n)
        .map(|i| (0..new_n).map(|j| push(&vertices, q, table, i, j)).collect())
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub n: usize,
    pub r: Table,
    pub s: Table,
    pub filled: Vec<Triple>,
}

impl State {
    pub fn new(n: usize, r: Table, s: Table, filled: Vec<Triple>) -> Res<Self> {
        let square = |t: &Table| t.len() == n && t.iter().all(|row| row.len() == n);
        if !square(&r) || !square(&s) {
            return Err("count table shape refused");
        }
        Ok(Self { n, r, s, filled })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    R,
    S,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change {
    Identify(usize, usize),
    Remove(Relation, usize, usize),
    Fill(usize, usize, usize),
    AddTerm,
    AddAssertion(Relation, usize, usize),
}

fn counts(state: &State, relation: Relation) -> &Table {
    match relation {
        Relation::R => &state.r,
        Relation::S => &state.s,
    }
}

/// Lean `wayRound`: rotate a triple so that its least entry comes first.
pub fn way_round(x: usize, y: usize, z: usize) -> Triple {
    if x < y && x < z {
        (x, y, z)
    } else if y < z {
        (y, z, x)
    } else {
        (z, x, y)
    }
}

/// Lean `normalize`: duplicates erased, sorted lexicographically (`tripleLE`).
pub fn normalize(mut triples: Vec<Triple>) -> Vec<Triple> {
    triples.sort();
    triples.dedup();
    triples
}

/// Lean `enabled`.
pub fn enabled(state: &State, change: Change) -> bool {
    let n = state.n;
    match change {
        Change::Identify(x, y) => x < y && y < n,
        Change::Remove(rel, x, y) => x < n && y < n && entry(counts(state, rel), x, y) > 0,
        Change::Fill(x, y, z) => {
            x < y && x < z && y != z && y < n && z < n && !state.filled.contains(&(x, y, z))
        }
        Change::AddTerm => true,
        Change::AddAssertion(_, x, y) => x < n && y < n,
    }
}

/// Lean `identificationMap x y`.
pub fn identification_map(x: usize, y: usize, vertex: usize) -> usize {
    if vertex == y {
        x
    } else {
        vertex - usize::from(y < vertex)
    }
}

/// Lean `carry`.
pub fn carry(q: &dyn Fn(usize) -> usize, filled: &[Triple]) -> Vec<Triple> {
    normalize(
        filled
            .iter()
            .filter_map(|&(t0, t1, t2)| {
                let (a, b, c) = (q(t0), q(t1), q(t2));
                (a != b && b != c && c != a).then(|| way_round(a, b, c))
            })
            .collect(),
    )
}

fn change_count(table: &Table, x: usize, y: usize, remove: bool) -> Res<Table> {
    let mut out = table.clone();
    let cell = out.get_mut(x).and_then(|row| row.get_mut(y)).ok_or("count cell outside table refused")?;
    *cell = if remove { cell.checked_sub(1) } else { cell.checked_add(1) }.ok_or("count overflow refused")?;
    Ok(out)
}

/// Lean `stepWith push`: the five declared edit cases over a pair-transport
/// implementation. `Ok(None)` is a refused event.
pub fn step_with(push: Push, state: &State, change: Change) -> Res<Option<State>> {
    if !enabled(state, change) {
        return Ok(None);
    }
    let n = state.n;
    let next = match change {
        Change::Identify(x, y) => {
            let q = move |v: usize| identification_map(x, y, v);
            State {
                n: n - 1,
                r: push_table(push, n, &q, &state.r, n - 1)?,
                s: push_table(push, n, &q, &state.s, n - 1)?,
                filled: carry(&q, &state.filled),
            }
        }
        Change::AddTerm => {
            let id = |v: usize| v;
            let grown = n.checked_add(1).ok_or("term count overflow refused")?;
            State {
                n: grown,
                r: push_table(push, n, &id, &state.r, grown)?,
                s: push_table(push, n, &id, &state.s, grown)?,
                filled: state.filled.clone(),
            }
        }
        Change::Fill(x, y, z) => {
            let mut filled = state.filled.clone();
            filled.push((x, y, z));
            State { filled: normalize(filled), ..state.clone() }
        }
        Change::Remove(rel, x, y) | Change::AddAssertion(rel, x, y) => {
            let remove = matches!(change, Change::Remove(..));
            match rel {
                Relation::R => State { r: change_count(&state.r, x, y, remove)?, ..state.clone() },
                Relation::S => State { s: change_count(&state.s, x, y, remove)?, ..state.clone() },
            }
        }
    };
    Ok(Some(next))
}

/// Lean `sourceStep`.
pub fn source_step(state: &State, change: Change) -> Res<Option<State>> {
    step_with(fiber_push, state, change)
}

/// Lean `nativeFormulaStep`.
pub fn native_formula_step(state: &State, change: Change) -> Res<Option<State>> {
    step_with(matrix_push, state, change)
}

/// Lean `additionPrice`: (term additions, assertion additions).
pub fn addition_price(change: Change) -> (u64, u64) {
    match change {
        Change::AddTerm => (1, 0),
        Change::AddAssertion(..) => (0, 1),
        _ => (0, 0),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Execution {
    pub last: State,
    pub states: Vec<State>,
    pub occurrences: Vec<Change>,
    pub term_additions: u64,
    pub assertion_additions: u64,
}

/// Lean `execute`: a refused event aborts the partial run (`Ok(None)`); it is
/// never an admitted no-op. Every intermediate state, every occurrence and
/// both addition prices are retained.
pub fn execute(push: Push, initial: &State, events: &[Change]) -> Res<Option<Execution>> {
    let mut run = Execution {
        last: initial.clone(),
        states: vec![initial.clone()],
        occurrences: Vec::new(),
        term_additions: 0,
        assertion_additions: 0,
    };
    for &change in events {
        let Some(after) = step_with(push, &run.last, change)? else { return Ok(None) };
        let (terms, assertions) = addition_price(change);
        run.term_additions = run.term_additions.checked_add(terms).ok_or("price overflow refused")?;
        run.assertion_additions =
            run.assertion_additions.checked_add(assertions).ok_or("price overflow refused")?;
        run.states.push(after.clone());
        run.occurrences.push(change);
        run.last = after;
    }
    Ok(Some(run))
}
