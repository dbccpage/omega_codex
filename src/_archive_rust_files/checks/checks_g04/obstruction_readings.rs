//! Finite computation: two readings of an obstructed change on a one-relation change system
//! (M1 local cause, M2 outcome), the refuse and perform closures, and the written-versus-class
//! census. Port of the former `scripts/check_obstruction_readings_census.py`.
//!
//! Objects. A STATE has n terms 0..n-1, a set of asserted ordered pairs (loops allowed) and
//! either no names or two names a, b carried by terms. Two states are the same CLASS when a
//! renumbering of the terms maps one to the other; the same WRITING only when equal as
//! numbered. A CHANGE identifies terms x < y (the merged term is x, later terms move down),
//! removes an asserted pair, adds a term, or adds a pair not yet asserted.
//! M1: adding (x, x) is obstructed; identifying x, y is obstructed when (x, y) or (y, x) is
//! asserted. M2: the change is obstructed when the resulting state asserts a loop. M1 reads
//! the state; M2 performs the change and inspects the result.
//!
//! Bound: at most 3 terms; class closures 6 rounds, written closures 12 rounds; the M1/M2
//! census runs over all labelled states with 1 to 3 terms. Cost: (state, change) pairs
//! examined in the first census and in the breadth-first closures; canonical-form,
//! orbit-stabilizer and depth-table verification work is not counted.
//!
//! A pass shows, at this bound only: M1 and M2 agree on every change of every loop-free
//! state and M1 implies M2 everywhere; the closures and the written census have the stated
//! counts; the class closure agrees with the least written depth; orbit size times
//! stabilizer size is n! on every reached writing; the negative cases are refused. It shows
//! nothing about more terms or more rounds. The second computation of the class depths
//! shares `closure`, `changes_of`, `m1`, `perform` and `canon` with the first, so it is a
//! different computation, not a separate code path.
//!
//! Source of the legacy numbers: H3V7N5QF at e38945d146faaa2c60dcae96cb6b6c6c5123bf38
//! (code/seventeenth, code/eighteenth); the code is written anew. Lean module:
//! WitnessedDifference.ObstructionReadings (DER-95); the counts have no Lean statement.

use crate::pyjson::{obj, J};
use std::collections::{BTreeMap, HashMap, HashSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const TERM_BOUND: usize = 3;
pub const ROUNDS_CLASS: u32 = 6;
pub const ROUNDS_WRITTEN: u32 = 12;
pub const BOUND: &str = "at most 3 terms; class closures 6 rounds, written closures 12 rounds; \
M1/M2 census over all labelled states with 1 to 3 terms";

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct State {
    pub n: usize,
    pub pairs: Vec<(u8, u8)>,
    pub names: Option<(u8, u8)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Change {
    Identify(u8, u8),
    Remove(u8, u8),
    AddTerm,
    AddPair(u8, u8),
}

pub fn make(n: usize, pairs: &[(u8, u8)], names: Option<(u8, u8)>) -> State {
    let mut p = pairs.to_vec();
    p.sort();
    p.dedup();
    State { n, pairs: p, names }
}

pub fn given(bra: bool, names_kept: bool) -> State {
    let pairs: &[(u8, u8)] = if bra { &[(0, 1), (1, 0)] } else { &[(0, 1)] };
    make(2, pairs, if names_kept { Some((0, 1)) } else { None })
}

pub fn has_loop(s: &State) -> bool {
    s.pairs.iter().any(|(x, y)| x == y)
}

pub fn changes_of(s: &State) -> Vec<Change> {
    let n = s.n as u8;
    let mut out = Vec::new();
    for x in 0..n {
        for y in x + 1..n {
            out.push(Change::Identify(x, y));
        }
    }
    out.extend(s.pairs.iter().map(|&(x, y)| Change::Remove(x, y)));
    out.push(Change::AddTerm);
    for x in 0..n {
        for y in 0..n {
            if !s.pairs.contains(&(x, y)) {
                out.push(Change::AddPair(x, y));
            }
        }
    }
    out
}

pub fn perform(s: &State, ch: Change) -> State {
    match ch {
        Change::AddTerm => make(s.n + 1, &s.pairs, s.names),
        Change::Remove(x, y) => {
            let p: Vec<_> = s.pairs.iter().copied().filter(|&q| q != (x, y)).collect();
            make(s.n, &p, s.names)
        }
        Change::AddPair(x, y) => {
            let mut p = s.pairs.clone();
            p.push((x, y));
            make(s.n, &p, s.names)
        }
        Change::Identify(x, y) => {
            let mv = |t: u8| if t == y { x } else if t > y { t - 1 } else { t };
            let p: Vec<_> = s.pairs.iter().map(|&(u, v)| (mv(u), mv(v))).collect();
            make(s.n - 1, &p, s.names.map(|(a, b)| (mv(a), mv(b))))
        }
    }
}

/// Local cause: read from the state and the change, without performing it.
pub fn m1(s: &State, ch: Change) -> bool {
    match ch {
        Change::AddPair(x, y) => x == y,
        Change::Identify(x, y) => s.pairs.contains(&(x, y)) || s.pairs.contains(&(y, x)),
        _ => false,
    }
}

/// Outcome: perform the change and look for a loop.
pub fn m2(s: &State, ch: Change) -> bool {
    has_loop(&perform(s, ch))
}

/// A wrong reading (negative case): an identification counts only when (x, y) is asserted
/// in that direction.
pub fn m3_wrong(s: &State, ch: Change) -> bool {
    match ch {
        Change::Identify(x, y) => s.pairs.contains(&(x, y)),
        _ => m1(s, ch),
    }
}

fn permutations(n: usize) -> Vec<Vec<u8>> {
    fn rec(n: usize, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for v in 0..n as u8 {
            if !cur.contains(&v) {
                cur.push(v);
                rec(n, cur, out);
                cur.pop();
            }
        }
    }
    let mut out = Vec::new();
    rec(n, &mut Vec::new(), &mut out);
    out
}

fn image(s: &State, p: &[u8]) -> State {
    let pairs: Vec<_> = s.pairs.iter().map(|&(x, y)| (p[x as usize], p[y as usize])).collect();
    make(s.n, &pairs, s.names.map(|(a, b)| (p[a as usize], p[b as usize])))
}

/// The least renumbering image (pairs first, then names): the class representative.
pub fn canon(s: &State) -> State {
    permutations(s.n).iter().map(|p| image(s, p)).min_by(|a, b| (&a.pairs, a.names).cmp(&(&b.pairs, b.names))).unwrap()
}

pub fn orbit_and_stabilizer(s: &State) -> (usize, usize) {
    let mut images = HashSet::new();
    let mut fixing = 0;
    for p in permutations(s.n) {
        let img = image(s, &p);
        if &img == s {
            fixing += 1;
        }
        images.insert(img);
    }
    (images.len(), fixing)
}

fn factorial(n: usize) -> usize {
    (1..=n).product()
}

// ------------------------------------------------------------ census 1

pub fn labelled_states(n: usize, with_loops: bool, names_kept: bool) -> Vec<State> {
    let n8 = n as u8;
    let mut cells = Vec::new();
    for x in 0..n8 {
        for y in 0..n8 {
            if with_loops || x != y {
                cells.push((x, y));
            }
        }
    }
    let mut name_sets: Vec<Option<(u8, u8)>> = Vec::new();
    if names_kept {
        for a in 0..n8 {
            for b in 0..n8 {
                name_sets.push(Some((a, b)));
            }
        }
    } else {
        name_sets.push(None);
    }
    let mut out = Vec::new();
    for bits in 0u32..(1 << cells.len()) {
        let pairs: Vec<_> = cells.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, c)| *c).collect();
        for nm in &name_sets {
            out.push(make(n, &pairs, *nm));
        }
    }
    out
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Readings {
    pub states_loopfree: i64,
    pub changes_loopfree: i64,
    pub disagree_loopfree: i64,
    pub states_loopy: i64,
    pub changes_loopy: i64,
    pub disagree_loopy: i64,
    pub m1_without_m2: i64,
    pub classes_loopfree: i64,
}

/// M1 against a second reading on every change of every labelled state with 1..max_terms
/// terms, under both name conventions. Each (state, change) adds one to `cost`.
pub fn readings_census(max_terms: usize, second: fn(&State, Change) -> bool, cost: &mut u64) -> Readings {
    let mut out = Readings::default();
    let mut classes = HashSet::new();
    for names_kept in [false, true] {
        for n in 1..=max_terms {
            for state in labelled_states(n, true, names_kept) {
                let loopy = has_loop(&state);
                if loopy {
                    out.states_loopy += 1;
                } else {
                    out.states_loopfree += 1;
                    classes.insert(canon(&state));
                }
                for ch in changes_of(&state) {
                    *cost += 1;
                    let (a, b) = (m1(&state, ch), second(&state, ch));
                    if loopy {
                        out.changes_loopy += 1;
                        out.disagree_loopy += (a != b) as i64;
                    } else {
                        out.changes_loopfree += 1;
                        out.disagree_loopfree += (a != b) as i64;
                    }
                    if a && !b {
                        out.m1_without_m2 += 1;
                    }
                }
            }
        }
    }
    out.classes_loopfree = classes.len() as i64;
    out
}

// ------------------------------------------------------------ census 2 and 3

/// A depth table in first-reached order.
#[derive(Clone, Debug, Default)]
pub struct Depths {
    pub order: Vec<State>,
    pub depth: HashMap<State, u32>,
}

impl Depths {
    pub fn len(&self) -> usize {
        self.order.len()
    }
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }
    pub fn get(&self, s: &State) -> Option<u32> {
        self.depth.get(s).copied()
    }
    fn insert(&mut self, s: State, d: u32) {
        self.order.push(s.clone());
        self.depth.insert(s, d);
    }
}

/// Breadth-first closure. `enter_obstructed` false is A-replace (an M1-obstructed change is
/// refused), true is A-perform. Outcomes with more than `bound` terms are not entered;
/// results first reached in the last round are not expanded. Returns the depth table, the
/// number of distinct (state, change) term-bound exits, and the number of unexpanded results.
pub fn closure(start: &State, bound: usize, rounds: u32, enter_obstructed: bool, merge_writings: bool, cost: &mut u64) -> (Depths, usize, usize) {
    let norm = |s: &State| if merge_writings { canon(s) } else { s.clone() };
    let root = norm(start);
    let mut depth = Depths::default();
    depth.insert(root.clone(), 0);
    let mut wave = vec![root];
    let mut term_exits: HashSet<(State, Change)> = HashSet::new();
    for rnd in 1..=rounds {
        let mut found = Vec::new();
        for state in &wave {
            for ch in changes_of(state) {
                *cost += 1;
                if m1(state, ch) && !enter_obstructed {
                    continue;
                }
                let out = perform(state, ch);
                if out.n > bound {
                    term_exits.insert((state.clone(), ch));
                    continue;
                }
                let key = norm(&out);
                if depth.get(&key).is_none() {
                    depth.insert(key.clone(), rnd);
                    found.push(key);
                }
            }
        }
        wave = found;
    }
    let unexpanded = wave.len();
    (depth, term_exits.len(), unexpanded)
}

pub fn class_depth_from_writings(written: &Depths) -> HashMap<State, u32> {
    let mut best: HashMap<State, u32> = HashMap::new();
    for s in &written.order {
        let d = written.depth[s];
        let c = canon(s);
        let slot = best.entry(c).or_insert(d);
        if d < *slot {
            *slot = d;
        }
    }
    best
}

pub fn loop_beginnings(bra: bool, names_kept: bool) -> Vec<State> {
    let base: Vec<(u8, u8)> = if bra { vec![(0, 1), (1, 0)] } else { vec![(0, 1)] };
    let names = if names_kept { Some((0, 1)) } else { None };
    (0..2u8)
        .map(|k| {
            let mut p = base.clone();
            p.push((k, k));
            canon(&make(2, &p, names))
        })
        .collect()
}

pub struct Run {
    pub bra: bool,
    pub names_kept: bool,
    pub replace_exits: usize,
    pub perform_exits: usize,
    pub replace_unexpanded: usize,
    pub perform_unexpanded: usize,
    pub replace_has_loop: usize,
    pub begin_in_replace: usize,
    pub begin_in_perform: usize,
    pub replace_depth: Depths,
    pub perform_depth: Depths,
    pub start: State,
}

pub fn class_census(cost: &mut u64) -> Vec<Run> {
    let mut runs = Vec::new();
    for bra in [false, true] {
        for names_kept in [false, true] {
            let start = given(bra, names_kept);
            let (rep, rep_exit, rep_un) = closure(&start, TERM_BOUND, ROUNDS_CLASS, false, true, cost);
            let (per, per_exit, per_un) = closure(&start, TERM_BOUND, ROUNDS_CLASS, true, true, cost);
            let begin = loop_beginnings(bra, names_kept);
            runs.push(Run {
                bra,
                names_kept,
                replace_exits: rep_exit,
                perform_exits: per_exit,
                replace_unexpanded: rep_un,
                perform_unexpanded: per_un,
                replace_has_loop: rep.order.iter().filter(|s| has_loop(s)).count(),
                begin_in_replace: begin.iter().filter(|b| rep.get(b).is_some()).count(),
                begin_in_perform: begin.iter().filter(|b| per.get(b).is_some()).count(),
                replace_depth: rep,
                perform_depth: per,
                start,
            });
        }
    }
    runs
}

/// Class depth from the unmerged closure cut at the same rounds, against the merged one:
/// the number of classes on which the two tables differ.
pub fn second_path_disagreements(runs: &[Run], cost: &mut u64) -> usize {
    let mut bad = 0;
    for run in runs {
        for (merged, reading) in [(&run.replace_depth, false), (&run.perform_depth, true)] {
            let (wd, _, _) = closure(&run.start, TERM_BOUND, ROUNDS_CLASS, reading, false, cost);
            let from_writings = class_depth_from_writings(&wd);
            let keys: HashSet<&State> = from_writings.keys().chain(merged.depth.keys()).collect();
            bad += keys.into_iter().filter(|c| from_writings.get(*c) != merged.depth.get(*c)).count();
        }
    }
    bad
}

pub struct Written {
    pub names_kept: bool,
    pub written: usize,
    pub classes: usize,
    pub split_classes: usize,
    pub orbit_failures: usize,
}

pub fn written_census(cost: &mut u64) -> Vec<Written> {
    let mut out = Vec::new();
    for names_kept in [true, false] {
        let start = given(false, names_kept);
        let (wd, _, _) = closure(&start, TERM_BOUND, ROUNDS_WRITTEN, false, false, cost);
        let mut classes: HashMap<State, usize> = HashMap::new();
        for s in &wd.order {
            *classes.entry(canon(s)).or_insert(0) += 1;
        }
        let bad_orbit = wd
            .order
            .iter()
            .filter(|s| {
                let (orbit, stab) = orbit_and_stabilizer(s);
                orbit * stab != factorial(s.n)
            })
            .count();
        out.push(Written {
            names_kept,
            written: wd.len(),
            classes: classes.len(),
            split_classes: classes.values().filter(|&&m| m > 1).count(),
            orbit_failures: bad_orbit,
        });
    }
    out
}

// ------------------------------------------------------------ verifier and controls

/// Re-check a depth table: the start is at depth 0, every other state has a one-change
/// predecessor one round earlier, and every eligible successor of a state expanded within
/// `rounds` is in the table at depth at most one more.
pub fn verify_closure(table: &HashMap<State, u32>, start: &State, bound: usize, rounds: u32, enter_obstructed: bool, merged: bool) -> bool {
    let norm = |s: &State| if merged { canon(s) } else { s.clone() };
    let eligible = |s: &State, ch: Change| (enter_obstructed || !m1(s, ch)) && perform(s, ch).n <= bound;
    if table.get(&norm(start)) != Some(&0) {
        return false;
    }
    for (state, &d) in table {
        if d > 0 {
            let has_pred = table.iter().any(|(s, &ds)| {
                ds == d - 1 && changes_of(s).into_iter().any(|ch| eligible(s, ch) && &norm(&perform(s, ch)) == state)
            });
            if !has_pred {
                return false;
            }
        }
        if d < rounds {
            for ch in changes_of(state) {
                if eligible(state, ch) {
                    match table.get(&norm(&perform(state, ch))) {
                        Some(&ds) if ds <= d + 1 => {}
                        _ => return false,
                    }
                }
            }
        }
    }
    true
}

/// Hand-checked instances. The two small closures add to `cost`, as in the reported total.
pub fn controls(cost: &mut u64) -> Vec<(&'static str, bool)> {
    let g = given(false, true);
    let (ident, addloop, addterm) = (Change::Identify(0, 1), Change::AddPair(0, 0), Change::AddTerm);
    let mut res = Vec::new();
    // by hand: identify a, b is obstructed (a r b asserted) and gives one term with a loop
    res.push(("hand_identify", m1(&g, ident) && m2(&g, ident) && perform(&g, ident) == make(1, &[(0, 0)], Some((0, 0)))));
    res.push(("hand_add_loop", m1(&g, addloop) && m2(&g, addloop)));
    res.push(("hand_add_term", !m1(&g, addterm) && !m2(&g, addterm)));
    // by hand at 2 terms, 1 round: A-replace reaches the given state, "a r b" removed and
    // "b r a" added (3 results); A-perform adds the identification and the two loops (3 more)
    let (rep, _, _) = closure(&g, 2, 1, false, true, cost);
    let (per, _, _) = closure(&g, 2, 1, true, true, cost);
    res.push(("hand_replace_3", rep.len() == 3 && verify_closure(&rep.depth, &g, 2, 1, false, true)));
    res.push(("hand_perform_6", per.len() == 6 && verify_closure(&per.depth, &g, 2, 1, true, true)));
    // the loopy witness: loop (0,0); identify 1,2 is allowed by M1, not by M2
    let loopy = make(3, &[(0, 0)], Some((0, 1)));
    res.push(("loopy_witness_disagrees", !m1(&loopy, Change::Identify(1, 2)) && m2(&loopy, Change::Identify(1, 2))));
    res
}

/// Each entry is true when the refusal happens (the bad object is rejected).
pub fn negative_cases(cost: &mut u64) -> Vec<(&'static str, bool)> {
    let mut scratch = 0;
    let mut res = Vec::new();
    // the wrong reading must disagree with M2 on a named loop-free instance
    let inst = make(2, &[(1, 0)], None);
    res.push(("wrong_reading_disagrees", m3_wrong(&inst, Change::Identify(0, 1)) != m2(&inst, Change::Identify(0, 1))));
    // a corrupted depth table (a depth-1 state moved to depth 2) fails the verifier
    let g = given(false, true);
    let (rep, _, _) = closure(&g, 2, 2, false, true, cost);
    let mut bad = rep.depth.clone();
    let victim = rep.order.iter().find(|s| rep.depth[*s] == 1).cloned();
    let refused = match victim {
        Some(v) => {
            bad.insert(v, 2);
            !verify_closure(&bad, &g, 2, 2, false, true)
        }
        None => false,
    };
    res.push(("corrupted_depth_refused", refused));
    // the census comparison with the wrong reading in place of M2 (at most 2 terms) must
    // report a disagreement on loop-free states; this run is not counted in the cost
    let wrong = readings_census(2, m3_wrong, &mut scratch);
    res.push(("census_refuses_wrong_reading", wrong.disagree_loopfree > 0));
    res
}

fn ints(v: &[i64]) -> J {
    J::Arr(v.iter().map(|&x| J::Int(x)).collect())
}

/// The expected counts. 201, 1188 (and the per-run lists), 874, 400, 137/109/28 and
/// 69/20/15 are the legacy numbers; 662, 8444, 4542, 58604, 40717 and 129 are counts of this
/// census (all labelled states with 1 to 3 terms), not legacy numbers.
pub fn expected() -> BTreeMap<String, J> {
    let mut e = BTreeMap::new();
    for (k, v) in [
        ("m1m2_states_loopfree", 662),
        ("m1m2_changes_loopfree", 8444),
        ("m1m2_disagree_loopfree", 0),
        ("m1m2_classes_loopfree", 129),
        ("m1m2_states_loopy", 4542),
        ("m1m2_changes_loopy", 58604),
        ("m1m2_disagree_loopy", 40717),
        ("m1_without_m2", 0),
        ("replace_total", 201),
        ("perform_total", 1188),
        ("replace_has_loop", 0),
        ("begin_in_replace", 0),
        ("begin_in_perform", 8),
        ("term_exits", 874),
        ("round_unexpanded", 400),
        ("class_vs_written_disagreements", 0),
        ("written_named", 137),
        ("classes_named", 109),
        ("split_classes_named", 28),
        ("written_nameless", 69),
        ("classes_nameless", 20),
        ("split_classes_nameless", 15),
        ("orbit_stabilizer_failures", 0),
        ("orbit_stabilizer_states_checked", 206),
        ("oneterm_depth_replace", 2),
        ("oneterm_depth_perform", 2),
    ] {
        e.insert(k.to_string(), J::Int(v));
    }
    e.insert("replace_by_run".into(), ints(&[20, 85, 20, 76]));
    e.insert("perform_by_run".into(), ints(&[105, 486, 111, 486]));
    e.insert("identify_both_givens".into(), J::Bool(true));
    e
}

pub struct Collected {
    pub counts: BTreeMap<String, J>,
    pub controls: Vec<(&'static str, bool)>,
    pub negative: Vec<(&'static str, bool)>,
    pub cost: u64,
}

pub fn collect() -> Collected {
    let mut cost = 0u64;
    let ctrl = controls(&mut cost);
    let neg = negative_cases(&mut cost);
    let r1 = readings_census(TERM_BOUND, m2, &mut cost);
    let runs = class_census(&mut cost);
    let second = second_path_disagreements(&runs, &mut cost);
    let wr = written_census(&mut cost);
    let one_term = canon(&make(1, &[], Some((0, 0))));
    let named_run = runs.iter().find(|r| !r.bra && r.names_kept).expect("named run");
    let both = [false, true].iter().all(|&b| perform(&given(b, true), Change::Identify(0, 1)) == make(1, &[(0, 0)], Some((0, 0))));
    let named = wr.iter().find(|w| w.names_kept).expect("named written run");
    let nameless = wr.iter().find(|w| !w.names_kept).expect("nameless written run");
    let n = |x: usize| J::Int(x as i64);
    let depth = |d: Option<u32>| d.map_or(J::Null, |x| J::Int(x as i64));
    let mut c = BTreeMap::new();
    let mut put = |k: &str, v: J| {
        c.insert(k.to_string(), v);
    };
    put("m1m2_states_loopfree", J::Int(r1.states_loopfree));
    put("m1m2_changes_loopfree", J::Int(r1.changes_loopfree));
    put("m1m2_disagree_loopfree", J::Int(r1.disagree_loopfree));
    put("m1m2_classes_loopfree", J::Int(r1.classes_loopfree));
    put("m1m2_states_loopy", J::Int(r1.states_loopy));
    put("m1m2_changes_loopy", J::Int(r1.changes_loopy));
    put("m1m2_disagree_loopy", J::Int(r1.disagree_loopy));
    put("m1_without_m2", J::Int(r1.m1_without_m2));
    put("replace_total", n(runs.iter().map(|r| r.replace_depth.len()).sum()));
    put("perform_total", n(runs.iter().map(|r| r.perform_depth.len()).sum()));
    put("replace_by_run", J::Arr(runs.iter().map(|r| n(r.replace_depth.len())).collect()));
    put("perform_by_run", J::Arr(runs.iter().map(|r| n(r.perform_depth.len())).collect()));
    put("replace_has_loop", n(runs.iter().map(|r| r.replace_has_loop).sum()));
    put("begin_in_replace", n(runs.iter().map(|r| r.begin_in_replace).sum()));
    put("begin_in_perform", n(runs.iter().map(|r| r.begin_in_perform).sum()));
    put("term_exits", n(runs.iter().map(|r| r.replace_exits + r.perform_exits).sum()));
    put("round_unexpanded", n(runs.iter().map(|r| r.replace_unexpanded + r.perform_unexpanded).sum()));
    put("class_vs_written_disagreements", n(second));
    put("written_named", n(named.written));
    put("classes_named", n(named.classes));
    put("split_classes_named", n(named.split_classes));
    put("written_nameless", n(nameless.written));
    put("classes_nameless", n(nameless.classes));
    put("split_classes_nameless", n(nameless.split_classes));
    put("orbit_stabilizer_failures", n(named.orbit_failures + nameless.orbit_failures));
    put("orbit_stabilizer_states_checked", n(named.written + nameless.written));
    put("oneterm_depth_replace", depth(named_run.replace_depth.get(&one_term)));
    put("oneterm_depth_perform", depth(named_run.perform_depth.get(&one_term)));
    put("identify_both_givens", J::Bool(both));
    Collected { counts: c, controls: ctrl, negative: neg, cost }
}

pub struct CheckResult {
    pub ok: bool,
    pub mismatches: Vec<J>,
    pub collected: Collected,
}

impl CheckResult {
    pub fn to_json(&self) -> J {
        let flags = |v: &[(&'static str, bool)]| J::Obj(v.iter().map(|(k, b)| (k.to_string(), J::Bool(*b))).collect());
        obj(vec![
            ("ok", J::Bool(self.ok)),
            ("mismatches", J::Arr(self.mismatches.clone())),
            ("label", J::Str(LABEL.into())),
            ("bound", J::Str(BOUND.into())),
            ("cost", J::Int(self.collected.cost as i64)),
            ("counts", J::Obj(self.collected.counts.iter().map(|(k, v)| (k.clone(), v.clone())).collect())),
            ("controls", flags(&self.collected.controls)),
            ("negative_cases", flags(&self.collected.negative)),
        ])
    }
    /// The names of the counts that differ from the expected table.
    pub fn mismatched_counts(&self) -> Vec<String> {
        self.mismatches.iter().filter_map(|m| m.get("count").and_then(J::as_str).map(str::to_string)).collect()
    }
}

/// Recompute everything and compare with `expected`; every false control and every
/// negative case that was not refused is a mismatch too.
pub fn run_checks(expected: &BTreeMap<String, J>) -> CheckResult {
    let collected = collect();
    let mut mismatches = Vec::new();
    for (k, v) in expected {
        let got = collected.counts.get(k).cloned().unwrap_or(J::Null);
        if &got != v {
            mismatches.push(obj(vec![("count", J::Str(k.clone())), ("expected", v.clone()), ("got", got)]));
        }
    }
    for (k, v) in &collected.controls {
        if !v {
            mismatches.push(obj(vec![("control", J::Str(k.to_string())), ("expected", J::Bool(true)), ("got", J::Bool(*v))]));
        }
    }
    for (k, v) in &collected.negative {
        if !v {
            mismatches.push(obj(vec![("negative_case_not_refused", J::Str(k.to_string()))]));
        }
    }
    CheckResult { ok: mismatches.is_empty(), mismatches, collected }
}
