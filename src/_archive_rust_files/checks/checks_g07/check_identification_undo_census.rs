//! Finite computation: is the identification of two terms undone by one change? The bare
//! criterion against an exhaustive search over every single change, and the three-outcome
//! leftover classification, on all small states. Port of the former
//! `scripts/check_identification_undo_census.py`.
//!
//! Objects. A state is a number n of terms 0..n-1 and a finite multiset of assertions
//! (q, x, y) with q in {r, s} and x, y < n (the Omega carrier `St`; the list order is
//! ignored). The four single changes are the module's `Step`: add a term, add an assertion
//! over existing terms, remove an asserted assertion, identify two distinct terms u != v.
//! "Undone" means: some one change after the identification gives a state that is the
//! start up to a bijective renaming of the terms and any order of the assertions.
//!   Path (i), search: for every state and ordered pair u != v, apply the identification,
//!   try every single change of the result, and compare with the start by an explicit
//!   search over all bijections of the terms.
//!   Path (ii), criterion: u or v occurs in no assertion (is bare).
//! The two paths share only the encoding of a state. Leftover outcomes (nothing left: the
//! size rose; clearable: the size fell and the change is undone; uncleared: the size fell
//! and it is not undone) are counted for the identifications and for every change of
//! every state. At the bound, coverage of the three outcomes follows from the size change
//! of each move plus the undone test, so the coverage count carries little beyond the
//! criterion comparison. The argument-order count follows from the symmetric criterion and
//! is near trivial. The relation-exchange count is a finite observation of the
//! identification case of the legacy open item O2; it does not settle O2 in general.
//!
//! Source: H3V7N5QF at revision e38945d146faaa2c60dcae96cb6b6c6c5123bf38, paths
//! code/tenth/invariants.py, code/tenth/leftover.py, evidence/tenth/summary.json,
//! paper/tenth/paper.md (D8, open items O1 and O2); written anew from what they compute.
//!
//! Bound: terms n <= 4 and at most 3 assertions (relations r and s over terms < n),
//! including n = 0 and n = 1. The census is over ALL states of the bound, a different
//! class of objects from the legacy evidence (states reached from the empty state), whose
//! counts are not reproduced.
//!
//! Cost measure: single changes examined by path (i), reported as `cost`; renamings tried
//! over the whole run are reported as `renamings_tried`. Both count work done here and are
//! not bounds for larger states.
//!
//! A pass shows, at this bound only: the search and the bare criterion agree for every
//! state and ordered pair; the leftover outcomes are pairwise exclusive and every examined
//! change fell in one of them; the argument-order and relation-exchange differences are
//! the printed numbers; the controls hold; the negative cases are refused.
//! A pass does not show: the criterion for larger states, totality of the classification
//! in general, the open item O2 in general, restoration by two or more changes, or
//! anything about states with terms outside 0..n-1.
//!
//! Omega Lean module: WitnessedDifference.IdentificationUndo (DER-146). The state here has
//! multisets of well-formed atoms, while `St` allows any list.
//!
//! AuthorityEffect: None; finite integer check.

use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const MAX_TERMS: usize = 4;
pub const MAX_ASSERTIONS: usize = 3;
pub const BOUND: &str = "states with n <= 4 terms and at most 3 assertions (relations r, s over terms < n); \
ordered pairs u != v; single changes: add term, add assertion, remove, identify";

/// The recorded counts, in the order the Python script listed them.
pub const EXPECTED: [(&str, i64); 23] = [
    ("states", 8051),
    ("instances", 86850),
    ("undone", 31898),
    ("not_undone", 54952),
    ("disagreements", 0),
    ("nothing_left", 0),
    ("clearable", 31898),
    ("uncleared", 54952),
    ("not_exclusive", 0),
    ("not_covered", 0),
    ("argument_order_differences", 0),
    ("relation_exchange_instances", 86850),
    ("relation_exchange_differences", 0),
    ("exact_undo_instances", 9670),
    ("exact_undo_without_bare", 0),
    ("all_changes", 351365),
    ("all_nothing_left", 242771),
    ("all_clearable", 53642),
    ("all_uncleared", 54952),
    ("additions_not_nothing_left", 0),
    ("removals_not_clearable", 0),
    ("cost", 1459242),
    ("renamings_tried", 7792395),
];

pub fn expected() -> BTreeMap<String, i64> {
    EXPECTED.iter().map(|(k, v)| (k.to_string(), *v)).collect()
}

// ------------------------------------------------------------------ encoding

/// (relation, x, y)
pub type Atom = (u8, u8, u8);

/// A term count and a sorted multiset of atoms.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct State {
    pub n: usize,
    pub atoms: Vec<Atom>,
}

impl State {
    pub fn new(n: usize, mut atoms: Vec<Atom>) -> State {
        atoms.sort_unstable();
        State { n, atoms }
    }
}

/// Every state of the bound.
pub fn all_states(max_terms: usize, max_asserts: usize) -> Vec<State> {
    fn combos(atoms: &[Atom], k: usize, start: usize, cur: &mut Vec<Atom>, n: usize, out: &mut Vec<State>) {
        if cur.len() == k {
            out.push(State { n, atoms: cur.clone() });
            return;
        }
        for i in start..atoms.len() {
            cur.push(atoms[i]);
            combos(atoms, k, i, cur, n, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    for n in 0..=max_terms {
        let mut atoms = Vec::new();
        for q in 0..2u8 {
            for x in 0..n as u8 {
                for y in 0..n as u8 {
                    atoms.push((q, x, y));
                }
            }
        }
        for k in 0..=max_asserts {
            combos(&atoms, k, 0, &mut Vec::new(), n, &mut out);
        }
    }
    out
}

/// The same terms with the two relations r and s exchanged.
pub fn exchange_relations(state: &State) -> State {
    State::new(state.n, state.atoms.iter().map(|&(q, x, y)| (1 - q, x, y)).collect())
}

pub fn size(state: &State) -> usize {
    state.n + state.atoms.len()
}

// ------------------------------------------------- path (i): search over changes

/// Where term w goes when u and v are identified in n terms.
pub fn glue_term(n: usize, u: u8, v: u8, w: u8) -> u8 {
    let w = if w == v { u } else { w };
    if w as usize == n - 1 {
        v
    } else {
        w
    }
}

pub fn do_identify(state: &State, u: u8, v: u8) -> State {
    let n = state.n;
    State::new(n - 1, state.atoms.iter().map(|&(q, x, y)| (q, glue_term(n, u, v, x), glue_term(n, u, v, y))).collect())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Term,
    Add,
    Remove,
    Identify,
}

/// Every state one change away, as (kind, result): the added term first, then the added
/// assertions, the removals (one per distinct assertion), the identifications.
pub fn all_changes(state: &State) -> Vec<(Kind, State)> {
    let n = state.n;
    let a = &state.atoms;
    let mut out = vec![(Kind::Term, State { n: n + 1, atoms: a.clone() })];
    for q in 0..2u8 {
        for x in 0..n as u8 {
            for y in 0..n as u8 {
                let mut b = a.clone();
                b.push((q, x, y));
                out.push((Kind::Add, State::new(n, b)));
            }
        }
    }
    for (i, atom) in a.iter().enumerate() {
        if i > 0 && a[i - 1] == *atom {
            continue;
        }
        let mut rest = a.clone();
        rest.remove(i);
        out.push((Kind::Remove, State { n, atoms: rest }));
    }
    for u in 0..n as u8 {
        for v in 0..n as u8 {
            if u != v {
                out.push((Kind::Identify, do_identify(state, u, v)));
            }
        }
    }
    out
}

/// Work counters of the search.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counters {
    pub changes_examined: i64,
    pub renamings_tried: i64,
}

/// The bijections of 0..n-1 in lexicographic order.
pub fn permutations(n: usize) -> Vec<Vec<u8>> {
    fn go(n: usize, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if cur.len() == n {
            out.push(cur.clone());
            return;
        }
        for i in 0..n as u8 {
            if !cur.contains(&i) {
                cur.push(i);
                go(n, cur, out);
                cur.pop();
            }
        }
    }
    let mut out = Vec::new();
    go(n, &mut Vec::new(), &mut out);
    out
}

fn renamed(k: &State, f: &[u8]) -> Vec<Atom> {
    let mut v: Vec<Atom> = k.atoms.iter().map(|&(q, x, y)| (q, f[x as usize], f[y as usize])).collect();
    v.sort_unstable();
    v
}

/// Is state g the state k with terms renamed by a bijection of 0..n-1 (any order)?
pub fn renaming_search(k: &State, g: &State, ctr: &mut Counters) -> bool {
    if k.n != g.n || k.atoms.len() != g.atoms.len() {
        return false;
    }
    let mut target = g.atoms.clone();
    target.sort_unstable();
    for perm in permutations(k.n) {
        ctr.renamings_tried += 1;
        if renamed(k, &perm) == target {
            return true;
        }
    }
    false
}

/// Does some single change after identifying u, v give g back up to renaming?
pub fn undone_by_search(g: &State, u: u8, v: u8, ctr: &mut Counters) -> bool {
    let h = do_identify(g, u, v);
    for (_, k) in all_changes(&h) {
        ctr.changes_examined += 1;
        if renaming_search(&k, g, ctr) {
            return true;
        }
    }
    false
}

pub fn exact_undo_by_search(g: &State, u: u8, v: u8) -> bool {
    let h = do_identify(g, u, v);
    all_changes(&h).iter().any(|(_, k)| k == g)
}

// ------------------------------------------------------ path (ii): the criterion

pub fn occurs(state: &State, t: u8) -> bool {
    state.atoms.iter().any(|&(_, x, y)| t == x || t == y)
}

pub fn undone_by_criterion(g: &State, u: u8, v: u8) -> bool {
    !occurs(g, u) || !occurs(g, v)
}

// --------------------------------------------- verifier of a claimed restoration

/// Is k, with its terms moved by the list f (a bijection of 0..n-1), equal to g as a
/// multiset of assertions? Independent of the search above.
pub fn verify_restoration(g: &State, k: &State, f: &[u8]) -> bool {
    let n = g.n;
    let mut sorted_f = f.to_vec();
    sorted_f.sort_unstable();
    if k.n != n || f.len() != n || sorted_f != (0..n as u8).collect::<Vec<_>>() {
        return false;
    }
    let mut target = g.atoms.clone();
    target.sort_unstable();
    renamed(k, f) == target
}

/// A renaming list f making k equal to g, or None.
pub fn find_witness(g: &State, k: &State) -> Option<Vec<u8>> {
    if k.n != g.n {
        return None;
    }
    permutations(k.n).into_iter().find(|f| verify_restoration(g, k, f))
}

// ------------------------------------------------------- leftover outcomes

pub const OUTCOMES: [&str; 3] = ["nothing_left", "clearable", "uncleared"];

pub fn outcome_holds(which: &str, g: &State, h: &State, undone: bool) -> bool {
    let (s_g, s_h) = (size(g), size(h));
    match which {
        "nothing_left" => s_h == s_g + 1,
        "clearable" => s_h + 1 == s_g && undone,
        _ => s_h + 1 == s_g && !undone,
    }
}

pub fn undone_after_change(g: &State, h: &State, ctr: &mut Counters) -> bool {
    all_changes(h).iter().any(|(_, k)| renaming_search(k, g, ctr))
}

// ------------------------------------------------------------------ the census

pub fn census(max_terms: usize, max_asserts: usize) -> BTreeMap<String, i64> {
    let mut res: BTreeMap<&'static str, i64> = EXPECTED.iter().map(|(k, _)| (*k, 0)).collect();
    let bump = |res: &mut BTreeMap<&'static str, i64>, key: &str| {
        *res.get_mut(key).expect("a census key") += 1;
    };
    let mut exchange_outcome: HashMap<(State, u8, u8), (bool, Option<&'static str>)> = HashMap::new();
    let mut ctr = Counters::default();
    for g in all_states(max_terms, max_asserts) {
        bump(&mut res, "states");
        let n = g.n as u8;
        let mut outcome_of: HashMap<(u8, u8), Option<&'static str>> = HashMap::new();
        for u in 0..n {
            for v in 0..n {
                if u == v {
                    continue;
                }
                bump(&mut res, "instances");
                let by_search = undone_by_search(&g, u, v, &mut ctr);
                let by_crit = undone_by_criterion(&g, u, v);
                bump(&mut res, if by_search { "undone" } else { "not_undone" });
                if by_search != by_crit {
                    bump(&mut res, "disagreements");
                }
                if exact_undo_by_search(&g, u, v) {
                    bump(&mut res, "exact_undo_instances");
                    if !by_crit {
                        bump(&mut res, "exact_undo_without_bare");
                    }
                }
                let h = do_identify(&g, u, v);
                let holding: Vec<&'static str> =
                    OUTCOMES.into_iter().filter(|w| outcome_holds(w, &g, &h, by_search)).collect();
                if holding.len() > 1 {
                    bump(&mut res, "not_exclusive");
                }
                if holding.is_empty() {
                    bump(&mut res, "not_covered");
                }
                for w in &holding {
                    bump(&mut res, w);
                }
                let first = holding.first().copied();
                outcome_of.insert((u, v), first);
                exchange_outcome.insert((g.clone(), u, v), (by_search, first));
            }
        }
        for u in 0..n {
            for v in u + 1..n {
                if outcome_of[&(u, v)] != outcome_of[&(v, u)] {
                    bump(&mut res, "argument_order_differences");
                }
            }
        }
        // the classification of every change of this state
        for (kind, h) in all_changes(&g) {
            if kind == Kind::Identify {
                continue; // counted above, with its search
            }
            bump(&mut res, "all_changes");
            let und = if size(&h) < size(&g) { undone_after_change(&g, &h, &mut ctr) } else { false };
            let holding: Vec<&'static str> = OUTCOMES.into_iter().filter(|w| outcome_holds(w, &g, &h, und)).collect();
            if holding.len() != 1 {
                bump(&mut res, if holding.len() > 1 { "not_exclusive" } else { "not_covered" });
            }
            for w in &holding {
                bump(&mut res, &format!("all_{w}"));
            }
            if matches!(kind, Kind::Term | Kind::Add) && holding != ["nothing_left"] {
                bump(&mut res, "additions_not_nothing_left");
            }
            if kind == Kind::Remove && holding != ["clearable"] {
                bump(&mut res, "removals_not_clearable");
            }
        }
    }
    // relation exchange: the same outcome on the state with r and s exchanged
    for ((g, u, v), out) in &exchange_outcome {
        bump(&mut res, "relation_exchange_instances");
        if exchange_outcome.get(&(exchange_relations(g), *u, *v)) != Some(out) {
            bump(&mut res, "relation_exchange_differences");
        }
    }
    // fold the identifications into the all-change counts
    for (all, part) in [
        ("all_changes", "instances"),
        ("all_nothing_left", "nothing_left"),
        ("all_clearable", "clearable"),
        ("all_uncleared", "uncleared"),
    ] {
        let add = res[part];
        *res.get_mut(all).expect("a census key") += add;
    }
    res.insert("cost", ctr.changes_examined);
    res.insert("renamings_tried", ctr.renamings_tried);
    res.into_iter().map(|(k, v)| (k.to_string(), v)).collect()
}

// ------------------------------------------------------------------- controls

pub fn two_empty() -> State {
    State::new(2, vec![])
}
pub fn one_term() -> State {
    State::new(1, vec![])
}
pub fn two_between() -> State {
    State::new(2, vec![(0, 0, 1)])
}
/// Term 1 is bare, term 0 is not.
pub fn one_bare() -> State {
    State::new(2, vec![(0, 0, 0)])
}

/// A wrong criterion: both terms must be bare.
pub fn wrong_both_bare(g: &State, u: u8, v: u8) -> bool {
    !occurs(g, u) && !occurs(g, v)
}

pub fn controls() -> Vec<(&'static str, bool)> {
    let mut ctr = Counters::default();
    let (te, tb) = (two_empty(), two_between());
    let h = do_identify(&te, 0, 1);
    let plus_term = State { n: h.n + 1, atoms: h.atoms.clone() };
    let w = find_witness(&te, &plus_term);
    vec![
        ("twoEmpty_identify_is_one_term", h == one_term()),
        ("twoEmpty_add_term_restores_exactly", plus_term == te),
        ("twoEmpty_witness_verified", w.is_some_and(|w| verify_restoration(&te, &State::new(2, vec![]), &w))),
        (
            "twoEmpty_search_and_criterion_say_undone",
            undone_by_search(&te, 0, 1, &mut ctr) && undone_by_criterion(&te, 0, 1),
        ),
        (
            "twoBetween_not_undone_by_either",
            !undone_by_search(&tb, 0, 1, &mut ctr) && !undone_by_criterion(&tb, 0, 1),
        ),
        ("twoBetween_not_exact", !exact_undo_by_search(&tb, 0, 1)),
    ]
}

/// Each entry must be true: the refusal happened.
pub fn negatives() -> Vec<(&'static str, bool)> {
    let mut ctr = Counters::default();
    let (te, tb, ob) = (two_empty(), two_between(), one_bare());
    // a claimed restoration that is not one up to renaming: identify then add a term on
    // twoBetween gives (2, [r 0 0]), which is not twoBetween under any renaming
    let claim = do_identify(&tb, 0, 1);
    let claim = State { n: claim.n + 1, atoms: claim.atoms };
    vec![
        // wrong criterion "both bare" disagrees with the search on ONE_BARE, pair (0, 1)
        (
            "both_bare_disagrees_on_one_bare_pair01",
            undone_by_search(&ob, 0, 1, &mut ctr) != wrong_both_bare(&ob, 0, 1),
        ),
        (
            "claimed_restoration_refused_all_renamings",
            find_witness(&tb, &claim).is_none() && !permutations(2).iter().any(|f| verify_restoration(&tb, &claim, f)),
        ),
        // a witness list that is not a bijection is refused
        ("non_bijection_witness_refused", !verify_restoration(&te, &te, &[0, 0])),
    ]
}

// ------------------------------------------------------------------- the run

#[derive(Clone, Debug)]
pub struct Report {
    pub counts: BTreeMap<String, i64>,
    pub ok: bool,
    pub mismatches: Vec<J>,
    pub controls: Vec<(&'static str, bool)>,
    pub negatives: Vec<(&'static str, bool)>,
    pub seconds: f64,
}

impl Report {
    /// Does some mismatch name this count?
    pub fn mismatch_on(&self, key: &str) -> bool {
        self.mismatches.iter().any(|m| m.get("count") == Some(&J::from(key)))
    }

    pub fn to_j(&self) -> J {
        let mut pairs: Vec<(String, J)> = self.counts.iter().map(|(k, v)| (k.clone(), J::from(*v))).collect();
        let bools = |rows: &[(&'static str, bool)]| J::Obj(rows.iter().map(|(k, v)| (k.to_string(), J::from(*v))).collect());
        let mut secs = format!("{:.3}", self.seconds);
        while secs.ends_with('0') && !secs.ends_with(".0") {
            secs.pop();
        }
        pairs.extend([
            ("ok".to_string(), J::from(self.ok)),
            ("mismatches".to_string(), J::Arr(self.mismatches.clone())),
            ("label".to_string(), J::from(LABEL)),
            ("bound".to_string(), J::from(BOUND)),
            (
                "cost_measure".to_string(),
                J::from("single changes examined by the search (each followed by a renaming search)"),
            ),
            ("controls".to_string(), bools(&self.controls)),
            ("negatives".to_string(), bools(&self.negatives)),
            ("seconds".to_string(), J::Raw(secs)),
        ]);
        J::Obj(pairs)
    }
}

/// Compare an already computed census with the expected counts and run the controls.
pub fn check_census(res: &BTreeMap<String, i64>, expected: &BTreeMap<String, i64>, seconds: f64) -> Report {
    let mut mism = Vec::new();
    for (key, want) in expected {
        if res.get(key) != Some(want) {
            mism.push(obj(vec![
                ("count", J::from(key)),
                ("expected", J::from(*want)),
                ("got", J::from(res.get(key).copied())),
            ]));
        }
    }
    let ctl = controls();
    for (key, val) in &ctl {
        if !val {
            mism.push(obj(vec![("control_failed", J::from(*key))]));
        }
    }
    let neg = negatives();
    for (key, val) in &neg {
        if !val {
            mism.push(obj(vec![("negative_not_refused", J::from(*key))]));
        }
    }
    Report { counts: res.clone(), ok: mism.is_empty(), mismatches: mism, controls: ctl, negatives: neg, seconds }
}

pub fn run_checks(expected: &BTreeMap<String, i64>) -> Report {
    let t0 = Instant::now();
    let res = census(MAX_TERMS, MAX_ASSERTIONS);
    let mut r = check_census(&res, expected, 0.0);
    r.seconds = t0.elapsed().as_secs_f64();
    r
}

/// The text the check prints for a report, and its exit code.
pub fn render(result: &Report) -> (String, i32) {
    let text = format!("{}\n{}\n", result.to_j().dumps(Style::SORTED), if result.ok { "PASS" } else { "FAIL" });
    (text, if result.ok { 0 } else { 1 })
}

pub fn main() -> i32 {
    let (text, code) = render(&run_checks(&expected()));
    print!("{text}");
    code
}
