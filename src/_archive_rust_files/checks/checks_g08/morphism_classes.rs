//! Finite computation: which classes of maps leave a two-element candidate initial.
//!
//! Independent of the Lean module WitnessedDifference.MorphismClasses: candidates, objects,
//! maps and the five conditions are rebuilt here, everything on the stated finite sets is
//! enumerated, and nothing is read from Lean or from the legacy sweep of 19L57G1.
//!
//! Declared setting.
//!   Candidate: a relation r0 on {0, 1} with two points (a0, b0) and (a0, b0) in r0.
//!              16 relations, 4 pointings, 32 candidates.
//!   Object:    a relation r on {0..n-1}, n = 1, 2, 3, with two points (a, b) and (a, b) in r.
//!              Primary class: all of them. Secondary class: those with no loop.
//!   Map:       any function {0, 1} -> {0..n-1}.
//!   Menu:      P  f(a0) = a and f(b0) = b
//!              E  (x, y) in r0 implies (f x, f y) in r
//!              NE (x, y) not in r0 implies (f x, f y) not in r
//!              I  f injective
//!              S  f surjective
//!   Class:     a subset of the menu, 32 classes.
//!   Initial:   a candidate is initial for a class over an object class when every object of
//!              that class, at every carrier size up to the bound, has exactly one map from
//!              the candidate satisfying every condition of the class.
//!
//! What is computed: object counts; for every candidate and class whether the candidate is
//! initial over each object class (for the secondary class only loop-free candidates are
//! asked); the classes with at least one initial candidate; the initial candidates of {P},
//! {P,E}, {P,NE}, {P,E,NE}; cell counts.
//!
//! Scope: bounded enumeration at carrier size at most 3. Initiality quantifies over all
//! objects, so a positive cell here is "initial up to the bound" only. A negative cell is a
//! real countermodel. Agreement with the Lean classification at this bound is a regression
//! check, not a proof. Label FINITE_COMPUTATION.

use crate::pyjson::J;
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const MAX_CARRIER: usize = 3;
pub const MENU: [&str; 5] = ["P", "E", "NE", "I", "S"];

/// A relation on {0..n-1}: bit `x * n + y` is set when (x, y) is in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Rel {
    pub n: usize,
    pub mask: u16,
}

impl Rel {
    pub fn has(&self, x: usize, y: usize) -> bool {
        self.mask >> (x * self.n + y) & 1 == 1
    }
    pub fn full(n: usize) -> Rel {
        Rel { n, mask: ((1u32 << (n * n)) - 1) as u16 }
    }
    pub fn single(n: usize, x: usize, y: usize) -> Rel {
        Rel { n, mask: 1 << (x * n + y) }
    }
}

/// (r0, a0, b0) on two points.
pub type Cand = (Rel, usize, usize);
/// (n, r, a, b) on n points.
pub type Obj = (usize, Rel, usize, usize);

/// All 2^(n*n) relations on n points.
pub fn relations(n: usize) -> Vec<Rel> {
    (0..(1u32 << (n * n))).map(|m| Rel { n, mask: m as u16 }).collect()
}

pub fn has_loop(rel: &Rel) -> bool {
    (0..rel.n).any(|x| rel.has(x, x))
}

/// All (r0, a0, b0) on two points with the designated pair asserted.
pub fn candidates() -> Vec<Cand> {
    let mut out = Vec::new();
    for r0 in relations(2) {
        for a0 in 0..2 {
            for b0 in 0..2 {
                if r0.has(a0, b0) {
                    out.push((r0, a0, b0));
                }
            }
        }
    }
    out
}

/// All (n, r, a, b) on n points with the designated pair asserted.
pub fn objects(n: usize, irreflexive: bool, hooks: &Hooks) -> Vec<Obj> {
    let mut out = Vec::new();
    for r in relations(n) {
        for a in 0..n {
            for b in 0..n {
                if r.has(a, b) && !(irreflexive && (hooks.has_loop)(&r)) {
                    out.push((n, r, a, b));
                }
            }
        }
    }
    out
}

/// The 32 classes as bit sets over MENU (bit i = MENU[i]).
pub fn classes() -> Vec<u8> {
    let mut out: Vec<u8> = (0..32).collect();
    out.sort_by_key(|c| c.count_ones());
    out
}

/// One menu condition for the map f (a pair of values) from cand to obj.
pub fn holds(cond: &str, cand: &Cand, obj: &Obj, f: &[usize; 2]) -> bool {
    let (r0, a0, b0) = *cand;
    let (n, r, a, b) = *obj;
    let pairs = || (0..2).flat_map(|x| (0..2).map(move |y| (x, y)));
    match cond {
        "P" => f[a0] == a && f[b0] == b,
        "E" => pairs().filter(|(x, y)| r0.has(*x, *y)).all(|(x, y)| r.has(f[x], f[y])),
        "NE" => pairs().filter(|(x, y)| !r0.has(*x, *y)).all(|(x, y)| !r.has(f[x], f[y])),
        "I" => f[0] != f[1],
        "S" => (0..n).all(|v| f.contains(&v)),
        other => panic!("unknown condition {other}"),
    }
}

/// The parts of the computation the tests replace one at a time.
pub struct Hooks<'a> {
    pub holds: &'a dyn Fn(&str, &Cand, &Obj, &[usize; 2]) -> bool,
    pub max_carrier: usize,
    pub objects: &'a dyn Fn(usize, bool, &Hooks) -> Vec<Obj>,
    pub has_loop: &'a dyn Fn(&Rel) -> bool,
}

impl Hooks<'static> {
    pub fn standard() -> Hooks<'static> {
        Hooks { holds: &holds, max_carrier: MAX_CARRIER, objects: &objects, has_loop: &has_loop }
    }
}

fn satisfied(cand: &Cand, obj: &Obj, f: &[usize; 2], hooks: &Hooks) -> u8 {
    let mut bits = 0;
    for (i, c) in MENU.iter().enumerate() {
        if (hooks.holds)(c, cand, obj, f) {
            bits |= 1 << i;
        }
    }
    bits
}

/// table[i][c] is true when every object has exactly one map from candidate i satisfying
/// every condition of class c.
pub fn initial_table(cands: &[Cand], objs: &[Obj], hooks: &Hooks) -> Vec<[bool; 32]> {
    let mut table = vec![[true; 32]; cands.len()];
    for (i, cand) in cands.iter().enumerate() {
        for obj in objs {
            let n = obj.0;
            let mut flags = Vec::with_capacity(n * n);
            for f0 in 0..n {
                for f1 in 0..n {
                    flags.push(satisfied(cand, obj, &[f0, f1], hooks));
                }
            }
            for c in 0..32u8 {
                if table[i][c as usize] && flags.iter().filter(|s| *s & c == c).count() != 1 {
                    table[i][c as usize] = false;
                }
            }
        }
    }
    table
}

pub fn class_name(c: u8) -> String {
    let parts: Vec<&str> = MENU.iter().enumerate().filter(|(i, _)| c >> i & 1 == 1).map(|(_, m)| *m).collect();
    format!("{{{}}}", parts.join(","))
}

fn class_of(names: &[&str]) -> u8 {
    names.iter().map(|n| 1u8 << MENU.iter().position(|m| m == n).unwrap()).sum()
}

pub fn run_checks(hooks: &Hooks) -> J {
    let cands = candidates();
    let all_classes = classes();
    let mut primary = Vec::new();
    let mut secondary = Vec::new();
    for n in 1..=hooks.max_carrier {
        primary.extend((hooks.objects)(n, false, hooks));
        secondary.extend((hooks.objects)(n, true, hooks));
    }
    let loop_free: Vec<usize> = (0..cands.len()).filter(|i| !(hooks.has_loop)(&cands[*i].0)).collect();

    let t1 = initial_table(&cands, &primary, hooks);
    let t2 = initial_table(&cands, &secondary, hooks);

    let mut admit1: Vec<String> = all_classes
        .iter()
        .filter(|c| (0..cands.len()).any(|i| t1[i][**c as usize]))
        .map(|c| class_name(*c))
        .collect();
    admit1.sort();
    let mut admit2: Vec<String> = all_classes
        .iter()
        .filter(|c| loop_free.iter().any(|i| t2[*i][**c as usize]))
        .map(|c| class_name(*c))
        .collect();
    admit2.sort();

    let initial_for = |names: &[&str]| -> Vec<Cand> {
        let c = class_of(names) as usize;
        (0..cands.len()).filter(|i| t1[*i][c]).map(|i| cands[i]).collect()
    };
    let distinct: BTreeSet<Cand> = cands.iter().copied().filter(|c| c.1 != c.2).collect();
    let init_p = initial_for(&["P"]);
    let init_pe = initial_for(&["P", "E"]);
    let init_pne = initial_for(&["P", "NE"]);
    let init_pene = initial_for(&["P", "E", "NE"]);
    let full = Rel::full(2);

    let mut counts: BTreeMap<&str, i64> = BTreeMap::new();
    counts.insert("candidates", cands.len() as i64);
    counts.insert("classes", all_classes.len() as i64);
    counts.insert("primary_objects", primary.len() as i64);
    counts.insert("secondary_objects", secondary.len() as i64);
    counts.insert("loop_free_candidates", loop_free.len() as i64);
    counts.insert("primary_cells", (t1.len() * 32) as i64);
    counts.insert("primary_initial_cells", t1.iter().flatten().filter(|v| **v).count() as i64);
    counts.insert(
        "secondary_initial_cells",
        loop_free.iter().map(|i| t2[*i].iter().filter(|v| **v).count()).sum::<usize>() as i64,
    );
    counts.insert("initial_for_P", init_p.len() as i64);
    counts.insert("initial_for_P_E", init_pe.len() as i64);
    counts.insert("initial_for_P_NE", init_pne.len() as i64);
    counts.insert("initial_for_P_E_NE", init_pene.len() as i64);

    let expected: BTreeMap<&str, i64> = [
        ("candidates", 32),
        ("classes", 32),
        ("primary_objects", 1 + 32 + 2304),
        ("secondary_objects", 4 + 192),
        ("loop_free_candidates", 4),
        ("primary_cells", 1024),
        ("primary_initial_cells", 16 + 2 + 2),
        ("secondary_initial_cells", 4 + 4 + 2 + 2 + 2 + 2),
        ("initial_for_P", 16),
        ("initial_for_P_E", 2),
        ("initial_for_P_NE", 2),
        ("initial_for_P_E_NE", 0),
    ]
    .into_iter()
    .collect();

    let mut want1 = vec!["{P}", "{P,E}", "{P,NE}"];
    want1.sort();
    let mut want2 = vec!["{P}", "{P,E}", "{P,NE}", "{P,I}", "{P,E,I}", "{P,NE,I}"];
    want2.sort();
    let mut checks: BTreeMap<&str, bool> = BTreeMap::new();
    checks.insert("primary_admitting_classes", admit1 == want1);
    checks.insert("secondary_admitting_classes", admit2 == want2);
    checks.insert(
        "P_initial_are_the_distinctly_pointed",
        init_p.iter().copied().collect::<BTreeSet<Cand>>() == distinct,
    );
    checks.insert(
        "P_E_initial_have_only_the_designated_pair",
        init_pe.iter().all(|c| c.0 == Rel::single(2, c.1, c.2) && c.1 != c.2),
    );
    checks.insert("P_NE_initial_are_full", init_pne.iter().all(|c| c.0 == full && c.1 != c.2));

    let mut mismatches: Vec<J> = counts
        .iter()
        .filter(|(k, v)| expected[*k] != **v)
        .map(|(k, v)| crate::jobj! { "count" => *k, "expected" => expected[k], "got" => *v })
        .collect();
    mismatches.extend(checks.iter().filter(|(_, v)| !**v).map(|(k, v)| crate::jobj! { "check" => *k, "got" => *v }));
    let mut res = crate::jobj! {
        "ok" => mismatches.is_empty(), "label" => LABEL, "mismatches" => J::Arr(mismatches),
        "max_carrier" => hooks.max_carrier,
        "primary_admitting" => admit1, "secondary_admitting" => admit2,
    };
    for (k, v) in counts {
        res.set(k, v);
    }
    for (k, v) in checks {
        res.set(k, v);
    }
    res
}

/// Print the report and the verdict; return the exit code.
pub fn main() -> i32 {
    let res = run_checks(&Hooks::standard());
    println!("{}", res.dumps(None, true));
    let ok = res["ok"] == J::Bool(true);
    println!("{}", if ok { "PASS" } else { "FAIL" });
    if ok {
        0
    } else {
        1
    }
}
