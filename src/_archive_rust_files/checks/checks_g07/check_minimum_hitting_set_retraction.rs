//! Finite computation: all cardinality-minimum retractions (hitting sets of conflict sets over
//! non-axiom hypotheses) by two independent methods, a weight stage that keeps the
//! least-weight ones among them, a census over a stated finite class, and three property
//! checks. Port of `scripts/check_minimum_hitting_set_retraction.py`.
//!
//! What is computed. Objects: a hypothesis universe {0,..,4}, a subset marked as axioms (never
//! retracted), and a family of conflict sets (nonempty sets of hypotheses that cannot all be
//! kept). A retraction R is a subset of the NON-AXIOM hypotheses meeting every conflict set.
//! Wherever "minimum" appears, the task is "restore consistency", the comparison class is
//! "all subsets of the non-axiom hypotheses", and the cost measure is first |R|; then, among
//! the sets of minimum cardinality, the weight sum (weight of h is the rank h+1, this check's
//! choice); then the sorted tuple of hypothesis numbers (ordering only).
//! - Method A (brute force): every subset of the non-axiom hypotheses is tested (bitmasks).
//! - Method B (independent): iterative deepening on |R| with a branch on the first unhit
//!   conflict set, stopping at the first size that yields a hitting set. A and B share only
//!   the instance encoding. Disagreements are counted.
//! - Weight stage: from the cardinality-minimum sets keep those with the least weight sum.
//! - Three property checks on every weight-minimum set of every instance that has a hitting
//!   set: (a) no conflict set lies inside the kept set (the definition of a retraction, so a
//!   definitional check); (b) an instance with no conflict sets gives the empty retraction;
//!   (c) no axiom is retracted. These are not an audit of the legacy postulate checker.
//! - Refusal: an instance with a conflict set made only of axioms has no retraction and is
//!   refused (counted, never silently dropped).
//!
//! Source: 19L57G1 at revision 217130a61a1c591d42f746f7508ffa27b6f7b03b, paths
//! research/x302_operational_reasoning/reasoning.py (compute_minimal_retractions),
//! research/x302_operational_reasoning/tests/test_reasoning.py,
//! research/x302_operational_reasoning/lean/OperationalReasoning.lean (IsHittingSet). The
//! legacy routine works on conflict sets only; axioms as a marked subset are a change of
//! encoding.
//!
//! Bound: 5 hypotheses; every axiom set (32); every family of at most 3 distinct nonempty
//! conflict sets (1 + 31 + 465 + 4495 = 4992 families); 159744 instances. Fixed ranks h+1.
//!
//! Cost measure: subsets of the non-axiom hypotheses examined by method A, summed over the
//! instances that have a retraction (method B's work is not counted).
//!
//! A pass shows: at this bound, A and B return identical sets of cardinality-minimum
//! retractions and the three property checks hold on every weight-minimum set, with the stated
//! counts. A pass does not show: anything for more hypotheses or conflict sets, any statement
//! about the legacy tests, or any general claim about belief revision. No Omega Lean theorem
//! is instantiated here.
//!
//! AuthorityEffect: None; finite check. Arithmetic is integers only.

use crate::pyjson::{obj, Style, J};
use std::collections::{BTreeMap, BTreeSet};

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const N: u8 = 5;
pub const MAX_CONFLICTS: usize = 3;
pub const BOUND: &str = "5 hypotheses, all 32 axiom sets, all families of at most 3 distinct nonempty \
conflict sets (4992 families, 159744 instances), ranks h+1";
pub const PROPERTY_KEYS: [&str; 3] = ["conflict_survives", "nonempty_without_conflicts", "axiom_retracted"];

/// A set of hypotheses as a sorted list.
pub type Set = Vec<u8>;

/// The expected counts, as the JSON object the check compares against.
pub fn expected() -> J {
    obj(vec![
        ("families", J::from(4992)),
        ("instances", J::from(159744)),
        ("refused_all_axiom_conflict", J::from(68556)),
        ("with_retraction", J::from(91188)),
        ("min_size_distribution", obj(vec![("0", J::from(32)), ("1", J::from(48851)), ("2", J::from(41200)), ("3", J::from(1105))])),
        ("non_unique_minimum", J::from(24511)),
        ("method_disagreements", J::from(0)),
        ("non_unique_after_weight", J::from(111)),
        ("property_checks", J::from(91299)),
        ("property_failures", obj(PROPERTY_KEYS.iter().map(|k| (*k, J::from(0))).collect())),
        ("negative_cases_refused", J::from(4)),
    ])
}

pub fn rank(h: u8) -> u32 {
    u32::from(h) + 1
}

/// Entrenchment weight sum of a retraction (weight of h is rank(h) = h+1).
pub fn weight(r: &[u8]) -> u32 {
    r.iter().map(|h| rank(*h)).sum()
}

fn order_key(r: &Set) -> (usize, u32, Set) {
    (r.len(), weight(r), r.clone())
}

fn mask(s: &[u8]) -> u32 {
    s.iter().fold(0, |m, h| m | 1 << h)
}

fn members(m: u32) -> Set {
    (0..N).filter(|h| m >> h & 1 == 1).collect()
}

/// Method A. `(Some(sorted minimum retractions), subsets examined)`, or `(None, 0)` when a
/// conflict set consists of axioms only.
pub fn method_a(axioms: &[u8], conflicts: &[Set]) -> (Option<Vec<Set>>, u64) {
    let amask = mask(axioms);
    let cm: Vec<u32> = conflicts.iter().map(|c| mask(c)).collect();
    if cm.iter().any(|c| c & !amask == 0) {
        return (None, 0);
    }
    let free: Set = (0..N).filter(|h| !axioms.contains(h)).collect();
    let (mut best, mut found, mut seen): (Option<u32>, Vec<u32>, u64) = (None, Vec::new(), 0);
    for bits in 0u32..1 << free.len() {
        seen += 1;
        let m = (0..free.len()).filter(|i| bits >> i & 1 == 1).fold(0, |m, i| m | 1 << free[i]);
        if cm.iter().all(|c| m & c != 0) {
            let size = m.count_ones();
            if best.map_or(true, |b| size < b) {
                best = Some(size);
                found = vec![m];
            } else if best == Some(size) {
                found.push(m);
            }
        }
    }
    let mut sets: Vec<Set> = found.into_iter().map(members).collect();
    sets.sort_by_key(order_key);
    (Some(sets), seen)
}

/// Method B: iterative deepening with a branch on the first unhit conflict set, on sorted
/// sets (no bitmasks). `None` when a conflict set consists of axioms only.
pub fn method_b(axioms: &[u8], conflicts: &[Set]) -> Option<Vec<Set>> {
    let ax: BTreeSet<u8> = axioms.iter().copied().collect();
    let fam: Vec<BTreeSet<u8>> = conflicts.iter().map(|c| c.iter().copied().collect()).collect();
    if fam.iter().any(|c| c.is_subset(&ax)) {
        return None;
    }
    let free: BTreeSet<u8> = (0..N).filter(|h| !ax.contains(h)).collect();
    fn grow(fam: &[BTreeSet<u8>], free: &BTreeSet<u8>, chosen: &BTreeSet<u8>, budget: usize, out: &mut BTreeSet<BTreeSet<u8>>) {
        let Some(unhit) = fam.iter().find(|c| c.is_disjoint(chosen)) else {
            out.insert(chosen.clone());
            return;
        };
        if budget == 0 {
            return;
        }
        for h in unhit.intersection(free) {
            let mut next = chosen.clone();
            next.insert(*h);
            grow(fam, free, &next, budget - 1, out);
        }
    }
    for k in 0..=free.len() {
        let mut out = BTreeSet::new();
        grow(&fam, &free, &BTreeSet::new(), k, &mut out);
        if !out.is_empty() {
            let mut sets: Vec<Set> = out.into_iter().map(|r| r.into_iter().collect()).collect();
            sets.sort_by_key(order_key);
            return Some(sets);
        }
    }
    Some(Vec::new())
}

pub fn is_hitting(r: &[u8], conflicts: &[Set]) -> bool {
    conflicts.iter().all(|c| c.iter().any(|h| r.contains(h)))
}

/// Reasons for refusal (empty means accepted as a retraction).
pub fn verify_retraction(r: &[u8], axioms: &[u8], conflicts: &[Set]) -> Vec<&'static str> {
    let mut why = Vec::new();
    if r.iter().any(|h| axioms.contains(h)) {
        why.push("retracts an axiom");
    }
    if !is_hitting(r, conflicts) {
        why.push("does not hit every conflict set");
    }
    why
}

/// Accept only a retraction of least cardinality (class: subsets of non-axiom hypotheses;
/// cost: |R|), checked against method A.
pub fn verify_minimum(r: &[u8], axioms: &[u8], conflicts: &[Set]) -> Vec<&'static str> {
    let mut why = verify_retraction(r, axioms, conflicts);
    match method_a(axioms, conflicts).0 {
        None => why.push("no retraction exists"),
        Some(mins) => {
            if why.is_empty() && mins.first().map(Vec::len) != Some(r.len()) {
                why.push("not of minimum cardinality");
            }
        }
    }
    why
}

/// From the cardinality-minimum sets keep those of least weight sum.
pub fn weight_stage(card_min: &[Set]) -> Vec<Set> {
    let Some(w) = card_min.iter().map(|r| weight(r)).min() else { return Vec::new() };
    card_min.iter().filter(|r| weight(r) == w).cloned().collect()
}

/// Keys of failed checks for one retraction r: (a) a conflict set lies inside the kept set
/// (definitional), (b) nonempty retraction although there are no conflicts, (c) an axiom is
/// retracted.
pub fn property_checks(axioms: &[u8], conflicts: &[Set], r: &[u8]) -> Vec<&'static str> {
    let mut bad = Vec::new();
    if conflicts.iter().any(|c| c.iter().all(|h| !r.contains(h))) {
        bad.push(PROPERTY_KEYS[0]);
    }
    if conflicts.is_empty() && !r.is_empty() {
        bad.push(PROPERTY_KEYS[1]);
    }
    if r.iter().any(|h| axioms.contains(h)) {
        bad.push(PROPERTY_KEYS[2]);
    }
    bad
}

/// All k-subsets of `items`, in lexicographic order of positions.
fn combinations<T: Clone>(items: &[T], k: usize) -> Vec<Vec<T>> {
    fn go<T: Clone>(items: &[T], k: usize, start: usize, cur: &mut Vec<T>, out: &mut Vec<Vec<T>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..items.len() {
            cur.push(items[i].clone());
            go(items, k, i + 1, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    go(items, k, 0, &mut Vec::new(), &mut out);
    out
}

/// Every family of at most [`MAX_CONFLICTS`] distinct nonempty conflict sets.
pub fn families() -> Vec<Vec<Set>> {
    let universe: Set = (0..N).collect();
    let subsets: Vec<Set> = (1..=usize::from(N)).flat_map(|k| combinations(&universe, k)).collect();
    (0..=MAX_CONFLICTS).flat_map(|m| combinations(&subsets, m)).collect()
}

pub fn axiom_sets() -> Vec<Set> {
    let universe: Set = (0..N).collect();
    (0..=usize::from(N)).flat_map(|k| combinations(&universe, k)).collect()
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Census {
    pub families: u64,
    pub instances: u64,
    pub refused_all_axiom_conflict: u64,
    pub with_retraction: u64,
    pub non_unique_minimum: u64,
    pub non_unique_after_weight: u64,
    pub method_disagreements: u64,
    pub property_checks: u64,
    pub cost: u64,
    pub min_size_distribution: BTreeMap<usize, u64>,
    pub property_failures: BTreeMap<&'static str, u64>,
}

pub fn census() -> Census {
    let mut out = Census { property_failures: PROPERTY_KEYS.iter().map(|k| (*k, 0)).collect(), ..Census::default() };
    let axs = axiom_sets();
    for fam in families() {
        out.families += 1;
        for ax in &axs {
            out.instances += 1;
            let (a, seen) = method_a(ax, &fam);
            let b = method_b(ax, &fam);
            out.cost += seen;
            if a != b {
                out.method_disagreements += 1;
            }
            let Some(a) = a else {
                out.refused_all_axiom_conflict += 1;
                continue;
            };
            out.with_retraction += 1;
            *out.min_size_distribution.entry(a[0].len()).or_default() += 1;
            if a.len() > 1 {
                out.non_unique_minimum += 1;
            }
            let wmin = weight_stage(&a);
            if wmin.len() > 1 {
                out.non_unique_after_weight += 1;
            }
            for r in &wmin {
                out.property_checks += 1;
                for k in property_checks(ax, &fam, r) {
                    *out.property_failures.entry(k).or_default() += 1;
                }
            }
        }
    }
    out
}

/// Hand-known: conflicts {0,1},{0,2},{1,2}, no axioms. Minimum size 2; the candidates have
/// rank sums 3, 4, 5; the weight stage keeps only (0,1).
pub fn control() -> bool {
    let conf: Vec<Set> = vec![vec![0, 1], vec![0, 2], vec![1, 2]];
    let (a, _) = method_a(&[], &conf);
    let b = method_b(&[], &conf);
    let Some(a) = a else { return false };
    Some(&a) == b.as_ref()
        && a == conf
        && weight_stage(&a) == vec![vec![0, 1]]
        && verify_minimum(&a[0], &[], &conf).is_empty()
        && property_checks(&[], &conf, &a[0]).is_empty()
}

/// Each entry: (name, refused?). A false value is a failure of the check.
pub fn negative_cases() -> Vec<(&'static str, bool)> {
    let conf: Vec<Set> = vec![vec![0, 1], vec![2, 3]];
    vec![
        ("non_hitting_set {0} on {0,1},{2,3}", !verify_retraction(&[0], &[], &conf).is_empty()),
        // {0,1,2,3} hits both but |R|=4 > 2: refused by the minimality check
        (
            "non_minimum_hitting_set {0,1,2,3} on {0,1},{2,3}",
            verify_retraction(&[0, 1, 2, 3], &[], &conf).is_empty() && !verify_minimum(&[0, 1, 2, 3], &[], &conf).is_empty(),
        ),
        (
            "all_axiom_conflict {1,2} with axioms {1,2}",
            method_a(&[1, 2], &[vec![1, 2]]).0.is_none() && method_b(&[1, 2], &[vec![1, 2]]).is_none(),
        ),
        // a retraction containing an axiom is refused by both the verifier and check (c)
        (
            "axiom_in_retraction {1} with axioms {1} on {0,1}",
            !verify_retraction(&[1], &[1], &[vec![0, 1]]).is_empty() && property_checks(&[1], &[vec![0, 1]], &[1]) == ["axiom_retracted"],
        ),
    ]
}

/// Compare a census with `expected`; the JSON object the check prints (with `ok`).
pub fn check_census(c: &Census, expected: &J) -> J {
    let neg = negative_cases();
    let got: Vec<(&str, J)> = vec![
        ("families", J::from(c.families)),
        ("instances", J::from(c.instances)),
        ("refused_all_axiom_conflict", J::from(c.refused_all_axiom_conflict)),
        ("with_retraction", J::from(c.with_retraction)),
        ("min_size_distribution", J::Obj(c.min_size_distribution.iter().map(|(k, v)| (k.to_string(), J::from(*v))).collect())),
        ("non_unique_minimum", J::from(c.non_unique_minimum)),
        ("non_unique_after_weight", J::from(c.non_unique_after_weight)),
        ("method_disagreements", J::from(c.method_disagreements)),
        ("property_checks", J::from(c.property_checks)),
        ("property_failures", J::Obj(PROPERTY_KEYS.iter().map(|k| (k.to_string(), J::from(c.property_failures.get(k).copied().unwrap_or(0)))).collect())),
        ("negative_cases_refused", J::from(neg.iter().filter(|(_, v)| *v).count())),
    ];
    let same = |a: &J, b: &J| a.dumps(Style::SORTED) == b.dumps(Style::SORTED);
    let mut mism: Vec<J> = got
        .iter()
        .filter(|(k, v)| !expected.get(k).map_or(false, |e| same(e, v)))
        .map(|(k, v)| obj(vec![("count", J::from(*k)), ("expected", expected.get(k).cloned().unwrap_or(J::Null)), ("got", v.clone())]))
        .collect();
    let ctl = control();
    if !ctl {
        mism.push(obj(vec![("count", J::from("control")), ("expected", J::from(true)), ("got", J::from(false))]));
    }
    for (name, refused) in &neg {
        if !refused {
            mism.push(obj(vec![("count", J::from(format!("negative:{name}"))), ("expected", J::from("refused")), ("got", J::from("accepted"))]));
        }
    }
    let mut res: Vec<(String, J)> = got.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
    res.push(("ok".into(), J::from(mism.is_empty())));
    res.push(("mismatches".into(), J::Arr(mism)));
    res.push(("label".into(), J::from(LABEL)));
    res.push(("bound".into(), J::from(BOUND)));
    res.push(("cost".into(), J::from(c.cost)));
    res.push(("control_ok".into(), J::from(ctl)));
    res.push(("negative_cases".into(), J::Obj(neg.iter().map(|(n, v)| (n.to_string(), J::from(*v))).collect())));
    J::Obj(res)
}

pub fn run_checks(expected: &J) -> J {
    check_census(&census(), expected)
}

/// Prints the result object (sorted keys) and PASS or FAIL; exit code 0 or 1.
pub fn main() -> i32 {
    let res = run_checks(&expected());
    let ok = res.get("ok") == Some(&J::Bool(true));
    println!("{}", res.dumps(Style::SORTED));
    println!("{}", if ok { "PASS" } else { "FAIL" });
    i32::from(!ok)
}
