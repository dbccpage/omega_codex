//! Brute-force replay of the retention (64 -> 19) and functional (32 -> 20)
//! signature censuses of lean4/WitnessedDifference/SignatureCensus.lean. Every
//! figure is FINITE_COMPUTATION. (Port of `scripts/check_signature_census.py`.)
//!
//! Sources (read-only references, reconstructed from the stated claims; nothing
//! is copied):
//! - TFQM 127b1519ded2786543d727ecb666dcdf079c1795,
//!   code/rust/src/category_theory/finite_functional_classification.rs
//!   (`RetentionSignature::is_realizable`, `FunctionalSignature::is_realizable`,
//!   the two implication-countermodel functions).
//! - PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
//!   code/rust/tests/core_category_theory/finite_functional_classification.rs
//!   (19 and 20 realised, exhaustive necessity check over machines with at most
//!   three states).
//!
//! Retention model: n >= 1 states, raw reports, recognized reports (refused
//! unless they factor through raw report equality), and one successor table per
//! input. Signature (N, V, O, T, K, A): two states; every input column a
//! permutation; raw injective; two different raw reports with one recognition;
//! the behavioral quotient (Moore partition refinement on recognized reports)
//! has n classes; some input moves some state.
//! Functional model: presentation q, report s, context t (a total map on the
//! states), target b. Signature (F, P, S, C, B): s constant on q-fibres; q
//! t-stable; s t-stable; s = b; q not injective.
//!
//! What is checked.
//! 1. Necessity corroboration: every retention model with n <= 3, raw labels in
//!    0..n, recognized labels in {0, 1}, one input, and every functional model
//!    with n <= 3, all labels in 0..n, has a signature accepted by the criterion.
//! 2. Sufficiency by search, independent of the Lean tables: the accepted
//!    signatures are exactly those found by search over n <= 4 (retention) and
//!    n <= 3 (functional).
//! 3. The Lean witness tables `rreports` and `fdata`, parsed from the match arms
//!    in the Lean source, with the `rsucc` and `fwit` rules restated here,
//!    realise the signature they are built for.
//! 4. Implication countermodels: a literal implication fails exactly when an
//!    accepted signature satisfies the premises and refutes the conclusion.
//! 5. Refusals: invalid models (non-factoring recognition, wrong lengths,
//!    out-of-range successor, negative label) and out-of-range literal indices
//!    are errors.
//!
//! Not checked: models with several inputs beyond the one fixture, infinite
//! carriers, or anything beyond these finite searches; the Lean module carries
//! the general statements. The `rsucc`/`fwit` rules are restated by hand; the
//! check only confirms that the Lean lines they restate each occur once in the
//! source ([`LEAN_RULES`]), not that the restatement is the same function.

use crate::jobj;
use crate::pyjson::J;
use codex_check_common::repo_path;
use std::collections::{BTreeMap, BTreeSet};

pub const RETENTION_FIELDS: [&str; 6] = ["N", "V", "O", "T", "K", "A"];
pub const FUNCTIONAL_FIELDS: [&str; 5] = ["F", "P", "S", "C", "B"];

pub type RSig = [bool; 6];
pub type FSig = [bool; 5];

// ---------------------------------------------------------------- criteria
pub fn rcrit(sig: &RSig) -> bool {
    let [n, v, o, t, k, a] = *sig;
    if !n {
        return v && o && !t && k && !a;
    }
    if o && !t && !k {
        return false;
    }
    a || (v && k == (o && !t))
}

pub fn fcrit(sig: &FSig) -> bool {
    let [f, p, s, _c, b] = *sig;
    (b || f) && !(f && p && !s)
}

/// All 64 retention tuples, first coordinate most significant, false before true.
pub fn all_r() -> Vec<RSig> {
    (0..64u32).map(|c| std::array::from_fn(|i| (c >> (5 - i)) & 1 == 1)).collect()
}

/// All 32 functional tuples, same order.
pub fn all_f() -> Vec<FSig> {
    (0..32u32).map(|c| std::array::from_fn(|i| (c >> (4 - i)) & 1 == 1)).collect()
}

// ---------------------------------------------------------------- retention models
fn check_int_list(xs: &[i64], name: &str) -> Result<(), String> {
    if xs.iter().any(|&x| x < 0) {
        return Err(format!("{name} must be a list of non-negative ints"));
    }
    Ok(())
}

fn distinct(xs: &[i64]) -> usize {
    xs.iter().collect::<BTreeSet<_>>().len()
}

/// Number of classes of the coarsest partition refining recognized reports and
/// preserved by every successor column (Moore minimisation). Every column must
/// be a total map on the states.
pub fn behavioral_classes(recognized: &[i64], columns: &[Vec<i64>]) -> usize {
    let n = recognized.len();
    let mut block: Vec<i64> = recognized.to_vec();
    loop {
        let mut index: BTreeMap<Vec<i64>, i64> = BTreeMap::new();
        let mut new = Vec::with_capacity(n);
        for x in 0..n {
            let mut key = vec![block[x]];
            key.extend(columns.iter().map(|col| block[col[x] as usize]));
            let next_id = index.len() as i64;
            new.push(*index.entry(key).or_insert(next_id));
        }
        if index.len() == distinct(&block) {
            return index.len();
        }
        block = new;
    }
}

pub fn retention_signature(raw: &[i64], recognized: &[i64], columns: &[Vec<i64>]) -> Result<RSig, String> {
    check_int_list(raw, "raw")?;
    check_int_list(recognized, "recognized")?;
    let n = raw.len();
    if n == 0 || recognized.len() != n {
        return Err("raw and recognized must have the same positive length".into());
    }
    let mut factor: BTreeMap<i64, i64> = BTreeMap::new();
    for (&r, &s) in raw.iter().zip(recognized) {
        if *factor.entry(r).or_insert(s) != s {
            return Err("recognized report does not factor through raw report".into());
        }
    }
    for col in columns {
        check_int_list(col, "successor")?;
        if col.len() != n || col.iter().any(|&y| y >= n as i64) {
            return Err("successor column must be a total map on the states".into());
        }
    }
    let tolerance = distinct(raw) != distinct(recognized);
    Ok([
        n > 1,
        columns.iter().all(|col| distinct(col) == n),
        distinct(raw) == n,
        tolerance,
        behavioral_classes(recognized, columns) == n,
        columns.iter().any(|col| (0..n).any(|x| col[x] != x as i64)),
    ])
}

pub type RModel = (Vec<i64>, Vec<i64>, Vec<Vec<i64>>);
pub type FModel = (Vec<i64>, Vec<i64>, Vec<i64>, Vec<i64>);

/// All tuples in `0..base` of the given length, last coordinate fastest.
fn product(base: usize, len: usize) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for _ in 0..len {
        out = out
            .into_iter()
            .flat_map(|p: Vec<i64>| {
                (0..base as i64).map(move |v| {
                    let mut q = p.clone();
                    q.push(v);
                    q
                })
            })
            .collect();
    }
    out
}

/// Calls `visit` on every one-input retention model with n states, raw labels in
/// `0..raw_labels` and recognized labels in `0..rec_labels` (recognition chosen
/// per raw value, so it always factors); stops when `visit` returns false.
pub fn retention_models(n: usize, raw_labels: usize, rec_labels: usize, mut visit: impl FnMut(&RModel) -> bool) {
    let successors = product(n, n);
    for raw in product(raw_labels, n) {
        let values: Vec<i64> = raw.iter().copied().collect::<BTreeSet<_>>().into_iter().collect();
        for rmap in product(rec_labels, values.len()) {
            let recognized: Vec<i64> =
                raw.iter().map(|r| rmap[values.iter().position(|v| v == r).expect("value present")]).collect();
            for succ in &successors {
                if !visit(&(raw.clone(), recognized.clone(), vec![succ.clone()])) {
                    return;
                }
            }
        }
    }
}

// ---------------------------------------------------------------- functional models
pub fn functional_signature(q: &[i64], s: &[i64], t: &[i64], b: &[i64]) -> Result<FSig, String> {
    for (xs, name) in [(q, "q"), (s, "s"), (t, "t"), (b, "b")] {
        check_int_list(xs, name)?;
    }
    let n = q.len();
    if n == 0 || s.len() != n || t.len() != n || b.len() != n || t.iter().any(|&y| y >= n as i64) {
        return Err("functional model needs equal positive lengths and total t".into());
    }
    let mut factor: BTreeMap<i64, i64> = BTreeMap::new();
    let mut linked = true;
    for (&qx, &sx) in q.iter().zip(s) {
        if *factor.entry(qx).or_insert(sx) != sx {
            linked = false;
        }
    }
    Ok([
        linked,
        (0..n).all(|x| q[x] == q[t[x] as usize]),
        (0..n).all(|x| s[x] == s[t[x] as usize]),
        s == b,
        distinct(q) < n,
    ])
}

/// Every functional model with n states and labels in 0..n, each once with
/// target equal to the report and once with the target's first entry raised.
pub fn functional_models(n: usize) -> Vec<FModel> {
    let tuples = product(n, n);
    let mut out = Vec::new();
    for q in &tuples {
        for s in &tuples {
            for t in &tuples {
                out.push((q.clone(), s.clone(), t.clone(), s.clone()));
                let mut bad = s.clone();
                bad[0] += 1;
                out.push((q.clone(), s.clone(), t.clone(), bad));
            }
        }
    }
    out
}

// ---------------------------------------------------------------- Lean witness tables
pub const LEAN_SOURCE_REL: &str = "fm/lean/WitnessedDifference/SignatureCensus.lean";

pub fn lean_source_text() -> Result<String, String> {
    let path = repo_path(LEAN_SOURCE_REL);
    std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))
}

/// One match arm: patterns (`None` for `_`) and the pair of lists it returns.
pub type Arm = (Vec<Option<bool>>, (Vec<i64>, Vec<i64>));

fn nums(text: &str) -> Result<Vec<i64>, String> {
    text.replace(' ', "")
        .split(',')
        .filter(|x| !x.is_empty())
        .map(|x| x.parse::<i64>().map_err(|e| format!("bad number {x:?}: {e}")))
        .collect()
}

/// A row of the form `| pat, pat, ... => ([nums], [nums])` (surrounding
/// whitespace allowed), split into its three texts; `None` for any other row.
fn split_arm(row: &str) -> Option<(&str, &str, &str)> {
    let rest = row.trim().strip_prefix('|')?;
    let (pats, value) = rest.split_once("=>")?;
    let pats = pats.trim();
    if pats.is_empty() || !pats.chars().all(|c| c.is_ascii_lowercase() || matches!(c, '_' | ',' | ' ')) {
        return None;
    }
    let digits = |s: &str| s.chars().all(|c| c.is_ascii_digit() || matches!(c, ',' | ' '));
    let value = value.trim().strip_prefix("([")?;
    let (first, value) = value.split_once("],")?;
    let value = value.trim_start().strip_prefix('[')?;
    let second = value.strip_suffix("])")?;
    (digits(first) && digits(second)).then_some((pats, first, second))
}

/// Match arms of `def <name>` in the Lean module, in source order, read up to
/// the first blank line after the `def` line. `source` replaces the file text.
pub fn parse_lean_table(name: &str, source: Option<&str>) -> Result<Vec<Arm>, String> {
    let owned;
    let text = match source {
        Some(t) => t,
        None => {
            owned = lean_source_text()?;
            &owned
        }
    };
    let lines: Vec<&str> = text.split('\n').collect();
    let head = format!("def {name} ");
    let i = lines
        .iter()
        .position(|row| row.starts_with(&head))
        .ok_or_else(|| format!("def {name} not found in the Lean source"))?;
    let mut arms = Vec::new();
    for row in &lines[i + 1..] {
        if row.trim().is_empty() {
            break;
        }
        let Some((pats, first, second)) = split_arm(row) else { continue };
        let pats = pats
            .split(',')
            .map(|w| match w.trim() {
                "true" => Ok(Some(true)),
                "false" => Ok(Some(false)),
                "_" => Ok(None),
                other => Err(format!("unknown pattern {other:?} in def {name}")),
            })
            .collect::<Result<Vec<_>, String>>()?;
        arms.push((pats, (nums(first)?, nums(second)?)));
    }
    if arms.is_empty() {
        return Err(format!("no match arms parsed for {name}"));
    }
    Ok(arms)
}

/// The value of the first arm whose patterns match `key`.
pub fn lookup(arms: &[Arm], key: &[bool]) -> Result<(Vec<i64>, Vec<i64>), String> {
    arms.iter()
        .find(|(pats, _)| pats.len() == key.len() && pats.iter().zip(key).all(|(p, k)| p.is_none_or(|p| p == *k)))
        .map(|(_, value)| value.clone())
        .ok_or_else(|| format!("no arm matches {key:?}"))
}

/// Lean lines whose rule the functions below restate; each must occur once.
pub const LEAN_RULES: [&str; 8] = [
    "if !A then x else if V then (x + 1) % n else if K then min (x + 1) (n - 1) else 0",
    "else ⟨1, [0], [0], [0]⟩",
    "let p := rreports b.O b.T b.K",
    "let q := if b.B then [0, 0, 1] else [0, 1]",
    "let d := fdata b.F b.P b.S b.B",
    "| r :: rs => (if b.C then r else r + 1) :: rs",
    "fun _ x => ⟨m.succ.getD x.val 0 % m.n, Nat.mod_lt _ x.pos⟩",
    "def RWit.recog (m : RWit) : Nat → Nat := fun r => m.rmap.getD r 0",
];

/// Witness of `rwit`: reports parsed from `rreports` (match on K, O, T),
/// successor by the `rsucc` rule (identity, cycle, saturating step, constant 0).
pub fn lean_rwit(sig: &RSig, source: Option<&str>) -> Result<RModel, String> {
    let [n_, v, o, t, k, a] = *sig;
    if !n_ {
        return Ok((vec![0], vec![0], vec![vec![0]]));
    }
    let (raw, rmap) = lookup(&parse_lean_table("rreports", source)?, &[k, o, t])?;
    let n = raw.len() as i64;
    let succ = |x: i64| -> i64 {
        if !a {
            x
        } else if v {
            (x + 1) % n
        } else if k {
            (x + 1).min(n - 1)
        } else {
            0
        }
    };
    let recognized = raw.iter().map(|&r| rmap.get(r as usize).copied().unwrap_or(0)).collect();
    Ok((raw, recognized, vec![(0..n).map(succ).collect()]))
}

/// Witness of `fwit`: report and context parsed from `fdata` (match on B, F, P, S).
pub fn lean_fwit(sig: &FSig, source: Option<&str>) -> Result<FModel, String> {
    let [f, p, s_, c, b] = *sig;
    let q: Vec<i64> = if b { vec![0, 0, 1] } else { vec![0, 1] };
    let (s, t) = lookup(&parse_lean_table("fdata", source)?, &[b, f, p, s_])?;
    let mut target = s.clone();
    if !c {
        *target.first_mut().ok_or("fdata report list is empty")? += 1;
    }
    // the Lean witness reads t mod n
    let n = q.len() as i64;
    Ok((q, s, t.iter().map(|x| x % n).collect(), target))
}

// ---------------------------------------------------------------- implication checker
/// An accepted signature satisfying every premise literal (index, value) and
/// refuting the conclusion literal, or `None` when the implication holds on the
/// whole accepted class (also when the premises contradict each other).
/// `kind` is "retention"; anything else is read as functional. A literal index
/// outside the signature width is an error.
pub fn implication_countermodel(
    kind: &str,
    premises: &[(i64, bool)],
    conclusion: (i64, bool),
) -> Result<Option<Vec<bool>>, String> {
    let universe: Vec<(Vec<bool>, bool)> = if kind == "retention" {
        all_r().iter().map(|s| (s.to_vec(), rcrit(s))).collect()
    } else {
        all_f().iter().map(|s| (s.to_vec(), fcrit(s))).collect()
    };
    let width = universe[0].0.len() as i64;
    for &(index, _) in premises.iter().chain([&conclusion]) {
        if !(0..width).contains(&index) {
            return Err("literal index out of range".into());
        }
    }
    let (ci, cv) = conclusion;
    Ok(universe
        .into_iter()
        .find(|(sig, accepted)| {
            sig[ci as usize] != cv && premises.iter().all(|&(i, v)| sig[i as usize] == v) && *accepted
        })
        .map(|(sig, _)| sig))
}

// ---------------------------------------------------------------- searches
/// (signatures seen with n <= 3, signatures seen with n <= 4, models whose
/// signature the criterion rejects). The n = 4 pass stops once every accepted
/// tuple is seen.
pub fn search_retention() -> Result<(BTreeSet<RSig>, BTreeSet<RSig>, Vec<RModel>), String> {
    let mut seen_small = BTreeSet::new();
    let mut bad = Vec::new();
    let mut error = None;
    for n in 1..4 {
        retention_models(n, n, 2, |model| match retention_signature(&model.0, &model.1, &model.2) {
            Ok(sig) => {
                seen_small.insert(sig);
                if !rcrit(&sig) {
                    bad.push(model.clone());
                }
                true
            }
            Err(e) => {
                error = Some(e);
                false
            }
        });
    }
    let mut seen = seen_small.clone();
    let mut missing: BTreeSet<RSig> = all_r().into_iter().filter(|s| rcrit(s) && !seen.contains(s)).collect();
    retention_models(4, 4, 2, |model| {
        if missing.is_empty() {
            return false;
        }
        match retention_signature(&model.0, &model.1, &model.2) {
            Ok(sig) => {
                if !rcrit(&sig) {
                    bad.push(model.clone());
                }
                seen.insert(sig);
                missing.remove(&sig);
                true
            }
            Err(e) => {
                error = Some(e);
                false
            }
        }
    });
    match error {
        Some(e) => Err(e),
        None => Ok((seen_small, seen, bad)),
    }
}

/// (signatures seen with n <= 3, models whose signature the criterion rejects).
pub fn search_functional() -> Result<(BTreeSet<FSig>, Vec<FModel>), String> {
    let mut seen = BTreeSet::new();
    let mut bad = Vec::new();
    for n in 1..4 {
        for model in functional_models(n) {
            let sig = functional_signature(&model.0, &model.1, &model.2, &model.3)?;
            seen.insert(sig);
            if !fcrit(&sig) {
                bad.push(model);
            }
        }
    }
    Ok((seen, bad))
}

// ---------------------------------------------------------------- cases
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub case: String,
    pub ok: bool,
    pub detail: String,
}

fn case(name: &str, ok: bool, detail: String) -> Case {
    Case { case: name.to_string(), ok, detail }
}

/// `(True, False, ...)` as Python prints a tuple of bools.
fn py_tuple(sig: &[bool]) -> String {
    let items: Vec<&str> = sig.iter().map(|b| if *b { "True" } else { "False" }).collect();
    format!("({})", items.join(", "))
}

fn py_str_list(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| format!("'{s}'")).collect::<Vec<_>>().join(", "))
}

pub fn run_cases() -> Result<Vec<Case>, String> {
    let mut res = Vec::new();
    let all_r = all_r();
    let all_f = all_f();
    let accepted_r: BTreeSet<RSig> = all_r.iter().copied().filter(rcrit).collect();
    let accepted_f: BTreeSet<FSig> = all_f.iter().copied().filter(fcrit).collect();
    res.push(case("retention_count", accepted_r.len() == 19, format!("{} of {} accepted", accepted_r.len(), all_r.len())));
    res.push(case("functional_count", accepted_f.len() == 20, format!("{} of {} accepted", accepted_f.len(), all_f.len())));

    // necessity corroboration and search, retention
    let (seen_small, seen, bad) = search_retention()?;
    res.push(case(
        "retention_necessity_n_le_3",
        bad.is_empty() && seen_small.is_subset(&accepted_r),
        format!("{} signatures seen, {} rejected models", seen_small.len(), bad.len()),
    ));
    let mut need_four: Vec<String> = accepted_r
        .difference(&seen_small)
        .map(|s| s.iter().map(|b| if *b { '1' } else { '0' }).collect())
        .collect();
    need_four.sort();
    res.push(case(
        "retention_search_n_le_4",
        seen == accepted_r && bad.is_empty(),
        format!(
            "found {} of 19; needing 4 states: {}",
            seen.intersection(&accepted_r).count(),
            py_str_list(&need_four)
        ),
    ));

    // necessity and search, functional
    let (seen_f, bad_f) = search_functional()?;
    res.push(case(
        "functional_necessity_and_search_n_le_3",
        seen_f == accepted_f && bad_f.is_empty(),
        format!("{} signatures seen, {} rejected models", seen_f.len(), bad_f.len()),
    ));

    // Lean witness tables
    let text = lean_source_text()?;
    let mut wrong = 0usize;
    for sig in &accepted_r {
        let (raw, rec, cols) = lean_rwit(sig, Some(&text))?;
        if retention_signature(&raw, &rec, &cols)? != *sig || raw.len() > 4 {
            wrong += 1;
        }
    }
    res.push(case("lean_retention_witnesses", wrong == 0, format!("{wrong} mismatches")));
    let mut wrong_f = 0usize;
    for sig in &accepted_f {
        let (q, s, t, b) = lean_fwit(sig, Some(&text))?;
        if functional_signature(&q, &s, &t, &b)? != *sig || q.len() > 3 {
            wrong_f += 1;
        }
    }
    res.push(case("lean_functional_witnesses", wrong_f == 0, format!("{wrong_f} mismatches")));

    // the hand-written rules restate these exact Lean lines
    let absent: Vec<String> =
        LEAN_RULES.iter().filter(|r| text.matches(**r).count() != 1).map(|r| r.to_string()).collect();
    let arms = (parse_lean_table("rreports", Some(&text))?.len(), parse_lean_table("fdata", Some(&text))?.len());
    res.push(case(
        "lean_rules_and_tables_parsed",
        absent.is_empty() && arms == (8, 10),
        format!("arms parsed ({}, {}), rule lines absent {}", arms.0, arms.1, py_str_list(&absent)),
    ));

    // multi-input fixture: two inputs, one a swap, one the identity, report injective
    let sig2 = retention_signature(&[0, 1], &[0, 1], &[vec![1, 0], vec![0, 1]])?;
    res.push(case("two_input_fixture", sig2 == [true, true, true, false, true, true] && rcrit(&sig2), py_tuple(&sig2)));

    // implication checker cases (legacy test literals)
    let c1 = implication_countermodel("retention", &[(1, true)], (2, true))?;
    let c2 = implication_countermodel("retention", &[(2, true), (3, false)], (4, true))?;
    let c3 = implication_countermodel("functional", &[(1, true)], (2, true))?;
    let c4 = implication_countermodel("functional", &[(0, true), (1, true)], (2, true))?;
    let c5 = implication_countermodel("functional", &[(0, true), (0, false)], (3, true))?;
    let ok_imp = c1.as_ref().is_some_and(|c| c[1] && !c[2])
        && c2.is_none()
        && c3.as_ref().is_some_and(|c| c[1] && !c[2] && !c[0])
        && c4.is_none()
        && c5.is_none();
    let shown: Vec<String> =
        [&c1, &c2, &c3, &c4, &c5].iter().map(|c| c.as_ref().map_or("None".to_string(), |s| py_tuple(s))).collect();
    res.push(case("implication_countermodels", ok_imp, format!("[{}]", shown.join(", "))));

    // refusals
    let refusals: Vec<bool> = vec![
        retention_signature(&[0, 0], &[0, 1], &[vec![0, 1]]).is_err(), // recognition not a factor
        retention_signature(&[0, 1], &[0], &[vec![0, 1]]).is_err(),    // length mismatch
        retention_signature(&[0, 1], &[0, 1], &[vec![0, 2]]).is_err(), // successor out of range
        retention_signature(&[], &[], &[]).is_err(),                   // empty carrier
        functional_signature(&[0], &[0], &[1], &[0]).is_err(),         // context out of range
        functional_signature(&[0], &[], &[0], &[0]).is_err(),          // length mismatch
        // Negative label. (The Python case here passed the float 1.0 as a label;
        // a non-integer label cannot be written in this port.)
        retention_signature(&[0, -1], &[0, 1], &[vec![0, 1]]).is_err(),
        implication_countermodel("retention", &[], (6, true)).is_err(),
        implication_countermodel("functional", &[(5, false)], (0, true)).is_err(),
    ];
    let refused = refusals.iter().filter(|r| **r).count();
    res.push(case("refusals", refused == refusals.len(), format!("{refused} of {} refused", refusals.len())));

    // negative controls: a mutated criterion is caught by the search
    let loose: BTreeSet<RSig> = all_r.iter().copied().filter(|s| !s[0] || rcrit(s)).collect();
    res.push(case(
        "negative_loose_retention_criterion_detected",
        loose != seen,
        format!("loose accepts {}, search finds {}", loose.len(), seen.len()),
    ));
    let tight: BTreeSet<FSig> = all_f.iter().copied().filter(|s| s[0] && fcrit(s)).collect();
    res.push(case(
        "negative_tight_functional_criterion_detected",
        tight != seen_f,
        format!("tight accepts {}, search finds {}", tight.len(), seen_f.len()),
    ));
    Ok(res)
}

pub const USAGE: &str = "usage: check_signature_census [-h] [--json]";

/// Runs the cases and returns (exit code, text for stdout). `args` are the
/// command-line arguments after the program name. `Err` is (exit code, text for
/// stderr): 2 for an unknown argument, 1 when a case could not be evaluated.
pub fn main_output(args: &[String]) -> Result<(i32, String), (i32, String)> {
    let mut as_json = false;
    for a in args {
        match a.as_str() {
            "--json" => as_json = true,
            "-h" | "--help" => {
                return Ok((
                    0,
                    format!(
                        "{USAGE}\n\nBrute-force replay of the retention (64 -> 19) and functional (32 -> 20) signature\n\noptions:\n  -h, --help  show this help message and exit\n  --json\n"
                    ),
                ))
            }
            other => {
                return Err((2, format!("{USAGE}\ncheck_signature_census: error: unrecognized arguments: {other}")))
            }
        }
    }
    let res = run_cases().map_err(|e| (1, format!("ValueError: {e}")))?;
    let good = res.iter().all(|r| r.ok);
    let mut out = String::new();
    if as_json {
        let cases: Vec<J> = res
            .iter()
            .map(|r| jobj! { "case" => r.case.as_str(), "ok" => r.ok, "detail" => r.detail.as_str() })
            .collect();
        out.push_str(&jobj! { "label" => "FINITE_COMPUTATION", "ok" => good, "cases" => cases }.dumps(Some(1), false));
        out.push('\n');
    } else {
        for r in &res {
            out.push_str(&format!("{}{}: {}\n", if r.ok { "PASS " } else { "FAIL " }, r.case, r.detail));
        }
        out.push_str(&format!("FINITE_COMPUTATION {}\n", if good { "OK" } else { "FAILED" }));
    }
    Ok((if good { 0 } else { 1 }, out))
}
