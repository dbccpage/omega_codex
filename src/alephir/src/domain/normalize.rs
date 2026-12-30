//! Layered statement normal forms for ExportIR type trees (TARGET 007).
//!
//! AuthorityEffect: None.
//!
//! * **L2a** (`l2a_normalize`): de Bruijn tree (already given by ExportIR) with
//!   every universe level put in a normal form for the `max`/`imax`/`succ`
//!   algebra, then universe parameters relabelled canonically: with at most
//!   [`L2A_EXHAUSTIVE_PARAMS`] parameters every relabelling is tried and the
//!   least canonical JSON kept (review 1872 F7: first-occurrence order was
//!   not canonical when `max` reorders atoms); above that, first pre-order
//!   occurrence iterated to a bound. Equal L2a keys mean the two statements are equal up to
//!   universe-parameter renaming and level equivalence (soundness argument in
//!   `ALEPHIR_REFACTOR_007_RECEIPT.md` §2; checked by the property tests
//!   below, not proved in Lean). Distinct keys say nothing: the level normal
//!   form is complete only for `imax`-free levels.
//! * **L2b** (`l2b_normalize`): a *syntactic lead*, never an equivalence.
//!   Erases implicit / strict-implicit binder annotations, and removes
//!   instance-implicit binders and instance constants only when the class is
//!   witnessed by an `@[instance]` record in the corpus (`ClassEvidence`).
//!   Value projections (`proj`), coercion functions and every other constant
//!   are kept by name: `Prod.fst`/`Prod.snd`, `Int.toNat`/`List.toArray` never
//!   collide.

use std::collections::{BTreeMap, BTreeSet};

use serde_json::{json, Value};

use crate::domain::accounting::sha256_hex;
use crate::domain::expr::{canonical_json, conclusion_head};
use crate::outcome::EngineError;

pub const L2A_VERSION: &str = "l2a-v2";
/// Up to this many universe parameters L2a tries every relabelling and keeps
/// the least canonical form (a canonical labeling); above it, the bounded
/// first-occurrence iteration is used and distinct keys may hide a renaming.
pub const L2A_EXHAUSTIVE_PARAMS: u64 = 6;
pub const L2B_VERSION: &str = "l2b-v1";
pub const L2B_CONFIDENCE: &str = "syntactic-lead";
/// Same bound as the JSON reader (`infrastructure::jsonl::MAX_JSON_DEPTH`).
pub const MAX_TREE_DEPTH: usize = 2048;

/// Why a tree has no normal form. The tree is refused, never guessed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalizeRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> NormalizeRefusal {
    NormalizeRefusal {
        code,
        detail: detail.into(),
    }
}

// ---------------------------------------------------------------- names

/// Injective encoding of an ExportIR name (`[parent, leaf]` nesting, leaf a
/// string or a number) as a flat component list `[["s",..] | ["n",..], ...]`.
/// `ir_name_str` is not injective (`a.«b.c»` vs `a.b.c`, `.str a "1"` vs
/// `.num a 1`), so L2a never compares display strings. A bare JSON string
/// (not produced by ExportIR) is kept as `["raw", s]`, distinct from all
/// structured names.
pub fn name_key(name: &Value) -> Value {
    let mut comps = Vec::new();
    let mut cur = name;
    loop {
        match cur {
            Value::Null => break,
            Value::Array(arr) if arr.len() == 2 => {
                let leaf = match &arr[1] {
                    Value::String(s) => json!(["s", s]),
                    Value::Number(n) => json!(["n", n]),
                    other => json!(["x", other]),
                };
                comps.push(leaf);
                cur = &arr[0];
            }
            Value::String(s) => {
                comps.push(json!(["raw", s]));
                break;
            }
            other => {
                comps.push(json!(["x", other]));
                break;
            }
        }
    }
    comps.reverse();
    Value::Array(comps)
}

fn name_id(name: &Value) -> String {
    name_key(name).to_string()
}

// ---------------------------------------------------------------- levels

/// An atom of the max-plus normal form. Each atom denotes a natural number.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Atom {
    /// Declaration universe parameter by position (`["u", i]`).
    Param(u64),
    /// Universe parameter not bound by the declaration (`["param", name]`).
    Named(String),
    /// `imax a b` that could not be reduced (`b` may be zero).
    IMax(Box<LevelNf>, Box<LevelNf>),
}

/// `max(constant, max_i (atom_i + k_i))` over the naturals.
///
/// Canonical: `constant` is kept only when it exceeds every `k_i` (otherwise
/// `atom_i + k_i >= k_i >= constant` absorbs it, since atoms are >= 0).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LevelNf {
    constant: u64,
    terms: BTreeMap<Atom, u64>,
}

impl LevelNf {
    fn zero() -> Self {
        Self {
            constant: 0,
            terms: BTreeMap::new(),
        }
    }

    fn atom(a: Atom) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(a, 0);
        Self { constant: 0, terms }
    }

    fn absorb(mut self) -> Self {
        if let Some(&max_k) = self.terms.values().max() {
            if self.constant <= max_k {
                self.constant = 0;
            }
        }
        self
    }

    fn is_zero(&self) -> bool {
        self.constant == 0 && self.terms.is_empty()
    }

    /// True when the level is >= 1 under every assignment.
    fn never_zero(&self) -> bool {
        self.constant >= 1 || self.terms.values().any(|&k| k >= 1)
    }

    fn succ(mut self) -> Self {
        if self.terms.is_empty() {
            self.constant += 1;
        } else {
            for k in self.terms.values_mut() {
                *k += 1;
            }
            if self.constant > 0 {
                self.constant += 1;
            }
        }
        self.absorb()
    }

    fn max(mut self, other: Self) -> Self {
        self.constant = self.constant.max(other.constant);
        for (a, k) in other.terms {
            let slot = self.terms.entry(a).or_insert(k);
            *slot = (*slot).max(k);
        }
        self.absorb()
    }

    /// `imax a b` = 0 when `b` = 0, else `max a b`.
    ///
    /// Only the reductions Lean's own level normalizer makes are applied
    /// (`imax a 0 = 0`, `imax a b = max a b` for `b >= 1`, `imax 0 b = b`,
    /// `imax b b = b`); anything else stays one `imax` atom. Distributing over
    /// `max` in the second argument is valid on the naturals but Lean 4.35
    /// does not identify the results (checked: `imax u (max v w)` vs
    /// `max (imax u v) (imax u w)` is a type mismatch), so L2a must not merge
    /// them.
    fn imax(a: Self, b: Self) -> Self {
        if b.is_zero() {
            return Self::zero();
        }
        if b.never_zero() || a.is_zero() {
            return a.max(b);
        }
        if a == b {
            return b;
        }
        Self::atom(Atom::IMax(Box::new(a), Box::new(b)))
    }

    fn to_json(&self) -> Value {
        let terms: Vec<Value> = self
            .terms
            .iter()
            .map(|(a, k)| json!([atom_json(a), k]))
            .collect();
        json!(["lv", self.constant, terms])
    }

    fn collect_params(&self, out: &mut Vec<u64>) {
        for a in self.terms.keys() {
            match a {
                Atom::Param(i) => {
                    if !out.contains(i) {
                        out.push(*i);
                    }
                }
                Atom::Named(_) => {}
                Atom::IMax(x, y) => {
                    x.collect_params(out);
                    y.collect_params(out);
                }
            }
        }
    }

    /// Evaluate under an assignment of the declaration parameters (tests).
    pub fn eval(&self, params: &[u64], named: &dyn Fn(&str) -> u64) -> u64 {
        let mut v = self.constant;
        for (a, k) in &self.terms {
            v = v.max(eval_atom(a, params, named) + k);
        }
        v
    }
}

fn eval_atom(a: &Atom, params: &[u64], named: &dyn Fn(&str) -> u64) -> u64 {
    match a {
        Atom::Param(i) => params[*i as usize],
        Atom::Named(n) => named(n),
        Atom::IMax(x, y) => {
            let yv = y.eval(params, named);
            if yv == 0 {
                0
            } else {
                x.eval(params, named).max(yv)
            }
        }
    }
}

fn atom_json(a: &Atom) -> Value {
    match a {
        Atom::Param(i) => json!(["u", i]),
        Atom::Named(n) => json!(["param", n]),
        Atom::IMax(x, y) => json!(["imax", x.to_json(), y.to_json()]),
    }
}

fn tag_of(arr: &[Value]) -> Option<&str> {
    arr.first().and_then(Value::as_str)
}

/// Parse an ExportIR level (`["0"]`, `["s",l]`, `["max",a,b]`, `["imax",a,b]`,
/// `["u",i]`, `["param",name]`) into its normal form. `["invalid"]` (a level
/// metavariable) and any other shape are refused.
pub fn level_nf(level: &Value, depth: usize) -> Result<LevelNf, NormalizeRefusal> {
    if depth > MAX_TREE_DEPTH {
        return Err(refuse("depth-exceeded", "level deeper than the tree bound"));
    }
    let arr = level
        .as_array()
        .ok_or_else(|| refuse("malformed-level", format!("not an array: {level}")))?;
    match (tag_of(arr), arr.len()) {
        (Some("0"), 1) => Ok(LevelNf::zero()),
        (Some("s"), 2) => Ok(level_nf(&arr[1], depth + 1)?.succ()),
        (Some("max"), 3) => Ok(level_nf(&arr[1], depth + 1)?.max(level_nf(&arr[2], depth + 1)?)),
        (Some("imax"), 3) => Ok(LevelNf::imax(
            level_nf(&arr[1], depth + 1)?,
            level_nf(&arr[2], depth + 1)?,
        )),
        (Some("u"), 2) => arr[1]
            .as_u64()
            .map(|i| LevelNf::atom(Atom::Param(i)))
            .ok_or_else(|| refuse("malformed-level", "universe index is not a natural")),
        (Some("param"), 2) => Ok(LevelNf::atom(Atom::Named(name_id(&arr[1])))),
        (Some("invalid"), _) => Err(refuse("level-mvar", "level metavariable in tree")),
        _ => Err(refuse("malformed-level", format!("unknown level shape: {level}"))),
    }
}

/// Canonical JSON of a level's normal form.
pub fn normalize_level(level: &Value) -> Result<Value, NormalizeRefusal> {
    Ok(level_nf(level, 0)?.to_json())
}

// ---------------------------------------------------------------- L2a

fn bi_of(v: &Value) -> Result<u64, NormalizeRefusal> {
    v.as_u64()
        .filter(|b| *b <= 3)
        .ok_or_else(|| refuse("malformed-tree", "binder info is not 0..3"))
}

/// Level-normalize every `sort` and constant level list; reject anything that
/// is not a closed kernel term (free variables, metavariables, unknown tags).
fn l2a_tree(tree: &Value, depth: usize, n_levels: u64) -> Result<Value, NormalizeRefusal> {
    if depth > MAX_TREE_DEPTH {
        return Err(refuse("depth-exceeded", "tree deeper than the bound"));
    }
    let arr = tree
        .as_array()
        .ok_or_else(|| refuse("malformed-tree", format!("node is not an array: {tree}")))?;
    let lvl = |l: &Value| -> Result<Value, NormalizeRefusal> {
        let nf = level_nf(l, depth + 1)?;
        let mut ps = Vec::new();
        nf.collect_params(&mut ps);
        if let Some(bad) = ps.iter().find(|i| **i >= n_levels) {
            return Err(refuse(
                "malformed-tree",
                format!("universe index {bad} >= level_params count {n_levels}"),
            ));
        }
        Ok(nf.to_json())
    };
    match (tag_of(arr), arr.len()) {
        (Some("v"), 2) => arr[1]
            .as_u64()
            .map(|i| json!(["v", i]))
            .ok_or_else(|| refuse("malformed-tree", "bvar index is not a natural")),
        (Some("sort"), 2) => Ok(json!(["sort", lvl(&arr[1])?])),
        (Some("c"), 2 | 3) => {
            let levels = match arr.get(2) {
                None => Vec::new(),
                Some(Value::Array(ls)) => ls.iter().map(lvl).collect::<Result<_, _>>()?,
                Some(_) => return Err(refuse("malformed-tree", "constant levels not a list")),
            };
            Ok(json!(["c", name_key(&arr[1]), levels]))
        }
        (Some("@"), 3) => Ok(json!([
            "@",
            l2a_tree(&arr[1], depth + 1, n_levels)?,
            l2a_tree(&arr[2], depth + 1, n_levels)?
        ])),
        (Some(t @ ("lam" | "pi")), 4) => Ok(json!([
            t,
            bi_of(&arr[1])?,
            l2a_tree(&arr[2], depth + 1, n_levels)?,
            l2a_tree(&arr[3], depth + 1, n_levels)?
        ])),
        (Some("let"), 5) => Ok(json!([
            "let",
            arr[1].as_bool().ok_or_else(|| refuse("malformed-tree", "let flag not bool"))?,
            l2a_tree(&arr[2], depth + 1, n_levels)?,
            l2a_tree(&arr[3], depth + 1, n_levels)?,
            l2a_tree(&arr[4], depth + 1, n_levels)?
        ])),
        (Some("nat"), 2) => Ok(json!(["nat", arr[1]])),
        (Some("str"), 2) => Ok(json!(["str", arr[1]])),
        (Some("proj"), 4) => Ok(json!([
            "proj",
            name_key(&arr[1]),
            arr[2].as_u64().ok_or_else(|| refuse("malformed-tree", "proj index"))?,
            l2a_tree(&arr[3], depth + 1, n_levels)?
        ])),
        (Some("fvar"), _) => Err(refuse("open-term", "free variable in tree")),
        (Some("mvar"), _) => Err(refuse("open-term", "metavariable in tree")),
        _ => Err(refuse("malformed-tree", format!("unknown node shape: {tree}"))),
    }
}

/// First pre-order occurrence order of universe parameters in a normalized tree.
fn first_occurrence(tree: &Value, out: &mut Vec<u64>) {
    let mut stack = vec![tree];
    while let Some(v) = stack.pop() {
        if let Some(arr) = v.as_array() {
            if tag_of(arr) == Some("u") && arr.len() == 2 {
                if let Some(i) = arr[1].as_u64() {
                    if !out.contains(&i) {
                        out.push(i);
                    }
                }
                continue;
            }
            for child in arr.iter().rev() {
                stack.push(child);
            }
        }
    }
}

/// Rename `["u", i]` leaves of a raw ExportIR tree by `perm[i]`.
fn rename_params(tree: &Value, perm: &[u64]) -> Value {
    match tree {
        Value::Array(arr) => {
            if tag_of(arr) == Some("u") && arr.len() == 2 {
                if let Some(i) = arr[1].as_u64() {
                    if let Some(&j) = perm.get(i as usize) {
                        return json!(["u", j]);
                    }
                }
            }
            Value::Array(arr.iter().map(|c| rename_params(c, perm)).collect())
        }
        other => other.clone(),
    }
}

/// An L2a statement normal form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L2a {
    pub level_count: u64,
    pub tree: Value,
    /// `perm[old] = new`: the universe renaming applied to the input.
    pub param_permutation: Vec<u64>,
}

impl L2a {
    pub fn key(&self) -> Result<String, EngineError> {
        let payload = json!([L2A_VERSION, self.level_count, self.tree]);
        Ok(sha256_hex(canonical_json(&payload)?.as_bytes()))
    }
}

/// L2a normal form of a declaration type: level algebra, then universe
/// parameters relabelled by first occurrence (used parameters first, unused
/// ones after, in their original order). The relabelling is iterated to a
/// fixed point because renaming changes the order inside normalized `max`es;
/// every iterate is a renaming of the input, so the result is sound whether or
/// not the bounded iteration settles.
pub fn l2a_normalize(type_tree: &Value, level_count: u64) -> Result<L2a, NormalizeRefusal> {
    if (2..=L2A_EXHAUSTIVE_PARAMS).contains(&level_count) {
        return l2a_canonical(type_tree, level_count);
    }
    l2a_first_occurrence(type_tree, level_count)
}

fn permutations(n: usize) -> Vec<Vec<u64>> {
    let mut out = Vec::new();
    let mut cur: Vec<u64> = (0..n as u64).collect();
    fn go(k: usize, cur: &mut Vec<u64>, out: &mut Vec<Vec<u64>>) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            go(k + 1, cur, out);
            cur.swap(k, i);
        }
    }
    go(0, &mut cur, &mut out);
    out
}

/// Canonical labeling: the least canonical JSON over every relabelling
/// (`perm[old] = new`); ties broken by the permutation itself.
fn l2a_canonical(type_tree: &Value, level_count: u64) -> Result<L2a, NormalizeRefusal> {
    let mut best: Option<(String, Vec<u64>, Value)> = None;
    for perm in permutations(level_count as usize) {
        let tree = l2a_tree(&rename_params(type_tree, &perm), 0, level_count)?;
        let text = canonical_json(&tree).map_err(|e| refuse("malformed-tree", e.to_string()))?;
        let better = match &best {
            None => true,
            Some((t, p, _)) => (&text, &perm) < (t, p),
        };
        if better {
            best = Some((text, perm, tree));
        }
    }
    let (_, perm, tree) = best.expect("at least one permutation");
    Ok(L2a { level_count, tree, param_permutation: perm })
}

fn l2a_first_occurrence(type_tree: &Value, level_count: u64) -> Result<L2a, NormalizeRefusal> {
    let n = level_count as usize;
    let mut raw = type_tree.clone();
    let mut total: Vec<u64> = (0..level_count).collect();
    let mut tree = l2a_tree(&raw, 0, level_count)?;
    for _ in 0..=n + 1 {
        let mut order = Vec::new();
        first_occurrence(&tree, &mut order);
        for i in 0..level_count {
            if !order.contains(&i) {
                order.push(i);
            }
        }
        // order[new] = old  ->  perm[old] = new
        let mut perm = vec![0u64; n];
        for (new, old) in order.iter().enumerate() {
            perm[*old as usize] = new as u64;
        }
        if perm.iter().enumerate().all(|(i, p)| *p == i as u64) {
            break;
        }
        raw = rename_params(&raw, &perm);
        total = total.iter().map(|t| perm[*t as usize]).collect();
        tree = l2a_tree(&raw, 0, level_count)?;
    }
    Ok(L2a {
        level_count,
        tree,
        param_permutation: total,
    })
}

// ---------------------------------------------------------------- L2b

/// Instance declarations witnessed by an `@[instance]` attribute record
/// (export-ir-v2 `attributes.status = "queried"`), with the class each one
/// instantiates (the conclusion head of its type).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClassEvidence {
    pub instances: BTreeMap<String, String>,
    pub classes: BTreeSet<String>,
}

impl ClassEvidence {
    /// Read one export record; only `queried` attribute blocks count.
    pub fn observe(&mut self, record: &Value) {
        let Some(attrs) = record.get("attributes") else {
            return;
        };
        if attrs.get("status").and_then(Value::as_str) != Some("queried") {
            return;
        }
        let has_instance = attrs
            .get("instance")
            .and_then(Value::as_array)
            .is_some_and(|a| !a.is_empty());
        if !has_instance {
            return;
        }
        let (Some(name), Some(tt)) = (
            record.get("name").and_then(Value::as_str),
            record.get("type_tree"),
        ) else {
            return;
        };
        if let Some(class) = conclusion_head(tt) {
            self.instances.insert(name.to_owned(), class.clone());
            self.classes.insert(class);
        }
    }
}

fn head_const_name(tree: &Value) -> Option<String> {
    let mut t = tree;
    loop {
        let arr = t.as_array()?;
        match tag_of(arr)? {
            "@" if arr.len() == 3 => t = &arr[1],
            "c" if arr.len() >= 2 => return Some(display_of_key(&arr[1])),
            _ => return None,
        }
    }
}

/// Display string of an L2a name key (inverse of the display, for matching
/// against `Name.toString` names; L2b is a lead, so display collisions only
/// widen a lead and never reach L2a).
fn display_of_key(key: &Value) -> String {
    let Some(comps) = key.as_array() else {
        return key.to_string();
    };
    comps
        .iter()
        .map(|c| match c.as_array().map(|a| (a.first().and_then(Value::as_str), a.get(1))) {
            Some((Some("s" | "raw"), Some(Value::String(s)))) => s.clone(),
            Some((_, Some(v))) => v.to_string(),
            _ => c.to_string(),
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// `stack[pos]` is `Some(class)` for a removed instance binder, `None` if kept.
fn l2b_var(idx: u64, stack: &[Option<String>]) -> Value {
    let len = stack.len();
    let idx_us = idx as usize;
    if idx_us < len {
        let pos = len - 1 - idx_us;
        if let Some(class) = &stack[pos] {
            return json!(["inst", class]);
        }
        let new_idx = stack[pos + 1..].iter().filter(|s| s.is_none()).count();
        json!(["v", new_idx])
    } else {
        let removed = stack.iter().filter(|s| s.is_some()).count() as u64;
        json!(["v", idx - removed])
    }
}

fn l2b_tree(tree: &Value, ev: &ClassEvidence, stack: &mut Vec<Option<String>>) -> Value {
    let Some(arr) = tree.as_array() else {
        return tree.clone();
    };
    match (tag_of(arr), arr.len()) {
        (Some("v"), 2) => match arr[1].as_u64() {
            Some(i) => l2b_var(i, stack),
            None => tree.clone(),
        },
        (Some("pi"), 4) => {
            let bi = arr[1].as_u64().unwrap_or(0);
            let class = if bi == 3 {
                head_const_name(&arr[2]).filter(|c| ev.classes.contains(c))
            } else {
                None
            };
            if let Some(class) = class {
                stack.push(Some(class));
                let body = l2b_tree(&arr[3], ev, stack);
                stack.pop();
                return body;
            }
            let dom = l2b_tree(&arr[2], ev, stack);
            stack.push(None);
            let body = l2b_tree(&arr[3], ev, stack);
            stack.pop();
            // implicit (1) and strict-implicit (2) annotations erased; 3 kept.
            let bi_out = if bi == 3 { 3 } else { 0 };
            json!(["pi", bi_out, dom, body])
        }
        (Some("lam"), 4) => {
            let bi = arr[1].as_u64().unwrap_or(0);
            let dom = l2b_tree(&arr[2], ev, stack);
            stack.push(None);
            let body = l2b_tree(&arr[3], ev, stack);
            stack.pop();
            let bi_out = if bi == 3 { 3 } else { 0 };
            json!(["lam", bi_out, dom, body])
        }
        (Some("let"), 5) => {
            let ty = l2b_tree(&arr[2], ev, stack);
            let val = l2b_tree(&arr[3], ev, stack);
            stack.push(None);
            let body = l2b_tree(&arr[4], ev, stack);
            stack.pop();
            json!(["let", arr[1], ty, val, body])
        }
        (Some("@"), 3) => {
            if let Some(class) = head_const_name(tree).and_then(|h| ev.instances.get(&h)) {
                return json!(["inst", class]);
            }
            json!(["@", l2b_tree(&arr[1], ev, stack), l2b_tree(&arr[2], ev, stack)])
        }
        (Some("c"), _) => match ev.instances.get(&display_of_key(&arr[1])) {
            Some(class) => json!(["inst", class]),
            None => tree.clone(),
        },
        (Some("proj"), 4) => json!(["proj", arr[1], arr[2], l2b_tree(&arr[3], ev, stack)]),
        _ => tree.clone(),
    }
}

/// L2b syntactic lead computed from an L2a form. Never an equivalence.
pub fn l2b_normalize(l2a: &L2a, ev: &ClassEvidence) -> Value {
    let mut stack = Vec::new();
    l2b_tree(&l2a.tree, ev, &mut stack)
}

pub fn l2b_key(l2a: &L2a, ev: &ClassEvidence) -> Result<String, EngineError> {
    let payload = json!([L2B_VERSION, l2a.level_count, l2b_normalize(l2a, ev)]);
    Ok(sha256_hex(canonical_json(&payload)?.as_bytes()))
}

// ---------------------------------------------------------------- features

/// Name-free structural bucket that replaces the retired name-prefix
/// `basis_hint`: binder count and the shape of the conclusion head.
pub fn structural_bucket(type_tree: &Value) -> String {
    let (body, binders) = crate::domain::expr::peel_pi(type_tree);
    let mut t = body;
    let head = loop {
        match t.as_array() {
            Some(a) if tag_of(a) == Some("@") && a.len() >= 2 => t = &a[1],
            Some(a) => {
                break match tag_of(a) {
                    Some("c") => "const",
                    Some("v") => "bvar",
                    Some("sort") => "sort",
                    Some("lam") => "lam",
                    Some("proj") => "proj",
                    Some("nat" | "str") => "lit",
                    _ => "other",
                }
            }
            None => break "other",
        }
    };
    format!("structural:binders={binders}:head={head}")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn u(i: u64) -> Value {
        json!(["u", i])
    }
    fn z() -> Value {
        json!(["0"])
    }
    fn s(l: Value) -> Value {
        json!(["s", l])
    }
    fn mx(a: Value, b: Value) -> Value {
        json!(["max", a, b])
    }
    fn imx(a: Value, b: Value) -> Value {
        json!(["imax", a, b])
    }
    fn nl(l: Value) -> Value {
        normalize_level(&l).unwrap()
    }

    #[test]
    fn level_identities() {
        assert_eq!(nl(mx(u(0), z())), nl(u(0)));
        assert_eq!(nl(mx(u(0), u(1))), nl(mx(u(1), u(0))));
        assert_eq!(nl(mx(u(0), u(0))), nl(u(0)));
        assert_eq!(nl(mx(mx(u(0), u(1)), u(2))), nl(mx(u(0), mx(u(1), u(2)))));
        assert_eq!(nl(mx(s(u(0)), u(0))), nl(s(u(0))));
        assert_eq!(nl(mx(s(z()), s(u(0)))), nl(s(u(0))));
        assert_eq!(nl(imx(u(0), z())), nl(z()));
        assert_eq!(nl(imx(u(0), s(u(1)))), nl(mx(u(0), s(u(1)))));
        assert_eq!(nl(imx(z(), u(1))), nl(u(1)));
        assert_eq!(nl(imx(u(1), u(1))), nl(u(1)));
        assert_ne!(nl(u(0)), nl(u(1)));
        assert_ne!(nl(imx(u(0), u(1))), nl(mx(u(0), u(1))));
        assert_ne!(nl(s(u(0))), nl(u(0)));
        // Lean 4.35 does not identify these, so neither does L2a.
        assert_ne!(nl(imx(u(0), mx(u(1), u(2)))), nl(mx(imx(u(0), u(1)), imx(u(0), u(2)))));
        assert_ne!(nl(imx(u(0), imx(u(1), u(2)))), nl(mx(imx(u(0), u(2)), imx(u(1), u(2)))));
        // ... but AC inside an imax atom is identified (Lean agrees).
        assert_eq!(nl(imx(mx(u(0), u(1)), u(2))), nl(imx(mx(u(1), u(0)), u(2))));
        assert_eq!(nl(imx(u(0), imx(u(1), s(u(2))))), nl(mx(mx(u(0), u(1)), s(u(2)))));
    }

    #[test]
    fn level_mvar_refused() {
        assert_eq!(level_nf(&json!(["invalid"]), 0).unwrap_err().code, "level-mvar");
        assert_eq!(level_nf(&json!(["max", ["0"]]), 0).unwrap_err().code, "malformed-level");
    }

    /// Small deterministic generator (no external crates).
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            self.0 >> 33
        }
    }

    fn gen_level(r: &mut Lcg, depth: u32, params: u64) -> Value {
        let pick = if depth == 0 { r.next() % 2 } else { r.next() % 5 };
        match pick {
            0 => z(),
            1 => u(r.next() % params),
            2 => s(gen_level(r, depth - 1, params)),
            3 => mx(gen_level(r, depth - 1, params), gen_level(r, depth - 1, params)),
            _ => imx(gen_level(r, depth - 1, params), gen_level(r, depth - 1, params)),
        }
    }

    fn eval_raw(l: &Value, p: &[u64]) -> u64 {
        let a = l.as_array().unwrap();
        match a[0].as_str().unwrap() {
            "0" => 0,
            "s" => eval_raw(&a[1], p) + 1,
            "max" => eval_raw(&a[1], p).max(eval_raw(&a[2], p)),
            "imax" => {
                let b = eval_raw(&a[2], p);
                if b == 0 {
                    0
                } else {
                    eval_raw(&a[1], p).max(b)
                }
            }
            "u" => p[a[1].as_u64().unwrap() as usize],
            _ => unreachable!(),
        }
    }

    fn assignments(params: usize, max_v: u64) -> Vec<Vec<u64>> {
        let mut out = vec![vec![]];
        for _ in 0..params {
            let mut next = Vec::new();
            for a in &out {
                for v in 0..=max_v {
                    let mut b = a.clone();
                    b.push(v);
                    next.push(b);
                }
            }
            out = next;
        }
        out
    }

    /// Soundness: the normal form denotes the same function as the input on
    /// every assignment in {0..3}^3, for 4,000 random levels (imax included).
    #[test]
    fn level_nf_is_semantics_preserving() {
        let mut r = Lcg(7);
        let asg = assignments(3, 3);
        for _ in 0..4000 {
            let l = gen_level(&mut r, 5, 3);
            let nf = level_nf(&l, 0).unwrap();
            for a in &asg {
                assert_eq!(nf.eval(a, &|_| 0), eval_raw(&l, a), "level {l}");
            }
        }
    }

    /// Completeness on imax-free levels: two levels with equal values on every
    /// assignment in {0..4}^3 get the same normal form. (Two max-plus forms
    /// with distinct canonical shapes differ on such an assignment: values
    /// up to max offset + 1 separate them for offsets <= 3.)
    #[test]
    fn level_nf_complete_without_imax() {
        let mut r = Lcg(11);
        let asg = assignments(3, 4);
        let mut by_table: BTreeMap<Vec<u64>, Value> = BTreeMap::new();
        let mut checked = 0;
        for _ in 0..4000 {
            let mut l = gen_level(&mut r, 4, 3);
            while l.to_string().contains("imax") {
                l = gen_level(&mut r, 4, 3);
            }
            let nf = level_nf(&l, 0).unwrap();
            if nf.terms.values().any(|k| *k > 3) || nf.constant > 3 {
                continue;
            }
            let table: Vec<u64> = asg.iter().map(|a| eval_raw(&l, a)).collect();
            if let Some(prev) = by_table.get(&table) {
                assert_eq!(prev, &nf.to_json(), "same function, different NF: {l}");
                checked += 1;
            } else {
                by_table.insert(table, nf.to_json());
            }
        }
        assert!(checked > 100, "too few collisions exercised: {checked}");
    }

    fn sort(l: Value) -> Value {
        json!(["sort", l])
    }
    fn pi(bi: u64, d: Value, b: Value) -> Value {
        json!(["pi", bi, d, b])
    }
    fn c(n: &str, ls: Vec<Value>) -> Value {
        json!(["c", n, ls])
    }
    fn app(f: Value, x: Value) -> Value {
        json!(["@", f, x])
    }
    fn v(i: u64) -> Value {
        json!(["v", i])
    }

    fn key(t: &Value, n: u64) -> String {
        l2a_normalize(t, n).unwrap().key().unwrap()
    }

    /// theorem a.{u,v} (α : Sort u) (β : Sort v) : Sort (max u v)
    /// theorem b.{v,u} (α : Sort u) (β : Sort v) : Sort (max u v)   (params swapped)
    #[test]
    fn swapped_universe_params_match() {
        let a = pi(0, sort(u(0)), pi(0, sort(u(1)), sort(mx(u(0), u(1)))));
        let b = pi(0, sort(u(1)), pi(0, sort(u(0)), sort(mx(u(1), u(0)))));
        assert_eq!(key(&a, 2), key(&b, 2));
        let b2 = pi(0, sort(u(1)), pi(0, sort(u(0)), sort(mx(u(0), u(1)))));
        assert_eq!(key(&a, 2), key(&b2, 2));
        // max u 0 = u inside a statement
        let x = pi(0, sort(mx(u(0), z())), sort(u(0)));
        let y = pi(0, sort(u(0)), sort(u(0)));
        assert_eq!(key(&x, 1), key(&y, 1));
    }

    #[test]
    fn level_structure_is_not_merged() {
        // (α : Sort u) (β : Sort v) : Sort u  vs  ... : Sort v  are not renamings.
        let a = pi(0, sort(u(0)), pi(0, sort(u(1)), sort(u(0))));
        let b = pi(0, sort(u(0)), pi(0, sort(u(1)), sort(u(1))));
        assert_ne!(key(&a, 2), key(&b, 2));
        // unused parameter count matters
        let t = pi(0, sort(u(0)), sort(u(0)));
        assert_ne!(key(&t, 1), key(&t, 2));
        // binder info is kept at L2a
        assert_ne!(key(&pi(0, sort(z()), sort(z())), 0), key(&pi(1, sort(z()), sort(z())), 0));
    }

    #[test]
    fn projections_and_coercions_never_collide() {
        let x = c("x", vec![]);
        let fst = json!(["proj", "Prod", 0, x]);
        let snd = json!(["proj", "Prod", 1, x]);
        let ev = ClassEvidence::default();
        let a = l2a_normalize(&fst, 0).unwrap();
        let b = l2a_normalize(&snd, 0).unwrap();
        assert_ne!(a.key().unwrap(), b.key().unwrap());
        assert_ne!(l2b_key(&a, &ev).unwrap(), l2b_key(&b, &ev).unwrap());
        let pairs = [
            ("Prod.fst", "Prod.snd"),
            ("Int.toNat", "List.toArray"),
            ("Fin.toNat", "Int.toNat"),
            ("And.left", "Subtype.val"),
        ];
        for (l, r) in pairs {
            let ta = app(c(l, vec![]), x.clone());
            let tb = app(c(r, vec![]), x.clone());
            let la = l2a_normalize(&ta, 0).unwrap();
            let lb = l2a_normalize(&tb, 0).unwrap();
            assert_ne!(la.key().unwrap(), lb.key().unwrap(), "{l} vs {r} at L2a");
            assert_ne!(l2b_key(&la, &ev).unwrap(), l2b_key(&lb, &ev).unwrap(), "{l} vs {r} at L2b");
        }
    }

    #[test]
    fn l2b_removes_only_witnessed_instance_binders() {
        // ∀ {α} [inst : Mul α] (x : α), Eq (HMul.hMul α inst x x) x
        let body = |cls: &str| {
            pi(
                1,
                sort(s(z())),
                pi(
                    3,
                    app(c(cls, vec![]), v(0)),
                    pi(0, v(1), app(app(c("Eq", vec![]), app(app(app(c("op", vec![]), v(2)), v(1)), v(0))), v(0))),
                ),
            )
        };
        let l = l2a_normalize(&body("Mul"), 0).unwrap();
        let none = ClassEvidence::default();
        // without evidence the instance binder stays
        assert!(l2b_normalize(&l, &none).to_string().contains("[\"pi\",3"));
        let mut ev = ClassEvidence::default();
        ev.observe(&json!({
            "name": "instMulNat",
            "type_tree": app(c("Mul", vec![]), c("Nat", vec![])),
            "attributes": {"status": "queried", "instance": [{"priority": 1000}]}
        }));
        assert_eq!(ev.instances.get("instMulNat").map(String::as_str), Some("Mul"));
        let out = l2b_normalize(&l, &ev);
        assert!(!out.to_string().contains("[\"pi\",3"), "{out}");
        assert!(out.to_string().contains("[\"inst\",\"Mul\"]"), "{out}");
        // the de Bruijn index of α (now under one fewer binder) is remapped
        assert_eq!(
            out,
            json!(["pi",0,["sort",["lv",1,[]]],["pi",0,["v",0],
              ["@",["@",["c",[["raw","Eq"]],[]],["@",["@",["@",["c",[["raw","op"]],[]],["v",1]],["inst","Mul"]],["v",0]]],["v",0]]]])
        );
        // a class without evidence keeps its binder; different classes never merge
        let l_add = l2a_normalize(&body("Add"), 0).unwrap();
        assert_ne!(l2b_key(&l, &ev).unwrap(), l2b_key(&l_add, &ev).unwrap());
        // not-queried attribute blocks are ignored
        let mut ev2 = ClassEvidence::default();
        ev2.observe(&json!({"name": "i", "type_tree": c("Mul", vec![]),
            "attributes": {"status": "not-queried", "instance": null}}));
        assert!(ev2.classes.is_empty());
    }

    /// `ir_name_str` maps `a."1"` and `a.1`, and `a.«b.c»` and `a.b.c`, to
    /// the same string; L2a keys keep them apart.
    #[test]
    fn names_are_compared_structurally() {
        let k = |n: Value| key(&json!(["c", n, []]), 0);
        assert_ne!(k(json!([[null, "a"], "1"])), k(json!([[null, "a"], 1])));
        assert_ne!(k(json!([[null, "a"], "b.c"])), k(json!([[[null, "a"], "b"], "c"])));
        assert_ne!(
            key(&json!(["proj", [[null, "a"], "b.c"], 0, ["v", 0]]), 0),
            key(&json!(["proj", [[[null, "a"], "b"], "c"], 0, ["v", 0]]), 0)
        );
    }

    #[test]
    fn open_terms_and_bad_indices_refused() {
        assert_eq!(l2a_normalize(&json!(["fvar", "x"]), 0).unwrap_err().code, "open-term");
        assert_eq!(l2a_normalize(&json!(["mvar"]), 0).unwrap_err().code, "open-term");
        assert_eq!(l2a_normalize(&sort(u(1)), 1).unwrap_err().code, "malformed-tree");
        assert_eq!(l2a_normalize(&json!(["weird", 1]), 0).unwrap_err().code, "malformed-tree");
    }

    #[test]
    fn relabel_permutation_is_reported() {
        let b = pi(0, sort(u(1)), pi(0, sort(u(0)), sort(mx(u(1), u(0)))));
        let l = l2a_normalize(&b, 2).unwrap();
        assert_eq!(l.param_permutation, vec![1, 0]);
    }

    #[test]
    fn structural_bucket_has_no_names() {
        let t = pi(0, sort(z()), app(c("Aleph.Mark.foo", vec![]), v(0)));
        assert_eq!(structural_bucket(&t), "structural:binders=1:head=const");
    }

    #[test]
    fn permuted_max_pair_shares_l2a_key() {
        // asymLeft.{u,v} (_a : Sort (max u v)) (_b : Sort u) vs the same with {v,u}
        let sort_max = |a: u64, b: u64| json!(["sort", ["max", ["u", a], ["u", b]]]);
        let left = json!(["pi", 0, sort_max(0, 1), ["pi", 0, ["sort", ["u", 0]], ["c", "True", []]]]);
        let right = json!(["pi", 0, sort_max(1, 0), ["pi", 0, ["sort", ["u", 1]], ["c", "True", []]]]);
        let a = l2a_normalize(&left, 2).unwrap();
        let b = l2a_normalize(&right, 2).unwrap();
        assert_eq!(a.key().unwrap(), b.key().unwrap());
        // a different level structure is still not merged
        let other = json!(["pi", 0, sort_max(0, 1), ["pi", 0, ["sort", ["s", ["u", 0]]], ["c", "True", []]]]);
        assert_ne!(a.key().unwrap(), l2a_normalize(&other, 2).unwrap().key().unwrap());
    }
}
