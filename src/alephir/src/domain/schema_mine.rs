//! Higher-order statement schemas over ExportIR trees (ALEPHIR_REFACTOR_009,
//! TARGET 009).
//!
//! AuthorityEffect: None.
//!
//! A schema is a template tree with holes plus a substitution per instance.
//! Unlike the leaf-only `generalize::anti_unify`, a hole may stand for any
//! subterm: a differing function head, a composite-vs-leaf pair, a binder
//! body, a binder domain, or a universe level. Binder info, constant names,
//! projection indices and `let` flags are never generalized: a mismatch there
//! makes the whole node a hole, so every instance keeps its exact
//! `BinderInfo`.
//!
//! Scoping (the capture rule). A hole whose two sides are closed terms is a
//! *closed hole*: it may be reused for the same pair anywhere and matched by
//! any closed term. A hole whose sides mention bound variables of enclosing
//! binders is a *pattern hole* `?h #k..#0` in the Miller sense: it is linear
//! (one occurrence), it records the exact binder depth `d` it was mined at,
//! and it accepts only a term whose loose bound variables are all `< d`, at
//! depth `d`. A substitution can therefore never move a term under a binder
//! that captures one of its variables, and never leave a variable dangling.
//! Ill-scoped input (a loose variable at the root) is refused before mining.
//!
//! Exactness: `instantiate(schema, subst)` is checked by the caller against
//! the original tree by canonical JSON equality, and universe parameters
//! `["u", i]` are checked against the declaration's level-parameter count.
//!
//! Tags `"?"` (expression hole) and `"?u"` (level hole) are reserved: an
//! input tree that contains either is refused, so a hole can never be
//! confused with data.

use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;

pub const HOLE_TAG: &str = "?";
pub const LEVEL_HOLE_TAG: &str = "?u";
/// Recursion guard, same bound as the JSON loaders.
pub const MAX_DEPTH: usize = 2048;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum HoleKind {
    /// Closed expression hole: reusable, any depth, closed terms only.
    Closed,
    /// Pattern expression hole bound to exactly `depth` enclosing binders.
    Pattern,
    /// Universe level hole.
    Level,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Hole {
    pub kind: HoleKind,
    /// Binder depth of a pattern hole; 0 for closed and level holes.
    pub depth: usize,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Schema {
    pub template: Value,
    pub holes: Vec<Hole>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SchemaRefusal {
    pub code: &'static str,
    pub detail: String,
}

fn refuse(code: &'static str, detail: impl Into<String>) -> SchemaRefusal {
    SchemaRefusal { code, detail: detail.into() }
}

fn tag(v: &Value) -> Option<&str> {
    v.as_array().and_then(|a| a.first()).and_then(Value::as_str)
}

fn arr(v: &Value) -> Result<&Vec<Value>, SchemaRefusal> {
    v.as_array().ok_or_else(|| refuse("malformed-tree", format!("not an array: {v}")))
}

fn binfo_ok(v: &Value) -> bool {
    v.as_u64().is_some_and(|b| b <= 3)
}

// ------------------------------------------------------------ validation

/// Validate a universe level; `["u", i]` must satisfy `i < level_count`.
pub fn check_level(l: &Value, level_count: u64, depth: usize) -> Result<(), SchemaRefusal> {
    if depth > MAX_DEPTH {
        return Err(refuse("depth-exceeded", "level deeper than the bound"));
    }
    let a = arr(l)?;
    match (tag(l), a.len()) {
        (Some("0"), 1) => Ok(()),
        (Some("s"), 2) => check_level(&a[1], level_count, depth + 1),
        (Some("max" | "imax"), 3) => {
            check_level(&a[1], level_count, depth + 1)?;
            check_level(&a[2], level_count, depth + 1)
        }
        (Some("u"), 2) => match a[1].as_u64() {
            Some(i) if i < level_count => Ok(()),
            Some(i) => Err(refuse(
                "universe-out-of-range",
                format!("level parameter {i} with {level_count} declared"),
            )),
            None => Err(refuse("malformed-level", "universe index is not a natural")),
        },
        (Some("param"), 2) => Ok(()),
        _ => Err(refuse("malformed-level", format!("unknown or reserved level shape: {l}"))),
    }
}

/// Validate a closed ExportIR expression tree at binder depth `depth`
/// (every loose `["v", i]` must have `i < depth`). Refuses unknown tags,
/// reserved hole tags, free and meta variables.
pub fn check_tree(t: &Value, depth: usize, level_count: u64) -> Result<(), SchemaRefusal> {
    check_tree_at(t, depth, level_count, 0)
}

fn check_tree_at(t: &Value, depth: usize, lc: u64, guard: usize) -> Result<(), SchemaRefusal> {
    if guard > MAX_DEPTH {
        return Err(refuse("depth-exceeded", "tree deeper than the bound"));
    }
    let a = arr(t)?;
    let g = guard + 1;
    match (tag(t), a.len()) {
        (Some("v"), 2) => match a[1].as_u64() {
            Some(i) if (i as usize) < depth => Ok(()),
            Some(i) => Err(refuse(
                "ill-scoped",
                format!("bound variable #{i} under {depth} binders"),
            )),
            None => Err(refuse("malformed-tree", "bvar index is not a natural")),
        },
        (Some("sort"), 2) => check_level(&a[1], lc, 0),
        (Some("c"), 3) => {
            let ls = arr(&a[2])?;
            for l in ls {
                check_level(l, lc, 0)?;
            }
            Ok(())
        }
        (Some("@"), 3) => {
            check_tree_at(&a[1], depth, lc, g)?;
            check_tree_at(&a[2], depth, lc, g)
        }
        (Some("lam" | "pi"), 4) => {
            if !binfo_ok(&a[1]) {
                return Err(refuse("malformed-tree", "binder info is not 0..3"));
            }
            check_tree_at(&a[2], depth, lc, g)?;
            check_tree_at(&a[3], depth + 1, lc, g)
        }
        (Some("let"), 5) => {
            check_tree_at(&a[2], depth, lc, g)?;
            check_tree_at(&a[3], depth, lc, g)?;
            check_tree_at(&a[4], depth + 1, lc, g)
        }
        (Some("proj"), 4) => check_tree_at(&a[3], depth, lc, g),
        (Some("nat" | "str"), 2) => Ok(()),
        (Some("fvar" | "mvar" | "invalid"), _) => {
            Err(refuse("not-closed-term", format!("{} in a statement", tag(t).unwrap_or(""))))
        }
        _ => Err(refuse("malformed-tree", format!("unknown or reserved tag: {}", tag(t).unwrap_or("<none>")))),
    }
}

/// One more than the largest loose bound-variable index (0 when closed).
pub fn loose_bound(t: &Value) -> usize {
    loose_bound_at(t, 0)
}

fn loose_bound_at(t: &Value, guard: usize) -> usize {
    let Some(a) = t.as_array() else { return 0 };
    if guard > MAX_DEPTH {
        return usize::MAX;
    }
    let g = guard + 1;
    match (tag(t), a.len()) {
        (Some("v"), 2) => a[1].as_u64().map_or(usize::MAX, |i| i as usize + 1),
        (Some("@"), 3) => loose_bound_at(&a[1], g).max(loose_bound_at(&a[2], g)),
        (Some("lam" | "pi"), 4) => {
            loose_bound_at(&a[2], g).max(loose_bound_at(&a[3], g).saturating_sub(1))
        }
        (Some("let"), 5) => loose_bound_at(&a[2], g)
            .max(loose_bound_at(&a[3], g))
            .max(loose_bound_at(&a[4], g).saturating_sub(1)),
        (Some("proj"), 4) => loose_bound_at(&a[3], g),
        _ => 0,
    }
}

/// Number of expression nodes.
pub fn tree_size(t: &Value) -> usize {
    let Some(a) = t.as_array() else { return 0 };
    1 + match (tag(t), a.len()) {
        (Some("@"), 3) => tree_size(&a[1]) + tree_size(&a[2]),
        (Some("lam" | "pi"), 4) => tree_size(&a[2]) + tree_size(&a[3]),
        (Some("let"), 5) => tree_size(&a[2]) + tree_size(&a[3]) + tree_size(&a[4]),
        (Some("proj"), 4) => tree_size(&a[3]),
        _ => 0,
    }
}

/// Expression nodes of a template that are not holes.
pub fn template_weight(t: &Value) -> usize {
    if tag(t) == Some(HOLE_TAG) {
        return 0;
    }
    let Some(a) = t.as_array() else { return 0 };
    1 + match (tag(t), a.len()) {
        (Some("@"), 3) => template_weight(&a[1]) + template_weight(&a[2]),
        (Some("lam" | "pi"), 4) => template_weight(&a[2]) + template_weight(&a[3]),
        (Some("let"), 5) => template_weight(&a[2]) + template_weight(&a[3]) + template_weight(&a[4]),
        (Some("proj"), 4) => template_weight(&a[3]),
        _ => 0,
    }
}

// ------------------------------------------------------------ anti-unification

/// Result of generalizing two statements.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Generalization {
    pub schema: Schema,
    pub subst_left: Vec<Value>,
    pub subst_right: Vec<Value>,
}

struct Au {
    holes: Vec<Hole>,
    left: Vec<Value>,
    right: Vec<Value>,
    closed: BTreeMap<(String, String), usize>,
    levels: BTreeMap<(String, String), usize>,
}

fn key(v: &Value) -> String {
    v.to_string()
}

impl Au {
    fn expr(&mut self, a: &Value, b: &Value, depth: usize, guard: usize) -> Result<Value, SchemaRefusal> {
        if guard > MAX_DEPTH {
            return Err(refuse("depth-exceeded", "tree deeper than the bound"));
        }
        if a == b {
            return Ok(a.clone());
        }
        let g = guard + 1;
        if let (Some(x), Some(y)) = (a.as_array(), b.as_array()) {
            if x.len() == y.len() && tag(a) == tag(b) {
                match (tag(a), x.len()) {
                    (Some("@"), 3) => {
                        return Ok(json!([
                            "@",
                            self.expr(&x[1], &y[1], depth, g)?,
                            self.expr(&x[2], &y[2], depth, g)?
                        ]))
                    }
                    (Some(t @ ("lam" | "pi")), 4) if x[1] == y[1] => {
                        return Ok(json!([
                            t,
                            x[1].clone(),
                            self.expr(&x[2], &y[2], depth, g)?,
                            self.expr(&x[3], &y[3], depth + 1, g)?
                        ]))
                    }
                    (Some("let"), 5) if x[1] == y[1] => {
                        return Ok(json!([
                            "let",
                            x[1].clone(),
                            self.expr(&x[2], &y[2], depth, g)?,
                            self.expr(&x[3], &y[3], depth, g)?,
                            self.expr(&x[4], &y[4], depth + 1, g)?
                        ]))
                    }
                    (Some("c"), 3) if x[1] == y[1] => {
                        if let (Some(lx), Some(ly)) = (x[2].as_array(), y[2].as_array()) {
                            if lx.len() == ly.len() {
                                let ls: Vec<Value> =
                                    lx.iter().zip(ly).map(|(p, q)| self.level(p, q)).collect();
                                return Ok(json!(["c", x[1].clone(), ls]));
                            }
                        }
                    }
                    (Some("sort"), 2) => return Ok(json!(["sort", self.level(&x[1], &y[1])])),
                    (Some("proj"), 4) if x[1] == y[1] && x[2] == y[2] => {
                        return Ok(json!([
                            "proj",
                            x[1].clone(),
                            x[2].clone(),
                            self.expr(&x[3], &y[3], depth, g)?
                        ]))
                    }
                    _ => {}
                }
            }
        }
        self.hole(a, b, depth)
    }

    fn hole(&mut self, a: &Value, b: &Value, depth: usize) -> Result<Value, SchemaRefusal> {
        let lb = loose_bound(a).max(loose_bound(b));
        if lb > depth {
            return Err(refuse("ill-scoped", format!("hole content needs {lb} binders, {depth} in scope")));
        }
        if lb == 0 {
            let k = (key(a), key(b));
            if let Some(&id) = self.closed.get(&k) {
                return Ok(json!([HOLE_TAG, id]));
            }
            let id = self.push(HoleKind::Closed, 0, a, b);
            self.closed.insert(k, id);
            Ok(json!([HOLE_TAG, id]))
        } else {
            let id = self.push(HoleKind::Pattern, depth, a, b);
            Ok(json!([HOLE_TAG, id]))
        }
    }

    fn level(&mut self, a: &Value, b: &Value) -> Value {
        if a == b {
            return a.clone();
        }
        let k = (key(a), key(b));
        if let Some(&id) = self.levels.get(&k) {
            return json!([LEVEL_HOLE_TAG, id]);
        }
        let id = self.push(HoleKind::Level, 0, a, b);
        self.levels.insert(k, id);
        json!([LEVEL_HOLE_TAG, id])
    }

    fn push(&mut self, kind: HoleKind, depth: usize, a: &Value, b: &Value) -> usize {
        self.holes.push(Hole { kind, depth });
        self.left.push(a.clone());
        self.right.push(b.clone());
        self.holes.len() - 1
    }
}

/// Least general generalization of two validated statement trees (each with
/// its own level-parameter count). Never refuses for differing heads,
/// composite-vs-leaf pairs or binder-body differences; refuses ill-scoped or
/// malformed input.
pub fn generalize(a: &Value, a_levels: u64, b: &Value, b_levels: u64) -> Result<Generalization, SchemaRefusal> {
    check_tree(a, 0, a_levels)?;
    check_tree(b, 0, b_levels)?;
    let mut au = Au {
        holes: vec![],
        left: vec![],
        right: vec![],
        closed: BTreeMap::new(),
        levels: BTreeMap::new(),
    };
    let template = au.expr(a, b, 0, 0)?;
    Ok(Generalization {
        schema: Schema { template, holes: au.holes },
        subst_left: au.left,
        subst_right: au.right,
    })
}

// ------------------------------------------------------------ instantiation

/// Rebuild a tree from a schema and a substitution, enforcing hole kinds and
/// scoping. The result must still be compared with the original by the
/// caller; this function only guarantees a well-scoped tree.
pub fn instantiate(schema: &Schema, subst: &[Value], level_count: u64) -> Result<Value, SchemaRefusal> {
    if subst.len() != schema.holes.len() {
        return Err(refuse(
            "substitution-arity",
            format!("{} values for {} holes", subst.len(), schema.holes.len()),
        ));
    }
    let out = inst_expr(&schema.template, schema, subst, level_count, 0, 0)?;
    check_tree(&out, 0, level_count)?;
    Ok(out)
}

fn hole_id(a: &[Value], n: usize) -> Result<usize, SchemaRefusal> {
    match (a.len(), a.get(1).and_then(Value::as_u64)) {
        (2, Some(i)) if (i as usize) < n => Ok(i as usize),
        _ => Err(refuse("malformed-template", "hole index out of range")),
    }
}

fn inst_level(l: &Value, s: &Schema, subst: &[Value], lc: u64) -> Result<Value, SchemaRefusal> {
    if tag(l) == Some(LEVEL_HOLE_TAG) {
        let id = hole_id(arr(l)?, s.holes.len())?;
        if s.holes[id].kind != HoleKind::Level {
            return Err(refuse("hole-kind", format!("hole {id} used as a level")));
        }
        check_level(&subst[id], lc, 0)?;
        return Ok(subst[id].clone());
    }
    Ok(l.clone())
}

fn inst_expr(t: &Value, s: &Schema, subst: &[Value], lc: u64, depth: usize, guard: usize) -> Result<Value, SchemaRefusal> {
    if guard > MAX_DEPTH {
        return Err(refuse("depth-exceeded", "template deeper than the bound"));
    }
    let a = arr(t)?;
    let g = guard + 1;
    match (tag(t), a.len()) {
        (Some(HOLE_TAG), _) => {
            let id = hole_id(a, s.holes.len())?;
            let h = &s.holes[id];
            let v = &subst[id];
            match h.kind {
                HoleKind::Level => Err(refuse("hole-kind", format!("level hole {id} used as an expression"))),
                HoleKind::Closed => {
                    check_tree(v, 0, lc).map_err(|e| refuse("ill-scoped-substitution", e.detail))?;
                    Ok(v.clone())
                }
                HoleKind::Pattern => {
                    if h.depth != depth {
                        return Err(refuse(
                            "ill-scoped-substitution",
                            format!("pattern hole {id} mined at depth {}, used at {depth}", h.depth),
                        ));
                    }
                    check_tree(v, depth, lc).map_err(|e| refuse("ill-scoped-substitution", e.detail))?;
                    Ok(v.clone())
                }
            }
        }
        (Some("@"), 3) => Ok(json!([
            "@",
            inst_expr(&a[1], s, subst, lc, depth, g)?,
            inst_expr(&a[2], s, subst, lc, depth, g)?
        ])),
        (Some(tg @ ("lam" | "pi")), 4) => Ok(json!([
            tg,
            a[1].clone(),
            inst_expr(&a[2], s, subst, lc, depth, g)?,
            inst_expr(&a[3], s, subst, lc, depth + 1, g)?
        ])),
        (Some("let"), 5) => Ok(json!([
            "let",
            a[1].clone(),
            inst_expr(&a[2], s, subst, lc, depth, g)?,
            inst_expr(&a[3], s, subst, lc, depth, g)?,
            inst_expr(&a[4], s, subst, lc, depth + 1, g)?
        ])),
        (Some("proj"), 4) => Ok(json!([
            "proj",
            a[1].clone(),
            a[2].clone(),
            inst_expr(&a[3], s, subst, lc, depth, g)?
        ])),
        (Some("c"), 3) => {
            let ls = arr(&a[2])?
                .iter()
                .map(|l| inst_level(l, s, subst, lc))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(json!(["c", a[1].clone(), ls]))
        }
        (Some("sort"), 2) => Ok(json!(["sort", inst_level(&a[1], s, subst, lc)?])),
        _ => Ok(t.clone()),
    }
}

// ------------------------------------------------------------ matching

/// One-sided matching of a schema against a validated statement. Returns the
/// substitution, or `None`. Closed holes accept only closed terms and must
/// agree on every occurrence; pattern holes accept only terms scoped by the
/// binders at their recorded depth.
pub fn match_schema(schema: &Schema, t: &Value) -> Option<Vec<Value>> {
    let mut sub: Vec<Option<Value>> = vec![None; schema.holes.len()];
    if m_expr(&schema.template, t, schema, &mut sub, 0, 0) {
        sub.into_iter().collect()
    } else {
        None
    }
}

fn assign(sub: &mut [Option<Value>], id: usize, v: &Value) -> bool {
    match &sub[id] {
        Some(old) => old == v,
        None => {
            sub[id] = Some(v.clone());
            true
        }
    }
}

fn m_level(p: &Value, l: &Value, s: &Schema, sub: &mut [Option<Value>]) -> bool {
    if tag(p) == Some(LEVEL_HOLE_TAG) {
        let Some(id) = p.as_array().and_then(|a| hole_id(a, s.holes.len()).ok()) else { return false };
        return s.holes[id].kind == HoleKind::Level && assign(sub, id, l);
    }
    p == l
}

fn m_expr(p: &Value, t: &Value, s: &Schema, sub: &mut [Option<Value>], depth: usize, guard: usize) -> bool {
    if guard > MAX_DEPTH {
        return false;
    }
    let (Some(pa), Some(ta)) = (p.as_array(), t.as_array()) else { return false };
    if tag(p) == Some(HOLE_TAG) {
        let Ok(id) = hole_id(pa, s.holes.len()) else { return false };
        let h = &s.holes[id];
        return match h.kind {
            HoleKind::Level => false,
            HoleKind::Closed => loose_bound(t) == 0 && assign(sub, id, t),
            HoleKind::Pattern => h.depth == depth && loose_bound(t) <= depth && assign(sub, id, t),
        };
    }
    if pa.len() != ta.len() || tag(p) != tag(t) {
        return false;
    }
    let g = guard + 1;
    match (tag(p), pa.len()) {
        (Some("@"), 3) => m_expr(&pa[1], &ta[1], s, sub, depth, g) && m_expr(&pa[2], &ta[2], s, sub, depth, g),
        (Some("lam" | "pi"), 4) => {
            pa[1] == ta[1]
                && m_expr(&pa[2], &ta[2], s, sub, depth, g)
                && m_expr(&pa[3], &ta[3], s, sub, depth + 1, g)
        }
        (Some("let"), 5) => {
            pa[1] == ta[1]
                && m_expr(&pa[2], &ta[2], s, sub, depth, g)
                && m_expr(&pa[3], &ta[3], s, sub, depth, g)
                && m_expr(&pa[4], &ta[4], s, sub, depth + 1, g)
        }
        (Some("proj"), 4) => pa[1] == ta[1] && pa[2] == ta[2] && m_expr(&pa[3], &ta[3], s, sub, depth, g),
        (Some("c"), 3) => {
            if pa[1] != ta[1] {
                return false;
            }
            match (pa[2].as_array(), ta[2].as_array()) {
                (Some(pl), Some(tl)) if pl.len() == tl.len() => {
                    pl.iter().zip(tl).all(|(x, y)| m_level(x, y, s, sub))
                }
                _ => false,
            }
        }
        (Some("sort"), 2) => m_level(&pa[1], &ta[1], s, sub),
        _ => p == t,
    }
}

/// Holes renumbered by first pre-order occurrence: two schemas that differ
/// only in hole numbering get the same canonical form.
pub fn canonical_schema(s: &Schema) -> Schema {
    let mut order: Vec<usize> = vec![];
    collect_holes(&s.template, &mut order);
    let mut map = vec![usize::MAX; s.holes.len()];
    for (new, old) in order.iter().enumerate() {
        map[*old] = new;
    }
    let holes = order.iter().map(|o| s.holes[*o].clone()).collect();
    Schema { template: renumber(&s.template, &map), holes }
}

fn collect_holes(t: &Value, order: &mut Vec<usize>) {
    if let Some(a) = t.as_array() {
        if matches!(tag(t), Some(HOLE_TAG | LEVEL_HOLE_TAG)) && a.len() == 2 {
            if let Some(i) = a[1].as_u64() {
                if !order.contains(&(i as usize)) {
                    order.push(i as usize);
                }
            }
            return;
        }
        for c in a {
            collect_holes(c, order);
        }
    }
}

fn renumber(t: &Value, map: &[usize]) -> Value {
    match t.as_array() {
        Some(a) if matches!(tag(t), Some(HOLE_TAG | LEVEL_HOLE_TAG)) && a.len() == 2 => {
            let i = a[1].as_u64().unwrap_or(0) as usize;
            json!([a[0].clone(), map.get(i).copied().unwrap_or(i)])
        }
        Some(a) => Value::Array(a.iter().map(|c| renumber(c, map)).collect()),
        None => t.clone(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn c(n: &str) -> Value {
        json!(["c", [null, n], []])
    }
    fn app(f: Value, x: Value) -> Value {
        json!(["@", f, x])
    }
    fn lam(t: Value, b: Value) -> Value {
        json!(["lam", 0, t, b])
    }
    fn pi(t: Value, b: Value) -> Value {
        json!(["pi", 0, t, b])
    }
    fn v(i: u64) -> Value {
        json!(["v", i])
    }

    fn roundtrip(a: &Value, la: u64, b: &Value, lb: u64) -> Generalization {
        let g = generalize(a, la, b, lb).unwrap();
        assert_eq!(&instantiate(&g.schema, &g.subst_left, la).unwrap(), a);
        assert_eq!(&instantiate(&g.schema, &g.subst_right, lb).unwrap(), b);
        assert_eq!(match_schema(&g.schema, a).as_deref(), Some(&g.subst_left[..]));
        assert_eq!(match_schema(&g.schema, b).as_deref(), Some(&g.subst_right[..]));
        g
    }

    #[test]
    fn differing_heads_and_composite_vs_leaf_generalize() {
        // f a vs g a: the old anti_unify refused this.
        let g = roundtrip(&app(c("f"), c("a")), 0, &app(c("g"), c("a")), 0);
        assert_eq!(g.schema.template, app(json!(["?", 0]), c("a")));
        // f a vs b: composite vs leaf
        let g = roundtrip(&app(c("f"), c("a")), 0, &c("b"), 0);
        assert_eq!(g.schema.holes[0].kind, HoleKind::Closed);
        // same closed pair twice reuses one hole
        let a = app(app(c("h"), c("x")), c("x"));
        let b = app(app(c("h"), c("y")), c("y"));
        let g = roundtrip(&a, 0, &b, 0);
        assert_eq!(g.schema.holes.len(), 1);
    }

    #[test]
    fn nested_binder_capture_is_never_ill_scoped() {
        // λ x, f x  vs  λ x, g y   with y a constant: f/g closed hole, x/y pattern hole at depth 1
        let a = lam(c("T"), app(c("f"), v(0)));
        let b = lam(c("T"), app(c("g"), c("y")));
        let g = roundtrip(&a, 0, &b, 0);
        let pat = g.schema.holes.iter().position(|h| h.kind == HoleKind::Pattern).unwrap();
        assert_eq!(g.schema.holes[pat].depth, 1);
        // The pattern hole may not be filled by a variable bound outside its scope
        let mut bad = g.subst_left.clone();
        bad[pat] = v(1);
        assert_eq!(instantiate(&g.schema, &bad, 0).unwrap_err().code, "ill-scoped-substitution");
        // and the closed hole may not receive an open term (capture)
        let closed = g.schema.holes.iter().position(|h| h.kind == HoleKind::Closed).unwrap();
        let mut bad = g.subst_left.clone();
        bad[closed] = v(0);
        assert_eq!(instantiate(&g.schema, &bad, 0).unwrap_err().code, "ill-scoped-substitution");
        // matching: a closed hole does not match a term that mentions the binder
        let probe = lam(c("T"), app(v(0), c("y")));
        assert!(match_schema(&g.schema, &probe).is_none());
        // λ x, f x vs λ x, g y with y loose at the root: refused before mining
        let loose = lam(c("T"), app(c("g"), v(1)));
        assert_eq!(generalize(&a, 0, &loose, 0).unwrap_err().code, "ill-scoped");
    }

    #[test]
    fn pattern_hole_is_bound_to_its_depth() {
        let a = pi(c("T"), pi(c("T"), app(c("P"), v(1))));
        let b = pi(c("T"), pi(c("T"), app(c("P"), v(0))));
        let g = roundtrip(&a, 0, &b, 0);
        assert_eq!(g.schema.holes, vec![Hole { kind: HoleKind::Pattern, depth: 2 }]);
        // relocating the template one binder shallower must not match
        let shallow = pi(c("T"), app(c("P"), v(0)));
        assert!(match_schema(&g.schema, &shallow).is_none());
    }

    #[test]
    fn binder_info_is_never_generalized() {
        let a = json!(["pi", 0, c("T"), c("P")]);
        let b = json!(["pi", 1, c("T"), c("P")]);
        let g = roundtrip(&a, 0, &b, 0);
        assert_eq!(g.schema.template, json!(["?", 0]));
    }

    #[test]
    fn universe_holes_and_universe_mismatch() {
        let a = json!(["sort", ["u", 0]]);
        let b = json!(["sort", ["s", ["0"]]]);
        let g = roundtrip(&a, 1, &b, 0);
        assert_eq!(g.schema.holes[0].kind, HoleKind::Level);
        // a level substitution naming an undeclared parameter is refused
        assert_eq!(
            instantiate(&g.schema, &[json!(["u", 3])], 1).unwrap_err().code,
            "universe-out-of-range"
        );
        // a template that keeps ["u",0] literally cannot be instantiated for a 0-parameter declaration
        let s = Schema { template: json!(["c", [null, "List"], [["u", 0]]]), holes: vec![] };
        assert_eq!(instantiate(&s, &[], 0).unwrap_err().code, "universe-out-of-range");
        // level hole cannot be used as an expression
        let s = Schema { template: json!(["?", 0]), holes: vec![Hole { kind: HoleKind::Level, depth: 0 }] };
        assert_eq!(instantiate(&s, &[c("a")], 0).unwrap_err().code, "hole-kind");
    }

    #[test]
    fn reserved_tags_and_open_terms_are_refused() {
        assert_eq!(check_tree(&json!(["?", 0]), 0, 0).unwrap_err().code, "malformed-tree");
        assert_eq!(check_tree(&json!(["sort", ["?u", 0]]), 0, 0).unwrap_err().code, "malformed-level");
        assert_eq!(check_tree(&json!(["fvar", 1]), 0, 0).unwrap_err().code, "not-closed-term");
        assert_eq!(check_tree(&json!(["mvar"]), 0, 0).unwrap_err().code, "not-closed-term");
    }

    #[test]
    fn canonical_schema_ignores_hole_numbering() {
        let s1 = Schema {
            template: json!(["@", ["?", 1], ["?", 0]]),
            holes: vec![Hole { kind: HoleKind::Closed, depth: 0 }, Hole { kind: HoleKind::Pattern, depth: 0 }],
        };
        let c1 = canonical_schema(&s1);
        assert_eq!(c1.template, json!(["@", ["?", 0], ["?", 1]]));
        assert_eq!(c1.holes[0].kind, HoleKind::Pattern);
    }
}
