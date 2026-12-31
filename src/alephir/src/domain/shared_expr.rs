//! `shared-dag/v1` expression encoding (ALEPHIR phase 10.1B): the consumer half
//! of `aleph-export-ir --shared-exprs`.
//!
//! A shared record carries one node table `expr_nodes` for its type and body,
//! and roots `type_root` / `body_root` (index or null). Each node uses the tree
//! vocabulary of `export-ir-v2`, except that a child is a node index (strictly
//! smaller than the node's own index, so the table is acyclic by construction)
//! and binder nodes (`lam`, `pi`, `let`) carry their binder name as one extra
//! last element. `type_tree` and `body_tree` are null and the binder lists are
//! empty: both are functions of the table.
//!
//! The relation this module establishes is exact: expanding the table from a
//! root gives the `export-ir-v2` tree byte for byte (`expand_to`), and the
//! binder list in the tree's pre-order (`binders_preorder`). Nothing here
//! identifies two subterms by a hash: the exporter merges subterms by
//! `Expr.equal`, and `ExprInterner` merges by full node shape (its SHA-256 key
//! only detects a collision and refuses).
//!
//! AuthorityEffect: None.

use crate::domain::expr::{child_positions, expected_arity, Budget, ExprInterner, InternStop};
use crate::outcome::{EngineError, RefusalReason};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::io::Write;

pub const SHARED_ENCODING: &str = "shared-dag/v1";
/// A shared record after `tree_view`: trees filled in, table kept.
pub const TREE_VIEW_ENCODING: &str = "shared-dag/v1:tree-view";

/// Typed problem with a shared record. `Unsupported` means the record is well
/// formed but asks for more than the caller's budget (never a statement about
/// the mathematics); `Malformed` means the record breaks the contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SharedError {
    Malformed(String),
    Budget { what: &'static str, limit: u64 },
    /// The caller's time budget ran out during a traversal.
    Deadline,
}

impl SharedError {
    pub fn refusal(&self) -> RefusalReason {
        match self {
            SharedError::Malformed(d) => RefusalReason::new("malformed-shared-expr", d.clone()),
            SharedError::Budget { what, limit } => RefusalReason::new(
                "tree-expansion-budget",
                format!("{what} over {limit}: expanding this shared expression needs more than the budget allows"),
            ),
            SharedError::Deadline => RefusalReason::new("time-budget", "the time budget ran out while expanding a shared expression"),
        }
    }
    pub fn engine(&self) -> EngineError {
        let r = self.refusal();
        EngineError::new(&r.code, r.detail)
    }
}

fn bad(s: impl Into<String>) -> SharedError {
    SharedError::Malformed(s.into())
}

/// Whether `rec` uses the shared encoding. A record that names another
/// `expr_encoding` is refused by `SharedView::of`.
pub fn is_shared(rec: &Map<String, Value>) -> bool {
    rec.contains_key("expr_encoding") || rec.contains_key("expr_nodes")
}

/// Binder tags carry one extra element (the binder name) in the table.
fn is_binder(tag: &str) -> bool {
    matches!(tag, "lam" | "pi" | "let")
}

/// A validated view of one record's node table.
#[derive(Debug)]
pub struct SharedView<'a> {
    pub nodes: &'a [Value],
    pub type_root: usize,
    pub body_root: Option<usize>,
}

impl<'a> SharedView<'a> {
    /// Validate the table: every node a non-empty array with a known tag and
    /// the right length, every child an integer index smaller than the node's
    /// own index, every root inside the table, tree fields null.
    pub fn of(rec: &'a Map<String, Value>) -> Result<SharedView<'a>, SharedError> {
        match rec.get("expr_encoding").and_then(Value::as_str) {
            Some(SHARED_ENCODING) => {
                for f in ["type_tree", "body_tree"] {
                    if !rec.get(f).is_none_or(Value::is_null) {
                        return Err(bad(format!("{f} must be null in a shared record")));
                    }
                }
            }
            Some(TREE_VIEW_ENCODING) => {}
            other => return Err(bad(format!("expr_encoding {other:?} is not {SHARED_ENCODING:?}"))),
        }
        let nodes = rec
            .get("expr_nodes")
            .and_then(Value::as_array)
            .ok_or_else(|| bad("expr_nodes is not a list"))?;
        let idx = |v: &Value, what: &str| -> Result<usize, SharedError> {
            v.as_u64().filter(|_| v.is_u64()).map(|n| n as usize).ok_or_else(|| bad(format!("{what} is not a node index")))
        };
        for (i, n) in nodes.iter().enumerate() {
            let arr = n.as_array().filter(|a| !a.is_empty()).ok_or_else(|| bad(format!("node {i} is not a non-empty list")))?;
            let tag = arr[0].as_str().ok_or_else(|| bad(format!("node {i} has no string tag")))?;
            let want = expected_arity(tag).ok_or_else(|| bad(format!("node {i}: unknown tag {tag:?}")))?
                + usize::from(is_binder(tag));
            if arr.len() != want {
                return Err(bad(format!("node {i}: tag {tag:?} needs {want} elements, has {}", arr.len())));
            }
            for &p in child_positions(tag) {
                let c = idx(&arr[p], "child")?;
                if c >= i {
                    return Err(bad(format!("node {i}: child {c} is not an earlier node")));
                }
            }
        }
        let type_root = idx(rec.get("type_root").unwrap_or(&Value::Null), "type_root")?;
        let body_root = match rec.get("body_root") {
            None | Some(Value::Null) => None,
            Some(v) => Some(idx(v, "body_root")?),
        };
        for r in std::iter::once(type_root).chain(body_root) {
            if r >= nodes.len() {
                return Err(bad(format!("root {r} outside a table of {} nodes", nodes.len())));
            }
        }
        Ok(SharedView { nodes, type_root, body_root })
    }

    fn node(&self, i: usize) -> (&'a [Value], &'a str) {
        let arr = self.nodes[i].as_array().map(Vec::as_slice).unwrap_or(&[]);
        (arr, arr.first().and_then(Value::as_str).unwrap_or(""))
    }

    fn child(&self, v: &Value) -> usize {
        v.as_u64().unwrap_or(0) as usize
    }

    /// Size of the expanded tree under `root`, saturating (memoized: linear in
    /// the table).
    pub fn tree_size(&self, root: usize) -> u64 {
        let mut size = vec![0u64; root + 1];
        for i in 0..=root {
            let (arr, tag) = self.node(i);
            size[i] = child_positions(tag)
                .iter()
                .fold(1u64, |acc, &p| acc.saturating_add(size[self.child(&arr[p])]));
        }
        size[root]
    }

    /// Write the `export-ir-v2` tree under `root` as compact JSON, exactly as
    /// `serde_json::to_string` writes the tree `Value`. Explicit stack; memory
    /// is linear in the table and the tree depth, never in the tree size.
    pub fn expand_to<W: Write>(&self, root: usize, w: &mut W, max_tree_nodes: Option<u64>) -> Result<u64, SharedError> {
        self.expand_to_until(root, w, max_tree_nodes, &|| false)
    }

    /// `expand_to` that asks `expired` every 4,096 nodes and stops with
    /// `SharedError::Deadline` once it answers true.
    pub fn expand_to_until<W: Write>(
        &self,
        root: usize,
        w: &mut W,
        max_tree_nodes: Option<u64>,
        expired: &dyn Fn() -> bool,
    ) -> Result<u64, SharedError> {
        enum Step {
            Node(usize),
            Text(&'static str),
        }
        let io = |e: std::io::Error| bad(format!("write failed: {e}"));
        let mut stack = vec![Step::Node(root)];
        let mut written = 0u64;
        while let Some(s) = stack.pop() {
            match s {
                Step::Text(t) => w.write_all(t.as_bytes()).map_err(io)?,
                Step::Node(i) => {
                    written += 1;
                    if written & 0xFFF == 0 && expired() {
                        return Err(SharedError::Deadline);
                    }
                    if let Some(lim) = max_tree_nodes {
                        if written > lim {
                            return Err(SharedError::Budget { what: "expanded tree nodes", limit: lim });
                        }
                    }
                    let (arr, tag) = self.node(i);
                    let cpos = child_positions(tag);
                    let end = arr.len() - usize::from(is_binder(tag));
                    // "[" tag, then each element; children are expanded in place.
                    w.write_all(b"[").map_err(io)?;
                    let mut parts: Vec<Step> = Vec::new();
                    for (k, part) in arr.iter().enumerate().take(end) {
                        if k > 0 {
                            parts.push(Step::Text(","));
                        }
                        if cpos.contains(&k) {
                            parts.push(Step::Node(self.child(part)));
                        } else {
                            // scalar: write now if nothing deferred precedes it
                            let text = serde_json::to_string(part).map_err(|e| bad(e.to_string()))?;
                            if parts.iter().all(|p| matches!(p, Step::Text(_))) {
                                for p in parts.drain(..) {
                                    if let Step::Text(t) = p {
                                        w.write_all(t.as_bytes()).map_err(io)?;
                                    }
                                }
                                w.write_all(text.as_bytes()).map_err(io)?;
                            } else {
                                // a scalar after a child never occurs in the vocabulary
                                return Err(bad(format!("node {i}: scalar after a child in tag {tag:?}")));
                            }
                        }
                    }
                    parts.push(Step::Text("]"));
                    while let Some(p) = parts.pop() {
                        stack.push(p);
                    }
                }
            }
        }
        Ok(written)
    }

    /// The tree under `root` as a `Value`, refusing past `max_tree_nodes`.
    /// Built bottom-up over the table (no recursion, no text round trip).
    pub fn expand_value(&self, root: usize, max_tree_nodes: u64) -> Result<Value, SharedError> {
        if self.tree_size(root) > max_tree_nodes {
            return Err(SharedError::Budget { what: "expanded tree nodes", limit: max_tree_nodes });
        }
        // Post-order over the expanded tree with an explicit stack.
        let mut work: Vec<(usize, bool)> = vec![(root, false)];
        let mut out: Vec<Value> = Vec::new();
        while let Some((i, built)) = work.pop() {
            let (arr, tag) = self.node(i);
            let cpos = child_positions(tag);
            if !built {
                work.push((i, true));
                for &p in cpos.iter().rev() {
                    work.push((self.child(&arr[p]), false));
                }
                continue;
            }
            let end = arr.len() - usize::from(is_binder(tag));
            let mut kids = out.split_off(out.len() - cpos.len()).into_iter();
            let v: Vec<Value> = arr[..end]
                .iter()
                .enumerate()
                .map(|(k, part)| if cpos.contains(&k) { kids.next().unwrap_or(Value::Null) } else { part.clone() })
                .collect();
            out.push(Value::Array(v));
        }
        out.pop().ok_or_else(|| bad("empty expansion"))
    }

    /// Content address of the expression under `root` that does not depend on
    /// the table layout: SHA-256 Merkle hash over (tag, scalars, child hashes),
    /// binder names included, linear in the table (a 2^61-node tree costs 61
    /// hashes). Two equal hashes name a candidate identity only; identity of
    /// expressions stays `Expr.equal` (structural comparison).
    pub fn merkle_sha256(&self, root: usize) -> String {
        let mut h: Vec<[u8; 32]> = Vec::with_capacity(root + 1);
        for i in 0..=root {
            let (arr, tag) = self.node(i);
            let kids = child_positions(tag);
            let mut d = Sha256::new();
            d.update(b"expr-merkle/v1\0");
            for (pos, v) in arr.iter().enumerate() {
                if kids.contains(&pos) {
                    d.update(b"c");
                    d.update(h[self.child(v)]);
                } else {
                    let t = serde_json::to_string(v).unwrap_or_default();
                    d.update(b"s");
                    d.update((t.len() as u64).to_be_bytes());
                    d.update(t.as_bytes());
                }
            }
            h.push(d.finalize().into());
        }
        h[root].iter().map(|b| format!("{b:02x}")).collect()
    }

    /// SHA-256 of the compact tree JSON under `root` (the bytes `expand_to`
    /// writes), streamed: equal to hashing `serde_json::to_string(tree)`.
    pub fn tree_sha256(&self, root: usize) -> Result<(String, u64), SharedError> {
        struct H(Sha256, u64);
        impl Write for H {
            fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
                self.0.update(b);
                self.1 += b.len() as u64;
                Ok(b.len())
            }
            fn flush(&mut self) -> std::io::Result<()> {
                Ok(())
            }
        }
        let mut h = H(Sha256::new(), 0);
        self.expand_to(root, &mut h, None)?;
        let bytes = h.1;
        Ok((h.0.finalize().iter().map(|b| format!("{b:02x}")).collect(), bytes))
    }

    /// `exact_key` of the record (`sha256(canonical_json([universe_count,
    /// type_tree, body_tree|null]))`, see `ir_keys::exact_key`) streamed from
    /// the table: the same key a tree record of the same declaration gets,
    /// without building the body tree.
    pub fn exact_key(&self, universe_count: i64) -> Result<String, SharedError> {
        self.exact_key_until(universe_count, &|| false)
    }

    /// `exact_key` that stops with `SharedError::Deadline` once `expired`
    /// answers true (asked every 4,096 expanded nodes).
    pub fn exact_key_until(&self, universe_count: i64, expired: &dyn Fn() -> bool) -> Result<String, SharedError> {
        let io = |e: std::io::Error| bad(format!("write failed: {e}"));
        let mut h = Sha256Writer(Sha256::new(), 0);
        h.write_all(format!("[{universe_count},").as_bytes()).map_err(io)?;
        self.expand_to_until(self.type_root, &mut h, None, expired)?;
        h.write_all(b",").map_err(io)?;
        match self.body_root {
            Some(b) => {
                self.expand_to_until(b, &mut h, None, expired)?;
            }
            None => h.write_all(b"null").map_err(io)?,
        }
        h.write_all(b"]").map_err(io)?;
        Ok(h.0.finalize().iter().map(|b| format!("{b:02x}")).collect())
    }

    /// `[name, binder_kind]` for every binder of the tree under `root`, in the
    /// tree's pre-order (the `type_binders` / `body_binders` of a tree record;
    /// `let` binders have kind 0). Refuses past `max_binders`.
    pub fn binders_preorder(&self, root: usize, max_binders: u64) -> Result<Vec<Value>, SharedError> {
        let mut out = Vec::new();
        let mut stack = vec![root];
        while let Some(i) = stack.pop() {
            let (arr, tag) = self.node(i);
            if is_binder(tag) {
                if out.len() as u64 >= max_binders {
                    return Err(SharedError::Budget { what: "binders", limit: max_binders });
                }
                let name = arr[arr.len() - 1].clone();
                let kind = if tag == "let" { Value::from(0) } else { arr[1].clone() };
                out.push(Value::Array(vec![name, kind]));
            }
            for &p in child_positions(tag).iter().rev() {
                stack.push(self.child(&arr[p]));
            }
        }
        Ok(out)
    }

    /// Intern every table node into `interner` without expanding: node `i`
    /// becomes the interner node of the tree node it denotes. Returns the
    /// interner ids of the type root and the body root.
    pub fn intern_into(&self, interner: &mut ExprInterner, budget: &Budget) -> Result<(usize, Option<usize>), InternStop> {
        let last = self.body_root.unwrap_or(self.type_root).max(self.type_root);
        // `--max-expr-depth` as the tree interner applies it (root at depth
        // 0, refused when a node lies deeper than the limit): the height of
        // each root in the DAG, children before parents in the table.
        if let Some(limit) = budget.max_expr_depth {
            let mut height: Vec<usize> = Vec::with_capacity(last + 1);
            for i in 0..=last {
                let (arr, tag) = self.node(i);
                let cpos = child_positions(tag);
                let h = arr
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| cpos.contains(k))
                    .map(|(_, part)| height.get(self.child(part)).map_or(0, |c| c + 1))
                    .max()
                    .unwrap_or(0);
                height.push(h);
            }
            let deepest = [Some(self.type_root), self.body_root].into_iter().flatten().map(|r| height[r]).max().unwrap_or(0);
            if deepest > limit {
                return Err(InternStop::BudgetHit("max_expr_depth", limit as u64));
            }
        }
        let mut ids: Vec<usize> = Vec::with_capacity(last + 1);
        for i in 0..=last {
            let (arr, tag) = self.node(i);
            let cpos = child_positions(tag);
            let end = arr.len() - usize::from(is_binder(tag));
            let mut scalars = Vec::new();
            let mut children = Vec::with_capacity(cpos.len());
            for (k, part) in arr.iter().enumerate().take(end).skip(1) {
                if cpos.contains(&k) {
                    children.push(ids[self.child(part)]);
                } else {
                    scalars.push(crate::domain::expr::canonical_json(part).map_err(InternStop::Error)?);
                }
            }
            ids.push(interner.intern_node(tag, scalars, children, budget)?);
        }
        Ok((ids[self.type_root], self.body_root.map(|b| ids[b])))
    }
}

/// The type tree of a record of either encoding: the stored tree, or the
/// shared type expanded within `max_tree_nodes` (types are small; a refusal
/// is typed, never a silent skip).
pub fn type_tree_of(rec: &Map<String, Value>, max_tree_nodes: u64) -> Result<Option<Value>, SharedError> {
    if is_shared(rec) {
        let v = SharedView::of(rec)?;
        return v.expand_value(v.type_root, max_tree_nodes).map(Some);
    }
    Ok(rec.get("type_tree").filter(|t| !t.is_null()).cloned())
}

/// The body tree of a record of either encoding (see `type_tree_of`).
pub fn body_tree_of(rec: &Map<String, Value>, max_tree_nodes: u64) -> Result<Option<Value>, SharedError> {
    if is_shared(rec) {
        let v = SharedView::of(rec)?;
        return match v.body_root {
            Some(b) => v.expand_value(b, max_tree_nodes).map(Some),
            None => Ok(None),
        };
    }
    Ok(rec.get("body_tree").filter(|t| !t.is_null()).cloned())
}

/// A tree-form view of a shared record for consumers that read trees
/// (statement keys, census, audit): the type is expanded, and so is the body of
/// a non-theorem; a theorem's proof stays in the table, replaced by
/// `body_tree: null` plus `body_tree_sha256` / `body_tree_nodes` of its
/// expansion (no consumer of this view reads proof trees; the proof is not
/// dropped from the store). Binder lists are rebuilt in tree pre-order.
/// Over `max_tree_nodes` the view is refused with a typed reason.
pub fn tree_view(rec: &Map<String, Value>, max_tree_nodes: u64) -> Result<Map<String, Value>, SharedError> {
    let v = SharedView::of(rec)?;
    let mut out = rec.clone();
    out.insert("expr_encoding".into(), Value::from(TREE_VIEW_ENCODING));
    out.insert("type_tree".into(), v.expand_value(v.type_root, max_tree_nodes)?);
    out.insert("type_binders".into(), Value::Array(v.binders_preorder(v.type_root, max_tree_nodes)?));
    let theorem = rec.get("kind").and_then(Value::as_str) == Some("theorem");
    out.insert("body_tree".into(), Value::Null);
    out.insert("body_binders".into(), Value::Array(vec![]));
    if let Some(b) = v.body_root {
        let size = v.tree_size(b);
        out.insert("body_tree_nodes".into(), Value::from(size));
        if !theorem && size <= max_tree_nodes {
            out.insert("body_tree".into(), v.expand_value(b, max_tree_nodes)?);
            out.insert("body_binders".into(), Value::Array(v.binders_preorder(b, max_tree_nodes)?));
        } else {
            out.insert("body_tree_view".into(), Value::from("in-table"));
        }
    }
    Ok(out)
}

/// `decl-identity/v1` text of a record whose expressions are in a table,
/// streamed into `w`: the same bytes as `serde_json::to_string` of the
/// identity parts built from the expanded trees (see `audit::decl_identity`).
/// `None` when the record lacks a part the identity needs.
pub fn write_decl_identity<W: Write>(rec: &Map<String, Value>, w: &mut W) -> Result<Option<()>, SharedError> {
    let v = SharedView::of(rec)?;
    let io = |e: std::io::Error| bad(format!("write failed: {e}"));
    let Some(kind) = rec.get("kind").and_then(Value::as_str) else { return Ok(None) };
    let Some(levels) = rec.get("level_params").and_then(Value::as_array).map(Vec::len) else { return Ok(None) };
    let safety = rec.get("safety").cloned().unwrap_or(Value::Null);
    let head = format!(
        "[\"decl-identity/v1\",{},{levels},{},",
        serde_json::to_string(kind).map_err(|e| bad(e.to_string()))?,
        serde_json::to_string(&safety).map_err(|e| bad(e.to_string()))?
    );
    w.write_all(head.as_bytes()).map_err(io)?;
    v.expand_to(v.type_root, w, None)?;
    if kind != "theorem" {
        if matches!(kind, "def" | "opaque") {
            if rec.get("body_status").and_then(Value::as_str) != Some("extracted") {
                return Ok(None);
            }
            let Some(b) = v.body_root else { return Ok(None) };
            w.write_all(b",").map_err(io)?;
            v.expand_to(b, w, None)?;
        }
        let extra = rec.get("extra").cloned().unwrap_or(Value::Null);
        w.write_all(b",").map_err(io)?;
        w.write_all(serde_json::to_string(&extra).map_err(|e| bad(e.to_string()))?.as_bytes()).map_err(io)?;
    }
    w.write_all(b"]").map_err(io)?;
    Ok(Some(()))
}

/// Streaming SHA-256 writer.
pub struct Sha256Writer(pub Sha256, pub u64);

impl Write for Sha256Writer {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.0.update(b);
        self.1 += b.len() as u64;
        Ok(b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// `tree_view` when `rec` is a shared record, else `rec` unchanged.
pub fn as_tree_record(rec: Value, max_tree_nodes: u64) -> Result<Value, SharedError> {
    match rec.as_object() {
        Some(o) if is_shared(o) => tree_view(o, max_tree_nodes).map(Value::Object),
        _ => Ok(rec),
    }
}

/// Default expansion allowance for callers that need a tree `Value`.
pub const DEFAULT_TREE_NODES: u64 = 1 << 20;

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn rec(nodes: Value, t: usize, b: Option<usize>) -> Map<String, Value> {
        let v = json!({"expr_encoding": SHARED_ENCODING, "expr_nodes": nodes, "type_root": t,
                       "body_root": b, "type_tree": null, "body_tree": null});
        v.as_object().cloned().unwrap()
    }

    /// `fun (x : Nat) => f x x` with `f x` shared nowhere, `Nat` shared twice.
    fn sample() -> Map<String, Value> {
        rec(
            json!([["c", [null, "Nat"], []], ["c", [null, "f"], []], ["v", 0], ["@", 1, 2], ["@", 3, 2],
                   ["pi", 0, 0, 0, "x"], ["lam", 0, 0, 4, "x"]]),
            5,
            Some(6),
        )
    }

    /// Review of #1901 (P2): shared ingest applies `--max-expr-depth` exactly
    /// as the tree interner does, so one declaration is refused or accepted
    /// in both encodings alike.
    #[test]
    fn shared_and_tree_interning_share_the_depth_limit() {
        use crate::domain::expr::{Budget, ExprInterner, InternStop};
        // f (f (f c)): depth 3 below the root, as a shared chain
        let nodes = json!([["c", [null, "c"], []], ["c", [null, "f"], []], ["@", 1, 0], ["@", 1, 2], ["@", 1, 3]]);
        let r = rec(nodes, 4, None);
        let v = SharedView::of(&r).unwrap();
        let tree = v.expand_value(4, 100).unwrap();
        for (limit, ok) in [(1usize, false), (2, false), (3, true), (4, true)] {
            let b = Budget { max_expr_depth: Some(limit), ..Budget::unbounded() };
            let shared = v.intern_into(&mut ExprInterner::new(), &b);
            let treed = ExprInterner::new().intern_with_budget::<std::time::Instant>(&tree, &b, None, 0);
            assert_eq!(shared.is_ok(), ok, "shared at limit {limit}");
            assert_eq!(treed.is_ok(), ok, "tree at limit {limit}");
            if !ok {
                assert!(matches!(shared, Err(InternStop::BudgetHit("max_expr_depth", _))));
            }
        }
    }

    /// Review of #1901 (P2): the streamed exact key stops at the caller's
    /// deadline. 20 nested self-applications are 21 table nodes and over two
    /// million tree nodes; an expired clock stops after at most 4,096.
    #[test]
    fn exact_key_stops_at_the_deadline() {
        let mut nodes = vec![json!(["c", [null, "f"], []])];
        for i in 0..20 {
            nodes.push(json!(["@", i, i]));
        }
        let r = rec(Value::Array(nodes), 20, None);
        let v = SharedView::of(&r).unwrap();
        let calls = std::cell::Cell::new(0u32);
        let expired = || {
            calls.set(calls.get() + 1);
            true
        };
        assert!(matches!(v.exact_key_until(0, &expired), Err(SharedError::Deadline)));
        assert_eq!(calls.get(), 1, "stopped at the first check");
        assert_eq!(v.exact_key_until(0, &|| false).unwrap(), v.exact_key(0).unwrap());
    }

    #[test]
    fn expansion_equals_the_tree() {
        let r = sample();
        let v = SharedView::of(&r).unwrap();
        let ty = v.expand_value(5, 100).unwrap();
        assert_eq!(ty, json!(["pi", 0, ["c", [null, "Nat"], []], ["c", [null, "Nat"], []]]));
        let body = v.expand_value(6, 100).unwrap();
        let want = json!(["lam", 0, ["c", [null, "Nat"], []], ["@", ["@", ["c", [null, "f"], []], ["v", 0]], ["v", 0]]]);
        assert_eq!(body, want);
        let (sha, n) = v.tree_sha256(6).unwrap();
        let text = serde_json::to_string(&want).unwrap();
        assert_eq!(n as usize, text.len());
        assert_eq!(sha, crate::domain::accounting::sha256_hex(text.as_bytes()));
        assert_eq!(v.tree_size(6), 7);
        assert_eq!(v.binders_preorder(6, 10).unwrap(), vec![json!(["x", 0])]);
    }

    /// The streamed exact key equals `ir_keys::exact_key` of the expanded
    /// trees, with and without a body.
    #[test]
    fn streamed_exact_key_equals_tree_key() {
        let r = sample();
        let v = SharedView::of(&r).unwrap();
        let (t, b) = (v.expand_value(5, 100).unwrap(), v.expand_value(6, 100).unwrap());
        assert_eq!(v.exact_key(3).unwrap(), crate::domain::ir_keys::exact_key(3, &t, Some(&b)).unwrap());
        let r2 = rec(r["expr_nodes"].clone(), 5, None);
        let v2 = SharedView::of(&r2).unwrap();
        assert_eq!(v2.exact_key(0).unwrap(), crate::domain::ir_keys::exact_key(0, &t, None).unwrap());
    }

    #[test]
    fn interning_shared_equals_interning_the_tree() {
        let r = sample();
        let v = SharedView::of(&r).unwrap();
        let mut a = ExprInterner::new();
        let (t, b) = v.intern_into(&mut a, &Budget::unbounded()).unwrap();
        let mut c = ExprInterner::new();
        let t2 = c.intern(&v.expand_value(5, 100).unwrap(), None).unwrap();
        let b2 = c.intern(&v.expand_value(6, 100).unwrap(), None).unwrap();
        assert_eq!(a.node_key(t), c.node_key(t2));
        assert_eq!(a.node_key(b.unwrap()), c.node_key(b2));
        assert_eq!(a.reconstruct(b.unwrap()).unwrap(), c.reconstruct(b2).unwrap());
    }

    #[test]
    fn forward_and_self_references_are_refused() {
        for bad_nodes in [json!([["@", 0, 0]]), json!([["c", [null, "a"], []], ["@", 0, 2], ["v", 0]])] {
            let r = rec(bad_nodes, 0, None);
            assert!(matches!(SharedView::of(&r), Err(SharedError::Malformed(_))));
        }
    }

    #[test]
    fn malformed_tables_are_refused() {
        let cases = [
            rec(json!([["lam", 0, 0, 0]]), 0, None),            // binder without name
            rec(json!([["v", 0], ["lam", 0, 0, 0]]), 1, None),  // binder without name
            rec(json!([["zz"]]), 0, None),                      // unknown tag
            rec(json!([["v", 0]]), 3, None),                    // root outside
            rec(json!([["v", 0], ["@", 0, -1]]), 1, None),      // negative child
            rec(json!([["v", 0], ["@", 0, 0.0]]), 1, None),     // float child
        ];
        for r in cases {
            assert!(SharedView::of(&r).is_err(), "{r:?}");
        }
        let mut r = sample();
        r.insert("type_tree".into(), json!(["v", 0]));
        assert!(SharedView::of(&r).is_err(), "tree field set beside a table");
        let mut r = sample();
        r.insert("expr_encoding".into(), json!("shared-dag/v9"));
        assert!(SharedView::of(&r).is_err());
    }

    #[test]
    fn tree_view_keeps_statement_and_refuses_over_budget() {
        let mut r = sample();
        r.insert("kind".into(), json!("theorem"));
        let t = tree_view(&r, 100).unwrap();
        assert_eq!(t["type_tree"], json!(["pi", 0, ["c", [null, "Nat"], []], ["c", [null, "Nat"], []]]));
        assert_eq!(t["body_tree"], Value::Null);
        assert_eq!(t["body_tree_nodes"], json!(7));
        assert_eq!(t["body_tree_view"], json!("in-table"));
        r.insert("kind".into(), json!("def"));
        let d = tree_view(&r, 100).unwrap();
        assert_eq!(d["body_binders"], json!([["x", 0]]));
        let small = tree_view(&r, 3).unwrap();
        assert_eq!(small["body_tree"], Value::Null, "an oversized def body stays in the table");
        assert!(matches!(tree_view(&r, 2), Err(SharedError::Budget { .. })));
    }

    #[test]
    fn decl_identity_is_the_same_from_table_and_tree() {
        for kind in ["theorem", "def"] {
            let mut r = sample();
            for (k, v) in [("kind", json!(kind)), ("level_params", json!(["u"])), ("safety", json!("safe")),
                           ("body_status", json!("extracted")), ("extra", json!({"all": ["x"]}))] {
                r.insert(k.into(), v);
            }
            let tv = tree_view(&r, 100).unwrap();
            let mut tree_rec = tv.clone();
            for k in ["expr_encoding", "expr_nodes", "type_root", "body_root"] {
                tree_rec.remove(k);
            }
            let v = SharedView::of(&r).unwrap();
            tree_rec.insert("body_tree".into(), v.expand_value(6, 100).unwrap());
            let from_tree = crate::domain::audit::decl_identity(&Value::Object(tree_rec));
            let from_table = crate::domain::audit::decl_identity(&Value::Object(r.clone()));
            let from_view = crate::domain::audit::decl_identity(&Value::Object(tv));
            assert!(from_tree.is_some());
            assert_eq!(from_tree, from_table, "{kind}");
            assert_eq!(from_tree, from_view, "{kind}");
        }
    }

    #[test]
    fn merkle_hash_ignores_layout_and_sees_names() {
        let a = rec(json!([["c", [null, "Nat"], []], ["c", [null, "Bool"], []], ["@", 0, 1]]), 2, None);
        let b = rec(json!([["c", [null, "Bool"], []], ["c", [null, "Nat"], []], ["@", 1, 0]]), 2, None);
        let c = rec(json!([["c", [null, "Nat"], []], ["c", [null, "Int"], []], ["@", 0, 1]]), 2, None);
        let m = |r: &Map<String, Value>| SharedView::of(r).unwrap().merkle_sha256(2);
        assert_eq!(m(&a), m(&b), "same expression, different table order");
        assert_ne!(m(&a), m(&c));
    }

    #[test]
    fn exponential_tree_is_refused_not_materialized() {
        // node k = @ (k-1) (k-1): the tree has 2^61 - 1 nodes.
        let mut nodes = vec![json!(["v", 0])];
        for k in 1..61 {
            nodes.push(json!(["@", k - 1, k - 1]));
        }
        let r = rec(Value::Array(nodes), 60, None);
        let v = SharedView::of(&r).unwrap();
        assert_eq!(v.tree_size(60), (1u64 << 61) - 1);
        assert!(matches!(v.expand_value(60, 1 << 20), Err(SharedError::Budget { .. })));
        let mut i = ExprInterner::new();
        let (t, _) = v.intern_into(&mut i, &Budget::unbounded()).unwrap();
        assert_eq!(i.unique_nodes(), 61);
        assert!(i.node_key(t).is_some());
    }

    #[test]
    fn distinct_binder_info_is_not_shared() {
        // two lambdas differing only in binder info stay two nodes after interning
        let r = rec(json!([["v", 0], ["lam", 0, 0, 0, "x"], ["lam", 1, 0, 0, "x"], ["@", 1, 2]]), 3, None);
        let v = SharedView::of(&r).unwrap();
        let mut i = ExprInterner::new();
        let (t, _) = v.intern_into(&mut i, &Budget::unbounded()).unwrap();
        let tree = i.reconstruct(t).unwrap();
        assert_eq!(tree, json!(["@", ["lam", 0, ["v", 0], ["v", 0]], ["lam", 1, ["v", 0], ["v", 0]]]));
    }
}

/// Byte spans of the top-level members of one JSON object line, without
/// building any value: `(key, start, end)` with `line[start..end]` the raw
/// member value. Lets a consumer hash or skip a 245 MB tree member while
/// parsing only the small ones. Keys with escapes are returned unescaped only
/// for the simple escapes `\"` and `\\` (export keys are plain ASCII).
pub fn top_level_spans(line: &[u8]) -> Result<Vec<(String, usize, usize)>, String> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let n = line.len();
    let skip_ws = |i: &mut usize| {
        while *i < n && line[*i].is_ascii_whitespace() {
            *i += 1;
        }
    };
    // end of a string starting at the opening quote `s`
    let str_end = |s: usize| -> Result<usize, String> {
        let mut j = s + 1;
        while j < n {
            match line[j] {
                b'\\' => j += 2,
                b'"' => return Ok(j + 1),
                _ => j += 1,
            }
        }
        Err("unterminated string".into())
    };
    skip_ws(&mut i);
    if i >= n || line[i] != b'{' {
        return Err("not a JSON object".into());
    }
    i += 1;
    loop {
        skip_ws(&mut i);
        if i < n && line[i] == b'}' {
            return Ok(out);
        }
        if i >= n || line[i] != b'"' {
            return Err(format!("expected a key at byte {i}"));
        }
        let ke = str_end(i)?;
        let key = String::from_utf8_lossy(&line[i + 1..ke - 1]).replace("\\\"", "\"").replace("\\\\", "\\");
        i = ke;
        skip_ws(&mut i);
        if i >= n || line[i] != b':' {
            return Err(format!("expected ':' at byte {i}"));
        }
        i += 1;
        skip_ws(&mut i);
        let start = i;
        let mut depth = 0i64;
        while i < n {
            match line[i] {
                b'"' => {
                    i = str_end(i)?;
                    if depth == 0 {
                        break;
                    }
                    continue;
                }
                b'[' | b'{' => depth += 1,
                b']' | b'}' => {
                    if depth == 0 {
                        break;
                    }
                    depth -= 1;
                    if depth == 0 {
                        i += 1;
                        break;
                    }
                }
                b',' if depth == 0 => break,
                _ => {}
            }
            i += 1;
        }
        let mut end = i;
        while end > start && line[end - 1].is_ascii_whitespace() {
            end -= 1;
        }
        out.push((key, start, end));
        skip_ws(&mut i);
        match line.get(i) {
            Some(b',') => i += 1,
            Some(b'}') => return Ok(out),
            _ => return Err(format!("expected ',' or '}}' at byte {i}")),
        }
    }
}

#[cfg(test)]
mod span_tests {
    use super::top_level_spans;

    #[test]
    fn spans_cover_every_member() {
        let line = br#"{"a":1,"b":[1,[2,"]"],{"x":"}"}],"c":"q\"z","d":null,"e":{"k":[]}}"#;
        let s = top_level_spans(line).unwrap();
        let got: Vec<(String, String)> =
            s.iter().map(|(k, a, b)| (k.clone(), String::from_utf8_lossy(&line[*a..*b]).into_owned())).collect();
        assert_eq!(
            got,
            vec![
                ("a".into(), "1".into()),
                ("b".into(), r#"[1,[2,"]"],{"x":"}"}]"#.into()),
                ("c".into(), r#""q\"z""#.into()),
                ("d".into(), "null".into()),
                ("e".into(), r#"{"k":[]}"#.into()),
            ]
        );
        assert!(top_level_spans(b"[1]").is_err());
        assert!(top_level_spans(br#"{"a":"x"#).is_err());
    }
}
