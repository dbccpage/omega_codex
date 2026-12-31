//! Expression DAG hash-consing (`expr-node-v2`), exact reconstruction, and
//! partial `AbsorbedExpr` observation.
//!
//! AuthorityEffect: None.
//!
//! Matches the canonical key formula in
//! `omega_engine/alephir/aleph_ir/ir.py` (`node_content_key`) and the
//! six-constructor partial projection in
//! `omega_engine/alephir/aleph_ir/expr_dag.py` (`observe`), specified by
//! `fm/lean/Aleph/Core/1.2.AlephIR.lean`.
//!
//! Hashes are indexes only; structural agreement is checked on the stored
//! node tuple before deduplicating. A key collision with differing structure
//! refuses rather than overwriting.

use crate::outcome::{EngineError, ObstructionWitness, RefusalReason};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Child positions matching `aleph_ir.ir.CHILD_POS`.
pub fn child_positions(tag: &str) -> &'static [usize] {
    match tag {
        "@" => &[1, 2],
        "lam" | "pi" => &[2, 3],
        "let" => &[2, 3, 4],
        "proj" => &[3],
        _ => &[],
    }
}

/// Expected total JSON array length (including tag) for known ExportIR tags.
pub fn expected_arity(tag: &str) -> Option<usize> {
    match tag {
        "v" | "sort" | "nat" | "str" => Some(2),
        "c" | "@" => Some(3),
        "lam" | "pi" | "proj" => Some(4),
        "let" => Some(5),
        "fvar" => Some(2),
        "mvar" | "invalid" => Some(1),
        _ => None,
    }
}

/// Exact canonical JSON serialization matching Python's
/// `json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)`.
///
/// `serde_json::Map` uses `BTreeMap` by default (keys sorted lexicographically),
/// and `arbitrary_precision` keeps big Lean `nat` literals verbatim.
pub fn canonical_json(value: &Value) -> Result<String, EngineError> {
    serde_json::to_string(value).map_err(|e| EngineError::new("serialization-error", e.to_string()))
}

pub(crate) fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

/// Decode an ExportIR nested name array `[parent, leaf]` into a dot-separated string.
pub fn ir_name_str(comps: &Value) -> String {
    match comps {
        Value::Null => String::new(),
        Value::Array(arr) if arr.len() == 2 => {
            let p = ir_name_str(&arr[0]);
            let leaf = match &arr[1] {
                Value::String(s) => s.clone(),
                other => other.to_string(),
            };
            if p.is_empty() {
                leaf
            } else {
                format!("{p}.{leaf}")
            }
        }
        Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// Structural signature derived from a declaration's type tree (Vertical B -> Vertical A feedback).
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct StructuralSig {
    pub conclusion_head: Option<String>,
    pub pi_depth: usize,
    pub coercion_depth: usize,
    pub stripped_type_key: String,
    pub coercion_stripped_key: String,
    pub basis_hint: String,
}

/// Peel leading `pi` binders from an ExportIR type tree, returning `(conclusion_body, pi_depth)`.
pub fn peel_pi(mut tree: &Value) -> (&Value, usize) {
    let mut depth: usize = 0;
    while let Some(arr) = tree.as_array() {
        if arr.first().and_then(Value::as_str) == Some("pi") && arr.len() >= 4 {
            tree = &arr[3];
            depth += 1;
        } else {
            break;
        }
    }
    (tree, depth)
}

/// Conclusion head constant after peeling leading `pi` binders and unwrapping `@` spines.
pub fn conclusion_head(tree: &Value) -> Option<String> {
    let (mut body, _) = peel_pi(tree);
    loop {
        let arr = body.as_array()?;
        match arr.first().and_then(Value::as_str)? {
            "@" if arr.len() >= 2 => body = &arr[1],
            "c" if arr.len() >= 2 => return Some(ir_name_str(&arr[1])),
            _ => return None,
        }
    }
}

/// True when a constant leaf looks like a Lean typeclass instance or projection coercion (`inst*` or `to[A-Z]*`).
fn is_coercion_leaf(name: &str) -> bool {
    let leaf = name.rsplit('.').next().unwrap_or(name);
    leaf.starts_with("inst")
        || (leaf.starts_with("to") && leaf.len() > 2 && leaf.as_bytes()[2].is_ascii_uppercase())
}

/// Measure Lean typeclass projection / coercion chain depth (`proj` nesting and `inst*`/`to[A-Z]*` apps).
pub fn coercion_depth(tree: &Value) -> usize {
    let Some(arr) = tree.as_array() else {
        return 0;
    };
    match arr.first().and_then(Value::as_str) {
        Some("proj") if arr.len() >= 4 => 1 + coercion_depth(&arr[3]),
        Some("@") if arr.len() >= 3 => {
            let (head, args) = collect_app_spine(tree);
            let bonus = match head.as_array() {
                Some(ha) if ha.first().and_then(Value::as_str) == Some("c") && ha.len() >= 2 => {
                    let n = ir_name_str(&ha[1]);
                    if is_coercion_leaf(&n) {
                        1
                    } else {
                        0
                    }
                }
                _ => 0,
            };
            let max_child = args
                .into_iter()
                .map(coercion_depth)
                .fold(coercion_depth(head), usize::max);
            bonus + max_child
        }
        Some("lam" | "pi") if arr.len() >= 4 => {
            coercion_depth(&arr[2]).max(coercion_depth(&arr[3]))
        }
        Some("let") if arr.len() >= 5 => coercion_depth(&arr[2])
            .max(coercion_depth(&arr[3]))
            .max(coercion_depth(&arr[4])),
        Some("mdata") if arr.len() >= 2 => coercion_depth(&arr[1]),
        _ => 0,
    }
}

/// Universe-level and binder-info normalized type tree.
pub fn stripped_type(tree: &Value) -> Value {
    let Some(arr) = tree.as_array() else {
        return json!(["invalid"]);
    };
    match arr.first().and_then(Value::as_str) {
        Some("c") if arr.len() >= 2 => json!(["c", ir_name_str(&arr[1])]),
        Some("@") if arr.len() >= 3 => json!(["@", stripped_type(&arr[1]), stripped_type(&arr[2])]),
        Some("lam" | "pi") if arr.len() >= 4 => {
            json!([arr[0], stripped_type(&arr[2]), stripped_type(&arr[3])])
        }
        Some("let") if arr.len() >= 5 => json!([
            "let",
            stripped_type(&arr[2]),
            stripped_type(&arr[3]),
            stripped_type(&arr[4])
        ]),
        Some("proj") if arr.len() >= 4 => {
            json!(["proj", ir_name_str(&arr[1]), arr[2], stripped_type(&arr[3])])
        }
        Some("v") if arr.len() >= 2 => json!(["v", arr[1]]),
        Some("sort") => json!(["sort"]),
        Some("nat" | "str") => json!([arr[0]]),
        Some(other) => json!([other]),
        None => json!(["invalid"]),
    }
}

/// Map heterogeneous/arithmetic wrapper head names to shared `(abstract_slot, operand_arity)`
/// so multiplicative/additive dual operators (e.g. `HMul`/`HAdd`, `Inv`/`Neg`) cluster as structural leads.
fn abstract_op_slot(name: &str) -> Option<(&'static str, usize)> {
    let leaf = name.rsplit('.').next().unwrap_or(name);
    match leaf {
        "hMul" | "mul" | "HMul" | "Mul" | "hAdd" | "add" | "HAdd" | "Add" => Some(("op_bin", 2)),
        "hSub" | "sub" | "HSub" | "Sub" | "hDiv" | "div" | "HDiv" | "Div" => {
            Some(("op_bin_inv", 2))
        }
        "inv" | "Inv" | "hNeg" | "neg" | "Neg" => Some(("op_unary_inv", 1)),
        "hPow" | "pow" | "HPow" | "Pow" | "hSMul" | "smul" | "HSMul" | "SMul" => {
            Some(("op_act", 2))
        }
        "one" | "One" | "zero" | "Zero" => Some(("op_id", 0)),
        _ => None,
    }
}

/// Unwrap a curried `@` application spine into `(head, left_to_right_args)`.
fn collect_app_spine(mut tree: &Value) -> (&Value, Vec<&Value>) {
    let mut args = Vec::new();
    while let Some(arr) = tree.as_array() {
        if arr.first().and_then(Value::as_str) == Some("@") && arr.len() >= 3 {
            args.push(&arr[2]);
            tree = &arr[1];
        } else {
            break;
        }
    }
    args.reverse();
    (tree, args)
}

fn remap_bvar(idx: usize, kept_flags: &[bool]) -> Value {
    let len = kept_flags.len();
    if idx < len {
        let pos = len - 1 - idx;
        if !kept_flags[pos] {
            return json!(["tc_slot"]);
        }
        let new_idx = kept_flags[(pos + 1)..len].iter().filter(|&&k| k).count();
        json!(["v", new_idx])
    } else {
        let kept_total = kept_flags.iter().filter(|&&k| k).count();
        let new_idx = idx.saturating_sub(len - kept_total);
        json!(["v", new_idx])
    }
}

fn coercion_stripped_inner(tree: &Value, kept_flags: &mut Vec<bool>) -> Value {
    let Some(arr) = tree.as_array() else {
        return json!(["invalid"]);
    };
    match arr.first().and_then(Value::as_str) {
        Some("pi") if arr.len() >= 4 => {
            if arr[1].as_i64() == Some(3) {
                kept_flags.push(false);
                let out = coercion_stripped_inner(&arr[3], kept_flags);
                kept_flags.pop();
                out
            } else {
                let dom = coercion_stripped_inner(&arr[2], kept_flags);
                kept_flags.push(true);
                let body = coercion_stripped_inner(&arr[3], kept_flags);
                kept_flags.pop();
                json!(["pi", dom, body])
            }
        }
        Some("lam") if arr.len() >= 4 => {
            let dom = coercion_stripped_inner(&arr[2], kept_flags);
            kept_flags.push(true);
            let body = coercion_stripped_inner(&arr[3], kept_flags);
            kept_flags.pop();
            json!(["lam", dom, body])
        }
        Some("let") if arr.len() >= 5 => {
            let dom = coercion_stripped_inner(&arr[2], kept_flags);
            let val = coercion_stripped_inner(&arr[3], kept_flags);
            kept_flags.push(true);
            let body = coercion_stripped_inner(&arr[4], kept_flags);
            kept_flags.pop();
            json!(["let", dom, val, body])
        }
        // Value projections keep structure name and field index (TARGET 007):
        // `Prod.fst` / `Prod.snd` / `And.left` / `Subtype.val` never collapse.
        Some("proj") if arr.len() >= 4 => json!([
            "proj",
            ir_name_str(&arr[1]),
            arr[2],
            coercion_stripped_inner(&arr[3], kept_flags)
        ]),
        Some("@") if arr.len() >= 3 => {
            let (head, args) = collect_app_spine(tree);
            if let Some(ha) = head.as_array() {
                if ha.first().and_then(Value::as_str) == Some("c") && ha.len() >= 2 {
                    let hname = ir_name_str(&ha[1]);
                    if let Some((slot, arity)) = abstract_op_slot(&hname) {
                        if args.len() >= arity {
                            let tail = &args[args.len() - arity..];
                            let mut out = Vec::with_capacity(1 + arity);
                            out.push(Value::String(slot.to_owned()));
                            for a in tail {
                                out.push(coercion_stripped_inner(a, kept_flags));
                            }
                            return Value::Array(out);
                        }
                    }
                }
            }
            let mut acc = coercion_stripped_inner(head, kept_flags);
            for a in args {
                let sa = coercion_stripped_inner(a, kept_flags);
                acc = json!(["@", acc, sa]);
            }
            acc
        }
        Some("c") if arr.len() >= 2 => {
            let n = ir_name_str(&arr[1]);
            if let Some((slot, _)) = abstract_op_slot(&n) {
                json!([slot])
            } else {
                json!(["c", n])
            }
        }
        Some("v") if arr.len() >= 2 => match arr[1].as_u64() {
            Some(i) => remap_bvar(i as usize, kept_flags),
            None => json!(["v", arr[1]]),
        },
        Some("sort") => json!(["sort"]),
        Some("nat" | "str") => json!([arr[0]]),
        Some(other) => json!([other]),
        None => json!(["invalid"]),
    }
}

/// Vertical B -> Vertical A feedback view: strips `BinderInfo = 3` typeclass binders
/// with de Bruijn remapping (references become `["tc_slot"]`), and normalizes curried
/// `HMul`/`HAdd`/`Inv`/`Neg` spines to shared abstract op slots keeping only their
/// operands. Since TARGET 007 (`coercion-stripped-v2`) no constant is collapsed by its
/// name and `proj` keeps structure and index: `Int.toNat`, `List.toArray`, `Prod.fst`
/// stay distinct. Structural lead only; never mathematical equivalence.
pub fn coercion_stripped_type(tree: &Value) -> Value {
    let mut kept_flags = Vec::new();
    coercion_stripped_inner(tree, &mut kept_flags)
}

/// Version tag hashed into `coercion_stripped_key` so v1 keys (name-collapsing) and
/// v2 keys never coincide in one database.
pub const COERCION_STRIPPED_VERSION: &str = "coercion-stripped-v2";

/// Compute the full `StructuralSig` for a declaration's `type_tree`.
pub fn compute_structural_sig(type_tree: &Value) -> Result<StructuralSig, EngineError> {
    let ch = conclusion_head(type_tree);
    let (_, pi_d) = peel_pi(type_tree);
    let c_d = coercion_depth(type_tree);
    let st = stripped_type(type_tree);
    let stripped_type_key = sha256_hex(canonical_json(&st)?.as_bytes());
    let cst = json!([COERCION_STRIPPED_VERSION, coercion_stripped_type(type_tree)]);
    let coercion_stripped_key = sha256_hex(canonical_json(&cst)?.as_bytes());
    let hint = crate::domain::normalize::structural_bucket(type_tree);
    Ok(StructuralSig {
        conclusion_head: ch,
        pi_depth: pi_d,
        coercion_depth: c_d,
        stripped_type_key,
        coercion_stripped_key,
        basis_hint: hint,
    })
}

/// Extract sorted unique constant dependency names from a `deps_type` or `deps_body` JSON array.
pub fn extract_dep_names(val: Option<&Value>) -> Vec<String> {
    let Some(Value::Array(arr)) = val else {
        return Vec::new();
    };
    let mut set = BTreeSet::new();
    for item in arr {
        if let Some(s) = item.as_str() {
            if !s.is_empty() {
                set.insert(s.to_owned());
            }
        }
    }
    set.into_iter().collect()
}

/// Recursive `expr-node-v2` content key matching `aleph_ir.ir.node_content_key`.
pub fn node_content_key(
    tag: &str,
    scalars: &[String],
    child_pos: &[usize],
    child_keys: &[String],
) -> Result<String, EngineError> {
    let payload = json!(["expr-node-v2", tag, scalars, child_pos, child_keys]);
    Ok(sha256_hex(canonical_json(&payload)?.as_bytes()))
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct NodeShape {
    tag: String,
    scalars: Vec<String>,
    children: Vec<usize>,
    child_pos: Vec<usize>,
}

#[derive(Clone, Debug)]
struct StoredNode {
    shape: NodeShape,
    key: String,
    /// 1-based `AbsorbedExpr` view report ID, or `None` if residual-only.
    report_id: Option<usize>,
}

pub type NodeWireParts<'a> = (&'a str, &'a [String], &'a [usize], Vec<String>);

pub const REPRESENTATION_VERSION: &str = "expr-node-v2";
pub const OBSERVATION_CONTRACT: &str = "AbsorbedExpr/6-ctor";
pub const DEFAULT_DEMAND: &str = "absorbed-expr-injectivity";

/// Elapsed wall time as seen by the caller that owns a clock. The domain
/// never reads a clock itself; `std::time::Instant` implements this in
/// `infrastructure::clock`.
pub trait ElapsedClock {
    fn elapsed_ms(&self) -> u64;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Budget {
    pub max_nodes: Option<usize>,
    pub max_decls: Option<usize>,
    pub max_input_bytes: Option<usize>,
    pub max_record_bytes: Option<usize>,
    pub max_expr_visits: Option<usize>,
    pub max_expr_depth: Option<usize>,
    pub max_scalar_bytes: Option<usize>,
    pub max_output_bytes: Option<usize>,
    pub max_time_ms: Option<u64>,
}

impl Budget {
    pub const fn unbounded() -> Self {
        Self {
            max_nodes: None,
            max_decls: None,
            max_input_bytes: None,
            max_record_bytes: None,
            max_expr_visits: None,
            max_expr_depth: None,
            max_scalar_bytes: None,
            max_output_bytes: None,
            max_time_ms: None,
        }
    }
}

/// Partial `AbsorbedExpr` closed numeric level check matching `expr_dag.py:observe`.
fn numeric_sort_level(level: &Value) -> Option<String> {
    let mut cur = level;
    let mut n: u64 = 0;
    loop {
        let arr = cur.as_array()?;
        if arr.len() == 1 && arr[0].as_str() == Some("0") {
            return Some(n.to_string());
        }
        if arr.len() == 2 && arr[0].as_str() == Some("s") {
            n = n.checked_add(1)?;
            cur = &arr[1];
        } else {
            return None;
        }
    }
}

fn is_nonneg_int_token(v: &Value) -> bool {
    match v {
        Value::Number(num) => {
            let s = num.to_string();
            !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
        }
        _ => false,
    }
}

/// Six-constructor partial view (`AbsorbedExpr`) matching `expr_dag.py:observe`.
fn observe_view(
    shape: &NodeShape,
    child_reports: &[Option<usize>],
) -> Result<Option<String>, EngineError> {
    if child_reports.iter().any(Option::is_none) {
        return Ok(None);
    }
    let reports: Vec<usize> = child_reports.iter().copied().flatten().collect();
    match shape.tag.as_str() {
        "sort" => {
            let Some(raw) = shape.scalars.first() else {
                return Ok(None);
            };
            let Ok(level) = serde_json::from_str::<Value>(raw) else {
                return Ok(None);
            };
            let Some(n) = numeric_sort_level(&level) else {
                return Ok(None);
            };
            let Ok(n_val) = n.parse::<serde_json::Number>() else {
                return Ok(None);
            };
            canonical_json(&Value::Array(vec![
                Value::String("sort".to_owned()),
                Value::Number(n_val),
            ]))
            .map(Some)
        }
        "v" => {
            let Some(idx_raw) = shape.scalars.first() else {
                return Ok(None);
            };
            let Ok(idx) = serde_json::from_str::<Value>(idx_raw) else {
                return Ok(None);
            };
            if !is_nonneg_int_token(&idx) {
                return Ok(None);
            }
            canonical_json(&Value::Array(vec![Value::String("bvar".to_owned()), idx])).map(Some)
        }
        "c" => {
            let Some(name_raw) = shape.scalars.first() else {
                return Ok(None);
            };
            // Verify it parses as valid JSON; preserve exact canonical wire string.
            let Ok(name_val) = serde_json::from_str::<Value>(name_raw) else {
                return Ok(None);
            };
            let name_wire = canonical_json(&name_val)?;
            canonical_json(&Value::Array(vec![
                Value::String("const".to_owned()),
                Value::String(name_wire),
            ]))
            .map(Some)
        }
        "@" if reports.len() >= 2 => {
            canonical_json(&json!(["app", reports[0], reports[1]])).map(Some)
        }
        "lam" if reports.len() >= 2 => {
            canonical_json(&json!(["lam", reports[0], reports[1]])).map(Some)
        }
        "pi" if reports.len() >= 2 => {
            canonical_json(&json!(["pi", reports[0], reports[1]])).map(Some)
        }
        _ => Ok(None),
    }
}

/// Hash-consed expression DAG with `expr-node-v2` content keys and exact round-trip check.
#[derive(Default, Debug)]
pub struct ExprInterner {
    nodes: Vec<StoredNode>,
    by_shape: HashMap<NodeShape, usize>,
    by_key: HashMap<String, usize>,
    reports: HashMap<String, usize>,
    fibers: BTreeMap<usize, Vec<usize>>,
    total_visits: usize,
    residual_only_nodes: usize,
}

impl ExprInterner {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn unique_nodes(&self) -> usize {
        self.nodes.len()
    }

    pub fn total_visits(&self) -> usize {
        self.total_visits
    }

    pub fn residual_only_nodes(&self) -> usize {
        self.residual_only_nodes
    }

    pub fn report_count(&self) -> usize {
        self.reports.len()
    }

    pub fn node_key(&self, nid: usize) -> Option<&str> {
        self.nodes.get(nid).map(|n| n.key.as_str())
    }

    pub fn all_node_keys(&self) -> Vec<String> {
        self.nodes.iter().map(|n| n.key.clone()).collect()
    }

    pub fn report_id(&self, nid: usize) -> Option<usize> {
        self.nodes.get(nid).and_then(|n| n.report_id)
    }

    pub fn node_id_by_key(&self, key: &str) -> Option<usize> {
        self.by_key.get(key).copied()
    }

    pub fn node_children(&self, nid: usize) -> Option<&[usize]> {
        self.nodes.get(nid).map(|n| n.shape.children.as_slice())
    }

    pub fn node_wire_parts(&self, nid: usize) -> Option<NodeWireParts<'_>> {
        let node = self.nodes.get(nid)?;
        let child_keys = node
            .shape
            .children
            .iter()
            .map(|&cid| self.nodes[cid].key.clone())
            .collect();
        Some((
            node.shape.tag.as_str(),
            node.shape.scalars.as_slice(),
            node.shape.child_pos.as_slice(),
            child_keys,
        ))
    }

    pub fn node_shapes_equal(&self, left: usize, right: usize) -> bool {
        match (self.nodes.get(left), self.nodes.get(right)) {
            (Some(l), Some(r)) => l.shape == r.shape,
            _ => false,
        }
    }

    pub fn node_view_wire(&self, nid: usize) -> Result<Option<String>, EngineError> {
        let Some(node) = self.nodes.get(nid) else {
            return Ok(None);
        };
        let child_reports: Vec<Option<usize>> = node
            .shape
            .children
            .iter()
            .map(|&cid| self.nodes[cid].report_id)
            .collect();
        observe_view(&node.shape, &child_reports)
    }

    pub fn obstructed_report_count(&self) -> usize {
        self.fibers.values().filter(|ids| ids.len() > 1).count()
    }

    /// Deterministic first `AbsorbedExpr` fiber collision witness, bound
    /// to stable content keys and the supplied corpus digest.
    pub fn first_obstruction(&self, input_digest: &str) -> Option<ObstructionWitness> {
        for (&report_id, ids) in &self.fibers {
            if ids.len() > 1 {
                let left = ids[0];
                let right = ids[ids.len() - 1];
                return Some(ObstructionWitness {
                    kind: "absorbed-expr-fiber-collision".to_owned(),
                    obstruction_class: "structural-fiber-collision".to_owned(),
                    input_digest: input_digest.to_owned(),
                    representation_version: REPRESENTATION_VERSION.to_owned(),
                    observation_contract: OBSERVATION_CONTRACT.to_owned(),
                    demand: DEFAULT_DEMAND.to_owned(),
                    report_id,
                    left_node_id: left,
                    right_node_id: right,
                    left_node_key: self.nodes[left].key.clone(),
                    right_node_key: self.nodes[right].key.clone(),
                    fiber_size: ids.len(),
                    detail: format!(
                        "AbsorbedExpr report {report_id} collides across {} exact expression nodes",
                        ids.len()
                    ),
                });
            }
        }
        None
    }

    /// Intern one exported expression tree with explicit node, visit, and depth bounds.
    pub fn intern(&mut self, tree: &Value, max_nodes: Option<usize>) -> Result<usize, InternStop> {
        self.intern_bounded(tree, max_nodes, None, None, 0)
    }

    /// Intern one exported expression tree with full traversal and depth bounds.
    pub fn intern_bounded(
        &mut self,
        tree: &Value,
        max_nodes: Option<usize>,
        max_expr_visits: Option<usize>,
        max_expr_depth: Option<usize>,
        depth: usize,
    ) -> Result<usize, InternStop> {
        self.intern_with_budget(
            tree,
            &Budget {
                max_nodes,
                max_expr_visits,
                max_expr_depth,
                ..Budget::unbounded()
            },
            None::<&dyn ElapsedClock>,
            depth,
        )
    }

    /// Intern one exported expression tree enforcing cooperative node, visit,
    /// depth, scalar-byte, and elapsed-time bounds.
    ///
    /// Iterative (explicit frame stack, ALEPHIR_REFACTOR_003): native stack use
    /// is constant in the expression depth. Check order per node is the same
    /// as the former recursive version: entry checks in pre-order, children
    /// left to right, then hash-consing in post-order.
    ///
    /// The domain reads no clock (ALEPHIR_REFACTOR_006): the caller passes an
    /// `ElapsedClock` (the application's `Instant`) when `max_time_ms` is set.
    pub fn intern_with_budget<C: ElapsedClock + ?Sized>(
        &mut self,
        tree: &Value,
        budget: &Budget,
        started: Option<&C>,
        depth: usize,
    ) -> Result<usize, InternStop> {
        let mut stack: Vec<InternFrame<'_>> =
            vec![self.intern_enter(tree, budget, started, depth)?];
        loop {
            let top = stack.last_mut().ok_or_else(|| {
                InternStop::Error(EngineError::new("corrupt-dag", "empty intern stack"))
            })?;
            if top.next < top.child_pos.len() {
                let pos = top.child_pos[top.next];
                if pos >= top.arr.len() {
                    return Err(InternStop::Refused(RefusalReason {
                        code: "malformed-arity".to_owned(),
                        detail: format!("tag {:?} missing child at position {pos}", top.tag),
                    }));
                }
                top.next += 1;
                let child = &top.arr[pos];
                let child_depth = top.depth + 1;
                let frame = self.intern_enter(child, budget, started, child_depth)?;
                stack.push(frame);
                continue;
            }
            let frame = stack.pop().ok_or_else(|| {
                InternStop::Error(EngineError::new("corrupt-dag", "empty intern stack"))
            })?;
            let nid = self.intern_finish(frame, budget)?;
            match stack.last_mut() {
                Some(parent) => parent.children.push(nid),
                None => return Ok(nid),
            }
        }
    }

    fn intern_enter<'t, C: ElapsedClock + ?Sized>(
        &mut self,
        tree: &'t Value,
        budget: &Budget,
        started: Option<&C>,
        depth: usize,
    ) -> Result<InternFrame<'t>, InternStop> {
        if let (Some(limit_ms), Some(t0)) = (budget.max_time_ms, started) {
            if t0.elapsed_ms() >= limit_ms {
                return Err(InternStop::BudgetHit("max_time_ms", limit_ms));
            }
        }
        if let Some(limit) = budget.max_expr_depth {
            if depth > limit {
                return Err(InternStop::BudgetHit("max_expr_depth", limit as u64));
            }
        }
        if let Some(limit) = budget.max_expr_visits {
            if self.total_visits >= limit {
                return Err(InternStop::BudgetHit("max_expr_visits", limit as u64));
            }
        }
        self.total_visits += 1;
        let arr = match tree.as_array() {
            Some(a) if !a.is_empty() => a,
            _ => {
                return Err(InternStop::Refused(RefusalReason {
                    code: "malformed-expr".to_owned(),
                    detail: "expression node must be a non-empty JSON array".to_owned(),
                }));
            }
        };
        let tag = match arr[0].as_str() {
            Some(t) => t,
            None => {
                return Err(InternStop::Refused(RefusalReason {
                    code: "malformed-expr".to_owned(),
                    detail: "expression tag must be a string".to_owned(),
                }));
            }
        };
        if let Some(arity) = expected_arity(tag) {
            if arr.len() != arity {
                return Err(InternStop::Refused(RefusalReason {
                    code: "malformed-arity".to_owned(),
                    detail: format!("tag {tag:?} expected arity {arity}, got {}", arr.len()),
                }));
            }
        }
        if (tag == "v" || tag == "nat") && !is_nonneg_int_token(&arr[1]) {
            return Err(InternStop::Refused(RefusalReason {
                code: "malformed-expr".to_owned(),
                detail: format!("tag {tag:?} expects non-negative integer payload"),
            }));
        }
        let child_pos = child_positions(tag);
        let mut scalars = Vec::with_capacity(arr.len().saturating_sub(1 + child_pos.len()));
        for (i, part) in arr.iter().enumerate().skip(1) {
            if !child_pos.contains(&i) {
                let s = canonical_json(part)?;
                if let Some(limit) = budget.max_scalar_bytes {
                    if s.len() > limit {
                        return Err(InternStop::BudgetHit("max_scalar_bytes", limit as u64));
                    }
                }
                scalars.push(s);
            }
        }
        Ok(InternFrame {
            arr,
            tag,
            child_pos,
            depth,
            scalars,
            children: Vec::with_capacity(child_pos.len()),
            next: 0,
        })
    }

    /// Intern one node whose children are already interned (shared-dag/v1
    /// ingestion, phase 10.1B): same identity, keys, collision refusal and
    /// view as a node reached through `intern_with_budget`. Counts one visit.
    pub fn intern_node(
        &mut self,
        tag: &str,
        scalars: Vec<String>,
        children: Vec<usize>,
        budget: &Budget,
    ) -> Result<usize, InternStop> {
        if let Some(limit) = budget.max_expr_visits {
            if self.total_visits >= limit {
                return Err(InternStop::BudgetHit("max_expr_visits", limit as u64));
            }
        }
        if let Some(limit) = budget.max_scalar_bytes {
            if scalars.iter().any(|s| s.len() > limit) {
                return Err(InternStop::BudgetHit("max_scalar_bytes", limit as u64));
            }
        }
        let child_pos = child_positions(tag);
        if children.len() != child_pos.len() || children.iter().any(|&c| c >= self.nodes.len()) {
            return Err(InternStop::Refused(RefusalReason {
                code: "malformed-arity".to_owned(),
                detail: format!("tag {tag:?}: children do not match the interned table"),
            }));
        }
        self.total_visits += 1;
        self.finish_shape(NodeShape { tag: tag.to_owned(), scalars, children, child_pos: child_pos.to_vec() }, budget)
    }

    fn intern_finish(
        &mut self,
        frame: InternFrame<'_>,
        budget: &Budget,
    ) -> Result<usize, InternStop> {
        let shape = NodeShape {
            tag: frame.tag.to_owned(),
            scalars: frame.scalars,
            children: frame.children,
            child_pos: frame.child_pos.to_vec(),
        };
        self.finish_shape(shape, budget)
    }

    fn finish_shape(&mut self, shape: NodeShape, budget: &Budget) -> Result<usize, InternStop> {
        if let Some(&existing) = self.by_shape.get(&shape) {
            return Ok(existing);
        }
        if let Some(limit) = budget.max_nodes {
            if self.nodes.len() >= limit {
                return Err(InternStop::BudgetHit("max_nodes", limit as u64));
            }
        }

        let child_keys: Vec<String> = shape
            .children
            .iter()
            .map(|&cid| self.nodes[cid].key.clone())
            .collect();
        let key = node_content_key(&shape.tag, &shape.scalars, &shape.child_pos, &child_keys)?;

        if let Some(&existing_id) = self.by_key.get(&key) {
            if self.nodes[existing_id].shape != shape {
                return Err(InternStop::Refused(RefusalReason {
                    code: "node-key-collision".to_owned(),
                    detail: format!(
                        "content key {key} matched distinct structure at node {existing_id}"
                    ),
                }));
            }
            return Ok(existing_id);
        }

        let child_reports: Vec<Option<usize>> = shape
            .children
            .iter()
            .map(|&cid| self.nodes[cid].report_id)
            .collect();
        let report_id = match observe_view(&shape, &child_reports)? {
            Some(view_wire) => {
                let next_id = self.reports.len() + 1;
                let rid = *self.reports.entry(view_wire).or_insert(next_id);
                Some(rid)
            }
            None => {
                self.residual_only_nodes += 1;
                None
            }
        };

        let nid = self.nodes.len();
        self.by_shape.insert(shape.clone(), nid);
        self.by_key.insert(key.clone(), nid);
        self.nodes.push(StoredNode {
            shape,
            key,
            report_id,
        });
        if let Some(rid) = report_id {
            self.fibers.entry(rid).or_default().push(nid);
        }
        Ok(nid)
    }

    /// Reconstruct the exact exported tree for `nid`, guarding against cycles
    /// and bad IDs. Iterative (ALEPHIR_REFACTOR_003); every child must be an
    /// earlier node, so the walk terminates and cannot cycle.
    pub fn reconstruct(&self, nid: usize) -> Result<Value, EngineError> {
        let mut memo: HashMap<usize, Value> = HashMap::new();
        let mut stack: Vec<(usize, bool)> = vec![(nid, false)];
        while let Some((id, ready)) = stack.pop() {
            if memo.contains_key(&id) {
                continue;
            }
            let node = self
                .nodes
                .get(id)
                .ok_or_else(|| EngineError::new("missing-node", format!("node id {id} missing")))?;
            let shape = &node.shape;
            if !ready {
                stack.push((id, true));
                for &cid in shape.children.iter().rev() {
                    if cid >= id {
                        return Err(EngineError::new(
                            "invalid-forward-edge",
                            format!("node {id} references non-earlier child {cid}"),
                        ));
                    }
                    if !memo.contains_key(&cid) {
                        stack.push((cid, false));
                    }
                }
                continue;
            }
            let len = 1 + shape.scalars.len() + shape.children.len();
            let mut out = Vec::with_capacity(len);
            out.push(Value::String(shape.tag.clone()));
            let mut si = shape.scalars.iter();
            let mut ci = shape.children.iter();
            for i in 1..len {
                if shape.child_pos.contains(&i) {
                    let &cid = ci.next().ok_or_else(|| {
                        EngineError::new("corrupt-dag", format!("missing child slot at node {id}"))
                    })?;
                    let child = memo.get(&cid).cloned().ok_or_else(|| {
                        EngineError::new(
                            "corrupt-dag",
                            format!("child {cid} not rebuilt before {id}"),
                        )
                    })?;
                    out.push(child);
                } else {
                    let raw = si.next().ok_or_else(|| {
                        EngineError::new("corrupt-dag", format!("missing scalar slot at node {id}"))
                    })?;
                    let val: Value = serde_json::from_str(raw).map_err(|e| {
                        EngineError::new("corrupt-dag", format!("invalid scalar JSON at {id}: {e}"))
                    })?;
                    out.push(val);
                }
            }
            memo.insert(id, Value::Array(out));
        }
        memo.remove(&nid)
            .ok_or_else(|| EngineError::new("missing-node", format!("node id {nid} missing")))
    }
}

struct InternFrame<'t> {
    arr: &'t [Value],
    tag: &'t str,
    child_pos: &'static [usize],
    depth: usize,
    scalars: Vec<String>,
    children: Vec<usize>,
    next: usize,
}

#[derive(Debug)]
pub enum InternStop {
    Refused(RefusalReason),
    BudgetHit(&'static str, u64),
    Error(EngineError),
}

impl From<EngineError> for InternStop {
    fn from(err: EngineError) -> Self {
        Self::Error(err)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn peel_pi_and_conclusion_head_resolve_quantified_theorems() {
        let tree: Value = serde_json::from_str(
            r#"["pi",0,["sort",["0"]],["pi",3,["c",[null,"Group"],[]],["@",["c",[null,"Eq"],[]],["v",0]]]]"#,
        )
        .unwrap();
        let (_, depth) = peel_pi(&tree);
        assert_eq!(depth, 2);
        assert_eq!(conclusion_head(&tree).as_deref(), Some("Eq"));
        let sig = compute_structural_sig(&tree).unwrap();
        assert_eq!(sig.pi_depth, 2);
        assert_eq!(sig.basis_hint, "structural:binders=2:head=const");
    }

    #[test]
    fn coercion_depth_and_coercion_stripped_collapse_group_addgroup_leads() {
        let mul_tree: Value = serde_json::from_str(
            r#"["pi",0,["c",[null,"G"],[]],["pi",0,["c",[null,"G"],[]],["@",["@",["@",["c",[null,"HMul.hMul"],[]],["c",[null,"G"],[]]],["v",1]],["v",0]]]]"#,
        )
        .unwrap();
        let add_tree: Value = serde_json::from_str(
            r#"["pi",0,["c",[null,"A"],[]],["pi",0,["c",[null,"A"],[]],["@",["@",["@",["c",[null,"HAdd.hAdd"],[]],["c",[null,"A"],[]]],["v",1]],["v",0]]]]"#,
        )
        .unwrap();
        let proj_chain: Value = serde_json::from_str(
            r#"["proj",[null,"Group"],0,["proj",[null,"DivInvMonoid"],0,["proj",[null,"Monoid"],0,["v",0]]]]"#,
        )
        .unwrap();
        assert_eq!(coercion_depth(&proj_chain), 3);
        assert_eq!(
            coercion_stripped_type(&proj_chain),
            json!(["proj", "Group", 0, ["proj", "DivInvMonoid", 0, ["proj", "Monoid", 0, ["v", 0]]]])
        );
        // TARGET 007: value projections and coercion functions never collide.
        let x = json!(["c", [null, "x"], []]);
        let fst = json!(["proj", [null, "Prod"], 0, x]);
        let snd = json!(["proj", [null, "Prod"], 1, x]);
        assert_ne!(
            compute_structural_sig(&fst).unwrap().coercion_stripped_key,
            compute_structural_sig(&snd).unwrap().coercion_stripped_key
        );
        for (l, r) in [("Int.toNat", "List.toArray"), ("Fin.toNat", "Int.toNat"), ("And.left", "Subtype.val")] {
            let a = json!(["@", ["c", l, []], x]);
            let b = json!(["@", ["c", r, []], x]);
            assert_ne!(
                compute_structural_sig(&a).unwrap().coercion_stripped_key,
                compute_structural_sig(&b).unwrap().coercion_stripped_key,
                "{l} vs {r}"
            );
        }

        let mul_same: Value = serde_json::from_str(
            r#"["pi",0,["c",[null,"M"],[]],["pi",0,["c",[null,"M"],[]],["@",["@",["c",[null,"HMul.hMul"],[]],["v",1]],["v",0]]]]"#,
        )
        .unwrap();
        let add_same: Value = serde_json::from_str(
            r#"["pi",0,["c",[null,"M"],[]],["pi",0,["c",[null,"M"],[]],["@",["@",["c",[null,"HAdd.hAdd"],[]],["v",1]],["v",0]]]]"#,
        )
        .unwrap();
        assert_ne!(mul_tree, add_tree);
        assert_eq!(
            compute_structural_sig(&mul_same)
                .unwrap()
                .coercion_stripped_key,
            compute_structural_sig(&add_same)
                .unwrap()
                .coercion_stripped_key
        );
    }

    #[test]
    fn realistic_mathlib_mul_inv_and_add_neg_cancel_right_cluster() {
        let mul_cancel: Value = serde_json::from_str(
            r#"["pi",1,["sort",["s",["u",0]]],["pi",3,["@",["c",[null,"Group"],[["u",0]]],["v",0]],["pi",0,["v",1],["pi",0,["v",2],["@",["@",["@",["c",[null,"Eq"],[["s",["u",0]]]],["v",3]],["@",["@",["@",["@",["@",["@",["c",[[null,"HMul"],"hMul"],[["u",0],["u",0],["u",0]]],["v",3]],["v",3]],["v",3]],["@",["@",["c",[null,"instHMul"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"MulOne"],"toMul"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"MulOneClass"],"toMulOne"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"Monoid"],"toMulOneClass"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"DivInvMonoid"],"toMonoid"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"Group"],"toDivInvMonoid"],[["u",0]]],["v",3]],["v",2]]]]]]]],["@",["@",["@",["@",["@",["@",["c",[[null,"HMul"],"hMul"],[["u",0],["u",0],["u",0]]],["v",3]],["v",3]],["v",3]],["@",["@",["c",[null,"instHMul"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"MulOne"],"toMul"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"MulOneClass"],"toMulOne"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"Monoid"],"toMulOneClass"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"DivInvMonoid"],"toMonoid"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"Group"],"toDivInvMonoid"],[["u",0]]],["v",3]],["v",2]]]]]]]],["v",1]],["v",0]]],["@",["@",["@",["c",[[null,"Inv"],"inv"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"DivInvMonoid"],"toInv"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"Group"],"toDivInvMonoid"],[["u",0]]],["v",3]],["v",2]]]],["v",0]]]],["v",1]]]]]]"#,
        )
        .unwrap();
        let add_cancel: Value = serde_json::from_str(
            r#"["pi",1,["sort",["s",["u",0]]],["pi",3,["@",["c",[null,"AddGroup"],[["u",0]]],["v",0]],["pi",0,["v",1],["pi",0,["v",2],["@",["@",["@",["c",[null,"Eq"],[["s",["u",0]]]],["v",3]],["@",["@",["@",["@",["@",["@",["c",[[null,"HAdd"],"hAdd"],[["u",0],["u",0],["u",0]]],["v",3]],["v",3]],["v",3]],["@",["@",["c",[null,"instHAdd"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddZero"],"toAdd"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddZeroClass"],"toAddZero"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddMonoid"],"toAddZeroClass"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"SubNegMonoid"],"toAddMonoid"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddGroup"],"toSubNegMonoid"],[["u",0]]],["v",3]],["v",2]]]]]]]],["@",["@",["@",["@",["@",["@",["c",[[null,"HAdd"],"hAdd"],[["u",0],["u",0],["u",0]]],["v",3]],["v",3]],["v",3]],["@",["@",["c",[null,"instHAdd"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddZero"],"toAdd"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddZeroClass"],"toAddZero"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddMonoid"],"toAddZeroClass"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"SubNegMonoid"],"toAddMonoid"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddGroup"],"toSubNegMonoid"],[["u",0]]],["v",3]],["v",2]]]]]]]],["v",1]],["v",0]]],["@",["@",["@",["c",[[null,"Neg"],"neg"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"SubNegMonoid"],"toNeg"],[["u",0]]],["v",3]],["@",["@",["c",[[null,"AddGroup"],"toSubNegMonoid"],[["u",0]]],["v",3]],["v",2]]]],["v",0]]]],["v",1]]]]]]"#,
        )
        .unwrap();
        let s_mul = compute_structural_sig(&mul_cancel).unwrap();
        let s_add = compute_structural_sig(&add_cancel).unwrap();
        assert_eq!(s_mul.conclusion_head.as_deref(), Some("Eq"));
        assert_eq!(s_add.conclusion_head.as_deref(), Some("Eq"));
        assert_eq!(s_mul.pi_depth, 4);
        assert_eq!(s_add.pi_depth, 4);
        assert!(s_mul.coercion_depth >= 5, "got {}", s_mul.coercion_depth);
        assert!(s_add.coercion_depth >= 5, "got {}", s_add.coercion_depth);
        assert_ne!(s_mul.stripped_type_key, s_add.stripped_type_key);
        assert_eq!(s_mul.coercion_stripped_key, s_add.coercion_stripped_key);
    }

    #[test]
    fn coercion_stripped_debruijn_capture_and_dropped_inst_slot() {
        let tree: Value = serde_json::from_str(
            r#"["pi",0,["c",[null,"A"],[]],["pi",3,["@",["c",[null,"Group"],[]],["v",0]],["pi",0,["v",1],["lam",0,["v",2],["@",["@",["v",3],["v",2]],["v",0]]]]]]"#,
        )
        .unwrap();
        let expected: Value = serde_json::from_str(
            r#"["pi",["c","A"],["pi",["v",0],["lam",["v",1],["@",["@",["v",2],["tc_slot"]],["v",0]]]]]"#,
        )
        .unwrap();
        assert_eq!(coercion_stripped_type(&tree), expected);
    }

    #[test]
    fn coercion_stripped_false_collision_and_underapplied_op_are_explicit() {
        let g_tree: Value = serde_json::from_str(
            r#"["pi",1,["sort",["0"]],["pi",3,["@",["c",[null,"Group"],[]],["v",0]],["pi",0,["v",1],["v",2]]]]"#,
        )
        .unwrap();
        let cg_tree: Value = serde_json::from_str(
            r#"["pi",1,["sort",["0"]],["pi",3,["@",["c",[null,"CommGroup"],[]],["v",0]],["pi",0,["v",1],["v",2]]]]"#,
        )
        .unwrap();
        let sg = compute_structural_sig(&g_tree).unwrap();
        let scg = compute_structural_sig(&cg_tree).unwrap();
        assert_ne!(sg.stripped_type_key, scg.stripped_type_key);
        assert_eq!(sg.coercion_stripped_key, scg.coercion_stripped_key);

        let under: Value =
            serde_json::from_str(r#"["@",["c",[[null,"HMul"],"hMul"],[]],["v",0]]"#).unwrap();
        assert_eq!(
            coercion_stripped_type(&under),
            json!(["@", ["op_bin"], ["v", 0]])
        );
    }

    #[test]
    fn coercion_depth_handles_curried_spine_and_mdata() {
        let tree: Value = serde_json::from_str(
            r#"["mdata",["@",["@",["c",[[null,"Group"],"toDivInvMonoid"],[]],["v",0]],["@",["c",[null,"instHMul"],[]],["v",1]]]]"#,
        )
        .unwrap();
        assert_eq!(coercion_depth(&tree), 2);
    }
}
