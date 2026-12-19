//! Expression DAG hash-consing (`expr-node-v2`), exact reconstruction, and
//! partial `One.AbsorbedExpr` observation.
//!
//! AuthorityEffect: None.
//!
//! Matches the canonical key formula in
//! `omega_engine_one_aleph_ir/aleph_ir/ir.py` (`node_content_key`) and the
//! six-constructor partial projection in
//! `omega_engine_one_aleph_ir/aleph_ir/one.py` (`observe`), specified by
//! `atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/AlephIR.lean`.
//!
//! Hashes are indexes only; structural agreement is checked on the stored
//! node tuple before deduplicating. A key collision with differing structure
//! refuses rather than overwriting.

use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, ObstructionWitness, PartialReceipt,
    RefusalReason,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::BufRead;
use std::time::Instant;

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
pub fn canonical_json(value: &Value) -> String {
    serde_json::to_string(value).expect("serde_json::Value serialization is infallible")
}

fn sha256_hex(bytes: &[u8]) -> String {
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
        || (leaf.starts_with("to")
            && leaf.len() > 2
            && leaf.as_bytes()[2].is_ascii_uppercase())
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
                    if is_coercion_leaf(&n) { 1 } else { 0 }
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
        Some("let") if arr.len() >= 5 => {
            coercion_depth(&arr[2])
                .max(coercion_depth(&arr[3]))
                .max(coercion_depth(&arr[4]))
        }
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
fn collect_app_spine<'a>(mut tree: &'a Value) -> (&'a Value, Vec<&'a Value>) {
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
        Some("proj") if arr.len() >= 4 => json!(["tc_slot"]),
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
                    if is_coercion_leaf(&hname) {
                        return json!(["tc_slot"]);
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
            } else if is_coercion_leaf(&n) {
                json!(["tc_slot"])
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
/// with de Bruijn remapping, collapses `proj`/`inst*`/`to[A-Z]*` chains to `["tc_slot"]`,
/// and normalizes curried `HMul`/`HAdd`/`Inv`/`Neg` spines to shared abstract op slots.
/// Structural lead only; never mathematical equivalence.
pub fn coercion_stripped_type(tree: &Value) -> Value {
    let mut kept_flags = Vec::new();
    coercion_stripped_inner(tree, &mut kept_flags)
}

/// 4-tier basis hint derived from `conclusion_head`.
pub fn basis_hint(conclusion_head: Option<&str>) -> String {
    let Some(h) = conclusion_head else {
        return "tier3_corpus".to_owned();
    };
    if h.starts_with("Aleph.MinusOne") || h.starts_with("One.MinusOne") {
        "tier0_minus_one".to_owned()
    } else if h.starts_with("Aleph.Mark")
        || h.starts_with("Aleph.PreMark")
        || h.starts_with("Aleph.Relation")
        || h.starts_with("Aleph.Obstruction")
        || h.starts_with("Aleph.Refinement")
        || matches!(
            h,
            "Eq" | "Ne" | "Not" | "And" | "Or" | "Iff" | "Exists" | "True" | "False"
        )
    {
        "tier1_mark_relation".to_owned()
    } else if h.contains("Group")
        || h.contains("Monoid")
        || h.contains("Mul")
        || h.contains("Add")
        || h.contains("Inv")
        || h.contains("Neg")
        || h.contains("Sub")
        || h.contains("Div")
        || h.contains("Semigroup")
        || h.contains("Ring")
        || h.contains("Field")
        || h.contains("Module")
        || matches!(h, "LE" | "LT" | "GE" | "GT")
    {
        "tier2_algebraic".to_owned()
    } else {
        "tier3_corpus".to_owned()
    }
}

/// Compute the full `StructuralSig` for a declaration's `type_tree`.
pub fn compute_structural_sig(type_tree: &Value) -> StructuralSig {
    let ch = conclusion_head(type_tree);
    let (_, pi_d) = peel_pi(type_tree);
    let c_d = coercion_depth(type_tree);
    let st = stripped_type(type_tree);
    let stripped_type_key = sha256_hex(canonical_json(&st).as_bytes());
    let cst = coercion_stripped_type(type_tree);
    let coercion_stripped_key = sha256_hex(canonical_json(&cst).as_bytes());
    let hint = basis_hint(ch.as_deref());
    StructuralSig {
        conclusion_head: ch,
        pi_depth: pi_d,
        coercion_depth: c_d,
        stripped_type_key,
        coercion_stripped_key,
        basis_hint: hint,
    }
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
) -> String {
    let payload = json!(["expr-node-v2", tag, scalars, child_pos, child_keys]);
    sha256_hex(canonical_json(&payload).as_bytes())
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
    /// 1-based `One.AbsorbedExpr` view report ID, or `None` if residual-only.
    report_id: Option<usize>,
}

pub const REPRESENTATION_VERSION: &str = "expr-node-v2";
pub const OBSERVATION_CONTRACT: &str = "One.AbsorbedExpr/6-ctor";
pub const DEFAULT_DEMAND: &str = "absorbed-expr-injectivity";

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

pub(crate) fn parse_json_bounded(s: &str, max_depth: usize) -> Result<Value, String> {
    let mut depth: usize = 0;
    let mut in_str = false;
    let mut esc = false;
    for b in s.bytes() {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'[' | b'{' => {
                depth += 1;
                if depth > max_depth {
                    return Err(format!("JSON nesting depth exceeded limit {max_depth}"));
                }
            }
            b']' | b'}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    let mut de = serde_json::Deserializer::from_str(s);
    de.disable_recursion_limit();
    let val = Value::deserialize(&mut de).map_err(|e| e.to_string())?;
    de.end().map_err(|e| e.to_string())?;
    Ok(val)
}

/// Pre-allocation bounded line read result.
pub(crate) enum LineRead {
    Eof,
    Line(()),
    TooLong(usize),
}

/// Read up to one LF-terminated line without allocating beyond `max_record_bytes`.
pub(crate) fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    buf: &mut Vec<u8>,
    max_record_bytes: Option<usize>,
) -> std::io::Result<LineRead> {
    buf.clear();
    loop {
        let avail = reader.fill_buf()?;
        if avail.is_empty() {
            return if buf.is_empty() {
                Ok(LineRead::Eof)
            } else {
                Ok(LineRead::Line(()))
            };
        }
        if let Some(pos) = avail.iter().position(|&b| b == b'\n') {
            let chunk = &avail[..=pos];
            let new_len = buf.len().saturating_add(chunk.len());
            if let Some(limit) = max_record_bytes {
                // Exclude trailing \n / \r\n from logical record length.
                let mut content_len = new_len.saturating_sub(1);
                if pos > 0 && avail[pos - 1] == b'\r' {
                    content_len = content_len.saturating_sub(1);
                } else if pos == 0 && buf.last() == Some(&b'\r') {
                    content_len = content_len.saturating_sub(1);
                }
                if content_len > limit {
                    reader.consume(pos + 1);
                    return Ok(LineRead::TooLong(content_len));
                }
            }
            buf.extend_from_slice(chunk);
            reader.consume(pos + 1);
            return Ok(LineRead::Line(()));
        } else {
            let n = avail.len();
            let new_len = buf.len().saturating_add(n);
            if let Some(limit) = max_record_bytes {
                // Wait for trailing newline only if within limit + 1 (for \r).
                if new_len > limit.saturating_add(1) {
                    reader.consume(n);
                    return Ok(LineRead::TooLong(new_len));
                }
            }
            buf.extend_from_slice(avail);
            reader.consume(n);
        }
    }
}

/// Partial `One.AbsorbedExpr` closed numeric level check matching `one.py:observe`.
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

/// Six-constructor partial view (`One.AbsorbedExpr`) matching `one.py:observe`.
fn observe_view(shape: &NodeShape, child_reports: &[Option<usize>]) -> Option<String> {
    if child_reports.iter().any(Option::is_none) {
        return None;
    }
    let reports: Vec<usize> = child_reports.iter().copied().flatten().collect();
    match shape.tag.as_str() {
        "sort" => {
            let level: Value = serde_json::from_str(shape.scalars.first()?).ok()?;
            let n = numeric_sort_level(&level)?;
            let n_val: serde_json::Number = n.parse().ok()?;
            Some(canonical_json(&Value::Array(vec![
                Value::String("sort".to_owned()),
                Value::Number(n_val),
            ])))
        }
        "v" => {
            let idx_raw = shape.scalars.first()?;
            let idx: Value = serde_json::from_str(idx_raw).ok()?;
            if !is_nonneg_int_token(&idx) {
                return None;
            }
            Some(canonical_json(&Value::Array(vec![
                Value::String("bvar".to_owned()),
                idx,
            ])))
        }
        "c" => {
            let name_raw = shape.scalars.first()?;
            // Verify it parses as valid JSON; preserve exact canonical wire string.
            let name_val: Value = serde_json::from_str(name_raw).ok()?;
            let name_wire = canonical_json(&name_val);
            Some(canonical_json(&Value::Array(vec![
                Value::String("const".to_owned()),
                Value::String(name_wire),
            ])))
        }
        "@" => Some(canonical_json(&json!(["app", reports[0], reports[1]]))),
        "lam" => Some(canonical_json(&json!(["lam", reports[0], reports[1]]))),
        "pi" => Some(canonical_json(&json!(["pi", reports[0], reports[1]]))),
        _ => None,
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

    pub fn report_id(&self, nid: usize) -> Option<usize> {
        self.nodes.get(nid).and_then(|n| n.report_id)
    }

    pub fn node_id_by_key(&self, key: &str) -> Option<usize> {
        self.by_key.get(key).copied()
    }

    pub fn node_children(&self, nid: usize) -> Option<&[usize]> {
        self.nodes.get(nid).map(|n| n.shape.children.as_slice())
    }

    pub fn node_wire_parts(&self, nid: usize) -> Option<(&str, &[String], &[usize], Vec<String>)> {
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

    pub fn node_view_wire(&self, nid: usize) -> Option<String> {
        let node = self.nodes.get(nid)?;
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

    /// Deterministic first `One.AbsorbedExpr` fiber collision witness, bound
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
                        "One.AbsorbedExpr report {report_id} collides across {} exact expression nodes",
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
        self.intern_with_budget(tree, &Budget {
            max_nodes,
            max_expr_visits,
            max_expr_depth,
            ..Budget::unbounded()
        }, None, depth)
    }

    /// Intern one exported expression tree enforcing cooperative node, visit,
    /// depth, scalar-byte, and elapsed-time bounds inside single-record recursion.
    pub fn intern_with_budget(
        &mut self,
        tree: &Value,
        budget: &Budget,
        started: Option<Instant>,
        depth: usize,
    ) -> Result<usize, InternStop> {
        if let (Some(limit_ms), Some(t0)) = (budget.max_time_ms, started) {
            if t0.elapsed().as_millis() as u64 >= limit_ms {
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
        if tag == "v" || tag == "nat" {
            if !is_nonneg_int_token(&arr[1]) {
                return Err(InternStop::Refused(RefusalReason {
                    code: "malformed-expr".to_owned(),
                    detail: format!("tag {tag:?} expects non-negative integer payload"),
                }));
            }
        }
        let child_pos = child_positions(tag);
        let mut scalars = Vec::with_capacity(arr.len().saturating_sub(1 + child_pos.len()));
        for (i, part) in arr.iter().enumerate().skip(1) {
            if !child_pos.contains(&i) {
                let s = canonical_json(part);
                if let Some(limit) = budget.max_scalar_bytes {
                    if s.len() > limit {
                        return Err(InternStop::BudgetHit("max_scalar_bytes", limit as u64));
                    }
                }
                scalars.push(s);
            }
        }
        let mut children = Vec::with_capacity(child_pos.len());
        for &pos in child_pos {
            if pos >= arr.len() {
                return Err(InternStop::Refused(RefusalReason {
                    code: "malformed-arity".to_owned(),
                    detail: format!("tag {tag:?} missing child at position {pos}"),
                }));
            }
            children.push(self.intern_with_budget(
                &arr[pos],
                budget,
                started,
                depth + 1,
            )?);
        }

        let shape = NodeShape {
            tag: tag.to_owned(),
            scalars,
            children,
            child_pos: child_pos.to_vec(),
        };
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
        let key = node_content_key(&shape.tag, &shape.scalars, &shape.child_pos, &child_keys);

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
        let report_id = match observe_view(&shape, &child_reports) {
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

    /// Reconstruct the exact exported tree for `nid`, guarding against cycles and bad IDs.
    pub fn reconstruct(&self, nid: usize) -> Result<Value, EngineError> {
        let mut stack = BTreeSet::new();
        self.reconstruct_inner(nid, &mut stack)
    }

    fn reconstruct_inner(
        &self,
        nid: usize,
        stack: &mut BTreeSet<usize>,
    ) -> Result<Value, EngineError> {
        let node = self
            .nodes
            .get(nid)
            .ok_or_else(|| EngineError::new("missing-node", format!("node id {nid} missing")))?;
        if !stack.insert(nid) {
            return Err(EngineError::new(
                "dag-cycle",
                format!("cycle detected at node id {nid}"),
            ));
        }
        let shape = &node.shape;
        let len = 1 + shape.scalars.len() + shape.children.len();
        let mut out = Vec::with_capacity(len);
        out.push(Value::String(shape.tag.clone()));
        let mut si = shape.scalars.iter();
        let mut ci = shape.children.iter();
        for i in 1..len {
            if shape.child_pos.contains(&i) {
                let &cid = ci.next().ok_or_else(|| {
                    EngineError::new("corrupt-dag", format!("missing child slot at node {nid}"))
                })?;
                if cid >= nid {
                    return Err(EngineError::new(
                        "invalid-forward-edge",
                        format!("node {nid} references non-earlier child {cid}"),
                    ));
                }
                out.push(self.reconstruct_inner(cid, stack)?);
            } else {
                let raw = si.next().ok_or_else(|| {
                    EngineError::new("corrupt-dag", format!("missing scalar slot at node {nid}"))
                })?;
                let val: Value = serde_json::from_str(raw).map_err(|e| {
                    EngineError::new("corrupt-dag", format!("invalid scalar JSON at {nid}: {e}"))
                })?;
                out.push(val);
            }
        }
        stack.remove(&nid);
        Ok(Value::Array(out))
    }
}

#[derive(Debug)]
pub enum InternStop {
    Refused(RefusalReason),
    BudgetHit(&'static str, u64),
}

/// Summary report emitted by `analyze_jsonl`.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DagStatsReport {
    pub declarations: usize,
    pub with_body: usize,
    pub kinds: BTreeMap<String, usize>,
    pub total_expr_nodes: usize,
    pub unique_dag_nodes: usize,
    pub residual_only_nodes: usize,
    pub report_count: usize,
    pub obstructed_reports: usize,
    pub first_obstruction_witness: Option<ObstructionWitness>,
    pub duplicate_identities: Vec<String>,
    pub reconstruction_failures: usize,
    pub root_keys_sha256: String,
    pub elapsed_us: u128,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub node_keys: Option<Vec<String>>,
}

/// Stream ExportIR JSONL, hash-cons all type/body trees, verify exact
/// reconstruction of every root, and compute partial `One.AbsorbedExpr` fiber stats.
pub fn analyze_jsonl<R: BufRead>(
    mut reader: R,
    budget: Budget,
    check_view_injective: bool,
    emit_node_keys: bool,
) -> EngineResult<DagStatsReport> {
    let started = Instant::now();
    let mut interner = ExprInterner::new();
    let mut declarations: usize = 0;
    let mut with_body: usize = 0;
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut seen_ids: BTreeSet<(String, String)> = BTreeSet::new();
    let mut duplicate_identities: Vec<String> = Vec::new();
    let mut root_keys: Vec<Option<String>> = Vec::new();
    let mut reconstruction_failures: usize = 0;
    let mut input_bytes_read: usize = 0;
    let mut input_hasher = Sha256::new();
    let mut line_buf: Vec<u8> = Vec::new();
    let mut line_idx: usize = 0;

    loop {
        if let Some(limit_ms) = budget.max_time_ms {
            let elapsed_ms = started.elapsed().as_millis() as u64;
            if elapsed_ms >= limit_ms {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_time_ms".to_owned(),
                    limit: limit_ms,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms,
                }));
            }
        }
        let read_res = read_bounded_line(&mut reader, &mut line_buf, budget.max_record_bytes)
            .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match read_res {
            LineRead::Eof => break,
            LineRead::TooLong(seen_len) => {
                input_bytes_read = input_bytes_read.saturating_add(seen_len);
                let limit = budget.max_record_bytes.unwrap_or(0) as u64;
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_record_bytes".to_owned(),
                    limit,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::Line(()) => {}
        }
        input_bytes_read = input_bytes_read.saturating_add(line_buf.len());
        input_hasher.update(&line_buf);
        if let Some(limit) = budget.max_input_bytes {
            if input_bytes_read > limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_input_bytes".to_owned(),
                    limit: limit as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
        let line = std::str::from_utf8(&line_buf).map_err(|e| {
            EngineError::new("invalid-utf8", format!("line {}: {e}", line_idx))
        })?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(limit) = budget.max_decls {
            if declarations >= limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_decls".to_owned(),
                    limit: limit as u64,
                    counted_as: "completed".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
        let json_limit = budget.max_expr_depth.map(|d| d.saturating_add(16)).unwrap_or(2048);
        let row: Value = parse_json_bounded(trimmed, json_limit).map_err(|e| {
            EngineError::new("malformed-json", format!("line {}: {e}", line_idx))
        })?;
        let obj = row.as_object().ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {}: expected JSON object", line_idx + 1),
            )
        })?;
        let name = obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                EngineError::new(
                    "malformed-record",
                    format!("line {}: missing string field 'name'", line_idx + 1),
                )
            })?
            .to_owned();
        let module = obj
            .get("module")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let kind = obj
            .get("kind")
            .and_then(Value::as_str)
            .unwrap_or("unknown")
            .to_owned();
        let type_tree = obj.get("type_tree").ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {}: missing 'type_tree'", line_idx + 1),
            )
        })?;
        let body_tree = obj.get("body_tree").filter(|v| !v.is_null());

        if !seen_ids.insert((module.clone(), name.clone())) {
            duplicate_identities.push(format!("{module}::{name}"));
        }

        let tid = match interner.intern_with_budget(type_tree, &budget, Some(started), 0) {
            Ok(id) => id,
            Err(InternStop::Refused(reason)) => return Ok(MathematicalOutcome::Refused(reason)),
            Err(InternStop::BudgetHit(kind, limit)) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: kind.to_owned(),
                    limit,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        };
        let rebuilt_type = interner.reconstruct(tid)?;
        if canonical_json(&rebuilt_type) != canonical_json(type_tree) {
            reconstruction_failures += 1;
        }
        let type_key = interner.node_key(tid).map(str::to_owned);

        let body_key = if let Some(bt) = body_tree {
            let bid = match interner.intern_with_budget(bt, &budget, Some(started), 0) {
                Ok(id) => id,
                Err(InternStop::Refused(reason)) => return Ok(MathematicalOutcome::Refused(reason)),
                Err(InternStop::BudgetHit(kind, limit)) => {
                    return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                        budget_kind: kind.to_owned(),
                        limit,
                        counted_as: "attempted".to_owned(),
                        declarations_processed: declarations,
                        total_expr_nodes: interner.total_visits(),
                        unique_dag_nodes: interner.unique_nodes(),
                        input_bytes_read,
                        elapsed_ms: started.elapsed().as_millis() as u64,
                    }));
                }
            };
            let rebuilt_body = interner.reconstruct(bid)?;
            if canonical_json(&rebuilt_body) != canonical_json(bt) {
                reconstruction_failures += 1;
            }
            with_body += 1;
            interner.node_key(bid).map(str::to_owned)
        } else {
            None
        };

        root_keys.push(type_key);
        root_keys.push(body_key);
        *kinds.entry(kind).or_insert(0) += 1;
        declarations += 1;
    }

    if declarations == 0 {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "empty-corpus".to_owned(),
            detail: "input JSONL contained zero declaration records".to_owned(),
        }));
    }
    if !duplicate_identities.is_empty() {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "duplicate-identity".to_owned(),
            detail: format!(
                "{} duplicate (module, name) identities; first: {}",
                duplicate_identities.len(),
                duplicate_identities[0]
            ),
        }));
    }
    if reconstruction_failures > 0 {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "reconstruction-failed".to_owned(),
            detail: format!("{reconstruction_failures} roots failed exact round-trip"),
        }));
    }

    let input_digest_bytes = input_hasher.finalize();
    let mut input_digest = String::with_capacity(7 + 64);
    input_digest.push_str("sha256:");
    for byte in input_digest_bytes {
        use std::fmt::Write;
        let _ = write!(&mut input_digest, "{byte:02x}");
    }
    let witness = interner.first_obstruction(&input_digest);
    if check_view_injective {
        if let Some(w) = witness {
            return Ok(MathematicalOutcome::Obstructed(w));
        }
    }

    let root_digest_payload = canonical_json(&json!(root_keys));
    let root_keys_sha256 = sha256_hex(root_digest_payload.as_bytes());
    let node_keys = if emit_node_keys {
        Some(interner.nodes.iter().map(|n| n.key.clone()).collect())
    } else {
        None
    };

    let report = DagStatsReport {
        declarations,
        with_body,
        kinds,
        total_expr_nodes: interner.total_visits(),
        unique_dag_nodes: interner.unique_nodes(),
        residual_only_nodes: interner.residual_only_nodes(),
        report_count: interner.report_count(),
        obstructed_reports: interner.obstructed_report_count(),
        first_obstruction_witness: witness,
        duplicate_identities,
        reconstruction_failures,
        root_keys_sha256,
        elapsed_us: started.elapsed().as_micros(),
        node_keys,
    };
    if let Some(limit) = budget.max_output_bytes {
        let encoded_len = serde_json::to_vec(&report).map(|v| v.len()).unwrap_or(usize::MAX);
        if encoded_len > limit {
            return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                budget_kind: "max_output_bytes".to_owned(),
                limit: limit as u64,
                counted_as: "completed".to_owned(),
                declarations_processed: declarations,
                total_expr_nodes: interner.total_visits(),
                unique_dag_nodes: interner.unique_nodes(),
                input_bytes_read,
                elapsed_ms: started.elapsed().as_millis() as u64,
            }));
        }
    }
    Ok(MathematicalOutcome::Accepted(report))
}

/// Receipt emitted by independent replay of a structural fiber-collision witness.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct WitnessVerificationReceipt {
    pub status: String,
    pub establishes: String,
    pub proves_mathematical_inequivalence: bool,
    pub input_digest: String,
    pub representation_version: String,
    pub observation_contract: String,
    pub demand: String,
    pub left_node_key: String,
    pub right_node_key: String,
    pub shared_observation_wire: String,
    pub checked_declarations: usize,
}

/// Independently replay and verify an `ObstructionWitness` against a raw JSONL corpus.
///
/// Establishes only: `input_digest` matches, contracts match, both content-keyed
/// expressions exist in the corpus with distinct shapes, and both map to the same
/// `One.AbsorbedExpr` observation report. Does NOT establish mathematical inequivalence.
pub fn verify_witness<R: BufRead>(
    mut reader: R,
    witness: &ObstructionWitness,
    budget: Budget,
) -> EngineResult<WitnessVerificationReceipt> {
    if witness.representation_version != REPRESENTATION_VERSION {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "representation-mismatch".to_owned(),
            detail: format!(
                "expected {REPRESENTATION_VERSION}, got {}",
                witness.representation_version
            ),
        }));
    }
    if witness.observation_contract != OBSERVATION_CONTRACT {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "contract-mismatch".to_owned(),
            detail: format!(
                "expected {OBSERVATION_CONTRACT}, got {}",
                witness.observation_contract
            ),
        }));
    }
    if witness.demand != DEFAULT_DEMAND {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "demand-mismatch".to_owned(),
            detail: format!("expected {DEFAULT_DEMAND}, got {}", witness.demand),
        }));
    }
    if witness.left_node_key == witness.right_node_key {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "identical-expression-keys".to_owned(),
            detail: format!(
                "left and right node keys are identical: {}",
                witness.left_node_key
            ),
        }));
    }

    let started = Instant::now();
    let mut interner = ExprInterner::new();
    let mut hasher = Sha256::new();
    let mut buf: Vec<u8> = Vec::new();
    let mut input_bytes_read: usize = 0;
    let mut declarations: usize = 0;

    loop {
        match read_bounded_line(&mut reader, &mut buf, budget.max_record_bytes)
            .map_err(|e| EngineError::new("io-error", e.to_string()))?
        {
            LineRead::Eof => break,
            LineRead::TooLong(seen_len) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_record_bytes".to_owned(),
                    limit: budget.max_record_bytes.unwrap_or(0) as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read: input_bytes_read.saturating_add(seen_len),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::Line(()) => {}
        }
        input_bytes_read = input_bytes_read.saturating_add(buf.len());
        hasher.update(&buf);
        let line = std::str::from_utf8(&buf)
            .map_err(|e| EngineError::new("invalid-utf8", e.to_string()))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let row: Value = serde_json::from_str(trimmed)
            .map_err(|e| EngineError::new("malformed-json", e.to_string()))?;
        let obj = row
            .as_object()
            .ok_or_else(|| EngineError::new("malformed-record", "expected JSON object"))?;
        let type_tree = obj
            .get("type_tree")
            .ok_or_else(|| EngineError::new("malformed-record", "missing type_tree"))?;
        if let Err(InternStop::Refused(r)) =
            interner.intern_with_budget(type_tree, &budget, Some(started), 0)
        {
            return Ok(MathematicalOutcome::Refused(r));
        }
        if let Some(bt) = obj.get("body_tree").filter(|v| !v.is_null()) {
            if let Err(InternStop::Refused(r)) =
                interner.intern_with_budget(bt, &budget, Some(started), 0)
            {
                return Ok(MathematicalOutcome::Refused(r));
            }
        }
        declarations += 1;
    }

    let mut actual_digest = String::with_capacity(7 + 64);
    actual_digest.push_str("sha256:");
    for b in hasher.finalize() {
        use std::fmt::Write;
        let _ = write!(&mut actual_digest, "{b:02x}");
    }
    if actual_digest != witness.input_digest {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "input-digest-mismatch".to_owned(),
            detail: format!("witness expected {}, got {actual_digest}", witness.input_digest),
        }));
    }
    let left_id = match interner.node_id_by_key(&witness.left_node_key) {
        Some(id) => id,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-node-key".to_owned(),
                detail: format!("left_node_key not found in corpus: {}", witness.left_node_key),
            }));
        }
    };
    let right_id = match interner.node_id_by_key(&witness.right_node_key) {
        Some(id) => id,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-node-key".to_owned(),
                detail: format!("right_node_key not found in corpus: {}", witness.right_node_key),
            }));
        }
    };
    if interner.node_shapes_equal(left_id, right_id) {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "identical-expression-structure".to_owned(),
            detail: "left and right expressions have identical structure".to_owned(),
        }));
    }
    let left_view = match interner.node_view_wire(left_id) {
        Some(v) => v,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-observation-report".to_owned(),
                detail: "left expression has no One.AbsorbedExpr report".to_owned(),
            }));
        }
    };
    let right_view = match interner.node_view_wire(right_id) {
        Some(v) => v,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-observation-report".to_owned(),
                detail: "right expression has no One.AbsorbedExpr report".to_owned(),
            }));
        }
    };
    if left_view != right_view {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "distinct-observation-reports".to_owned(),
            detail: format!("left report {left_view} != right report {right_view}"),
        }));
    }
    // Verify round-trip reconstruction of both witnessed expressions.
    let _ = interner.reconstruct(left_id)?;
    let _ = interner.reconstruct(right_id)?;

    Ok(MathematicalOutcome::Accepted(WitnessVerificationReceipt {
        status: "verified".to_owned(),
        establishes: "structural-fiber-collision-only".to_owned(),
        proves_mathematical_inequivalence: false,
        input_digest: actual_digest,
        representation_version: witness.representation_version.clone(),
        observation_contract: witness.observation_contract.clone(),
        demand: witness.demand.clone(),
        left_node_key: witness.left_node_key.clone(),
        right_node_key: witness.right_node_key.clone(),
        shared_observation_wire: left_view,
        checked_declarations: declarations,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn shared_subterms_hash_cons_and_reconstruct_arbitrarily_large_nat() {
        let big = "12345678901234567890123456789012345678901234567890";
        let line = format!(
            r#"{{"module":"Aleph.«α.β»","name":"Aleph.big","kind":"def","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":["@",["@",["c",[null,"Nat"],[]],["nat",{big}]],["@",["c",[null,"Nat"],[]],["nat",{big}]]]}}"#
        );
        let out = analyze_jsonl(Cursor::new(line), Budget::unbounded(), false, true)
            .expect("no engine error");
        match out {
            MathematicalOutcome::Accepted(report) => {
                assert_eq!(report.declarations, 1);
                assert_eq!(report.with_body, 1);
                assert_eq!(report.reconstruction_failures, 0);
                // type_tree=1 (shared in body), nat=1, app(Nat,nat)=1, app(app,app)=1 => 4 unique
                assert_eq!(report.unique_dag_nodes, 4);
                // type_tree=1 + body(app + app(c,nat) + app(c,nat))=7 => 8 total visits
                assert_eq!(report.total_expr_nodes, 8);
                // nat and all ancestors are outside One.AbsorbedExpr; only `c` has a view
                assert_eq!(report.residual_only_nodes, 3);
                assert_eq!(report.report_count, 1);
                assert_eq!(report.obstructed_reports, 0);
            }
            other => panic!("unexpected outcome: {other:?}"),
        }
    }

    #[test]
    fn absorbed_expr_forgets_universe_levels_and_reports_obstruction() {
        let lines = concat!(
            r#"{"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["u",0]]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["s",["u",0]]]],"body_tree":null}"#,
            "\n"
        );
        let out = analyze_jsonl(Cursor::new(lines), Budget::unbounded(), true, false)
            .expect("no engine error");
        match out {
            MathematicalOutcome::Obstructed(w) => {
                assert_eq!(w.kind, "absorbed-expr-fiber-collision");
                assert_eq!(w.fiber_size, 2);
                assert_ne!(w.left_node_id, w.right_node_id);
            }
            other => panic!("expected obstructed, got {other:?}"),
        }
    }

    #[test]
    fn empty_corpus_and_duplicate_identity_refuse() {
        let empty = analyze_jsonl(Cursor::new("  \n"), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(empty, MathematicalOutcome::Refused(r) if r.code == "empty-corpus"));

        let dup = concat!(
            r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#,
            "\n"
        );
        let out = analyze_jsonl(Cursor::new(dup), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "duplicate-identity"));
    }

    #[test]
    fn budget_exhaustion_is_outcome_not_engine_error() {
        let line = r#"{"module":"M","name":"x","kind":"def","type_tree":["pi",0,["sort",["0"]],["v",0]],"body_tree":null}"#;
        let out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_nodes: Some(2),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                limit: 2,
                unique_dag_nodes: 2,
                ..
            })
        ));
    }

    #[test]
    fn repeated_identical_subterms_hit_max_expr_visits_and_deep_nesting_hits_depth() {
        let line = r#"{"module":"M","name":"r","kind":"def","type_tree":["@",["@",["sort",["0"]],["sort",["0"]]],["@",["sort",["0"]],["sort",["0"]]]],"body_tree":null}"#;
        let visits_out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_expr_visits: Some(3),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            visits_out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 3,
                ..
            }) if budget_kind == "max_expr_visits"
        ));

        let depth_out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_expr_depth: Some(1),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            depth_out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 1,
                ..
            }) if budget_kind == "max_expr_depth"
        ));
    }

    #[test]
    fn malformed_json_is_engine_error_and_bad_arity_is_refused() {
        let bad_json = analyze_jsonl(Cursor::new("{not json"), Budget::unbounded(), false, false);
        assert!(bad_json.is_err());

        let bad_arity =
            r#"{"module":"M","name":"x","kind":"def","type_tree":["pi",0,["sort",["0"]]],"body_tree":null}"#;
        let out = analyze_jsonl(Cursor::new(bad_arity), Budget::unbounded(), false, false)
            .expect("bad arity is a structured refusal");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "malformed-arity"));
    }

    #[test]
    fn bool_is_rejected_where_nonneg_int_required() {
        let bool_bvar =
            r#"{"module":"M","name":"x","kind":"def","type_tree":["v",true],"body_tree":null}"#;
        let out = analyze_jsonl(Cursor::new(bool_bvar), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "malformed-expr"));
    }

    #[test]
    fn witness_verification_accepts_valid_and_rejects_tampered_inputs() {
        let corpus = concat!(
            r#"{"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["u",0]]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["s",["u",0]]]],"body_tree":null}"#,
            "\n"
        );
        let witness = match analyze_jsonl(Cursor::new(corpus), Budget::unbounded(), true, false)
            .expect("no engine error")
        {
            MathematicalOutcome::Obstructed(w) => w,
            other => panic!("expected obstructed, got {other:?}"),
        };

        // Valid replay
        match verify_witness(Cursor::new(corpus), &witness, Budget::unbounded())
            .expect("no engine error")
        {
            MathematicalOutcome::Accepted(receipt) => {
                assert_eq!(receipt.status, "verified");
                assert_eq!(receipt.establishes, "structural-fiber-collision-only");
                assert!(!receipt.proves_mathematical_inequivalence);
                assert_eq!(receipt.checked_declarations, 2);
            }
            other => panic!("expected accepted witness verification, got {other:?}"),
        }

        // Altered corpus digest
        let altered = format!("{corpus}\n");
        let out = verify_witness(Cursor::new(altered), &witness, Budget::unbounded())
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "input-digest-mismatch"));

        // Altered contract
        let mut bad_contract = witness.clone();
        bad_contract.observation_contract = "wrong".to_owned();
        let out = verify_witness(Cursor::new(corpus), &bad_contract, Budget::unbounded())
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "contract-mismatch"));

        // Identical expression keys
        let mut same_keys = witness.clone();
        same_keys.right_node_key = same_keys.left_node_key.clone();
        let out = verify_witness(Cursor::new(corpus), &same_keys, Budget::unbounded())
            .expect("no engine error");
        assert!(
            matches!(out, MathematicalOutcome::Refused(r) if r.code == "identical-expression-keys")
        );

        // Missing expression key
        let mut missing_key = witness.clone();
        missing_key.right_node_key = "deadbeef".to_owned();
        let out = verify_witness(Cursor::new(corpus), &missing_key, Budget::unbounded())
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "missing-node-key"));
    }

    #[test]
    fn oversized_record_large_scalar_output_budget_and_single_record_timeout() {
        let big_str = "x".repeat(200);
        let line = format!(
            r#"{{"module":"M","name":"s","kind":"def","type_tree":["str","{big_str}"],"body_tree":null}}"#
        );
        // Oversized record caught before allocating the whole line
        let out_rec = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_record_bytes: Some(32),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_rec,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 32,
                ..
            }) if budget_kind == "max_record_bytes"
        ));

        // Large scalar payload rejected during interning
        let out_scalar = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_scalar_bytes: Some(16),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_scalar,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 16,
                ..
            }) if budget_kind == "max_scalar_bytes"
        ));

        // Output budget exceeded
        let out_bytes = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_output_bytes: Some(16),
                ..Budget::unbounded()
            },
            false,
            true,
        )
        .expect("no engine error");
        assert!(matches!(
            out_bytes,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 16,
                ..
            }) if budget_kind == "max_output_bytes"
        ));

        // Time exhaustion on single record (0ms cooperative bound)
        let out_time = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_time_ms: Some(0),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_time,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 0,
                ..
            }) if budget_kind == "max_time_ms"
        ));
    }

    #[test]
    fn peel_pi_and_conclusion_head_resolve_quantified_theorems() {
        let tree: Value = serde_json::from_str(
            r#"["pi",0,["sort",["0"]],["pi",3,["c",[null,"Group"],[]],["@",["c",[null,"Eq"],[]],["v",0]]]]"#,
        )
        .unwrap();
        let (_, depth) = peel_pi(&tree);
        assert_eq!(depth, 2);
        assert_eq!(conclusion_head(&tree).as_deref(), Some("Eq"));
        let sig = compute_structural_sig(&tree);
        assert_eq!(sig.pi_depth, 2);
        assert_eq!(sig.basis_hint, "tier1_mark_relation");
    }

    #[test]
    fn coercion_depth_and_coercion_stripped_collapse_group_addgroup_leads() {
        // (a b : G) (a b : A) with HMul vs HAdd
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
        assert_eq!(coercion_stripped_type(&proj_chain), json!(["tc_slot"]));

        // Same carrier name with HMul vs HAdd collapses to the same coercion_stripped_key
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
            compute_structural_sig(&mul_same).coercion_stripped_key,
            compute_structural_sig(&add_same).coercion_stripped_key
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
        let s_mul = compute_structural_sig(&mul_cancel);
        let s_add = compute_structural_sig(&add_cancel);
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
        // pi(0, A, pi(3, Group #0, pi(0, #1, lam(0, #2, app(app(#3, #2), #0)))))
        // Dropping bi=3 binder shifts outer kept `A` consistently and replaces any ref to the bi=3 binder with ["tc_slot"].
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
        // Distinct algebraic strength (Group vs CommGroup) intentionally collide under coercion_stripped_type
        // while remaining distinct under stripped_type — proving coercion_stripped_key is a lead only.
        let g_tree: Value = serde_json::from_str(
            r#"["pi",1,["sort",["0"]],["pi",3,["@",["c",[null,"Group"],[]],["v",0]],["pi",0,["v",1],["v",2]]]]"#,
        )
        .unwrap();
        let cg_tree: Value = serde_json::from_str(
            r#"["pi",1,["sort",["0"]],["pi",3,["@",["c",[null,"CommGroup"],[]],["v",0]],["pi",0,["v",1],["v",2]]]]"#,
        )
        .unwrap();
        let sg = compute_structural_sig(&g_tree);
        let scg = compute_structural_sig(&cg_tree);
        assert_ne!(sg.stripped_type_key, scg.stripped_type_key);
        assert_eq!(sg.coercion_stripped_key, scg.coercion_stripped_key);

        // Under-applied binary op (`HMul.hMul` with 1 arg < arity 2) must not drop its argument.
        let under: Value = serde_json::from_str(
            r#"["@",["c",[[null,"HMul"],"hMul"],[]],["v",0]]"#,
        )
        .unwrap();
        assert_eq!(coercion_stripped_type(&under), json!(["@", ["op_bin"], ["v", 0]]));
    }

    #[test]
    fn coercion_depth_handles_curried_spine_and_mdata() {
        let tree: Value = serde_json::from_str(
            r#"["mdata",["@",["@",["c",[[null,"Group"],"toDivInvMonoid"],[]],["v",0]],["@",["c",[null,"instHMul"],[]],["v",1]]]]"#,
        )
        .unwrap();
        // Outer toDivInvMonoid (+1) + inner instHMul (+1) = 2
        assert_eq!(coercion_depth(&tree), 2);
    }
}
