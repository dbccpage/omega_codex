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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Budget {
    pub max_nodes: Option<usize>,
    pub max_decls: Option<usize>,
}

impl Budget {
    pub const fn unbounded() -> Self {
        Self {
            max_nodes: None,
            max_decls: None,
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

    pub fn obstructed_report_count(&self) -> usize {
        self.fibers.values().filter(|ids| ids.len() > 1).count()
    }

    /// Deterministic first `One.AbsorbedExpr` fiber collision witness.
    pub fn first_obstruction(&self) -> Option<ObstructionWitness> {
        for (&report_id, ids) in &self.fibers {
            if ids.len() > 1 {
                let left = ids[0];
                let right = ids[ids.len() - 1];
                return Some(ObstructionWitness {
                    kind: "absorbed-expr-fiber-collision".to_owned(),
                    report_id,
                    left_node_id: left,
                    right_node_id: right,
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

    /// Intern one exported expression tree. Returns `Err(RefusalReason)` on
    /// malformed shape, content-key collision, or node budget exhaustion.
    pub fn intern(&mut self, tree: &Value, max_nodes: Option<usize>) -> Result<usize, InternStop> {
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
                scalars.push(canonical_json(part));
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
            children.push(self.intern(&arr[pos], max_nodes)?);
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
        if let Some(limit) = max_nodes {
            if self.nodes.len() >= limit {
                return Err(InternStop::BudgetHit(limit));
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
    BudgetHit(usize),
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
    reader: R,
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

    for (line_idx, line_res) in reader.lines().enumerate() {
        let line = line_res
            .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(limit) = budget.max_decls {
            if declarations >= limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_decls".to_owned(),
                    limit,
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                }));
            }
        }
        let row: Value = serde_json::from_str(trimmed).map_err(|e| {
            EngineError::new("malformed-json", format!("line {}: {e}", line_idx + 1))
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

        let tid = match interner.intern(type_tree, budget.max_nodes) {
            Ok(id) => id,
            Err(InternStop::Refused(reason)) => return Ok(MathematicalOutcome::Refused(reason)),
            Err(InternStop::BudgetHit(limit)) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_nodes".to_owned(),
                    limit,
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                }));
            }
        };
        let rebuilt_type = interner.reconstruct(tid)?;
        if canonical_json(&rebuilt_type) != canonical_json(type_tree) {
            reconstruction_failures += 1;
        }
        let type_key = interner.node_key(tid).map(str::to_owned);

        let body_key = if let Some(bt) = body_tree {
            let bid = match interner.intern(bt, budget.max_nodes) {
                Ok(id) => id,
                Err(InternStop::Refused(reason)) => return Ok(MathematicalOutcome::Refused(reason)),
                Err(InternStop::BudgetHit(limit)) => {
                    return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                        budget_kind: "max_nodes".to_owned(),
                        limit,
                        declarations_processed: declarations,
                        total_expr_nodes: interner.total_visits(),
                        unique_dag_nodes: interner.unique_nodes(),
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

    let witness = interner.first_obstruction();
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

    Ok(MathematicalOutcome::Accepted(DagStatsReport {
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
                max_decls: None,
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
}
