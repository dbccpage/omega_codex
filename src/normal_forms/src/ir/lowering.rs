//! Multi-target lowering and seeded counterexample synthesis (NF-IR layer 4),
//! plus strict scalar lowering.
//!
//! Ported from `atlas/ANA-057-NORMAL-FORMS/code/python/normal_forms/ir_lowering.py`
//! and aligned with `code/rust/checks/normal_forms/ir/lowering.rs`.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use serde_json::Value;

use crate::contracts::CanonicalTerminal;
use crate::rop::Refusal;

use super::kernel::{ordered_union, LawMode, NFKernelSpec, Row};
use super::prng::SeededMt19937;
use super::value::{str_repr, val_str};
use super::wiring::{
    evaluate_wiring_dag, guard_pass, leaf_pass, NFWiringNode, WiringEvaluationReceipt,
};

/// Receipt returned by a lowered guard invocation.
#[derive(Clone, Debug, PartialEq)]
pub struct LoweredDecoratorReceipt<T> {
    pub wiring_receipt: WiringEvaluationReceipt,
    pub function_executed: bool,
    pub function_output: Option<T>,
    pub canonical_terminal: String,
    pub admitted: bool,
    pub certified: bool,
    pub authorized: bool,
    pub authority_effect: String,
    pub certified_implies_authorized: bool,
}

/// Compiled SQLite DDL and trigger bundle for a kernel spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqliteLoweredBundle {
    pub contract_id: String,
    pub table_name: String,
    pub key_field: String,
    pub columns: Vec<String>,
    pub required_columns: Vec<String>,
    pub require_support_floor: bool,
    pub create_table_sql: String,
    pub before_insert_trigger_sql: String,
    pub before_update_trigger_sql: String,
}

/// Minimal failing fixture synthesized deterministically from a kernel spec.
#[derive(Clone, Debug, PartialEq)]
pub struct SynthesizedCounterexampleFixture {
    pub failure_kind: String,
    pub expected_canonical_terminal: String,
    pub carrier_rows: Vec<Row>,
    pub asserted_pairs: Option<Vec<(String, String)>>,
}

fn is_safe_ident(identifier: &str) -> bool {
    let mut chars = identifier.chars();
    match chars.next() {
        Some(c) if c.is_ascii_alphabetic() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | ':' | '-'))
}

/// Validates and double-quotes a SQLite identifier; refuses unsafe tokens
/// (including trailing newlines, quotes, semicolons, and whitespace).
pub fn sanitize_ident(identifier: &str) -> Result<String, Refusal> {
    if !is_safe_ident(identifier) {
        return Err(Refusal::simple(
            "LOWERING_UNSAFE_IDENTIFIER",
            &format!("Unsafe SQL identifier: {}", str_repr(identifier)),
            CanonicalTerminal::Refuse,
        ));
    }
    Ok(format!("\"{identifier}\""))
}

/// Fail-closed guard compiled from a spec or wiring DAG.
#[derive(Clone, Debug, PartialEq)]
pub struct LoweredGuard {
    pub base_node: NFWiringNode,
    pub require_authorization: bool,
    pub policy_verifier: Option<Value>,
    pub producer_identity: String,
}

/// Input accepted by [`compile_to_python_decorator`].
#[derive(Clone, Debug, PartialEq)]
pub enum SpecOrNode {
    Spec(NFKernelSpec),
    Node(NFWiringNode),
}

/// Default producer identity of a lowered guard.
pub const DEFAULT_LOWERED_PRODUCER_IDENTITY: &str = "nf_lowered_guard";

/// Default table name emitted by [`compile_to_sqlite_triggers`].
pub const DEFAULT_TABLE_NAME: &str = "nf_carrier";

/// Compiles a spec or wiring DAG into a fail-closed [`LoweredGuard`].
pub fn compile_to_python_decorator(
    spec_or_node: SpecOrNode,
    require_authorization: bool,
    policy_verifier: Option<Value>,
    producer_identity: &str,
) -> LoweredGuard {
    let base_node = match spec_or_node {
        SpecOrNode::Spec(s) => leaf_pass(s),
        SpecOrNode::Node(n) => n,
    };
    LoweredGuard {
        base_node,
        require_authorization,
        policy_verifier,
        producer_identity: producer_identity.to_string(),
    }
}

impl LoweredGuard {
    /// Invokes `f(rows)` only when the compiled wiring DAG passes (and, when
    /// `require_authorization` is true, an independent verifier authorizes it).
    pub fn call<T>(
        &self,
        rows: &[Row],
        policy_verifier_override: Option<Value>,
        f: impl FnOnce(&[Row]) -> T,
    ) -> LoweredDecoratorReceipt<T> {
        let active = match policy_verifier_override {
            Some(v) if !v.is_null() => Some(v),
            _ => self.policy_verifier.clone(),
        };
        let active_present = active.as_ref().is_some_and(|v| !v.is_null());
        let node = if self.require_authorization || active_present {
            guard_pass(self.base_node.clone(), active, &self.producer_identity)
        } else {
            self.base_node.clone()
        };
        let w = evaluate_wiring_dag(&node, rows);
        let execute = if self.require_authorization {
            w.admitted && w.certified && w.authorized
        } else {
            w.admitted && w.certified
        };
        let output = if execute { Some(f(rows)) } else { None };
        LoweredDecoratorReceipt {
            canonical_terminal: w.canonical_terminal.clone(),
            admitted: w.admitted,
            certified: w.certified,
            authorized: w.authorized,
            function_executed: execute,
            function_output: output,
            wiring_receipt: w,
            authority_effect: "None".to_string(),
            certified_implies_authorized: false,
        }
    }
}

fn all_columns(spec: &NFKernelSpec) -> Vec<String> {
    let mut head = vec![spec.key_field.clone()];
    head.extend(spec.distinction_fields.iter().cloned());
    let head = ordered_union(&head, &spec.collapse_fields);
    ordered_union(&head, &spec.protected_law_fields)
}

/// Compiles a spec into SQLite `CREATE TABLE` and `BEFORE INSERT` / `BEFORE UPDATE`
/// triggers raising `NF_VIOLATION:<contract_id>:<reason>`.
pub fn compile_to_sqlite_triggers(
    spec: &NFKernelSpec,
    table_name: &str,
) -> Result<SqliteLoweredBundle, Refusal> {
    let q_table = sanitize_ident(table_name)?;
    let all_cols = all_columns(spec);
    let col_defs = all_cols
        .iter()
        .map(|c| Ok(format!("{} BLOB", sanitize_ident(c)?)))
        .collect::<Result<Vec<_>, Refusal>>()?;
    let create_table_sql = format!("CREATE TABLE {q_table} ({});", col_defs.join(", "));
    let cid = &spec.contract_id;
    let ins_name = sanitize_ident(&format!("trg_{table_name}_before_insert"))?;
    let upd_name = sanitize_ident(&format!("trg_{table_name}_before_update"))?;

    let mut ins: Vec<String> = Vec::new();
    let mut upd: Vec<String> = Vec::new();
    let required_cols: Vec<String>;

    if spec.require_protected_law_declaration && spec.protected_law_fields.is_empty() {
        let abort = format!(
            "SELECT RAISE(ABORT, 'NF_VIOLATION:{cid}:RequireProtectedLawDeclaration');"
        );
        ins.push(abort.clone());
        upd.push(abort);
        required_cols = Vec::new();
    } else if spec.law_mode == LawMode::RepresentationTransport {
        required_cols = spec.protected_law_fields.clone();
        if let Some(bad) = spec
            .protected_law_fields
            .iter()
            .find(|pf| !spec.collapse_fields.contains(pf))
        {
            let abort =
                format!("SELECT RAISE(ABORT, 'NF_VIOLATION:{cid}:TransportViolation:{bad}');");
            ins.push(abort.clone());
            upd.push(abort);
        } else {
            for pf in &spec.protected_law_fields {
                let q = sanitize_ident(pf)?;
                let null_check = format!(
                    "SELECT CASE WHEN NEW.{q} IS NULL THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:TransportViolation:{pf}') END;"
                );
                ins.push(null_check.clone());
                upd.push(null_check);
            }
            if let Some(first_pf) = spec.protected_law_fields.first() {
                let prot_eq = spec
                    .protected_law_fields
                    .iter()
                    .map(|pf| {
                        let q = sanitize_ident(pf)?;
                        Ok(format!("existing.{q} = NEW.{q}"))
                    })
                    .collect::<Result<Vec<_>, Refusal>>()?
                    .join(" AND ");
                let q_key = sanitize_ident(&spec.key_field)?;
                ins.push(format!(
                    "SELECT CASE WHEN EXISTS (SELECT 1 FROM {q_table} AS existing WHERE existing.{q_key} != NEW.{q_key} AND {prot_eq}) THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:TransportViolation:{first_pf}') END;"
                ));
                upd.push(format!(
                    "SELECT CASE WHEN EXISTS (SELECT 1 FROM {q_table} AS existing WHERE existing.rowid != OLD.rowid AND existing.{q_key} != NEW.{q_key} AND {prot_eq}) THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:TransportViolation:{first_pf}') END;"
                ));
            }
        }
    } else {
        required_cols = ordered_union(&spec.collapse_fields, &spec.protected_law_fields);
        for col in &required_cols {
            let q = sanitize_ident(col)?;
            let null_check = format!(
                "SELECT CASE WHEN NEW.{q} IS NULL THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:MissingAttribute:{col}') END;"
            );
            ins.push(null_check.clone());
            upd.push(null_check);
        }
        if let (false, Some(first_pf)) = (
            spec.collapse_fields.is_empty(),
            spec.protected_law_fields.first(),
        ) {
            let col_eq = spec
                .collapse_fields
                .iter()
                .map(|c| {
                    let q = sanitize_ident(c)?;
                    Ok(format!("existing.{q} = NEW.{q}"))
                })
                .collect::<Result<Vec<_>, Refusal>>()?
                .join(" AND ");
            let prot_neq = spec
                .protected_law_fields
                .iter()
                .map(|p| {
                    let q = sanitize_ident(p)?;
                    Ok(format!("existing.{q} != NEW.{q}"))
                })
                .collect::<Result<Vec<_>, Refusal>>()?
                .join(" OR ");
            ins.push(format!(
                "SELECT CASE WHEN EXISTS (SELECT 1 FROM {q_table} AS existing WHERE ({col_eq}) AND ({prot_neq})) THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:PromoteToObstruction:{first_pf}') END;"
            ));
            upd.push(format!(
                "SELECT CASE WHEN EXISTS (SELECT 1 FROM {q_table} AS existing WHERE existing.rowid != OLD.rowid AND ({col_eq}) AND ({prot_neq})) THEN RAISE(ABORT, 'NF_VIOLATION:{cid}:PromoteToObstruction:{first_pf}') END;"
            ));
        }
    }

    let body = |stmts: &[String]| {
        if stmts.is_empty() {
            "SELECT 1;".to_string()
        } else {
            stmts.join("\n  ")
        }
    };
    let trigger = |name: &str, event: &str, stmts: &[String]| {
        format!(
            "CREATE TRIGGER {name}\nBEFORE {event} ON {q_table}\nFOR EACH ROW\nBEGIN\n  {}\nEND;",
            body(stmts)
        )
    };
    Ok(SqliteLoweredBundle {
        contract_id: cid.clone(),
        table_name: table_name.to_string(),
        key_field: spec.key_field.clone(),
        columns: all_cols,
        required_columns: required_cols,
        require_support_floor: spec.require_support_floor,
        create_table_sql,
        before_insert_trigger_sql: trigger(&ins_name, "INSERT", &ins),
        before_update_trigger_sql: trigger(&upd_name, "UPDATE", &upd),
    })
}

fn jstr(v: impl Into<String>) -> Value {
    Value::String(v.into())
}

/// Synthesizes a valid three-row carrier and minimal failing fixtures for `spec`,
/// seeded identically to CPython `random.Random(seed)`.
pub fn synthesize_counterexample_fixtures(
    spec: &NFKernelSpec,
    seed: i64,
) -> (Vec<Row>, Vec<SynthesizedCounterexampleFixture>) {
    let mut rng = SeededMt19937::new(i128::from(seed));
    let all_cols = all_columns(spec);
    let key = &spec.key_field;

    let mut valid: Vec<Row> = Vec::new();
    for idx in 0..3 {
        let mut row = Row::new();
        for col in &all_cols {
            if col == key {
                row.insert(col.clone(), jstr(format!("id_{seed}_{idx}")));
            } else {
                let draw = rng.randint(10, 99).unwrap_or(10);
                row.insert(col.clone(), jstr(format!("{col}_val_{idx}_{draw}")));
            }
        }
        valid.push(row);
    }

    let fixture =
        |kind: &str, terminal: &str, rows: Vec<Row>, pairs: Option<Vec<(String, String)>>| {
            SynthesizedCounterexampleFixture {
                failure_kind: kind.to_string(),
                expected_canonical_terminal: terminal.to_string(),
                carrier_rows: rows,
                asserted_pairs: pairs,
            }
        };
    let mut out = Vec::new();

    if spec.require_support_floor {
        out.push(fixture(
            "subsingleton_carrier",
            "Refuse",
            vec![valid[0].clone()],
            None,
        ));
    }

    let r0_id = valid[0]
        .get(key.as_str())
        .map(val_str)
        .unwrap_or_default();
    out.push(fixture(
        "self_difference",
        "Reject",
        vec![valid[0].clone(), valid[1].clone()],
        Some(vec![(r0_id.clone(), r0_id.clone())]),
    ));

    let ghost_0 = valid[0].clone();
    let mut ghost_1 = valid[1].clone();
    for df in &spec.distinction_fields {
        if df != key {
            let v = ghost_0.get(df).cloned().unwrap_or(Value::Null);
            ghost_1.insert(df.clone(), v);
        }
    }
    if !spec.distinction_fields.contains(key) {
        let r1_id = ghost_1
            .get(key.as_str())
            .map(val_str)
            .unwrap_or_default();
        out.push(fixture(
            "ghost_distinction",
            "Reject",
            vec![ghost_0, ghost_1],
            Some(vec![(r0_id, r1_id)]),
        ));
    }

    if let Some(target_pf) = spec.protected_law_fields.first() {
        let obs_0 = valid[0].clone();
        let mut obs_1 = valid[1].clone();
        if spec.law_mode == LawMode::RepresentationTransport {
            for pf in &spec.protected_law_fields {
                if pf != key {
                    let v = obs_0.get(pf.as_str()).cloned().unwrap_or(Value::Null);
                    obs_1.insert(pf.clone(), v);
                }
            }
            if spec.protected_law_fields.iter().any(|pf| pf != key) {
                out.push(fixture(
                    "obstructed_collision",
                    "Reject",
                    vec![obs_0, obs_1],
                    None,
                ));
            }
        } else {
            for cf in &spec.collapse_fields {
                let v = obs_0.get(cf.as_str()).cloned().unwrap_or(Value::Null);
                obs_1.insert(cf.clone(), v);
            }
            let base_val = obs_0
                .get(target_pf.as_str())
                .map(val_str)
                .unwrap_or_default();
            obs_1.insert(
                target_pf.clone(),
                jstr(format!("{base_val}_obstructed_conflict")),
            );
            out.push(fixture(
                "obstructed_collision",
                "Reject",
                vec![obs_0, obs_1],
                None,
            ));
        }

        let mut miss_0 = valid[0].clone();
        let miss_1 = valid[1].clone();
        if spec.law_mode == LawMode::RepresentationTransport {
            miss_0.insert(target_pf.clone(), Value::Null);
        } else {
            miss_0.remove(target_pf);
        }
        out.push(fixture(
            "missing_required_field",
            "Reject",
            vec![miss_0, miss_1],
            None,
        ));
    }

    (valid, out)
}

/// Alias of [`compile_to_sqlite_triggers`].
pub fn lower_to_sqlite_trigger(
    spec: &NFKernelSpec,
    table_name: &str,
) -> Result<SqliteLoweredBundle, Refusal> {
    compile_to_sqlite_triggers(spec, table_name)
}

/// Alias of [`compile_to_sqlite_triggers`].
pub fn lower_kernel_to_sqlite_trigger(
    spec: &NFKernelSpec,
    table_name: &str,
) -> Result<SqliteLoweredBundle, Refusal> {
    compile_to_sqlite_triggers(spec, table_name)
}

/// Alias of [`compile_to_python_decorator`].
pub fn lower_to_python_guard(
    spec_or_node: SpecOrNode,
    require_authorization: bool,
    policy_verifier: Option<Value>,
    producer_identity: &str,
) -> LoweredGuard {
    compile_to_python_decorator(
        spec_or_node,
        require_authorization,
        policy_verifier,
        producer_identity,
    )
}

/// Alias of [`compile_to_python_decorator`].
pub fn lower_kernel_to_python_guard(
    spec_or_node: SpecOrNode,
    require_authorization: bool,
    policy_verifier: Option<Value>,
    producer_identity: &str,
) -> LoweredGuard {
    compile_to_python_decorator(
        spec_or_node,
        require_authorization,
        policy_verifier,
        producer_identity,
    )
}

/// Strict scalar term lowering preserving exact integer text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScalarTerm {
    Int(i64),
    Text(String),
    Bool(bool),
}

/// Lowers a scalar term to its canonical text representation.
pub fn lower_scalar(term: &ScalarTerm) -> String {
    match term {
        ScalarTerm::Int(v) => v.to_string(),
        ScalarTerm::Text(s) => s.clone(),
        ScalarTerm::Bool(b) => b.to_string(),
    }
}

/// Parses an integer scalar strictly; fractional or exponent markers refuse.
pub fn parse_int_scalar(text: &str) -> Result<i64, Refusal> {
    if text.contains('.') || text.contains('e') || text.contains('E') {
        return Err(Refusal::simple(
            "LOWERING_NON_INTEGER",
            "integer scalar carries a fractional or exponent marker",
            CanonicalTerminal::Refuse,
        ));
    }
    text.parse::<i64>().map_err(|_| {
        Refusal::simple(
            "LOWERING_PARSE",
            "scalar is not an integer",
            CanonicalTerminal::Refuse,
        )
    })
}
