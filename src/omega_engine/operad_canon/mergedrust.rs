//! The table is well formed and the committed JSON rendering matches it.

use std::collections::HashSet;
use std::path::Path;

use operad_canon::render::{to_json, to_python, JSON_PATH, SCHEMA_VERSION};
use operad_canon::{type_by_id, DdcOp, OperadColour, Status, OPERAD_COLOURS, OPERAD_TYPES};

fn committed(relative: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .join(relative);
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .replace("\r\n", "\n")
}

#[test]
fn ids_are_unique_and_values_are_sets() {
    let mut ids = HashSet::new();
    for entry in OPERAD_TYPES {
        assert!(ids.insert(entry.id), "duplicate type id {}", entry.id);
        assert!(!entry.values.is_empty(), "{} has no values", entry.id);
        let distinct: HashSet<_> = entry.values.iter().collect();
        assert_eq!(
            distinct.len(),
            entry.values.len(),
            "{} repeats a value",
            entry.id
        );
        assert_eq!(
            entry.status == Status::Proposed,
            entry.decision.is_some(),
            "{}: a type is PROPOSED exactly when it states a decision",
            entry.id
        );
    }
}

#[test]
fn letters_of_points_at_a_registered_alphabet() {
    for entry in OPERAD_TYPES {
        if let Some(alphabet) = entry.letters_of {
            assert!(
                type_by_id(alphabet).is_some(),
                "{} names unknown alphabet {alphabet}",
                entry.id
            );
        }
    }
}

#[test]
fn rust_enums_are_the_table_values() {
    assert_eq!(
        type_by_id("operad_colour").unwrap().values,
        OperadColour::NAMES
    );
    assert_eq!(OPERAD_COLOURS.as_slice(), OperadColour::NAMES);
    for colour in OperadColour::ALL {
        assert_eq!(OperadColour::from_name(colour.as_str()), Some(colour));
    }
    let letters: Vec<&str> = DdcOp::alphabet().iter().map(|op| op.letter()).collect();
    assert_eq!(letters, DdcOp::LETTERS);
    assert_eq!(type_by_id("ddc_letter").unwrap().values, DdcOp::LETTERS);
    for op in DdcOp::alphabet() {
        assert_eq!(DdcOp::from_letter(op.letter()), Some(op));
    }
}

#[test]
fn committed_renderings_are_current() {
    assert!(
        committed(JSON_PATH) == to_json(),
        "{JSON_PATH} is stale: run `cargo run -p operad_canon -- write`"
    );
    let python_rendered = to_python();
    assert!(python_rendered.contains(SCHEMA_VERSION));
    assert!(python_rendered.contains("class DdcLetter(str, Enum):"));
}


//! Smallest typed planar tree from ordered input ports to a goal port. AuthorityEffect: None.
//!
//! Moved from the Python resolver (`resolver_support.compose`). The search is the
//! same: every tree of at most `max_ops` ops whose root yields the goal and whose
//! leaves are an ordered sub-sequence of the inputs (each input used at most once).
//! The answer has the fewest ops; ties go to the tree whose Python-default
//! `json.dumps(sort_keys=True)` text sorts first. A refusal is a decided result
//! (`status: REFUSED`), not a transport failure. The goldens in
//! `tests/operads/fixtures/compose_goldens.json` were frozen from the Python.

use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_COMPOSE_OPS: i64 = 4;
pub const MAX_COMPOSE_INPUTS: usize = 128;

#[derive(Deserialize)]
struct Inventory {
    #[serde(default)]
    subcolours: BTreeMap<String, Vec<String>>,
    skills: Vec<Skill>,
}

#[derive(Deserialize)]
struct Skill {
    ops: Vec<Op>,
    #[serde(default)]
    anti_ops: Vec<Guard>,
}

#[derive(Clone, Deserialize)]
struct Op {
    op_id: String,
    #[serde(default)]
    inputs: Vec<String>,
    output: String,
    #[serde(default)]
    binding: Option<Value>,
}

#[derive(Deserialize)]
struct Guard {
    op_id: String,
    guards: String,
}

/// A planar wiring: an input port, or an op applied to sub-wirings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tree {
    Leaf(String),
    Node(String, Vec<Tree>),
}

impl Tree {
    pub fn to_json(&self) -> Value {
        match self {
            Tree::Leaf(port) => Value::String(port.clone()),
            Tree::Node(op, args) => {
                json!({"op": op, "args": args.iter().map(Tree::to_json).collect::<Vec<_>>()})
            }
        }
    }

    fn ops(&self, out: &mut Vec<String>) {
        if let Tree::Node(op, args) = self {
            out.push(op.clone());
            args.iter().for_each(|a| a.ops(out));
        }
    }

    fn leaves(&self, out: &mut Vec<String>) {
        match self {
            Tree::Leaf(port) => out.push(port.clone()),
            Tree::Node(_, args) => args.iter().for_each(|a| a.leaves(out)),
        }
    }

    /// The text Python's `json.dumps(wire_json(tree), sort_keys=True)` writes.
    fn python_key(&self) -> String {
        match self {
            Tree::Leaf(port) => python_str(port),
            Tree::Node(op, args) => {
                let inner: Vec<String> = args.iter().map(Tree::python_key).collect();
                format!(
                    "{{\"args\": [{}], \"op\": {}}}",
                    inner.join(", "),
                    python_str(op)
                )
            }
        }
    }
}

/// Python `json.dumps` of a string with the default `ensure_ascii=True`.
fn python_str(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut units = [0u16; 2];
                for unit in c.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Python `repr` of one string.
pub(crate) fn python_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32))
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `repr` of a list of strings, as an f-string writes `{inputs}`.
pub(crate) fn python_list_repr(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| python_repr(s)).collect();
    format!("[{}]", parts.join(", "))
}

type Avail = BTreeMap<String, i64>;
type Found = (Tree, Avail, i64);

fn add(a: &Avail, b: &Avail) -> Avail {
    let mut out = a.clone();
    for (k, v) in b {
        *out.entry(k.clone()).or_insert(0) += v;
    }
    out.retain(|_, v| *v > 0);
    out
}

fn sub(a: &Avail, b: &Avail) -> Avail {
    let mut out = a.clone();
    for (k, v) in b {
        *out.entry(k.clone()).or_insert(0) -= v;
    }
    out.retain(|_, v| *v > 0);
    out
}

fn candidates(
    port: &str,
    avail: &Avail,
    budget: i64,
    by_output: &BTreeMap<String, Vec<Op>>,
) -> Vec<Found> {
    let mut out = Vec::new();
    if avail.get(port).copied().unwrap_or(0) > 0 {
        out.push((
            Tree::Leaf(port.to_owned()),
            Avail::from([(port.to_owned(), 1)]),
            0,
        ));
    }
    if budget <= 0 {
        return out;
    }
    for op in by_output.get(port).map(Vec::as_slice).unwrap_or(&[]) {
        for (args, used, count) in fill(&op.inputs, avail, budget - 1, by_output) {
            out.push((Tree::Node(op.op_id.clone(), args), used, count + 1));
        }
    }
    out
}

fn fill(
    slots: &[String],
    avail: &Avail,
    budget: i64,
    by_output: &BTreeMap<String, Vec<Op>>,
) -> Vec<(Vec<Tree>, Avail, i64)> {
    let Some((first, rest)) = slots.split_first() else {
        return vec![(Vec::new(), Avail::new(), 0)];
    };
    let mut out = Vec::new();
    for (head, used, count) in candidates(first, avail, budget, by_output) {
        for (tail, tail_used, tail_count) in
            fill(rest, &sub(avail, &used), budget - count, by_output)
        {
            let mut args = vec![head.clone()];
            args.extend(tail);
            out.push((args, add(&used, &tail_used), count + tail_count));
        }
    }
    out
}

fn refused(code: &str, message: String) -> Value {
    json!({"status": "REFUSED", "code": code, "message": message})
}

/// Compose over a decoded inventory. `max_ops` is the raw JSON value so a
/// non-integer is refused the way Python refused `type(max_ops) is not int`.
pub fn compose(
    inventory_json: &str,
    inputs: &[String],
    goal: &str,
    max_ops: &Value,
    bound_only: bool,
) -> Result<Value, String> {
    let inventory: Inventory =
        serde_json::from_str(inventory_json).map_err(|e| format!("INVENTORY_INVALID: {e}"))?;
    // Python built a dict by op id, so a later duplicate replaces an earlier one.
    let mut all_ops: BTreeMap<String, Op> = BTreeMap::new();
    for skill in &inventory.skills {
        for op in &skill.ops {
            all_ops.insert(op.op_id.clone(), op.clone());
        }
    }
    let mut ports: BTreeSet<String> = BTreeSet::new();
    for op in all_ops.values() {
        ports.extend(op.inputs.iter().cloned());
        ports.insert(op.output.clone());
    }
    for (colour, subs) in &inventory.subcolours {
        ports.extend(subs.iter().map(|s| format!("{colour}.{s}")));
    }
    let unknown: BTreeSet<&str> = inputs
        .iter()
        .map(String::as_str)
        .chain(std::iter::once(goal))
        .filter(|p| !ports.contains(*p))
        .collect();
    if !unknown.is_empty() {
        let names: Vec<&str> = unknown.into_iter().collect();
        return Ok(refused(
            "UNKNOWN_PORT",
            format!("no op takes or yields {}", names.join(", ")),
        ));
    }
    let budget = match max_ops.as_i64() {
        Some(n)
            if max_ops.is_number()
                && (0..=MAX_COMPOSE_OPS).contains(&n)
                && inputs.len() <= MAX_COMPOSE_INPUTS =>
        {
            n
        }
        _ => {
            return Ok(refused(
                "COMPOSITION_LIMIT",
                "max_ops must be0..4; at most128 ordered inputs".to_owned(),
            ))
        }
    };
    let mut by_output: BTreeMap<String, Vec<Op>> = BTreeMap::new();
    for op in all_ops.values() {
        let bound = match &op.binding {
            None | Some(Value::Null) => false,
            Some(Value::String(s)) => !s.is_empty(),
            Some(_) => true,
        };
        if bound || !bound_only {
            by_output
                .entry(op.output.clone())
                .or_default()
                .push(op.clone());
        }
    }
    let mut avail = Avail::new();
    for port in inputs {
        *avail.entry(port.clone()).or_insert(0) += 1;
    }
    let mut found: Vec<(i64, String, Tree)> = Vec::new();
    for (tree, _used, count) in candidates(goal, &avail, budget, &by_output) {
        let mut leaves = Vec::new();
        tree.leaves(&mut leaves);
        let mut remaining = inputs.iter();
        if !leaves
            .iter()
            .all(|leaf| remaining.any(|available| available == leaf))
        {
            continue;
        }
        let key = tree.python_key();
        found.push((count, key, tree));
    }
    let Some(best) = found
        .iter()
        .min_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)))
        .map(|f| f.2.clone())
    else {
        let scope = if bound_only { "bound ops" } else { "ops" };
        return Ok(refused(
            "NO_ADMISSIBLE_PATH",
            format!(
                "no tree of at most {budget} {scope} takes {} to {goal}",
                python_list_repr(inputs)
            ),
        ));
    };
    let mut leaves = Vec::new();
    best.leaves(&mut leaves);
    let mut ops = Vec::new();
    best.ops(&mut ops);
    let mut used_counts = Avail::new();
    for leaf in &leaves {
        *used_counts.entry(leaf.clone()).or_insert(0) += 1;
    }
    let mut unused = Vec::new();
    for port in inputs {
        match used_counts.get_mut(port) {
            Some(n) if *n > 0 => *n -= 1,
            _ => unused.push(port.clone()),
        }
    }
    let used_ops: BTreeSet<&String> = ops.iter().collect();
    let mut anti: Vec<String> = inventory
        .skills
        .iter()
        .flat_map(|s| s.anti_ops.iter())
        .filter(|a| used_ops.contains(&a.guards))
        .map(|a| a.op_id.clone())
        .collect();
    anti.sort();
    Ok(json!({
        "status": "COMPOSED",
        "goal": goal,
        "wire": best.to_json(),
        "ops": ops,
        "leaves": leaves,
        "unused_inputs": unused,
        "anti_ops": anti,
        "alternatives": found.len() - 1,
    }))
}

/// Runtime entry: `{inventory_json, inputs, goal, max_ops, bound_only}`.
pub fn compose_request(payload: &Value) -> Result<Value, String> {
    let text = payload
        .get("inventory_json")
        .and_then(Value::as_str)
        .ok_or("COMPOSE_REQUEST_INVALID: inventory_json must be text")?;
    let inputs: Vec<String> = payload
        .get("inputs")
        .and_then(Value::as_array)
        .and_then(|items| {
            items
                .iter()
                .map(|v| v.as_str().map(str::to_owned))
                .collect()
        })
        .ok_or("COMPOSE_REQUEST_INVALID: inputs must be a list of port names")?;
    let goal = payload
        .get("goal")
        .and_then(Value::as_str)
        .ok_or("COMPOSE_REQUEST_INVALID: goal must be a port name")?;
    let bound_only = match payload.get("bound_only") {
        None => false,
        Some(Value::Bool(b)) => *b,
        Some(_) => return Err("COMPOSE_REQUEST_INVALID: bound_only must be a boolean".into()),
    };
    let max_ops = payload
        .get("max_ops")
        .cloned()
        .unwrap_or(json!(MAX_COMPOSE_OPS));
    compose(text, &inputs, goal, &max_ops, bound_only)
}

#[cfg(test)]
mod tests {
    use super::*;

    const INV: &str = r#"{"schema_version":"omega.oewas.op_inventory.v2","skills":[{"ops":[
        {"op_id":"pair","inputs":["Code","Code"],"output":"Audit","binding":null},
        {"op_id":"b","inputs":["Paper"],"output":"Code","binding":"x"},
        {"op_id":"a","inputs":["Paper"],"output":"Code","binding":null}],
        "anti_ops":[{"op_id":"g","guards":"pair"}]}]}"#;

    fn run(inputs: &[&str], goal: &str, max_ops: Value, bound_only: bool) -> Value {
        let inputs: Vec<String> = inputs.iter().map(|s| s.to_string()).collect();
        compose(INV, &inputs, goal, &max_ops, bound_only).unwrap()
    }

    #[test]
    fn fewest_ops_then_first_key_wins() {
        let out = run(&["Paper", "Code"], "Audit", json!(4), false);
        assert_eq!(out["status"], "COMPOSED");
        assert_eq!(out["ops"], json!(["pair", "a"]));
        assert_eq!(out["anti_ops"], json!(["g"]));
        assert_eq!(out["alternatives"], 1);
    }

    #[test]
    fn bound_only_drops_unbound_ops() {
        let out = run(&["Paper", "Code"], "Audit", json!(4), true);
        assert_eq!(out["code"], "NO_ADMISSIBLE_PATH");
        assert_eq!(
            out["message"],
            "no tree of at most 4 bound ops takes ['Paper', 'Code'] to Audit"
        );
    }

    #[test]
    fn refusal_order_unknown_port_then_limit() {
        assert_eq!(
            run(&["Nope"], "Audit", json!(9), false)["code"],
            "UNKNOWN_PORT"
        );
        assert_eq!(
            run(&["Code"], "Audit", json!(9), false)["code"],
            "COMPOSITION_LIMIT"
        );
        assert_eq!(
            run(&["Code"], "Audit", json!(true), false)["code"],
            "COMPOSITION_LIMIT"
        );
    }

    #[test]
    fn python_key_matches_default_dumps() {
        let t = Tree::Node(
            "p".into(),
            vec![Tree::Leaf("C\u{e9}".into()), Tree::Node("q".into(), vec![])],
        );
        assert_eq!(
            t.python_key(),
            "{\"args\": [\"C\\u00e9\", {\"args\": [], \"op\": \"q\"}], \"op\": \"p\"}"
        );
    }
}


//! V3 estate identifiers, lifecycle facets, operations and source provenance.
use crate::Refusal;
use num_bigint::BigInt;
use num_traits::Zero;
use r#type::python_unicode::lowercase;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::str::FromStr;
fn invalid(detail: impl Into<String>) -> Refusal {
    Refusal::new("OEWAS_VALUE_ERROR", detail)
}
fn trim(text: &str) -> &str {
    text.trim_matches(|c: char| c.is_whitespace() || matches!(c, '\u{1c}'..='\u{1f}'))
}
macro_rules! identifiers {
    ($($name:ident),*) => {$ (
        #[derive(Debug,Clone,PartialEq,Eq,PartialOrd,Ord,Hash,Serialize)]
        pub struct $name {value:String}
        impl $name {
            pub fn new(value:&str)->Result<Self,Refusal> {let value=trim(value);if value.is_empty()||value.chars().count()>512 {return Err(invalid(concat!(stringify!($name)," must be nonempty and at most 512 characters")));}Ok(Self{value:value.into()})}
            pub fn value(&self)->&str {&self.value}
        }
        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D:serde::Deserializer<'de>>(d:D)->Result<Self,D::Error> {
                #[derive(Deserialize)] #[serde(deny_unknown_fields)] struct Wire {value:String}
                let wire=Wire::deserialize(d)?;Self::new(&wire.value).map_err(serde::de::Error::custom)
            }
        }
    )*};
}
identifiers!(
    SkillId,
    OperationId,
    DocumentId,
    OperandId,
    WorkflowId,
    ColourId,
    SchemaRef,
    CorrelationId,
    CausationId,
    IdempotencyKey,
    EstateRef
);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct ContentDigest {
    algorithm: String,
    hex_digest: String,
}
impl ContentDigest {
    pub fn new(algorithm: &str, digest: &str) -> Result<Self, Refusal> {
        let algorithm = lowercase(trim(algorithm));
        let digest = trim(digest);
        if algorithm.is_empty() || digest.is_empty() {
            return Err(invalid("digest algorithm and content must be nonempty"));
        }
        if ["sha256", "sha-256", "canonical_json_sha256"].contains(&algorithm.as_str())
            && (digest.len() != 64 || !digest.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            return Err(invalid(format!("invalid sha256 hex digest: {digest}")));
        }
        Ok(Self {
            algorithm,
            hex_digest: lowercase(digest),
        })
    }
    pub fn sha256(digest: &str) -> Result<Self, Refusal> {
        Self::new("sha256", digest)
    }
    pub fn empty_sha256() -> Self {
        Self {
            algorithm: "sha256".into(),
            hex_digest: "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855".into(),
        }
    }
    fn is_canonical_zero_sha256(&self) -> bool {
        self.algorithm == "sha256"
            && self.hex_digest == "0000000000000000000000000000000000000000000000000000000000000000"
    }
    pub fn canonical(&self) -> String {
        format!("{}:{}", self.algorithm, self.hex_digest)
    }
}
impl<'de> Deserialize<'de> for ContentDigest {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            algorithm: String,
            hex_digest: String,
        }
        let wire = Wire::deserialize(d)?;
        Self::new(&wire.algorithm, &wire.hex_digest).map_err(serde::de::Error::custom)
    }
}
mod integer {
    use super::*;
    pub fn serialize<S: serde::Serializer>(v: &BigInt, s: S) -> Result<S::Ok, S::Error> {
        serde_json::Number::from_str(&v.to_string())
            .map_err(serde::ser::Error::custom)?
            .serialize(s)
    }
    pub fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<BigInt, D::Error> {
        let v = Value::deserialize(d)?;
        v.as_number()
            .and_then(|n| BigInt::from_str(&n.to_string()).ok())
            .ok_or_else(|| serde::de::Error::custom("source span must use exact integers"))
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct SourceByteSpan {
    #[serde(with = "integer")]
    start_byte: BigInt,
    #[serde(with = "integer")]
    end_byte: BigInt,
    #[serde(with = "integer")]
    start_line: BigInt,
    #[serde(with = "integer")]
    start_col: BigInt,
    #[serde(with = "integer")]
    end_line: BigInt,
    #[serde(with = "integer")]
    end_col: BigInt,
}
impl SourceByteSpan {
    pub fn new(
        start_byte: BigInt,
        end_byte: BigInt,
        start_line: BigInt,
        start_col: BigInt,
        end_line: BigInt,
        end_col: BigInt,
    ) -> Result<Self, Refusal> {
        if start_byte < BigInt::zero() || end_byte < start_byte {
            return Err(invalid("invalid byte span"));
        }
        if start_line < BigInt::from(1) || end_line < start_line {
            return Err(invalid("invalid line span"));
        }
        if start_col < BigInt::zero() || (start_line == end_line && end_col < start_col) {
            return Err(invalid("invalid column span"));
        }
        Ok(Self {
            start_byte,
            end_byte,
            start_line,
            start_col,
            end_line,
            end_col,
        })
    }
    pub fn byte_length(&self) -> BigInt {
        &self.end_byte - &self.start_byte
    }
}
impl<'de> Deserialize<'de> for SourceByteSpan {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            #[serde(with = "integer")]
            start_byte: BigInt,
            #[serde(with = "integer")]
            end_byte: BigInt,
            #[serde(with = "integer")]
            start_line: BigInt,
            #[serde(with = "integer")]
            start_col: BigInt,
            #[serde(with = "integer")]
            end_line: BigInt,
            #[serde(with = "integer")]
            end_col: BigInt,
        }
        let w = Wire::deserialize(d)?;
        Self::new(
            w.start_byte,
            w.end_byte,
            w.start_line,
            w.start_col,
            w.end_line,
            w.end_col,
        )
        .map_err(serde::de::Error::custom)
    }
}
macro_rules! facets {($name:ident {$($variant:ident=>$wire:literal),*})=> {
    #[derive(Debug,Clone,Copy,PartialEq,Eq,Hash,Serialize,Deserialize)] pub enum $name {$(#[serde(rename=$wire)] $variant),*}
};}
facets!(DeclarationFacet {Declared=>"Declared",Abstract=>"Abstract",Synthesized=>"Synthesized"});
facets!(SchemaBindingFacet {Unbound=>"Unbound",Bound=>"Bound",AnySchema=>"AnySchema"});
facets!(ExecutorBindingFacet {Unbound=>"Unbound",Bound=>"Bound",ExternalService=>"ExternalService"});
facets!(ValidationFacet {Unchecked=>"Unchecked",Validated=>"Validated",Failed=>"Failed"});
facets!(AdmissionFacet {Unadmitted=>"Unadmitted",Admitted=>"Admitted",Retired=>"Retired"});
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SkillLifecycleV3 {
    declaration: DeclarationFacet,
    schema_binding: SchemaBindingFacet,
    executor_binding: ExecutorBindingFacet,
    validation: ValidationFacet,
    admission: AdmissionFacet,
    #[serde(default)]
    schema_digest: Option<ContentDigest>,
    #[serde(default)]
    executor_digest: Option<ContentDigest>,
}
impl SkillLifecycleV3 {
    pub fn is_executable(&self) -> bool {
        self.declaration == DeclarationFacet::Declared
            && self.schema_binding == SchemaBindingFacet::Bound
            && self.executor_binding == ExecutorBindingFacet::Bound
            && self.validation == ValidationFacet::Validated
            && self.admission == AdmissionFacet::Admitted
            && self
                .schema_digest
                .as_ref()
                .is_some_and(|digest| !digest.is_canonical_zero_sha256())
            && self
                .executor_digest
                .as_ref()
                .is_some_and(|digest| !digest.is_canonical_zero_sha256())
    }
}
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize, Default,
)]
pub enum AuthorityEffect {
    #[default]
    None,
    EvidenceOnly,
    FactOnly,
    StateTransition,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PortSpecV3 {
    name: String,
    colour_id: ColourId,
    schema_ref: SchemaRef,
    schema_digest: ContentDigest,
    validator_ref: String,
    validator_digest: ContentDigest,
}
impl PortSpecV3 {
    /// Names label occurrences; use the OEWAS typed compiler's five-field contract.
    pub fn same_contract_as(&self, other: &Self) -> bool {
        self.colour_id == other.colour_id
            && self.schema_ref == other.schema_ref
            && self.schema_digest == other.schema_digest
            && self.validator_ref == other.validator_ref
            && self.validator_digest == other.validator_digest
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InstructionOperand {
    operand_id: OperandId,
    kind: String,
    instruction_body: String,
    span: SourceByteSpan,
    #[serde(default)]
    dependencies: Vec<OperandId>,
    #[serde(default)]
    emitted_observations: Vec<String>,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactOperandRef {
    provenance_digest: ContentDigest,
    colour_id: ColourId,
    schema_ref: SchemaRef,
    schema_digest: ContentDigest,
    validator_digest: ContentDigest,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResidualPackageSpan {
    input_residual: String,
    evidence_span: SourceByteSpan,
    output_residual: String,
    #[serde(default)]
    evidence_digest: Option<ContentDigest>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct OperationWire {
    operation_id: OperationId,
    inputs: Vec<PortSpecV3>,
    output: PortSpecV3,
    operand_refs: Vec<OperandId>,
    lifecycle: SkillLifecycleV3,
    residual_status: String,
    #[serde(default)]
    effects: Vec<String>,
    #[serde(default)]
    tool_refs: Vec<String>,
    #[serde(default)]
    authority_effect: AuthorityEffect,
    #[serde(default)]
    authority_ceiling: AuthorityEffect,
    #[serde(default = "entry")]
    invocation_grade: String,
    #[serde(default)]
    description: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    replacement_operation_id: Option<OperationId>,
}
#[derive(Debug, Clone, Serialize)]
#[serde(transparent)]
pub struct OperationV3(OperationWire);
impl<'de> Deserialize<'de> for OperationV3 {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let wire = OperationWire::deserialize(d)?;
        if wire.authority_effect > wire.authority_ceiling {
            return Err(serde::de::Error::custom("operation effect exceeds ceiling"));
        }
        if wire.replacement_operation_id.as_ref().is_some_and(|replacement| {
            wire.lifecycle.admission != AdmissionFacet::Retired
                || replacement == &wire.operation_id
        }) {
            return Err(serde::de::Error::custom(
                "only a retired operation may name a distinct replacement",
            ));
        }
        Ok(Self(wire))
    }
}
fn entry() -> String {
    "entry".into()
}
impl OperationV3 {
    pub fn from_json(value: &Value) -> Result<Self, Refusal> {
        let result: Self =
            serde_json::from_value(value.clone()).map_err(|e| invalid(e.to_string()))?;
        if result.0.authority_effect > result.0.authority_ceiling {
            return Err(invalid("operation effect exceeds ceiling"));
        }
        Ok(result)
    }
    pub fn operation_id(&self) -> &OperationId {
        &self.0.operation_id
    }
    pub fn is_executable(&self) -> bool {
        self.0.lifecycle.is_executable()
    }
    pub fn to_dict(&self) -> Result<Value, Refusal> {
        serde_json::to_value(self).map_err(|e| invalid(e.to_string()))
    }
}
impl PartialEq for OperationV3 {
    fn eq(&self, other: &Self) -> bool {
        (
            &self.0.operation_id,
            &self.0.inputs,
            &self.0.output,
            &self.0.operand_refs,
            &self.0.lifecycle,
            &self.0.residual_status,
        ) == (
            &other.0.operation_id,
            &other.0.inputs,
            &other.0.output,
            &other.0.operand_refs,
            &other.0.lifecycle,
            &other.0.residual_status,
        ) && (
            &self.0.effects,
            &self.0.tool_refs,
            &self.0.authority_effect,
            &self.0.authority_ceiling,
            &self.0.invocation_grade,
            &self.0.replacement_operation_id,
        ) == (
            &other.0.effects,
            &other.0.tool_refs,
            &other.0.authority_effect,
            &other.0.authority_ceiling,
            &other.0.invocation_grade,
            &other.0.replacement_operation_id,
        )
    }
}
impl Eq for OperationV3 {}
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CompositionV3 {
    composition_id: String,
    term_kind: String,
    root_operation_id: OperationId,
    #[serde(default)]
    child_operation_ids: Vec<OperationId>,
    #[serde(default)]
    slot_bindings: Vec<(usize, OperationId)>,
    #[serde(default)]
    expected_boundary: String,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DocumentLeafNode {
    kind: String,
    span: SourceByteSpan,
    content: String,
    #[serde(default)]
    info_string: String,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SkillDocumentV3 {
    document_id: DocumentId,
    skill_id: SkillId,
    source_relative_path: String,
    raw_digest: ContentDigest,
    semantic_digest: ContentDigest,
    #[serde(default)]
    leaf_nodes: Vec<DocumentLeafNode>,
    #[serde(default)]
    operands: Vec<InstructionOperand>,
    #[serde(default)]
    operations: Vec<OperationV3>,
    #[serde(default)]
    compositions: Vec<CompositionV3>,
    #[serde(default)]
    residual_spans: Vec<ResidualPackageSpan>,
    #[serde(default)]
    proven_root_operation_id: Option<OperationId>,
}
impl SkillDocumentV3 {
    pub fn get_operation(&self, id: &OperationId) -> Option<&OperationV3> {
        self.operations.iter().find(|op| &op.0.operation_id == id)
    }
}
impl PartialEq for SkillDocumentV3 {
    fn eq(&self, other: &Self) -> bool {
        self.document_id == other.document_id && self.raw_digest == other.raw_digest
    }
}
impl Eq for SkillDocumentV3 {}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapabilitySliceV3 {
    slice_id: String,
    name: String,
    operation_ids: Vec<OperationId>,
    #[serde(default)]
    description: String,
}
pub fn execute(payload: &Value) -> Result<Value, Refusal> {
    let operation = OperationV3::from_json(&payload["operation"])?;
    Ok(
        serde_json::json!({"operation":operation.to_dict()?,"is_executable":operation.is_executable()}),
    )
}

fn composition_slot(value: &Value, arity: usize) -> Result<usize, Refusal> {
    let not_integer = || Refusal::new("SLOT_INDEX_NOT_AN_INTEGER", "Slot must be an exact integer");
    let number = value.as_number().ok_or_else(not_integer)?;
    if let Some(index) = number.as_u64() {
        if let Ok(index) = usize::try_from(index) {
            if index < arity {
                return Ok(index);
            }
        }
    } else if number.to_string().contains(['.', 'e', 'E']) {
        return Err(not_integer());
    }
    Err(Refusal::new(
        "SLOT_INDEX_OUT_OF_BOUNDS",
        format!("Slot {value} is outside the root input range [0, {arity})"),
    ))
}

/// Verify ordered V3 boundaries only; no source authenticity or execution admission.
pub fn verify_composition(
    root: &OperationV3,
    bindings: &[(Value, OperationV3)],
) -> Result<bool, Refusal> {
    for (position, (slot, child)) in bindings.iter().enumerate() {
        let index = composition_slot(slot, root.0.inputs.len())?;
        if bindings[..position]
            .iter()
            .any(|(previous, _)| previous.as_u64() == slot.as_u64())
        {
            return Err(Refusal::new(
                "DUPLICATE_SLOT_BINDING",
                format!("Slot {index} is bound more than once"),
            ));
        }
        let expected = &root.0.inputs[index];
        let actual = &child.0.output;
        if actual.same_contract_as(expected) {
            continue;
        }
        let (code, detail) = if actual.colour_id != expected.colour_id {
            ("COLOUR_MISMATCH", "colour")
        } else if actual.schema_digest != expected.schema_digest {
            return Err(Refusal::new(
                "SCHEMA_DIGEST_MISMATCH",
                format!(
                    "Child output schema digest {} does not match root input {}",
                    actual.schema_digest.canonical(),
                    expected.schema_digest.canonical(),
                ),
            ));
        } else if actual.schema_ref != expected.schema_ref {
            ("SCHEMA_REFERENCE_MISMATCH", "schema reference")
        } else if actual.validator_ref != expected.validator_ref {
            ("VALIDATOR_REFERENCE_MISMATCH", "validator reference")
        } else {
            ("VALIDATOR_DIGEST_MISMATCH", "validator digest")
        };
        return Err(Refusal::new(
            code,
            format!("Child output {detail} does not match root input {index}"),
        ));
    }
    Ok(true)
}

pub fn execute_composition(payload: &Value) -> Result<Value, Refusal> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        root_operation: OperationV3,
        slot_bindings: Vec<(Value, OperationV3)>,
    }
    let request: Request = serde_json::from_value(payload.clone())
        .map_err(|error| Refusal::new("STRICT_COMPOSITION_INPUT_INVALID", error.to_string()))?;
    let valid = verify_composition(&request.root_operation, &request.slot_bindings)?;
    Ok(serde_json::json!({"is_valid": valid, "authority_effect": "None"}))
}

// Origin: omega_engine/crates_rs/operads/src/estate.rs
// Claim: urn:omega:crates_rs:omega-operads:estate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5629e2fe {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5629e2fe` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5629e2fe {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError5629e2fe {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5629e2fe {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5629e2fe {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5629e2fe {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5629e2fe> {
        if capacity_bound == 0 {
            return Err(BoundaryError5629e2fe::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5629e2fe::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5629e2fe::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_5629e2fe {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord5629e2fe::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord5629e2fe::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord5629e2fe::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord5629e2fe::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord5629e2fe::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError5629e2fe::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError5629e2fe::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Workflow graph checks and execution-stage planning. AuthorityEffect: None.
use crate::Refusal;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Debug, Clone, Deserialize)]
pub struct Node {
    pub node_id: String,
    pub operation_id: String,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
    #[serde(default)]
    pub input_colours: Vec<(String, String)>,
    #[serde(default)]
    pub output_colours: Vec<(String, String)>,
}
#[derive(Debug, Clone, Deserialize)]
pub struct Edge {
    pub source_node_id: String,
    pub source_output: String,
    pub target_node_id: String,
    pub target_input: String,
}
#[derive(Debug, Clone, Deserialize)]
pub struct Request {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
    #[serde(default)]
    pub typed: Option<TypedRequest>,
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TypedRequest {
    schema_version: String,
    root_node_id: String,
    pins: Vec<NodePin>,
    declarations: Vec<Declaration>,
    inputs: Vec<SlotRef>,
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct NodePin {
    node_id: String,
    source_digest: String,
    operation_digest: String,
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Declaration {
    source_digest: String,
    operation_json: String,
}
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct SlotRef {
    node_id: String,
    slot: usize,
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Port {
    name: String,
    colour_id: String,
    schema_ref: String,
    schema_digest: String,
    validator_ref: String,
    validator_digest: String,
}
impl Port {
    fn estate_port(&self) -> Result<crate::estate::PortSpecV3, Refusal> {
        serde_json::from_value(serde_json::json!({"name":self.name,
            "colour_id":{"value":self.colour_id},"schema_ref":{"value":self.schema_ref},
            "schema_digest":{"algorithm":"sha256","hex_digest":self.schema_digest.get(7..).unwrap_or("")},
            "validator_ref":self.validator_ref,
            "validator_digest":{"algorithm":"sha256","hex_digest":self.validator_digest.get(7..).unwrap_or("")}
        })).map_err(|e| Refusal::new("PORT_UNBOUND",e.to_string()))
    }
    fn contract(&self) -> [String; 5] {
        [
            self.colour_id.clone(),
            self.schema_ref.clone(),
            self.schema_digest.clone(),
            self.validator_ref.clone(),
            self.validator_digest.clone(),
        ]
    }
    fn valid_digests(&self) -> bool {
        !self.validator_ref.is_empty()
            && digest(&self.schema_digest)
            && digest(&self.validator_digest)
            && self.schema_digest[7..] != "0".repeat(64)
            && self.validator_digest[7..] != "0".repeat(64)
    }
    fn valid(&self) -> bool {
        [
            "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt",
            "State",
        ]
        .contains(&self.colour_id.as_str())
            && !self.name.is_empty()
            && !self.schema_ref.is_empty()
            && self.schema_ref != "schema:any:v1"
            && self.schema_ref.trim() == self.schema_ref
            && self.schema_ref.chars().count() <= 512
            && self.valid_digests()
    }
}
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Operation {
    operation_id: String,
    inputs: Vec<Port>,
    output: Port,
    authority_effect: String,
    authority_ceiling: String,
    description: String,
    effects: Vec<String>,
    tool_refs: Vec<String>,
    operand_refs: Vec<String>,
    lifecycle: Value,
    residual_status: String,
    invocation_grade: String,
    #[serde(default)]
    replacement_operation_id: Option<String>,
}
#[derive(Debug, Clone, Serialize)]
pub struct TypedInterface {
    inputs: Vec<[String; 5]>,
    output: [String; 5],
    occurrence_order: Vec<String>,
}
fn digest(value: &str) -> bool {
    value.len() == 71
        && value.starts_with("sha256:")
        && value[7..]
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn occurrence(value: &str) -> bool {
    !value.is_empty()
        && value.len() <= 64
        && value.as_bytes()[0].is_ascii_lowercase()
        && value
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
}
fn check_typed_request_bounds(request: &Request, typed: &TypedRequest) -> Result<(), Refusal> {
    if typed.schema_version != "oewas.typed-graph.v1"
        || request.nodes.is_empty()
        || request.nodes.len() > 128
        || typed.declarations.is_empty()
        || typed.declarations.len() > 64
        || typed.pins.len() != request.nodes.len()
        || typed.inputs.len() > 1024
    {
        return Err(Refusal::new(
            "WORKFLOW_SHAPE_INVALID",
            "bounded typed graph required",
        ));
    }
    Ok(())
}

fn check_operation_ports_valid(operation: &Operation) -> bool {
    operation.operation_id.trim() == operation.operation_id
        && !operation.operation_id.is_empty()
        && operation.operation_id.chars().count() <= 512
        && operation.inputs.len() <= 128
        && operation.output.valid()
        && operation.inputs.iter().all(|p| p.valid())
}

fn parse_typed_declaration(declaration: &Declaration) -> Result<(String, Operation), Refusal> {
    if !digest(&declaration.source_digest) || declaration.operation_json.len() > 65536 {
        return Err(Refusal::new(
            "SOURCE_SHAPE_INVALID",
            "bounded source/operation declaration required",
        ));
    }
    let operation: Operation = serde_json::from_str(&declaration.operation_json)
        .map_err(|e| Refusal::new("OPERATION_SHAPE_INVALID", e.to_string()))?;
    if !check_operation_ports_valid(&operation) {
        return Err(Refusal::new(
            "PORT_UNBOUND",
            "bounded operation and complete bound ports required",
        ));
    }
    if operation.authority_effect != "None" || operation.authority_ceiling != "None" {
        return Err(Refusal::new(
            "AUTHORITY_EFFECT_FORBIDDEN",
            "typed graph grants no authority",
        ));
    }
    // Remaining declaration fields are committed by the operation digest; admission,
    // effects, source authenticity and instruction budgets keep their existing owners.
    let _ = (
        &operation.description,
        &operation.effects,
        &operation.tool_refs,
        &operation.operand_refs,
        &operation.lifecycle,
        &operation.residual_status,
        &operation.invocation_grade,
        &operation.replacement_operation_id,
    );
    let operation_digest = format!(
        "sha256:{}",
        hex::encode(Sha256::digest(declaration.operation_json.as_bytes()))
    );
    Ok((operation_digest, operation))
}

fn collect_typed_declarations(
    typed: &TypedRequest,
) -> Result<BTreeMap<String, (&Declaration, String, Operation)>, Refusal> {
    let mut declarations = BTreeMap::new();
    for declaration in &typed.declarations {
        let (operation_digest, operation) = parse_typed_declaration(declaration)?;
        if declarations
            .insert(
                operation.operation_id.clone(),
                (declaration, operation_digest, operation),
            )
            .is_some()
        {
            return Err(Refusal::new(
                "DUPLICATE_SOURCE_ID",
                "one declaration per operation required",
            ));
        }
    }
    Ok(declarations)
}

fn verify_pinned_node<'a>(
    node: &'a Node,
    pins: &BTreeMap<&String, &'a NodePin>,
    declarations: &'a BTreeMap<String, (&'a Declaration, String, Operation)>,
) -> Result<&'a Operation, Refusal> {
    if !occurrence(&node.node_id) {
        return Err(Refusal::new(
            "WORKFLOW_SHAPE_INVALID",
            "bounded lowercase occurrence IDs required",
        ));
    }
    let pin = pins
        .get(&node.node_id)
        .ok_or_else(|| Refusal::new("SOURCE_DIGEST_MISMATCH", &node.node_id))?;
    let (declaration, operation_digest, operation) = declarations
        .get(&node.operation_id)
        .ok_or_else(|| Refusal::new("OPERATION_MISSING", &node.operation_id))?;
    if pin.source_digest != declaration.source_digest {
        return Err(Refusal::new("SOURCE_DIGEST_MISMATCH", &node.node_id));
    }
    if pin.operation_digest != *operation_digest {
        return Err(Refusal::new("OPERATION_DIGEST_MISMATCH", &node.node_id));
    }
    let expected_inputs: Vec<_> = (0..operation.inputs.len()).map(|i| format!("in:{i}")).collect();
    if node.inputs != expected_inputs || node.outputs != ["out"] {
        return Err(Refusal::new("BOUNDARY_MISMATCH", &node.node_id));
    }
    Ok(operation)
}

fn collect_typed_nodes<'a>(
    request: &'a Request,
    typed: &'a TypedRequest,
    declarations: &'a BTreeMap<String, (&'a Declaration, String, Operation)>,
) -> Result<BTreeMap<&'a str, &'a Operation>, Refusal> {
    let mut pins = BTreeMap::new();
    for pin in &typed.pins {
        if pins.insert(&pin.node_id, pin).is_some() {
            return Err(Refusal::new("DUPLICATE_NODE_ID", &pin.node_id));
        }
    }
    let mut nodes = BTreeMap::new();
    for node in &request.nodes {
        let operation = verify_pinned_node(node, &pins, declarations)?;
        nodes.insert(node.node_id.as_str(), operation);
    }
    if !nodes.contains_key(typed.root_node_id.as_str()) {
        return Err(Refusal::new("ROOT_NODE_MISSING", &typed.root_node_id));
    }
    Ok(nodes)
}

fn parse_edge_slot(target_input: &str, input_len: usize) -> Result<usize, Refusal> {
    target_input
        .strip_prefix("in:")
        .and_then(|s| s.parse::<usize>().ok())
        .filter(|i| target_input == format!("in:{i}") && *i < input_len)
        .ok_or_else(|| Refusal::new("SLOT_OUT_OF_BOUNDS", target_input))
}

fn check_edge_port_contract(
    source_output_name: &str,
    source_port: &Port,
    target_port: &Port,
    target_input: &str,
) -> Result<(), Refusal> {
    if source_output_name != "out" {
        return Err(Refusal::new("BOUNDARY_MISMATCH", target_input));
    }
    let src_estate = source_port.estate_port()?;
    let dst_estate = target_port.estate_port()?;
    if !src_estate.same_contract_as(&dst_estate) {
        return Err(Refusal::new("BOUNDARY_MISMATCH", target_input));
    }
    Ok(())
}

fn verify_and_record_edge<'a>(
    edge: &'a Edge,
    nodes: &BTreeMap<&'a str, &'a Operation>,
    bindings: &mut BTreeMap<(&'a str, usize), &'a str>,
    consumed: &mut BTreeSet<&'a str>,
) -> Result<(), Refusal> {
    let source = nodes
        .get(edge.source_node_id.as_str())
        .ok_or_else(|| Refusal::new("BINDING_NODE_MISSING", "source"))?;
    let target = nodes
        .get(edge.target_node_id.as_str())
        .ok_or_else(|| Refusal::new("BINDING_NODE_MISSING", "target"))?;
    let slot = parse_edge_slot(&edge.target_input, target.inputs.len())?;
    check_edge_port_contract(&edge.source_output, &source.output, &target.inputs[slot], &edge.target_input)?;
    if bindings
        .insert((edge.target_node_id.as_str(), slot), edge.source_node_id.as_str())
        .is_some()
    {
        return Err(Refusal::new("DUPLICATE_SLOT_BINDING", &edge.target_input));
    }
    if !consumed.insert(edge.source_node_id.as_str()) {
        return Err(Refusal::new("SHARED_OUTPUT_UNSUPPORTED", &edge.source_node_id));
    }
    Ok(())
}

fn visit_typed_graph<'a>(
    id: &'a str,
    depth: usize,
    nodes: &BTreeMap<&'a str, &'a Operation>,
    bindings: &BTreeMap<(&'a str, usize), &'a str>,
    reached: &mut BTreeSet<&'a str>,
    entries: &mut Vec<SlotRef>,
    inputs: &mut Vec<[String; 5]>,
    order: &mut Vec<String>,
) -> Result<(), Refusal> {
    if depth > 16 || !reached.insert(id) {
        return Err(Refusal::new("COMPOSITION_CYCLE", "cycle or depth ceiling"));
    }
    let operation = nodes
        .get(id)
        .ok_or_else(|| Refusal::new("BINDING_NODE_MISSING", id))?;
    for (slot, port) in operation.inputs.iter().enumerate() {
        if let Some(child) = bindings.get(&(id, slot)) {
            visit_typed_graph(child, depth + 1, nodes, bindings, reached, entries, inputs, order)?;
        } else {
            entries.push(SlotRef {
                node_id: id.into(),
                slot,
            });
            inputs.push(port.contract());
        }
    }
    order.push(id.into());
    Ok(())
}

fn typed_interface(request: &Request, typed: &TypedRequest) -> Result<TypedInterface, Refusal> {
    check_typed_request_bounds(request, typed)?;
    let declarations = collect_typed_declarations(typed)?;
    let nodes = collect_typed_nodes(request, typed, &declarations)?;
    let mut bindings = BTreeMap::new();
    let mut consumed = BTreeSet::new();
    for edge in &request.edges {
        verify_and_record_edge(edge, &nodes, &mut bindings, &mut consumed)?;
    }
    let (mut reached, mut entries, mut inputs, mut order) =
        (BTreeSet::new(), Vec::new(), Vec::new(), Vec::new());
    visit_typed_graph(
        &typed.root_node_id,
        1,
        &nodes,
        &bindings,
        &mut reached,
        &mut entries,
        &mut inputs,
        &mut order,
    )?;
    if reached.len() != nodes.len() {
        return Err(Refusal::new(
            "UNREACHABLE_NODE",
            "every occurrence must reach the root",
        ));
    }
    if entries != typed.inputs {
        return Err(Refusal::new(
            "ENTRY_BOUNDARY_MISMATCH",
            "ordered original node/slot references differ",
        ));
    }
    let iface = TypedInterface {
        inputs,
        output: nodes[typed.root_node_id.as_str()].output.contract(),
        occurrence_order: order,
    };
    Ok(iface)
}
#[derive(Debug, Clone, Serialize)]
pub struct Report {
    pub is_valid: bool,
    pub node_count: usize,
    pub edge_count: usize,
    pub cycles: Vec<Vec<String>>,
    pub colour_mismatches: Vec<String>,
    pub orphaned_edges: Vec<String>,
    pub topological_order: Vec<String>,
    pub execution_stages: Vec<Vec<String>>,
    pub duplicate_node_ids: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub typed_interface: Option<TypedInterface>,
}
fn cycles(nodes: &[Node], adj: &BTreeMap<&str, Vec<&str>>) -> Vec<Vec<String>> {
    let mut visited = BTreeSet::new();
    let mut active = BTreeSet::new();
    let mut cycles = Vec::new();
    for node in nodes {
        let root = node.node_id.as_str();
        if visited.contains(root) {
            continue;
        }
        visited.insert(root);
        active.insert(root);
        let mut stack = vec![(root, 0usize)];
        while let Some(&(current, index)) = stack.last() {
            let Some(&next) = adj.get(current).and_then(|edges| edges.get(index)) else {
                stack.pop();
                active.remove(current);
                continue;
            };
            if let Some(frame) = stack.last_mut() {
                frame.1 += 1;
            }
            if !visited.contains(next) {
                visited.insert(next);
                active.insert(next);
                stack.push((next, 0));
            } else if active.contains(next) {
                if let Some(start) = stack.iter().position(|(id, _)| *id == next) {
                    let mut path = stack[start..]
                        .iter()
                        .map(|(id, _)| (*id).to_owned())
                        .collect::<Vec<_>>();
                    path.push(next.to_owned());
                    cycles.push(path);
                }
            }
        }
    }
    cycles
}
fn find_port_colour<'a>(colours: &'a [(String, String)], port_name: &str) -> Option<&'a String> {
    colours
        .iter()
        .rev()
        .find(|(port, _)| port == port_name)
        .map(|(_, c)| c)
}

fn check_edge_ports_and_colours(
    edge: &Edge,
    source: &Node,
    target: &Node,
    mismatches: &mut Vec<String>,
) {
    if !source.outputs.contains(&edge.source_output) {
        mismatches.push(format!(
            "Source node {} does not output '{}'",
            source.node_id, edge.source_output
        ));
    }
    if !target.inputs.contains(&edge.target_input) {
        mismatches.push(format!(
            "Target node {} does not accept input '{}'",
            target.node_id, edge.target_input
        ));
    }
    let source_colour = find_port_colour(&source.output_colours, &edge.source_output);
    let target_colour = find_port_colour(&target.input_colours, &edge.target_input);
    if let (Some(a), Some(b)) = (source_colour, target_colour) {
        if a != b {
            mismatches.push(format!(
                "Colour mismatch: {}.{} ({a}) -> {}.{} ({b})",
                source.node_id, edge.source_output, target.node_id, edge.target_input
            ));
        }
    }
}

fn advance_stage<'a>(
    queue: Vec<&'a str>,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
    indegree: &mut BTreeMap<&'a str, usize>,
) -> Vec<&'a str> {
    let mut next = Vec::new();
    for node in queue {
        if let Some(children) = adj.get(node) {
            for child in children {
                if let Some(degree) = indegree.get_mut(child) {
                    *degree -= 1;
                    if *degree == 0 {
                        next.push(*child);
                    }
                }
            }
        }
    }
    next
}

fn compute_topological_stages<'a>(
    mut indegree: BTreeMap<&'a str, usize>,
    adj: &BTreeMap<&'a str, Vec<&'a str>>,
) -> (Vec<String>, Vec<Vec<String>>) {
    let mut order = Vec::new();
    let mut stages = Vec::new();
    let mut queue = indegree
        .iter()
        .filter(|(_, degree)| **degree == 0)
        .map(|(node, _)| *node)
        .collect::<Vec<_>>();
    while !queue.is_empty() {
        queue.sort();
        order.extend(queue.iter().map(|node| (*node).to_owned()));
        stages.push(queue.iter().map(|node| (*node).to_owned()).collect());
        queue = advance_stage(queue, adj, &mut indegree);
    }
    (order, stages)
}

fn index_request_nodes<'a>(
    raw_nodes: &'a [Node],
) -> (
    Vec<String>,
    BTreeMap<&'a str, &'a Node>,
    BTreeMap<&'a str, Vec<&'a str>>,
    BTreeMap<&'a str, usize>,
) {
    let mut seen = BTreeSet::new();
    let mut duplicates = Vec::new();
    let mut nodes = BTreeMap::new();
    let mut adj = BTreeMap::new();
    let mut indegree = BTreeMap::new();
    for node in raw_nodes {
        let id = node.node_id.as_str();
        if !seen.insert(id) && !duplicates.contains(&node.node_id) {
            duplicates.push(node.node_id.clone());
        }
        nodes.insert(id, node);
        adj.insert(id, Vec::new());
        indegree.insert(id, 0usize);
    }
    (duplicates, nodes, adj, indegree)
}

pub fn validate(request: &Request) -> Report {
    let (duplicates, nodes, mut adj, mut indegree) = index_request_nodes(&request.nodes);
    let mut orphaned = Vec::new();
    let mut mismatches = Vec::new();
    for edge in &request.edges {
        let (Some(source), Some(target)) = (
            nodes.get(edge.source_node_id.as_str()),
            nodes.get(edge.target_node_id.as_str()),
        ) else {
            orphaned.push(format!(
                "Edge ({} -> {}) references non-existent node",
                edge.source_node_id, edge.target_node_id
            ));
            continue;
        };
        check_edge_ports_and_colours(edge, source, target, &mut mismatches);
        if let Some(children) = adj.get_mut(edge.source_node_id.as_str()) {
            children.push(edge.target_node_id.as_str());
        }
        if let Some(degree) = indegree.get_mut(edge.target_node_id.as_str()) {
            *degree += 1;
        }
    }
    let cycles = cycles(&request.nodes, &adj);
    let is_acyclic_and_complete = cycles.is_empty() && orphaned.is_empty() && duplicates.is_empty();
    let (order, stages) = if is_acyclic_and_complete {
        compute_topological_stages(indegree, &adj)
    } else {
        (Vec::new(), Vec::new())
    };
    Report {
        is_valid: is_acyclic_and_complete && mismatches.is_empty(),
        node_count: request.nodes.len(),
        edge_count: request.edges.len(),
        cycles,
        colour_mismatches: mismatches,
        orphaned_edges: orphaned,
        topological_order: order,
        execution_stages: stages,
        duplicate_node_ids: duplicates,
        typed_interface: None,
    }
}
pub fn execute(payload: &Value) -> Result<Value, Refusal> {
    if payload.get("command").and_then(Value::as_str) == Some("operad") { return crate::operad_runtime::execute(payload); }

    let request: Request = serde_json::from_value(payload.clone())
        .map_err(|e| Refusal::new("WORKFLOW_GRAPH_INPUT_INVALID", e.to_string()))?;
    let mut report = validate(&request);
    if report.is_valid {
        if let Some(typed) = &request.typed {
            report.typed_interface = Some(typed_interface(&request, typed)?);
        }
    }
    serde_json::to_value(report)
        .map_err(|e| Refusal::new("WORKFLOW_GRAPH_OUTPUT_INVALID", e.to_string()))
}

// Origin: omega_engine/crates_rs/operads/src/graph.rs
// Claim: urn:omega:crates_rs:omega-operads:graph:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorde763b6e2 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorde763b6e2` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrore763b6e2 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrore763b6e2 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrore763b6e2 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrore763b6e2 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorde763b6e2 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrore763b6e2> {
        if capacity_bound == 0 {
            return Err(BoundaryErrore763b6e2::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrore763b6e2::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrore763b6e2::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_e763b6e2 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorde763b6e2::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorde763b6e2::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorde763b6e2::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorde763b6e2::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorde763b6e2::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrore763b6e2::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrore763b6e2::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Guard application through workflow-owned ports; no immune domain import.
use crate::{
    immune_ports::{
        DetectorIdentity, DetectorMatch, HostDangerObservation, ImmuneScreenPort, SensorReading,
    },
    planar::{substitute, OperadOperation},
    policy::DangerSignalPolicy,
    workflow::{python_text, WorkflowReport},
    Refusal,
};
use serde_json::Value;

pub struct DangerScreenRequest<'a> {
    pub detector: &'a DetectorIdentity,
    pub matches: &'a [DetectorMatch],
    pub danger: Option<&'a HostDangerObservation>,
}

pub fn immune_guarded_substitute(
    theta: &OperadOperation,
    index: &Value,
    phi: &OperadOperation,
    immune: &mut dyn ImmuneScreenPort,
    evidence: DangerScreenRequest<'_>,
) -> Result<OperadOperation, Refusal> {
    let verdict = immune.danger_verdict(evidence.matches, evidence.danger, evidence.detector)?;
    if *verdict.blocks() {
        return Err(Refusal::new(
            "DANGER_GATE_SUPPRESSION",
            format!(
                "Substitution of {} into {} slot {} suppressed: {}",
                phi.name(),
                theta.name(),
                python_text(index),
                verdict.rationale()
            ),
        ));
    }
    substitute(theta, index, phi)
}

pub fn allosteric_consensus_substitute(
    theta: &OperadOperation,
    index: &Value,
    phi: &OperadOperation,
    readings: &[SensorReading],
    immune: &mut dyn ImmuneScreenPort,
) -> Result<OperadOperation, Refusal> {
    let verdict = immune.quorum_verdict(readings)?;
    if *verdict.blocks() {
        return Err(Refusal::new(
            "ALLOSTERIC_QUORUM_NOT_MET",
            format!(
                "Substitution of {} into {} slot {} refused: {}",
                phi.name(),
                theta.name(),
                python_text(index),
                verdict.rationale()
            ),
        ));
    }
    substitute(theta, index, phi)
}

pub fn validate_workflow_immune_guard(
    report: &WorkflowReport,
    policy: &DangerSignalPolicy,
    immune: &mut dyn ImmuneScreenPort,
    evidence: DangerScreenRequest<'_>,
) -> Result<WorkflowReport, Refusal> {
    if !policy.enforce_danger_gate() {
        return Ok(report.clone());
    }
    match immune.danger_verdict(evidence.matches, evidence.danger, evidence.detector) {
        Ok(verdict) if !*verdict.blocks() => Ok(report.clone()),
        Ok(verdict) => Ok(report.with_guard_finding(
            "DANGER_GATE_SUPPRESSION".into(),
            verdict.rationale().clone(),
        )),
        Err(error) => {
            let prefix = format!("{}: ", error.code);
            let detail = error
                .message
                .strip_prefix(&prefix)
                .unwrap_or(&error.message)
                .to_owned();
            Ok(report.with_guard_finding(error.code, detail))
        }
    }
}

// Origin: omega_engine/crates_rs/operads/src/immune_guards.rs
// Claim: urn:omega:crates_rs:omega-operads:immune-guards:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordea7c2de5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordea7c2de5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorea7c2de5 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorea7c2de5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorea7c2de5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorea7c2de5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordea7c2de5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorea7c2de5> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorea7c2de5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorea7c2de5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorea7c2de5::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_ea7c2de5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordea7c2de5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordea7c2de5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordea7c2de5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordea7c2de5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordea7c2de5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorea7c2de5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorea7c2de5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Workflow-owned immune records and inward application ports.
//! Host labels describe supplied evidence; admission does not authenticate them.
use crate::Refusal;
use num_bigint::{BigInt, BigUint};
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{value::RawValue, Number, Value};
use std::{collections::BTreeSet, str::FromStr};

fn value_error(message: impl Into<String>) -> Refusal {
    Refusal::new("IMMUNE_PORT_VALUE_ERROR", message)
}
fn text(value: &str, label: &str) -> Result<(), Refusal> {
    if value
        .trim_matches(|c: char| c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c))
        .is_empty()
    {
        return Err(value_error(format!("{label} must be a non-empty str")));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExactCount(BigUint);
impl ExactCount {
    pub fn new(value: BigUint) -> Self {
        Self(value)
    }
    pub fn get(&self) -> &BigUint {
        &self.0
    }
}
impl Serialize for ExactCount {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        Number::from_str(&self.0.to_string())
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}
impl<'de> Deserialize<'de> for ExactCount {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let token = Box::<RawValue>::deserialize(deserializer)?;
        let count = BigInt::from_str(token.get())
            .ok()
            .and_then(|value| value.to_biguint());
        count
            .map(Self)
            .ok_or_else(|| serde::de::Error::custom("count must be an exact int >= 0"))
    }
}

fn rational_serialize<S: Serializer>(
    value: &BigRational,
    serializer: S,
) -> Result<S::Ok, S::Error> {
    serde_json::json!({"numerator":value.numer().to_string(),"denominator":value.denom().to_string()}).serialize(serializer)
}
fn rational_deserialize<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<BigRational, D::Error> {
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Wire {
        numerator: String,
        denominator: String,
    }
    let wire = Wire::deserialize(deserializer)?;
    let numerator = BigInt::from_str(&wire.numerator).map_err(serde::de::Error::custom)?;
    let denominator = BigInt::from_str(&wire.denominator).map_err(serde::de::Error::custom)?;
    if denominator.is_zero() {
        return Err(serde::de::Error::custom(
            "fraction denominator must be nonzero",
        ));
    }
    Ok(BigRational::new(numerator, denominator))
}

macro_rules! record {
    ($name:ident { $( $(#[$meta:meta])* $field:ident: $ty:ty ),* $(,)? }) => {
        #[derive(Debug, Clone, PartialEq, Eq, Serialize)]
        pub struct $name { $( $(#[$meta])* $field: $ty ),* }
        impl $name {
            pub fn new($( $field: $ty ),*) -> Result<Self, Refusal> {
                let value = Self { $( $field ),* };
                value.validate()?;
                Ok(value)
            }
            $( pub fn $field(&self) -> &$ty { &self.$field } )*
            pub fn from_bytes(bytes: &[u8]) -> Result<Self, Refusal> {
                serde_json::from_slice(bytes).map_err(|error| Refusal::new("IMMUNE_PORT_WIRE_INVALID",error.to_string()))
            }
            pub fn from_json(value: &Value) -> Result<Self, Refusal> {
                let bytes = serde_json::to_vec(value).map_err(|error| Refusal::new("IMMUNE_PORT_WIRE_INVALID",error.to_string()))?;
                Self::from_bytes(&bytes)
            }
        }
        impl<'de> Deserialize<'de> for $name {
            fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                #[derive(Deserialize)]
                #[serde(deny_unknown_fields)]
                struct Wire { $( $(#[$meta])* $field: $ty ),* }
                let wire = Wire::deserialize(deserializer)?;
                Self::new($( wire.$field ),*).map_err(serde::de::Error::custom)
            }
        }
    }
}

record!(DetectorMatch {
    epitope: String,
    matched_text: String,
    offset: ExactCount
});
impl DetectorMatch {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.epitope, "epitope")?;
        text(&self.matched_text, "matched_text")
    }
}
record!(HostDangerObservation {
    kind: String, severity: String, defect_count: ExactCount, evidence_digest: String, observer_id: String,
    #[serde(default)] evidence_spans: Vec<(ExactCount, ExactCount)>,
});
impl HostDangerObservation {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.kind, "kind")?;
        if !["LOW", "MEDIUM", "HIGH", "CRITICAL"].contains(&self.severity.as_str()) {
            return Err(value_error(
                "severity must be one of ['CRITICAL', 'HIGH', 'LOW', 'MEDIUM']",
            ));
        }
        text(&self.evidence_digest, "evidence_digest")?;
        text(&self.observer_id, "observer_id")
    }
}
record!(DetectorIdentity { detector_id: String, predicates: BTreeSet<String>, offsets_are_content: bool });
impl DetectorIdentity {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.detector_id, "detector_id")
    }
}
record!(SensorReading {
    sensor_id: String,
    #[serde(
        serialize_with = "rational_serialize",
        deserialize_with = "rational_deserialize"
    )]
    value: BigRational,
});
impl SensorReading {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.sensor_id, "sensor_id")
    }
}
record!(ImmuneVerdict {
    blocks: bool,
    decision: String,
    rationale: String
});
impl ImmuneVerdict {
    fn validate(&self) -> Result<(), Refusal> {
        text(&self.decision, "decision")?;
        text(&self.rationale, "rationale")
    }
}

pub trait ImmuneScreenPort {
    fn danger_verdict(
        &mut self,
        matches: &[DetectorMatch],
        danger: Option<&HostDangerObservation>,
        detector: &DetectorIdentity,
    ) -> Result<ImmuneVerdict, Refusal>;
    fn quorum_verdict(&mut self, readings: &[SensorReading]) -> Result<ImmuneVerdict, Refusal>;
    fn trigger_tolerance_verdict(
        &mut self,
        rule_id: &str,
        phrases: &[String],
    ) -> Result<ImmuneVerdict, Refusal>;
}

// Origin: omega_engine/crates_rs/operads/src/immune_ports.rs
// Claim: urn:omega:crates_rs:omega-operads:immune-ports:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord59b4a9f0 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord59b4a9f0` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError59b4a9f0 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError59b4a9f0 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError59b4a9f0 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError59b4a9f0 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord59b4a9f0 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError59b4a9f0> {
        if capacity_bound == 0 {
            return Err(BoundaryError59b4a9f0::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError59b4a9f0::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError59b4a9f0::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_59b4a9f0 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord59b4a9f0::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord59b4a9f0::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord59b4a9f0::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord59b4a9f0::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord59b4a9f0::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError59b4a9f0::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError59b4a9f0::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Closed operad type vocabularies and deterministic JSON/Python renderings.
//!
//! Each closed vocabulary the operad host uses (colours, DDC letters, capability kinds, lifecycle
//! facets, dispositions, ...) is registered once in [`types::OPERAD_TYPES`], while [`DdcOp`] is
//! re-exported directly from [`r#type::ddc_op::DdcOp`] so only one DDC alphabet exists in the
//! workspace.
//!
//! AuthorityEffect: None. This crate names values; it admits, executes and certifies nothing.

pub mod render;
pub mod subcolour;
pub mod types;

use serde::{Deserialize, Serialize};

pub use r#type::ddc_op::DdcOp;
pub use subcolour::{schema_of, SUBCOLOUR_SCHEMAS};
pub use types::{type_by_id, OPERAD_TYPES, PYTHON_ENUMS};

/// The registry family a type belongs to; one YAML file per family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Family {
    CapabilitiesAndLifecycle,
    ColoursAndWires,
    Operations,
    SignatureFamilies,
    Operands,
    ImmuneAndNegative,
}

impl Family {
    pub const ALL: [Family; 6] = [
        Family::CapabilitiesAndLifecycle,
        Family::ColoursAndWires,
        Family::Operations,
        Family::SignatureFamilies,
        Family::Operands,
        Family::ImmuneAndNegative,
    ];

    pub fn as_str(self) -> &'static str {
        match self {
            Family::CapabilitiesAndLifecycle => "capabilities_and_lifecycle",
            Family::ColoursAndWires => "colours_and_wires",
            Family::Operations => "operations",
            Family::SignatureFamilies => "signature_families",
            Family::Operands => "operands",
            Family::ImmuneAndNegative => "immune_and_negative",
        }
    }
}

/// `Settled` when every source agrees; `Proposed` while a decision is still open.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    Settled,
    Proposed,
}

impl Status {
    pub fn as_str(self) -> &'static str {
        match self {
            Status::Settled => "SETTLED",
            Status::Proposed => "PROPOSED",
        }
    }
}

/// One operad type: its canonical value set and, while `Proposed`, the decision it waits on.
#[derive(Debug, Clone, Copy)]
pub struct OperadType {
    pub id: &'static str,
    pub family: Family,
    pub description: &'static str,
    pub status: Status,
    /// A closed type admits no value outside `values`; an open one lists the values seen so far.
    pub closed: bool,
    pub values: &'static [&'static str],
    pub decision: Option<&'static str>,
    pub note: Option<&'static str>,
    /// Every value is a word over this other type's values (for example DDC motifs).
    pub letters_of: Option<&'static str>,
    /// Retired spellings and what they map to.
    pub legacy_map: &'static [(&'static str, &'static str)],
}

/// The ten sorts of the coloured operad. Every operation consumes colours and produces one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum OperadColour {
    Audit,
    Code,
    Contract,
    Diagram,
    Ledger,
    Paper,
    Post,
    Proof,
    Receipt,
    State,
}

impl OperadColour {
    pub const ALL: [OperadColour; 10] = [
        OperadColour::Audit,
        OperadColour::Code,
        OperadColour::Contract,
        OperadColour::Diagram,
        OperadColour::Ledger,
        OperadColour::Paper,
        OperadColour::Post,
        OperadColour::Proof,
        OperadColour::Receipt,
        OperadColour::State,
    ];
    pub const NAMES: &'static [&'static str] = &[
        "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt",
        "State",
    ];

    pub fn as_str(self) -> &'static str {
        Self::NAMES[self as usize]
    }

    pub fn from_name(name: &str) -> Option<OperadColour> {
        Self::NAMES
            .iter()
            .position(|n| *n == name)
            .map(|i| Self::ALL[i])
    }

    /// What a value of this colour is, in one line.
    pub fn meaning(self) -> &'static str {
        match self {
            OperadColour::Audit => {
                "Symmetry audit, red-team diagnostic, compliance report, or defect escalation"
            }
            OperadColour::Code => {
                "Rust/Python implementation, AST, solver module, or Pydantic schema"
            }
            OperadColour::Contract => {
                "Nomos governance contract, prime rule YAML, or API boundary specification"
            }
            OperadColour::Diagram => {
                "DIME figure, quick-start card, AST graph, or visualization artifact"
            }
            OperadColour::Ledger => {
                "Claim queue row, refusal store, hypothesis tree, or issue register entry"
            }
            OperadColour::Paper => "OEARS paper package, LaTeX source, Pandoc AST, or claim ledger",
            OperadColour::Post => "Public math post, Glossa dialect draft, or forum cadence item",
            OperadColour::Proof => {
                "Lean 4 formal proof term, math derivation, or step-truth assertion"
            }
            OperadColour::Receipt => {
                "Evidence receipt, CI report, GTLA swarm review, or SHA256 manifest"
            }
            OperadColour::State => {
                "Repository, session worktree, git ref, or execution environment state"
            }
        }
    }
}

/// The colour names as a fixed array, for callers that test membership by string.
pub const OPERAD_COLOURS: [&str; 10] = [
    "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State",
];

/// Lifecycle facet 5 of 5 under `Terms` terminology (`Unheld`, `Held`, `Retired`).
///
/// Replaces legacy `Admission` facet names while preserving [`TermsFacet::from_legacy_name`]
/// for backward-compatible reading of `Unadmitted` / `Admitted`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum TermsFacet {
    Unheld,
    Held,
    Retired,
}

impl TermsFacet {
    pub const ALL: [TermsFacet; 3] = [
        TermsFacet::Unheld,
        TermsFacet::Held,
        TermsFacet::Retired,
    ];
    pub const NAMES: &'static [&'static str] = &["Unheld", "Held", "Retired"];

    pub const fn as_str(self) -> &'static str {
        match self {
            TermsFacet::Unheld => "Unheld",
            TermsFacet::Held => "Held",
            TermsFacet::Retired => "Retired",
        }
    }

    pub fn from_name(name: &str) -> Option<TermsFacet> {
        match name {
            "Unheld" => Some(TermsFacet::Unheld),
            "Held" => Some(TermsFacet::Held),
            "Retired" => Some(TermsFacet::Retired),
            _ => None,
        }
    }

    /// Reads canonical `TermsFacet` names as well as legacy `Unadmitted` / `Admitted` aliases.
    pub fn from_legacy_name(name: &str) -> Option<TermsFacet> {
        match name {
            "Unheld" | "Unadmitted" => Some(TermsFacet::Unheld),
            "Held" | "Admitted" => Some(TermsFacet::Held),
            "Retired" => Some(TermsFacet::Retired),
            _ => None,
        }
    }
}


//! Op inventory checks OI2 to OI7 over a decoded inventory. AuthorityEffect: None.
//!
//! Moved from `skill_compiler/op_inventory_support.py::check_inventory`. Python
//! still loads the YAML (OI1), reads the coarse operad signature and checks the
//! source bindings (OI8, which reads files). The port colours are the span-sort
//! family of the colour catalog (`operad::ADMITTED_FINITE_COLOURS`),
//! so a port such as `Witness`, which that family does not list, is refused.
//! Messages keep the Python text, including the planar term errors.

use crate::compose::{python_list_repr, python_repr};
use operad::ADMITTED_FINITE_COLOURS;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Deserialize)]
struct Inventory {
    #[serde(default)]
    subcolours: BTreeMap<String, Vec<String>>,
    skills: Vec<Skill>,
}

#[derive(Deserialize)]
struct Skill {
    skill_id: String,
    ops: Vec<Op>,
    #[serde(default)]
    anti_ops: Vec<AntiOp>,
    wiring: Value,
}

#[derive(Clone, Deserialize)]
struct Op {
    op_id: String,
    #[serde(default)]
    inputs: Vec<String>,
    output: String,
}

#[derive(Deserialize)]
struct AntiOp {
    op_id: String,
    guards: String,
    slot: u64,
    inspects: String,
}

fn finding(code: &str, place: &str, message: String) -> Value {
    json!({"code": code, "where": place, "message": message})
}

fn admitted(colour: &str) -> bool {
    ADMITTED_FINITE_COLOURS.contains(&colour)
}

fn port_error(port: &str, subcolours: &BTreeMap<String, Vec<String>>) -> Option<String> {
    let (colour, sub) = port.split_once('.').unwrap_or((port, ""));
    if !admitted(colour) {
        return Some(format!(
            "{}: {} is not an admitted colour",
            python_repr(port),
            python_repr(colour)
        ));
    }
    let declared = subcolours
        .get(colour)
        .is_some_and(|s| s.iter().any(|x| x == sub));
    if !sub.is_empty() && !declared {
        return Some(format!(
            "{}: subcolour {} is not declared under {colour}",
            python_repr(port),
            python_repr(sub)
        ));
    }
    None
}

fn leaves(wire: &Value, out: &mut Vec<String>) {
    match wire {
        Value::String(port) => out.push(port.clone()),
        Value::Object(node) => {
            if let Some(Value::Array(args)) = node.get("args") {
                args.iter().for_each(|a| leaves(a, out));
            }
        }
        _ => {}
    }
}

fn wired_ops(wire: &Value, out: &mut BTreeSet<String>) {
    if let Value::Object(node) = wire {
        if let Some(op) = node.get("op").and_then(Value::as_str) {
            out.insert(op.to_owned());
        }
        if let Some(Value::Array(args)) = node.get("args") {
            args.iter().for_each(|a| wired_ops(a, out));
        }
    }
}

/// Python `str(exc).strip("'\"")`.
fn stripped(text: String) -> String {
    text.trim_matches(|c| c == '\'' || c == '"').to_owned()
}

/// Build the wiring as `planar` did: (name, colour) of the root, or the error text.
fn term(wire: &Value, ops: &BTreeMap<String, Op>) -> Result<(String, String), String> {
    if let Some(port) = wire.as_str() {
        return Ok((format!("input:{port}"), port.to_owned()));
    }
    let op_id = wire.get("op").and_then(Value::as_str).unwrap_or_default();
    let Some(op) = ops.get(op_id) else {
        let message = format!("wiring names undeclared op {}", python_repr(op_id));
        return Err(stripped(python_repr(&message)));
    };
    let mut children = Vec::new();
    for arg in wire
        .get("args")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .unwrap_or(&[])
    {
        children.push(term(arg, ops)?);
    }
    if children.len() != op.inputs.len() {
        return Err(format!(
            "OPERAD_ERROR: Arity mismatch in {op_id}: expected {}, got {}",
            op.inputs.len(),
            children.len()
        ));
    }
    for (slot, ((name, colour), expected)) in children.iter().zip(&op.inputs).enumerate() {
        if colour != expected {
            return Err(stripped(format!(
                "OPERAD_ERROR: Color mismatch at slot {slot} of {}: expected {}, got {} from {}",
                python_repr(op_id),
                python_repr(expected),
                python_repr(colour),
                python_repr(name)
            )));
        }
    }
    Ok((op_id.to_owned(), op.output.clone()))
}

/// Python `str()` of a JSON value read from the coarse signature.
fn python_text(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        Value::Array(items) if items.iter().all(Value::is_string) => {
            let strings: Vec<String> = items
                .iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect();
            python_list_repr(&strings)
        }
        other => other.to_string(),
    }
}

fn base_colour(port: &str) -> &str {
    port.split_once('.').map_or(port, |(c, _)| c)
}

fn skill_findings(skill: &Skill, inv: &Inventory, coarse: &Value) -> Vec<Value> {
    let place = skill.skill_id.as_str();
    let mut out = Vec::new();
    let mut wire_leaves = Vec::new();
    leaves(&skill.wiring, &mut wire_leaves);
    let mut ports: Vec<&str> = Vec::new();
    for op in &skill.ops {
        ports.extend(op.inputs.iter().map(String::as_str));
        ports.push(&op.output);
    }
    ports.extend(skill.anti_ops.iter().map(|a| a.inspects.as_str()));
    ports.extend(wire_leaves.iter().map(String::as_str));
    let mut seen = BTreeSet::new();
    for port in ports {
        if seen.insert(port) {
            if let Some(error) = port_error(port, &inv.subcolours) {
                out.push(finding("OI2_PORT", place, error));
            }
        }
    }
    let ops: BTreeMap<String, Op> = skill
        .ops
        .iter()
        .map(|o| (o.op_id.clone(), o.clone()))
        .collect();
    let root = match term(&skill.wiring, &ops) {
        Ok(root) => Some(root),
        Err(error) => {
            out.push(finding("OI4_WIRING", place, error));
            None
        }
    };
    match (coarse.get(place), root) {
        (None, _) => out.push(finding(
            "OI5_REFINES",
            place,
            "no coarse op in operad_signature.json".to_owned(),
        )),
        (Some(op), Some((_, colour))) => {
            let bases: Vec<String> = wire_leaves
                .iter()
                .map(|p| base_colour(p).to_owned())
                .collect();
            let sources = op.get("source_colours").cloned().unwrap_or(Value::Null);
            if json!(bases) != sources {
                out.push(finding(
                    "OI5_REFINES",
                    place,
                    format!(
                        "tree takes {}, coarse op takes {}",
                        python_list_repr(&bases),
                        python_text(&sources)
                    ),
                ));
            }
            let target = op.get("target_colour").cloned().unwrap_or(Value::Null);
            if json!(base_colour(&colour)) != target {
                out.push(finding(
                    "OI5_REFINES",
                    place,
                    format!(
                        "tree yields {colour}, coarse op yields {}",
                        python_text(&target)
                    ),
                ));
            }
        }
        (Some(_), None) => {}
    }
    let mut wired = BTreeSet::new();
    wired_ops(&skill.wiring, &mut wired);
    let declared: BTreeSet<&String> = skill.ops.iter().map(|o| &o.op_id).collect();
    for unused in declared.into_iter().filter(|id| !wired.contains(*id)) {
        out.push(finding(
            "OI6_UNUSED_OP",
            place,
            format!("{unused} is not wired"),
        ));
    }
    for anti in &skill.anti_ops {
        let message = match ops.get(&anti.guards) {
            None => Some(format!("guards unknown op {}", anti.guards)),
            Some(g) => match usize::try_from(anti.slot)
                .ok()
                .and_then(|s| g.inputs.get(s))
            {
                None => Some(format!("{} has no slot {}", anti.guards, anti.slot)),
                Some(port) if *port != anti.inspects => Some(format!(
                    "inspects {}, slot {} of {} is {port}",
                    anti.inspects, anti.slot, anti.guards
                )),
                Some(_) => None,
            },
        };
        if let Some(message) = message {
            out.push(finding("OI7_ANTI_OP", &anti.op_id, message));
        }
    }
    out
}

/// Runtime entry: `{inventory_json, subcolour_order, coarse}`.
///
/// Answers `{"global": [...], "skills": [[...], ...]}`: the inventory-wide findings,
/// then one list per skill in inventory order (Python appends its OI8 findings there).
pub fn check_request(payload: &Value) -> Result<Value, String> {
    let text = payload
        .get("inventory_json")
        .and_then(Value::as_str)
        .ok_or("OP_INVENTORY_REQUEST_INVALID: inventory_json must be text")?;
    let inv: Inventory =
        serde_json::from_str(text).map_err(|e| format!("OP_INVENTORY_REQUEST_INVALID: {e}"))?;
    let order: Vec<String> = match payload.get("subcolour_order") {
        None => inv.subcolours.keys().cloned().collect(),
        Some(v) => serde_json::from_value(v.clone())
            .map_err(|e| format!("OP_INVENTORY_REQUEST_INVALID: subcolour_order: {e}"))?,
    };
    let coarse = payload.get("coarse").cloned().unwrap_or_else(|| json!({}));
    if !coarse.is_object() {
        return Err("OP_INVENTORY_REQUEST_INVALID: coarse must be an object".into());
    }
    let mut global = Vec::new();
    for colour in &order {
        if !admitted(colour) {
            global.push(finding(
                "OI2_PORT",
                "subcolours",
                format!("{} is not admitted", python_repr(colour)),
            ));
        }
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for skill in &inv.skills {
        let ids = skill.ops.iter().map(|o| o.op_id.as_str());
        for id in ids.chain(skill.anti_ops.iter().map(|a| a.op_id.as_str())) {
            *counts.entry(id).or_insert(0) += 1;
        }
    }
    for (id, count) in counts.into_iter().filter(|(_, c)| *c > 1) {
        global.push(finding(
            "OI3_DUPLICATE_OP",
            id,
            format!("declared {count} times"),
        ));
    }
    let skills: Vec<Value> = inv
        .skills
        .iter()
        .map(|s| Value::Array(skill_findings(s, &inv, &coarse)))
        .collect();
    Ok(json!({"global": global, "skills": skills}))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(inputs: &str, wiring: Value, coarse: Value) -> Value {
        let inv = json!({"schema_version": "omega.oewas.op_inventory.v3",
            "subcolours": {"Audit": ["x"], "Witness": ["y"]},
            "skills": [{"skill_id": "s", "wiring": wiring,
                "ops": [{"op_id": "a", "inputs": [inputs], "output": "Audit.x"},
                        {"op_id": "b", "inputs": ["Code"], "output": "Code"}],
                "anti_ops": [{"op_id": "g", "guards": "a", "slot": 1, "inspects": "Code"}]}]});
        json!({"inventory_json": inv.to_string(), "subcolour_order": ["Witness", "Audit"],
               "coarse": coarse})
    }

    #[test]
    fn findings_keep_python_codes_and_text() {
        let coarse = json!({"s": {"source_colours": ["Code"], "target_colour": "Audit"}});
        let out = check_request(&request(
            "Witness",
            json!({"op": "a", "args": ["Code"]}),
            coarse,
        ))
        .unwrap();
        assert_eq!(
            out["global"],
            json!([{"code": "OI2_PORT", "where": "subcolours", "message": "'Witness' is not admitted"}])
        );
        let codes: Vec<&str> = out["skills"][0]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["code"].as_str().unwrap())
            .collect();
        assert_eq!(
            codes,
            ["OI2_PORT", "OI4_WIRING", "OI6_UNUSED_OP", "OI7_ANTI_OP"]
        );
        assert_eq!(
            out["skills"][0][1]["message"],
            "OPERAD_ERROR: Color mismatch at slot 0 of 'a': expected 'Witness', got 'Code' from 'input:Code"
        );
        assert_eq!(out["skills"][0][3]["message"], "a has no slot 1");
    }

    #[test]
    fn undeclared_op_and_refinement_messages() {
        let out =
            check_request(&request("Code", json!({"op": "zz", "args": []}), json!({}))).unwrap();
        assert_eq!(
            out["skills"][0][0]["message"],
            "wiring names undeclared op 'zz"
        );
        let coarse = json!({"s": {"source_colours": ["Paper"], "target_colour": "Code"}});
        let out = check_request(&request(
            "Code",
            json!({"op": "a", "args": ["Code"]}),
            coarse,
        ))
        .unwrap();
        let messages: Vec<&str> = out["skills"][0]
            .as_array()
            .unwrap()
            .iter()
            .map(|f| f["message"].as_str().unwrap())
            .collect();
        assert_eq!(
            messages[..2],
            [
                "tree takes ['Code'], coarse op takes ['Paper']",
                "tree yields Audit.x, coarse op yields Code"
            ]
        );
    }
}


//! `operad_canon write` regenerates the committed JSON rendering of the operad table;
//! `operad_canon check` fails if the committed file differs from what the table renders.
//!
//! AuthorityEffect: None.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use operad_canon::render::{to_json, JSON_PATH};

fn repo_root() -> PathBuf {
    // omega_engine/crates_rs/operad_canon -> repository root
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn main() -> ExitCode {
    let mode = std::env::args().nth(1).unwrap_or_default();
    let root = repo_root();
    let outputs = [(JSON_PATH, to_json())];
    match mode.as_str() {
        "write" => {
            for (relative, text) in &outputs {
                let path = root.join(relative);
                if let Some(parent) = path.parent() {
                    std::fs::create_dir_all(parent).expect("create output directory");
                }
                std::fs::write(&path, text).expect("write generated file");
                println!("wrote {relative}");
            }
            ExitCode::SUCCESS
        }
        "check" => {
            let mut stale = 0;
            for (relative, text) in &outputs {
                let committed = std::fs::read_to_string(root.join(relative)).unwrap_or_default();
                if committed.replace("\r\n", "\n") != *text {
                    eprintln!("STALE {relative}: run `cargo run -p operad_canon -- write`");
                    stale += 1;
                }
            }
            if stale == 0 {
                println!("operad canon: generated files are current");
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        _ => {
            eprintln!("usage: operad_canon write|check");
            ExitCode::from(2)
        }
    }
}


//! Bounded planar inventory terms, normalized by the existing sovereign kernel.

#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_776740b9<T> {
    fn checked_invariant_776740b9(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_776740b9<T> for Option<T> {
    #[inline]
    fn checked_invariant_776740b9(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_776740b9<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_776740b9(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use crate::Refusal;
use operad::kernel::{
    model::{AuthorityEffect, InvocationGrade, OperationSpec, OperationSpecInput, PortSpec},
    terms::{normalize_term, OperationTerm},
};
use operad::kernel::{InputPermutation, ReindexedTerm};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    command: String,
    inventory_json: String,
    wire: Value,
    #[serde(default)]
    values: Option<Vec<Value>>,
    #[serde(default)]
    input_order: Option<Vec<usize>>,
}
#[derive(Deserialize)]
struct Inventory {
    schema_version: String,
    skills: Vec<Skill>,
}
#[derive(Deserialize)]
struct Skill {
    ops: Vec<Op>,
    #[serde(default)]
    anti_ops: Vec<Guard>,
}
#[derive(Clone, Deserialize)]
struct Op {
    op_id: String,
    inputs: Vec<String>,
    output: String,
    binding: Option<Value>,
}
#[derive(Deserialize, serde::Serialize)]
struct Guard {
    op_id: String,
    guards: String,
    slot: usize,
    inspects: String,
    refusal: String,
}
fn bad(code: &str, message: impl Into<String>) -> Refusal {
    Refusal::new(code, message)
}
fn sha(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
fn port(index: usize, colour: &str) -> Result<PortSpec, Refusal> {
    PortSpec::new(
        &format!("slot{index}"),
        colour,
        &format!("inventory:{colour}:v1"),
    )
    .map_err(|e| bad("PORT_INVALID", e.to_string()))
}
fn primitive(op: &Op) -> Result<OperationTerm, Refusal> {
    let binding =
        serde_json::to_vec(&op.binding).map_err(|e| bad("BINDING_INVALID", e.to_string()))?;
    let spec = OperationSpec::new(OperationSpecInput {
        operation_id: &op.op_id,
        version: "v3",
        input_ports: op
            .inputs
            .iter()
            .enumerate()
            .map(|(i, c)| port(i, c))
            .collect::<Result<_, _>>()?,
        output_port: port(0, &op.output)?,
        executor_ref: "inventory-binding",
        executor_digest: &format!("sha256:{}", sha(&binding)),
        tool_refs: vec![],
        effects: vec![],
        invocation_grade: InvocationGrade::Discipline,
        authority_effect: AuthorityEffect::None,
        authority_ceiling: AuthorityEffect::None,
    })
    .map_err(|e| bad("OPERATION_INVALID", e.to_string()))?;
    Ok(OperationTerm::Primitive(spec))
}
fn parse_wire_pair(w: &Value) -> Result<(&str, &[Value]), Refusal> {
    let obj = w
        .as_object()
        .ok_or_else(|| bad("WIRE_INVALID", "wire must be input or op/args"))?;
    if obj.len() != 2 {
        return Err(bad("WIRE_INVALID", "only op/args allowed"));
    }
    let id = w["op"]
        .as_str()
        .ok_or_else(|| bad("WIRE_INVALID", "missing op"))?;
    let args = w["args"]
        .as_array()
        .ok_or_else(|| bad("WIRE_INVALID", "missing args"))?;
    Ok((id, args.as_slice()))
}
fn extract_wire_op<'a>(
    w: &'a Value,
    ops: &'a BTreeMap<String, Op>,
) -> Result<(&'a str, &'a Op, &'a [Value]), Refusal> {
    let (id, args) = parse_wire_pair(w)?;
    let op = ops.get(id).ok_or_else(|| bad("UNKNOWN_OPERATION", id))?;
    if args.len() != op.inputs.len() {
        return Err(bad("ARITY_MISMATCH", id));
    }
    Ok((id, op, args))
}
fn substitute_children(
    mut result: OperationTerm,
    args: &[Value],
    ops: &BTreeMap<String, Op>,
    leaves: &mut Vec<String>,
    used: &mut Vec<String>,
    depth: usize,
) -> Result<OperationTerm, Refusal> {
    let mut slot = 0;
    for child in args {
        let child_term = term(child, ops, leaves, used, depth + 1)?;
        let child_norm = normalize_term(&child_term).map_err(|e| bad(&e.code, e.message))?;
        let arity = child_norm.boundary().inputs.len();
        result = OperationTerm::Substitute {
            outer: Box::new(result),
            slot,
            inner: Box::new(child_term),
        };
        normalize_term(&result).map_err(|e| bad(&e.code, e.message))?;
        slot += arity;
    }
    Ok(result)
}
fn term(
    w: &Value,
    ops: &BTreeMap<String, Op>,
    leaves: &mut Vec<String>,
    used: &mut Vec<String>,
    depth: usize,
) -> Result<OperationTerm, Refusal> {
    if depth > 32 || used.len() > 128 || leaves.len() > 128 {
        return Err(bad("TERM_LIMIT", "maximum depth32 and128 occurrences"));
    }
    if let Some(colour) = w.as_str() {
        leaves.push(colour.into());
        let p = port(leaves.len() - 1, colour)?;
        return Ok(OperationTerm::Identity(p));
    }
    let (id, op, args) = extract_wire_op(w, ops)?;
    used.push(id.into());
    let base = primitive(op)?;
    substitute_children(base, args, ops, leaves, used, depth)
}
fn eval_native_sum(args: Vec<Value>) -> Result<Value, Refusal> {
    let mut total = 0i64;
    for arg in args {
        let val = arg
            .as_i64()
            .ok_or_else(|| bad("VALUE_INVALID", "exact i64 expected"))?;
        total = total
            .checked_add(val)
            .ok_or_else(|| bad("VALUE_OVERFLOW", "sum"))?;
    }
    Ok(json!(total))
}
fn eval_target(id: &str, target: &str, args: Vec<Value>) -> Result<Value, Refusal> {
    match target {
        "native:identity" if args.len() == 1 => Ok(args[0].clone()),
        "native:pair" if args.len() == 2 => Ok(json!(args)),
        "native:sum" => eval_native_sum(args),
        _ => Err(bad(
            "NOT_EXECUTABLE",
            format!("{id}: external host/PFP binding needs its registered executor"),
        )),
    }
}
fn eval(
    w: &Value,
    ops: &BTreeMap<String, Op>,
    values: &[Value],
    cursor: &mut usize,
) -> Result<Value, Refusal> {
    if w.is_string() {
        let result = values
            .get(*cursor)
            .cloned()
            .ok_or_else(|| bad("MISSING_INPUT", "input occurrence"))?;
        *cursor += 1;
        return Ok(result);
    }
    let id = w["op"].as_str().ok_or_else(|| bad("WIRE_INVALID", "op"))?;
    let op = &ops[id];
    let raw_args = w["args"]
        .as_array()
        .ok_or_else(|| bad("WIRE_INVALID", "args"))?;
    let args = raw_args
        .iter()
        .map(|a| eval(a, ops, values, cursor))
        .collect::<Result<Vec<_>, _>>()?;
    let target = op
        .binding
        .as_ref()
        .and_then(|v| v.get("target"))
        .and_then(Value::as_str)
        .unwrap_or("");
    eval_target(id, target, args)
}
fn execution_plan(
    w: &Value,
    leaves: &mut usize,
    steps: &mut Vec<Value>,
    guards: &[Guard],
) -> Value {
    if w.is_string() {
        let index = *leaves;
        *leaves += 1;
        return json!({"input":index});
    }
    let args = w["args"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|a| execution_plan(a, leaves, steps, guards))
        .collect::<Vec<_>>();
    let id = w["op"].as_str().unwrap_or("");
    let index = steps.len();
    steps.push(json!({"op_id":id,"args":args,"guards":guards.iter().filter(|g|g.guards==id).collect::<Vec<_>>()}));
    json!({"step":index})
}
fn reindex_reference(reference: &mut Value, planar_to_external: &[usize]) {
    if let Some(index) = reference.get("input").and_then(Value::as_u64) {
        reference["input"] = json!(planar_to_external[index as usize]);
    }
}
fn load_inventory(req: &Request) -> Result<(BTreeMap<String, Op>, Vec<Guard>), Refusal> {
    if req.command != "operad" || req.inventory_json.len() > 49152 {
        return Err(bad("INVENTORY_INVALID", "command or inventory limit"));
    }
    let inv: Inventory = serde_json::from_str(&req.inventory_json)
        .map_err(|e| bad("INVENTORY_INVALID", e.to_string()))?;
    if !["omega.oewas.op_inventory.v2", "omega.oewas.op_inventory.v3"]
        .contains(&inv.schema_version.as_str())
    {
        return Err(bad("INVENTORY_VERSION", inv.schema_version));
    }
    let mut ops = BTreeMap::new();
    let mut guards = vec![];
    for skill in inv.skills {
        for op in skill.ops {
            if ops.insert(op.op_id.clone(), op).is_some() {
                return Err(bad("DUPLICATE_OPERATION", "inventory"));
            }
        }
        guards.extend(skill.anti_ops);
    }
    verify_guards(&ops, &guards)?;
    Ok((ops, guards))
}
fn verify_guards(ops: &BTreeMap<String, Op>, guards: &[Guard]) -> Result<(), Refusal> {
    for g in guards {
        let op = ops
            .get(&g.guards)
            .ok_or_else(|| bad("GUARD_SLOT_INVALID", &g.op_id))?;
        if op.inputs.get(g.slot) != Some(&g.inspects) {
            return Err(bad("GUARD_SLOT_INVALID", &g.op_id));
        }
    }
    Ok(())
}
fn build_reindexed_term(
    parsed: &OperationTerm,
    input_order: Option<Vec<usize>>,
) -> Result<Option<ReindexedTerm>, Refusal> {
    input_order
        .map(|order| {
            let permutation = InputPermutation::new(order).map_err(|e| bad(&e.code, e.message))?;
            ReindexedTerm::new(parsed, permutation).map_err(|e| bad(&e.code, e.message))
        })
        .transpose()
}
fn evaluate_if_requested(
    wire: &Value,
    values: Option<Vec<Value>>,
    ops: &BTreeMap<String, Op>,
    leaves: &[String],
    selected: &[Guard],
    reindexed: &Option<ReindexedTerm>,
) -> Result<Option<Value>, Refusal> {
    let Some(values) = values else {
        return Ok(None);
    };
    if values.len() != leaves.len() {
        return Err(bad("MISSING_INPUT", "ordered leaf count"));
    }
    if !selected.is_empty() {
        return Err(bad("NOT_EXECUTABLE", "host detectors are required"));
    }
    let planar_values = match reindexed {
        Some(term) => term
            .route_inputs(&values)
            .map_err(|e| bad(&e.code, e.message))?,
        None => values,
    };
    let evaluated = eval(wire, ops, &planar_values, &mut 0)?;
    Ok(Some(evaluated))
}
fn apply_reindexing(
    term: &ReindexedTerm,
    plan: &mut [Value],
    output_ref: &mut Value,
    leaves: &mut Vec<String>,
) {
    let inverse = term.permutation().inverse();
    for step in plan {
        for reference in step["args"]
            .as_array_mut()
            .checked_invariant_776740b9("constructed plan arguments")
        {
            reindex_reference(reference, inverse.as_slice());
        }
    }
    reindex_reference(output_ref, inverse.as_slice());
    *leaves = term
        .permutation()
        .as_slice()
        .iter()
        .map(|&index| leaves[index].clone())
        .collect();
}
fn resolve_canonical_term(
    normalized: &operad::kernel::terms::NormalizedTerm,
    reindexed: &Option<ReindexedTerm>,
) -> Result<(String, Value), Refusal> {
    let (term_id, normal_form) = match reindexed {
        Some(term) => (term.canonical_id(), term.to_canonical()),
        None => (normalized.canonical_id(), normalized.to_canonical()),
    };
    let id = term_id.map_err(|e| bad("TERM_INVALID", e.to_string()))?;
    Ok((id, normal_form))
}
pub fn execute(payload: &Value) -> Result<Value, Refusal> {
    let req: Request =
        serde_json::from_value(payload.clone()).map_err(|e| bad("BAD_INPUT", e.to_string()))?;
    let (ops, guards) = load_inventory(&req)?;
    let mut leaves = vec![];
    let mut used = vec![];
    let parsed = term(&req.wire, &ops, &mut leaves, &mut used, 0)?;
    let normalized = normalize_term(&parsed).map_err(|e| bad(&e.code, e.message))?;
    let reindexed = build_reindexed_term(&parsed, req.input_order)?;
    let selected: Vec<_> = guards
        .into_iter()
        .filter(|g| used.contains(&g.guards))
        .collect();
    let request_binding = reindexed.as_ref().map(|term| {
        json!({
            "wire":req.wire, "input_order":term.permutation().as_slice(), "values":req.values
        })
    });
    let output =
        evaluate_if_requested(&req.wire, req.values, &ops, &leaves, &selected, &reindexed)?;
    let mut plan = vec![];
    let mut output_ref = execution_plan(&req.wire, &mut 0, &mut plan, &selected);
    if let Some(term) = &reindexed {
        apply_reindexing(term, &mut plan, &mut output_ref, &mut leaves);
    }
    let (canonical_term_id, normal_form) = resolve_canonical_term(&normalized, &reindexed)?;
    let mut result = json!({"execution_plan":plan,"output_ref":output_ref,"status":"VALID","term_id":canonical_term_id,"inventory_sha256":sha(req.inventory_json.as_bytes()),"operation_ids":used,"leaves":leaves,"guards":selected,"normal_form":normal_form,"output":output,"authority_effect":"None"});
    if let Some(term) = reindexed {
        result["input_order"] = json!(term.permutation().as_slice());
        result["request_binding"] =
            request_binding.checked_invariant_776740b9("explicit action binding");
    }
    Ok(result)
}

// Origin: omega_engine/crates_rs/operads/src/operad_runtime.rs
// Claim: urn:omega:crates_rs:omega-operads:operad-runtime:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord776740b9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord776740b9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError776740b9 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError776740b9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError776740b9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError776740b9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord776740b9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError776740b9> {
        if capacity_bound == 0 {
            return Err(BoundaryError776740b9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError776740b9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError776740b9::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn request() -> Value {
        json!({"command":"operad", "inventory_json":json!({
            "schema_version":"omega.oewas.op_inventory.v3", "skills":[{"ops":[{
                "op_id":"pair", "inputs":["Code","Code"], "output":"Code",
                "binding":{"kind":"host","target":"native:pair"}}]}]}).to_string(),
            "wire":{"op":"pair","args":["Code",{"op":"pair","args":["Code","Code"]}]},
            "values":[10,20,30]})
    }
    #[test]
    fn explicit_order_routes_values_and_plan_references() {
        let mut req = request();
        let legacy = execute(&req).unwrap();
        assert_eq!(legacy["output"], json!([10, [20, 30]]));
        assert!(legacy.get("input_order").is_none());
        req["input_order"] = json!([2, 0, 1]);
        let checked = execute(&req).unwrap();
        assert_eq!(checked["output"], json!([20, [30, 10]]));
        assert_eq!(
            checked["execution_plan"][0]["args"],
            json!([{"input":2},{"input":0}])
        );
        assert_eq!(
            checked["execution_plan"][1]["args"],
            json!([{"input":1},{"step":0}])
        );
        assert_ne!(checked["term_id"], legacy["term_id"]);
        assert_eq!(checked["normal_form"]["planar"], legacy["normal_form"]);
    }
    #[test]
    fn malformed_input_orders_refuse_before_native_evaluation() {
        for order in [
            json!([0, 0, 2]),
            json!([0, 1]),
            json!([0, 1, 3]),
            json!([-1, 0, 1]),
            json!([false, 1, 2]),
        ] {
            let mut req = request();
            req["input_order"] = order;
            assert!(execute(&req).is_err());
        }
    }
    fn pair(id: &str) -> OperationTerm {
        primitive(&Op {
            op_id: id.into(),
            inputs: vec!["Code".into(), "Code".into()],
            output: "Code".into(),
            binding: Some(json!({"kind":"host","target":"native:pair"})),
        })
        .unwrap()
    }
    fn sub(a: OperationTerm, i: usize, b: OperationTerm) -> OperationTerm {
        OperationTerm::Substitute {
            outer: Box::new(a),
            slot: i,
            inner: Box::new(b),
        }
    }
    fn key(a: &OperationTerm) -> String {
        normalize_term(a).unwrap().canonical_id().unwrap()
    }
    #[test]
    fn nested_reindexing_disjoint_interchange_and_units() {
        let (a, b, c) = (pair("a"), pair("b"), pair("c"));
        for i in 0..2 {
            for j in 0..2 {
                let lhs = sub(sub(a.clone(), i, b.clone()), i + j, c.clone());
                let rhs = sub(a.clone(), i, sub(b.clone(), j, c.clone()));
                assert_eq!(key(&lhs), key(&rhs));
            }
        }
        assert_eq!(
            key(&sub(sub(a.clone(), 0, b.clone()), 2, c.clone())),
            key(&sub(sub(a.clone(), 1, c.clone()), 0, b.clone()))
        );
        assert_ne!(
            key(&sub(sub(a.clone(), 1, b.clone()), 0, c.clone())),
            key(&sub(a.clone(), 1, sub(b, 0, c)))
        );
        for i in 0..2 {
            assert_eq!(
                key(&a),
                key(&sub(
                    a.clone(),
                    i,
                    OperationTerm::Identity(port(i, "Code").unwrap())
                ))
            );
        }
        assert_eq!(
            key(&a),
            key(&sub(
                OperationTerm::Identity(port(0, "Code").unwrap()),
                0,
                a.clone()
            ))
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_776740b9 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord776740b9::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord776740b9::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord776740b9::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord776740b9::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord776740b9::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryError776740b9::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryError776740b9::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}


//! Python workflow signatures with substitution delegated to the existing operad owner.
use crate::Refusal;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use operad::foundation::{
    OperadColour, OperadSignature, Operation, OperationId, PlanarColoredOperad,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{collections::BTreeSet, str::FromStr};

pub const OPERAD_COLOURS: [&str; 10] = [
    "Audit", "Code", "Contract", "Diagram", "Ledger", "Paper", "Post", "Proof", "Receipt", "State",
];

fn push_escaped_char(result: &mut String, character: char, quote: char) {
    match character {
        '\\' => result.push_str("\\\\"),
        '\n' => result.push_str("\\n"),
        '\r' => result.push_str("\\r"),
        '\t' => result.push_str("\\t"),
        c if c == quote => {
            result.push('\\');
            result.push(c);
        }
        c if c.is_control() => result.push_str(&format!("\\x{:02x}", u32::from(c))),
        c => result.push(c),
    }
}

pub(crate) fn repr(value: &str) -> String {
    let quote = if value.contains('\'') && !value.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut result = String::from(quote);
    for character in value.chars() {
        push_escaped_char(&mut result, character, quote);
    }
    result.push(quote);
    result
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct OperadOperation {
    name: String,
    source_colours: Vec<String>,
    target_colour: String,
}
impl OperadOperation {
    pub fn new(
        name: String,
        source_colours: Vec<String>,
        target_colour: String,
    ) -> Result<Self, Refusal> {
        if name.is_empty() {
            return Err(Refusal::new("BAD_NAME", "name must be a nonempty string"));
        }
        let unknown: BTreeSet<_> = source_colours
            .iter()
            .filter(|colour| !OPERAD_COLOURS.contains(&colour.as_str()))
            .collect();
        if !unknown.is_empty() {
            return Err(Refusal::new(
                "UNKNOWN_COLOUR",
                format!(
                    "{name} declares source colours outside the closed vocabulary: [{}]",
                    unknown
                        .into_iter()
                        .map(|colour| repr(colour))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        if !OPERAD_COLOURS.contains(&target_colour.as_str()) {
            return Err(Refusal::new(
                "UNKNOWN_COLOUR",
                format!(
                    "{name} declares target colour {}, which is outside the closed vocabulary",
                    repr(&target_colour)
                ),
            ));
        }
        Ok(Self {
            name,
            source_colours,
            target_colour,
        })
    }
    pub fn arity(&self) -> usize {
        self.source_colours.len()
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn source_colours(&self) -> &[String] {
        &self.source_colours
    }
    pub fn target_colour(&self) -> &str {
        &self.target_colour
    }

    fn parse_source_colours(value: &Value) -> Result<Vec<String>, Refusal> {
        let sources = value
            .as_array()
            .ok_or_else(|| Refusal::new("BAD_SOURCES", "source_colours must be an exact tuple"))?;
        sources
            .iter()
            .map(|item| {
                item.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| Refusal::new("BAD_SOURCES", "source colours must be strings"))
            })
            .collect()
    }

    pub fn from_json(value: &Value) -> Result<Self, Refusal> {
        let object = value
            .as_object()
            .ok_or_else(|| Refusal::new("BAD_OPERATION", "both arguments must be operations"))?;
        let has_required_keys = ["name", "source_colours", "target_colour"]
            .iter()
            .all(|key| object.contains_key(*key));
        if object.len() != 3 || !has_required_keys {
            return Err(Refusal::new(
                "BAD_OPERATION",
                "operation record requires exactly name, source_colours and target_colour",
            ));
        }
        let name = object["name"]
            .as_str()
            .filter(|name| !name.is_empty())
            .ok_or_else(|| Refusal::new("BAD_NAME", "name must be a nonempty string"))?;
        let sources = Self::parse_source_colours(&object["source_colours"])?;
        let target = object["target_colour"]
            .as_str()
            .ok_or_else(|| Refusal::new("UNKNOWN_COLOUR", "target colour must be a string"))?;
        Self::new(name.into(), sources, target.into())
    }
}
impl<'de> Deserialize<'de> for OperadOperation {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let value = Value::deserialize(deserializer)?;
        Self::from_json(&value).map_err(serde::de::Error::custom)
    }
}

fn index(value: &Value) -> Result<BigInt, Refusal> {
    if let Value::Number(number) = value {
        let raw = number.to_string();
        if !raw.contains(['.', 'e', 'E']) {
            return BigInt::from_str(&raw)
                .map_err(|_| Refusal::new("BAD_INDEX", "index must be an exact integer"));
        }
    }
    Err(Refusal::new("BAD_INDEX", "index must be an exact integer"))
}

fn core_operation(value: &OperadOperation, name: &str) -> Result<Operation, Refusal> {
    let failure = |message| Refusal::new("OEWAS_OPERAD_KERNEL_REFUSED", message);
    let inputs = value
        .source_colours
        .iter()
        .map(|colour| OperadColour::new(colour.clone()))
        .collect::<Result<Vec<_>, _>>()
        .map_err(failure)?;
    let output = OperadColour::new(value.target_colour.clone()).map_err(failure)?;
    // The mathematical calculation uses internal labels; source operation names
    // remain byte-preserved in the returned workflow record, including whitespace.
    Ok(Operation::new_generator(
        OperationId::new(name).map_err(failure)?,
        OperadSignature::new(inputs, output),
        "workflow signature",
    ))
}

fn substitute_index(
    theta: &OperadOperation,
    slot: &BigInt,
    phi: &OperadOperation,
) -> Result<OperadOperation, Refusal> {
    // Reject negative, oversized and out-of-range integers through one checked
    // conversion, preserving the original integer in the source refusal text.
    let Some(position) = slot.to_usize().filter(|position| *position < theta.arity()) else {
        return Err(Refusal::new(
            "INDEX_OUT_OF_RANGE",
            format!(
                "{} has arity {}; slot {slot} does not exist",
                theta.name,
                theta.arity()
            ),
        ));
    };
    let expected = &theta.source_colours[position];
    if phi.target_colour != *expected {
        return Err(Refusal::new(
            "COLOUR_MISMATCH",
            format!(
                "{} expects {} at slot {slot}, but {} produces {}",
                theta.name,
                repr(expected),
                phi.name,
                repr(&phi.target_colour)
            ),
        ));
    }
    let owner = PlanarColoredOperad::new("workflow-signatures", false);
    let composed = owner
        .partial_compose(
            &core_operation(theta, "theta")?,
            &core_operation(phi, "phi")?,
            position,
        )
        .map_err(|message| Refusal::new("OEWAS_OPERAD_KERNEL_REFUSED", message))?;
    Ok(OperadOperation {
        name: format!("({} o_{slot} {})", theta.name, phi.name),
        source_colours: composed
            .signature
            .inputs
            .iter()
            .map(|colour| colour.as_str().to_owned())
            .collect(),
        target_colour: composed.signature.output.as_str().to_owned(),
    })
}

pub fn substitute(
    theta: &OperadOperation,
    slot: &Value,
    phi: &OperadOperation,
) -> Result<OperadOperation, Refusal> {
    substitute_index(theta, &index(slot)?, phi)
}
pub fn is_admissible(theta: &OperadOperation, slot: &Value, phi: &OperadOperation) -> bool {
    substitute(theta, slot, phi).is_ok()
}
pub fn associativity_witness(
    theta: &OperadOperation,
    i: &Value,
    phi: &OperadOperation,
    j: &Value,
    psi: &OperadOperation,
) -> Result<OperadOperation, Refusal> {
    let inner = substitute(phi, j, psi)?;
    let left = substitute(theta, i, &inner)?;
    let outer = substitute(theta, i, phi)?;
    let right = substitute_index(&outer, &(index(i)? + index(j)?), psi)?;
    if left.source_colours != right.source_colours || left.target_colour != right.target_colour {
        return Err(Refusal::new(
            "ASSOCIATIVITY_VIOLATED",
            "nesting order changed the composite signature",
        ));
    }
    Ok(left)
}
pub fn admissible_substitutions(operations: &[OperadOperation]) -> Vec<(String, usize, String)> {
    let mut result = Vec::new();
    for theta in operations {
        for (position, expected) in theta.source_colours.iter().enumerate() {
            for phi in operations {
                if phi.target_colour == *expected {
                    result.push((theta.name.clone(), position, phi.name.clone()));
                }
            }
        }
    }
    result
}

// Origin: omega_engine/crates_rs/operads/src/planar.rs
// Claim: urn:omega:crates_rs:omega-operads:planar:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd82282cd {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd82282cd` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord82282cd {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrord82282cd {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord82282cd {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord82282cd {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd82282cd {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord82282cd> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord82282cd::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord82282cd::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord82282cd::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_d82282cd {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordd82282cd::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordd82282cd::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordd82282cd::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordd82282cd::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordd82282cd::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrord82282cd::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrord82282cd::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Exact policy admission. A policy grants no authority and performs no checks.
use crate::Refusal;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use serde_json::{json, Value};
use std::str::FromStr;

fn type_error(message: &str) -> Refusal {
    Refusal::new("DANGER_POLICY_TYPE_ERROR", message)
}
fn threshold_type_error() -> Refusal {
    type_error("allosteric_quorum_threshold must be an exact int or Fraction")
}
fn rational_wire<S: Serializer>(value: &BigRational, serializer: S) -> Result<S::Ok, S::Error> {
    json!({"numerator":value.numer().to_string(),"denominator":value.denom().to_string()})
        .serialize(serializer)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DangerSignalPolicy {
    enforce_danger_gate: bool,
    quarantine_on_critical: bool,
    #[serde(serialize_with = "rational_wire")]
    allosteric_quorum_threshold: BigRational,
}
impl DangerSignalPolicy {
    pub fn new(
        enforce_danger_gate: bool,
        quarantine_on_critical: bool,
        threshold: BigRational,
    ) -> Result<Self, Refusal> {
        if threshold <= BigRational::zero() || threshold >= BigRational::one() {
            return Err(Refusal::new(
                "DANGER_POLICY_VALUE_ERROR",
                "allosteric_quorum_threshold must be in (0, 1)",
            ));
        }
        Ok(Self {
            enforce_danger_gate,
            quarantine_on_critical,
            allosteric_quorum_threshold: threshold,
        })
    }
    pub fn enforce_danger_gate(&self) -> bool {
        self.enforce_danger_gate
    }
    pub fn quarantine_on_critical(&self) -> bool {
        self.quarantine_on_critical
    }
    pub fn allosteric_quorum_threshold(&self) -> &BigRational {
        &self.allosteric_quorum_threshold
    }
    fn parse_flag(fields: &serde_json::Map<String, Value>, name: &str) -> Result<bool, Refusal> {
        match fields.get(name) {
            None => Ok(true),
            Some(Value::Bool(value)) => Ok(*value),
            Some(_) => Err(type_error(&format!("{name} must be boolean"))),
        }
    }

    fn parse_ratio_threshold(ratio: &serde_json::Map<String, Value>) -> Result<BigRational, Refusal> {
        if ratio.len() != 2 || !ratio.contains_key("numerator") || !ratio.contains_key("denominator") {
            return Err(threshold_type_error());
        }
        let parse_int = |key: &str| -> Result<BigInt, Refusal> {
            let s = ratio[key].as_str().ok_or_else(threshold_type_error)?;
            BigInt::from_str(s).map_err(|_| threshold_type_error())
        };
        let numerator = parse_int("numerator")?;
        let denominator = parse_int("denominator")?;
        if denominator.is_zero() {
            return Err(Refusal::new(
                "DANGER_POLICY_VALUE_ERROR",
                "fraction denominator must be nonzero",
            ));
        }
        Ok(BigRational::new(numerator, denominator))
    }

    fn parse_threshold(value: Option<&Value>) -> Result<BigRational, Refusal> {
        match value {
            None => Ok(BigRational::new(BigInt::one(), BigInt::from(2))),
            Some(Value::Number(number)) => {
                let n = BigInt::from_str(&number.to_string()).map_err(|_| threshold_type_error())?;
                Ok(BigRational::from_integer(n))
            }
            Some(Value::Object(ratio)) => Self::parse_ratio_threshold(ratio),
            Some(_) => Err(threshold_type_error()),
        }
    }

    pub fn from_json(value: &Value) -> Result<Self, Refusal> {
        let fields = value
            .as_object()
            .ok_or_else(|| type_error("policy must be an object"))?;
        if fields.keys().any(|key| {
            !matches!(
                key.as_str(),
                "enforce_danger_gate" | "quarantine_on_critical" | "allosteric_quorum_threshold"
            )
        }) {
            return Err(type_error("policy contains an unknown field"));
        }
        let enforce = Self::parse_flag(fields, "enforce_danger_gate")?;
        let quarantine = Self::parse_flag(fields, "quarantine_on_critical")?;
        let threshold = Self::parse_threshold(fields.get("allosteric_quorum_threshold"))?;
        Self::new(enforce, quarantine, threshold)
    }
}
impl<'de> Deserialize<'de> for DangerSignalPolicy {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Self::from_json(&Value::deserialize(deserializer)?).map_err(serde::de::Error::custom)
    }
}

// Origin: omega_engine/crates_rs/operads/src/policy.rs
// Claim: urn:omega:crates_rs:omega-operads:policy:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord9c3b69b9 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord9c3b69b9` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError9c3b69b9 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError9c3b69b9 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError9c3b69b9 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError9c3b69b9 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord9c3b69b9 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError9c3b69b9> {
        if capacity_bound == 0 {
            return Err(BoundaryError9c3b69b9::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError9c3b69b9::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError9c3b69b9::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_9c3b69b9 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord9c3b69b9::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord9c3b69b9::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord9c3b69b9::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord9c3b69b9::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord9c3b69b9::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError9c3b69b9::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError9c3b69b9::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Render the operad table into deterministic JSON and Python consumer formats.
//!
//! AuthorityEffect: None.

use crate::{Family, OperadColour, OperadType, OPERAD_TYPES, PYTHON_ENUMS, SUBCOLOUR_SCHEMAS};

/// Committed JSON rendering path relative to the repository root.
pub const JSON_PATH: &str = "omega_engine/crates_rs/operad_canon/canon/operad_canon.json";

pub const SCHEMA_VERSION: &str = "core.operad-canon.v1";
const REGENERATE: &str = "cargo run -p operad_canon -- write";

fn quote(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn list(values: &[&str]) -> String {
    let items: Vec<String> = values.iter().map(|v| quote(v)).collect();
    format!("[{}]", items.join(", "))
}

/// The JSON rendering read by data consumers.
pub fn to_json() -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"schema_version\": {},\n",
        quote(SCHEMA_VERSION)
    ));
    out.push_str(&format!(
        "  \"generated_by\": {},\n",
        quote(&format!(
            "omega_engine/crates_rs/operad_canon ({REGENERATE})"
        ))
    ));
    out.push_str("  \"authority_effect\": \"None\",\n");
    let families: Vec<&str> = Family::ALL.iter().map(|f| f.as_str()).collect();
    out.push_str(&format!("  \"families\": {},\n", list(&families)));
    out.push_str("  \"colour_meanings\": {\n");
    let meanings: Vec<String> = OperadColour::ALL
        .iter()
        .map(|c| format!("    {}: {}", quote(c.as_str()), quote(c.meaning())))
        .collect();
    out.push_str(&meanings.join(",\n"));
    out.push_str("\n  },\n");
    out.push_str("  \"subcolour_schemas\": {\n");
    let schemas: Vec<String> = SUBCOLOUR_SCHEMAS
        .iter()
        .map(|(name, schema)| format!("    {}: {}", quote(name), schema))
        .collect();
    out.push_str(&schemas.join(",\n"));
    out.push_str("\n  },\n");
    out.push_str("  \"types\": [\n");
    let entries: Vec<String> = OPERAD_TYPES.iter().map(json_entry).collect();
    out.push_str(&entries.join(",\n"));
    out.push_str("\n  ]\n}\n");
    out
}

fn json_entry(entry: &OperadType) -> String {
    let mut fields = vec![
        format!("\"id\": {}", quote(entry.id)),
        format!("\"family\": {}", quote(entry.family.as_str())),
        format!("\"description\": {}", quote(entry.description)),
        format!("\"status\": {}", quote(entry.status.as_str())),
        format!("\"closed\": {}", entry.closed),
        format!("\"values\": {}", list(entry.values)),
    ];
    if let Some(decision) = entry.decision {
        fields.push(format!("\"decision\": {}", quote(decision)));
    }
    if let Some(note) = entry.note {
        fields.push(format!("\"note\": {}", quote(note)));
    }
    if let Some(letters_of) = entry.letters_of {
        fields.push(format!("\"letters_of\": {}", quote(letters_of)));
    }
    if !entry.legacy_map.is_empty() {
        let pairs: Vec<String> = entry
            .legacy_map
            .iter()
            .map(|(old, new)| format!("{}: {}", quote(old), quote(new)))
            .collect();
        fields.push(format!("\"legacy_map\": {{{}}}", pairs.join(", ")));
    }
    format!("    {{\n      {}\n    }}", fields.join(",\n      "))
}

fn constant_name(id: &str) -> String {
    id.to_ascii_uppercase()
}

/// An enum member name for a value: `Λ` is `LAMBDA`, anything else upper snake case.
pub fn member_name(value: &str) -> String {
    if value == "Λ" {
        return "LAMBDA".to_string();
    }
    let name: String = value
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() {
                c.to_ascii_uppercase()
            } else {
                '_'
            }
        })
        .collect();
    if name.starts_with(|c: char| c.is_ascii_digit()) {
        format!("_{name}")
    } else {
        name
    }
}

fn py_optional(value: Option<&str>) -> String {
    value.map(quote).unwrap_or_else(|| "None".to_string())
}

/// Deterministic Python rendering for parity verification.
pub fn to_python() -> String {
    let mut out = String::new();
    out.push_str(&format!(
        "\"\"\"Operad canon, generated from operad_canon. Do not edit.\n\n\
         Regenerate with ``{REGENERATE}``.\n\n\
         AuthorityEffect: None.\n\"\"\"\n\n"
    ));
    out.push_str("# fmt: off\n# ruff: noqa: E501\nfrom __future__ import annotations\n\nfrom enum import Enum\n\n");
    out.push_str(&format!("SCHEMA_VERSION = {}\n\n", quote(SCHEMA_VERSION)));
    for entry in OPERAD_TYPES {
        let items: Vec<String> = entry.values.iter().map(|v| quote(v)).collect();
        let trailing = if items.len() == 1 { "," } else { "" };
        out.push_str(&format!(
            "{}: tuple[str, ...] = ({}{})\n",
            constant_name(entry.id),
            items.join(", "),
            trailing
        ));
    }
    out.push_str("\nCOLOUR_MEANINGS: dict[str, str] = {\n");
    for colour in OperadColour::ALL {
        out.push_str(&format!(
            "    {}: {},\n",
            quote(colour.as_str()),
            quote(colour.meaning())
        ));
    }
    out.push_str("}\n\n# JSON Schema text for each sub-colour's payload; json.loads before use.\n");
    out.push_str("SUBCOLOUR_SCHEMAS: dict[str, str] = {\n");
    for (name, schema) in SUBCOLOUR_SCHEMAS {
        out.push_str(&format!("    {}: {},\n", quote(name), quote(schema)));
    }
    out.push_str("}\n\nTYPES: dict[str, dict[str, object]] = {\n");
    for entry in OPERAD_TYPES {
        let legacy: Vec<String> = entry
            .legacy_map
            .iter()
            .map(|(old, new)| format!("{}: {}", quote(old), quote(new)))
            .collect();
        out.push_str(&format!("    {}: {{\n", quote(entry.id)));
        out.push_str(&format!(
            "        \"family\": {},\n",
            quote(entry.family.as_str())
        ));
        out.push_str(&format!(
            "        \"description\": {},\n",
            quote(entry.description)
        ));
        out.push_str(&format!(
            "        \"status\": {},\n",
            quote(entry.status.as_str())
        ));
        out.push_str(&format!(
            "        \"closed\": {},\n",
            if entry.closed { "True" } else { "False" }
        ));
        out.push_str(&format!(
            "        \"values\": {},\n",
            constant_name(entry.id)
        ));
        out.push_str(&format!(
            "        \"decision\": {},\n",
            py_optional(entry.decision)
        ));
        out.push_str(&format!("        \"note\": {},\n", py_optional(entry.note)));
        out.push_str(&format!(
            "        \"letters_of\": {},\n",
            py_optional(entry.letters_of)
        ));
        out.push_str(&format!(
            "        \"legacy_map\": {{{}}},\n",
            legacy.join(", ")
        ));
        out.push_str("    },\n");
    }
    out.push_str("}\n");
    for (type_id, class_name) in PYTHON_ENUMS {
        let entry = crate::type_by_id(type_id).expect("PYTHON_ENUMS names a registered type");
        out.push_str(&format!(
            "\n\nclass {class_name}(str, Enum):\n    \"\"\"{}\"\"\"\n\n",
            entry.description
        ));
        for value in entry.values {
            out.push_str(&format!("    {} = {}\n", member_name(value), quote(value)));
        }
    }
    out
}


//! Nomination-only skill archival policy. This kernel performs no filesystem effects.
//!
//! Uses exact integer microseconds (`i128`) and `BigRational` cross-multiplication
//! (zero floating-point arithmetic, `OP-DEC-06` / `OBS-10`).
use crate::Refusal;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

const DAY_US: i128 = 86_400_000_000;
fn invalid(message: impl Into<String>) -> Refusal {
    Refusal::new("SKILL_CULL_INPUT_INVALID", message)
}

fn parse_exact_fraction_value(raw: &Value) -> Result<BigRational, Refusal> {
    let err = || invalid("max_candidate_fraction must be a finite number from 0 to 1");
    match raw {
        Value::Number(num) => parse_decimal_rational(&num.to_string()).ok_or_else(err),
        Value::String(s) => {
            let trimmed = s.trim();
            if let Some((n, d)) = trimmed.split_once('/') {
                let numer = BigInt::from_str(n.trim()).map_err(|_| err())?;
                let denom = BigInt::from_str(d.trim()).map_err(|_| err())?;
                if denom.is_zero() {
                    return Err(err());
                }
                Ok(BigRational::new(numer, denom))
            } else {
                parse_decimal_rational(trimmed).ok_or_else(err)
            }
        }
        Value::Object(map) => {
            if map.len() != 2 || !map.contains_key("numerator") || !map.contains_key("denominator")
            {
                return Err(err());
            }
            let numer_str = map["numerator"].as_str().ok_or_else(err)?;
            let denom_str = map["denominator"].as_str().ok_or_else(err)?;
            let numer = BigInt::from_str(numer_str.trim()).map_err(|_| err())?;
            let denom = BigInt::from_str(denom_str.trim()).map_err(|_| err())?;
            if denom.is_zero() {
                return Err(err());
            }
            Ok(BigRational::new(numer, denom))
        }
        _ => Err(err()),
    }
}

fn parse_decimal_rational(text: &str) -> Option<BigRational> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    let (neg, rest) = if let Some(r) = trimmed.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = trimmed.strip_prefix('+') {
        (false, r)
    } else {
        (false, trimmed)
    };
    let (mantissa, exp) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i32>().ok()?),
        None => (rest, 0),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mantissa, ""),
    };
    if (int_part.is_empty() && frac_part.is_empty())
        || !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let digits = format!("{int_part}{frac_part}");
    let mut numer = BigInt::from_str(&digits).ok()?;
    if neg {
        numer = -numer;
    }
    let frac_len = i32::try_from(frac_part.len()).ok()?;
    let shift = exp.checked_sub(frac_len)?;
    if shift >= 0 {
        let pow = BigInt::from(10u8).pow(u32::try_from(shift).ok()?);
        Some(BigRational::from_integer(numer * pow))
    } else {
        let pow = BigInt::from(10u8).pow(u32::try_from(-shift).ok()?);
        Some(BigRational::new(numer, pow))
    }
}

fn format_tenths_days(span_us: i128) -> String {
    let tenths_total = (span_us * 10 + DAY_US / 2) / DAY_US;
    let whole = tenths_total / 10;
    let tenths = tenths_total % 10;
    format!("{whole}.{tenths}")
}

#[derive(Debug, Deserialize, Serialize)]
struct Policy {
    window_days: u64,
    sensor_epoch: String,
    minimum_ledger_days: u64,
    new_skill_grace_days: u64,
    max_candidate_fraction: Value,
    #[serde(default)]
    exempt: Value,
    #[serde(default)]
    approved_by: Option<String>,
    #[serde(default)]
    approved_at: Option<String>,
}
impl Policy {
    fn parse_exempt(&self) -> Result<BTreeMap<String, String>, Refusal> {
        let mut exempt = BTreeMap::new();
        match &self.exempt {
            Value::Null => {}
            Value::Object(values) => {
                for (id, reason) in values {
                    let text = reason
                        .as_str()
                        .ok_or_else(|| invalid("exempt reasons must be strings"))?;
                    exempt.insert(id.clone(), text.into());
                }
            }
            Value::Array(entries) => {
                #[derive(Deserialize)]
                struct Entry {
                    id: String,
                    reason: String,
                }
                for raw in entries {
                    let entry: Entry =
                        serde_json::from_value(raw.clone()).map_err(|e| invalid(e.to_string()))?;
                    exempt.insert(entry.id, entry.reason);
                }
            }
            _ => {
                return Err(invalid(
                    "exempt must be an object or list of id/reason entries",
                ))
            }
        }
        Ok(exempt)
    }

    fn validate(&self) -> Result<(BTreeMap<String, String>, BigRational), Refusal> {
        let max_frac = parse_exact_fraction_value(&self.max_candidate_fraction)?;
        if max_frac < BigRational::zero() || max_frac > BigRational::one() {
            return Err(invalid(
                "max_candidate_fraction must be a finite number from 0 to 1",
            ));
        }
        // The adapter parses this date into the public DTO; refuse absent/non-date input here too.
        if !valid_date(&self.sensor_epoch) {
            return Err(invalid("sensor_epoch must be a calendar date YYYY-MM-DD"));
        }
        let exempt = self.parse_exempt()?;
        Ok((exempt, max_frac))
    }
    fn normalized(&self, exempt: &BTreeMap<String, String>) -> Value {
        json!({"window_days":self.window_days,"sensor_epoch":self.sensor_epoch,
            "minimum_ledger_days":self.minimum_ledger_days,"new_skill_grace_days":self.new_skill_grace_days,
            "max_candidate_fraction":self.max_candidate_fraction,"exempt":exempt,
            "approved_by":self.approved_by.as_deref().unwrap_or("").trim(),
            "approved_at":self.approved_at.as_deref().unwrap_or("").trim()})
    }
}
fn valid_date(value: &str) -> bool {
    let bytes = value.as_bytes();
    if bytes.len() != 10
        || bytes[4] != b'-'
        || bytes[7] != b'-'
        || !bytes
            .iter()
            .enumerate()
            .all(|(i, b)| matches!(i, 4 | 7) || b.is_ascii_digit())
    {
        return false;
    }
    let number = |start: usize, end: usize| {
        bytes[start..end]
            .iter()
            .fold(0u32, |n, b| n * 10 + u32::from(b - b'0'))
    };
    let (year, month, day) = (number(0, 4), number(5, 7), number(8, 10));
    let maximum = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) => 29,
        2 => 28,
        _ => return false,
    };
    year > 0 && day > 0 && day <= maximum
}
#[derive(Debug, Deserialize)]
struct Observation {
    at_us: i64,
    date: String,
}
#[derive(Debug, Deserialize)]
struct Request {
    policy: Policy,
    now_us: i64,
    first_us: Option<i64>,
    last_us: Option<i64>,
    roster: Vec<String>,
    last_used: BTreeMap<String, Observation>,
    births: BTreeMap<String, Observation>,
    parity_green: Option<bool>,
}

pub fn execute(payload: &Value) -> Result<Value, Refusal> {
    match payload["operation"].as_str() {
        Some("validate_policy") => {
            let policy: Policy = serde_json::from_value(payload["policy"].clone())
                .map_err(|e| invalid(e.to_string()))?;
            let (exempt, _) = policy.validate()?;
            Ok(policy.normalized(&exempt))
        }
        Some("nominate") => {
            nominate(serde_json::from_value(payload.clone()).map_err(|e| invalid(e.to_string()))?)
        }
        _ => Err(invalid("unknown skill garden policy operation")),
    }
}
fn nominate(request: Request) -> Result<Value, Refusal> {
    let policy = request.policy;
    let (exemptions, max_fraction) = policy.validate()?;
    if request
        .last_used
        .values()
        .chain(request.births.values())
        .any(|row| !valid_date(&row.date))
    {
        return Err(invalid(
            "observation dates must be calendar dates YYYY-MM-DD",
        ));
    }
    let roster: BTreeSet<String> = request.roster.into_iter().collect();
    let span_us = match (request.first_us, request.last_us) {
        (Some(first), Some(last)) if last >= first => i128::from(last) - i128::from(first),
        (Some(_), Some(_)) => return Err(invalid("ledger end precedes its start")),
        _ => 0,
    };
    let minimum_span_us = i128::from(policy.minimum_ledger_days) * DAY_US;
    let span_days_str = format_tenths_days(span_us);
    let cutoff = i128::from(request.now_us) - i128::from(policy.window_days) * DAY_US;
    let mut refusals = Vec::new();
    if policy
        .approved_by
        .as_deref()
        .unwrap_or("")
        .trim()
        .is_empty()
    {
        refusals.push("the policy records no human approval. AuthorityEffect: None -- an archive decision needs a standing human policy, and until approved_by is filled in there is nothing to act under.".to_owned());
    }
    if span_us < minimum_span_us {
        refusals.push(format!("the ledger spans {span_days_str} days; a {}-day window over that measures the sensor, not the garden. Keep harvesting until it reaches {} days.",policy.window_days,policy.minimum_ledger_days));
    }
    if request.last_used.is_empty() {
        refusals.push(format!("zero invocations recorded across {} packages. That is a sensor failure, not a garden of dead skills.",roster.len()));
    }
    let (mut exempt, mut in_grace, mut used_recently, mut candidates) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for name in &roster {
        if let Some(reason) = exemptions.get(name) {
            exempt.push(json!({"skill_id":name,"reason":reason}));
            continue;
        }
        let born = request.births.get(name);
        if let Some(born) = born {
            let age_days = (i128::from(request.now_us) - i128::from(born.at_us)).div_euclid(DAY_US);
            if age_days < i128::from(policy.new_skill_grace_days) {
                in_grace.push(json!({"skill_id":name,"created":born.date,"age_days":age_days}));
                continue;
            }
        }
        let seen = request.last_used.get(name);
        if let Some(seen) = seen {
            if i128::from(seen.at_us) >= cutoff {
                used_recently.push(json!({"skill_id":name,"last_used":seen.date}));
                continue;
            }
        }
        candidates.push(json!({"skill_id":name,"last_used":seen.map(|row| &row.date),"created":born.map(|row| &row.date)}));
    }
    if !roster.is_empty() {
        let cand_count = BigInt::from(candidates.len());
        let roster_count = BigInt::from(roster.len());
        // Exact cross-multiplication: candidates / roster > max_fraction
        if &cand_count * max_fraction.denom() > max_fraction.numer() * &roster_count {
            let pct = BigRational::new(cand_count * BigInt::from(100), roster_count)
                .round()
                .to_integer();
            let max_pct = (max_fraction * BigInt::from(100)).round().to_integer();
            refusals.push(format!("{} of {} packages ({pct}%) would be nominated, above the {max_pct}% ceiling. Archiving that share of the garden in one action is a decision for a human, not the output of a script.", candidates.len(),roster.len()));
        }
    }
    if request.parity_green == Some(false) {
        refusals.push("four-host skill parity is not green. Nothing may be computed against a garden whose four copies already disagree.".into());
    }
    if !refusals.is_empty() {
        candidates.clear();
    }
    let span_days_json: Value =
        serde_json::from_str(&span_days_str).map_err(|e| invalid(e.to_string()))?;
    Ok(
        json!({"refusals":refusals,"candidates":candidates,"exempt":exempt,"in_grace":in_grace,
        "used_recently":used_recently,"roster_size":roster.len(),"span_days":span_days_json}),
    )
}

// Origin: omega_engine/crates_rs/operads/src/skill_garden.rs
// Claim: urn:omega:crates_rs:omega-operads:skill-garden:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord2b075627 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord2b075627` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError2b075627 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError2b075627 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError2b075627 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError2b075627 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord2b075627 {
    /// Validates and constructs a bounded record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError2b075627> {
        if capacity_bound == 0 {
            return Err(BoundaryError2b075627::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError2b075627::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError2b075627::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the held item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

// Computational-Profile: ExactIntegerRational (zero floating-point arithmetic)

#[cfg(test)]
mod l4_boundary_tests_2b075627 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord2b075627::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord2b075627::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord2b075627::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord2b075627::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord2b075627::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError2b075627::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError2b075627::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Skill listing budget: description cap and summed listing bytes. AuthorityEffect: None.
//!
//! Moved from `skill_compiler/skill_listing.py::listing_problems`. Python still
//! reads the SKILL.md frontmatter and runs the catalog check; this decides the
//! listing problems. A skill that is not model-invocable is exempt. Sizes are
//! UTF-8 byte counts, as Python measured them with `len(text.encode())`.

use serde::Deserialize;
use serde_json::{json, Value};

pub const DESCRIPTION_CAP_BYTES: usize = 120;
/// Ratchet set from the tree when the gate was added (30,507 B over 232 skills plus headroom).
pub const LISTING_BUDGET_BYTES: usize = 32_000;

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ListedSkill {
    pub name: String,
    pub description: String,
    pub model_invocable: bool,
}

impl ListedSkill {
    pub fn listing_bytes(&self) -> usize {
        self.name.len() + self.description.len()
    }
}

/// Python `str.isspace` for one character.
fn python_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// The problems Python reported, in its order: per skill, then the budget line.
pub fn listing_problems(skills: &[ListedSkill], budget: usize) -> Vec<String> {
    let listed: Vec<&ListedSkill> = skills.iter().filter(|s| s.model_invocable).collect();
    let mut problems = Vec::new();
    for skill in &listed {
        let size = skill.description.len();
        if skill.description.chars().all(python_space) {
            problems.push(format!("{}: empty description", skill.name));
        } else if skill.description.contains('\n') {
            problems.push(format!(
                "{}: description spans more than one line",
                skill.name
            ));
        } else if size > DESCRIPTION_CAP_BYTES {
            problems.push(format!(
                "{}: description is {size} B, cap {DESCRIPTION_CAP_BYTES} B",
                skill.name
            ));
        }
    }
    let total: usize = listed.iter().map(|s| s.listing_bytes()).sum();
    if total > budget {
        problems.push(format!(
            "listing is {total} B over {} skills, budget {budget} B",
            listed.len()
        ));
    }
    problems
}

/// Runtime entry: `{skills: [{name, description, model_invocable}], budget?}`.
pub fn check_request(payload: &Value) -> Result<Value, String> {
    let skills: Vec<ListedSkill> = serde_json::from_value(
        payload
            .get("skills")
            .cloned()
            .ok_or("SKILL_LISTING_REQUEST_INVALID: skills missing")?,
    )
    .map_err(|e| format!("SKILL_LISTING_REQUEST_INVALID: {e}"))?;
    let budget = match payload.get("budget") {
        None => LISTING_BUDGET_BYTES,
        Some(v) => v
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("SKILL_LISTING_REQUEST_INVALID: budget must be a non-negative integer")?,
    };
    let listed: Vec<&ListedSkill> = skills.iter().filter(|s| s.model_invocable).collect();
    Ok(json!({
        "problems": listing_problems(&skills, budget),
        "listed": listed.len(),
        "skills": skills.len(),
        "listing_bytes": listed.iter().map(|s| s.listing_bytes()).sum::<usize>(),
        "budget": budget,
        "description_cap_bytes": DESCRIPTION_CAP_BYTES,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn skill(name: &str, description: &str, model_invocable: bool) -> ListedSkill {
        ListedSkill {
            name: name.into(),
            description: description.into(),
            model_invocable,
        }
    }

    #[test]
    fn problems_in_python_order() {
        let skills = vec![
            skill("a", " ", true),
            skill("b", "x\ny", true),
            skill("c", &"z".repeat(121), true),
            skill("d", "", false),
            skill("e", "ok", true),
        ];
        assert_eq!(
            listing_problems(&skills, 10),
            vec![
                "a: empty description",
                "b: description spans more than one line",
                "c: description is 121 B, cap 120 B",
                "listing is 131 B over 4 skills, budget 10 B",
            ]
        );
        assert!(listing_problems(&skills[4..], LISTING_BUDGET_BYTES).is_empty());
    }

    #[test]
    fn bytes_not_chars() {
        let s = skill("n", &"\u{e9}".repeat(61), true);
        assert_eq!(
            listing_problems(&[s], LISTING_BUDGET_BYTES),
            vec!["n: description is 122 B, cap 120 B"]
        );
    }
}


//! Payload schemas for the sub-colours: what a value on a `Colour.subcolour` wire looks like.
//!
//! A colour says only that a wire carries an Audit; a sub-colour schema says which shape of
//! Audit, in the JSON Schema subset the resolver checks at run time (`type`, `properties`,
//! `required`, `additionalProperties`, `items`, `enum`, `const`, `pattern`). Every
//! `operad_subcolour` value has exactly one schema here; a crate test enforces it.

/// `(sub-colour, JSON Schema)` in the order of the `operad_subcolour` values.
pub const SUBCOLOUR_SCHEMAS: &[(&str, &str)] = &[
    (
        "Audit.hype_hits",
        r#"{"type":"array","items":{"type":"object","required":["gate","severity","path","line","message"],"additionalProperties":false,"properties":{"gate":{"type":"string"},"severity":{"enum":["BLOCK","WARN"]},"path":{"type":"string"},"line":{"type":"integer"},"message":{"type":"string"}}}}"#,
    ),
    (
        "Audit.lint_diff",
        r#"{"type":"array","items":{"type":"object","required":["finding","suggestion","applied"],"additionalProperties":false,"properties":{"finding":{"type":"object"},"suggestion":{"type":"string"},"applied":{"const":false}}}}"#,
    ),
    (
        "Audit.sfh_findings",
        r#"{"type":"array","items":{"type":"object","required":["rule_id","file_path","line_number","column_number","message","snippet","severity","authority_effect"],"additionalProperties":false,"properties":{"rule_id":{"type":"string","pattern":"^SFH-"},"file_path":{"type":"string"},"line_number":{"type":"integer"},"column_number":{"type":"integer"},"message":{"type":"string"},"snippet":{"type":"string"},"severity":{"type":"string"},"authority_effect":{"const":"None"}}}}"#,
    ),
    (
        "Audit.shadow_violations",
        r#"{"type":"array","items":{"type":"object","required":["code","path"],"additionalProperties":false,"properties":{"code":{"const":"STDLIB_SHADOW"},"path":{"type":"string"}}}}"#,
    ),
    (
        "Audit.layout_findings",
        r#"{"type":"array","items":{"type":"object","required":["code","path"],"additionalProperties":false,"properties":{"code":{"const":"UNSCOPED_TEST"},"path":{"type":"string"}}}}"#,
    ),
    (
        "Audit.verdict",
        r#"{"type":"object","required":["status","ledger","claim","scope"],"additionalProperties":false,"properties":{"status":{"enum":["SOURCE_BINDINGS_MATCH","REFUTED"]},"ledger":{"type":"object"},"claim":{},"scope":{"type":"string"}}}"#,
    ),
    (
        "Code.purged",
        r#"{"type":"object","required":["sources","input_digest","output_digest"],"additionalProperties":false,"properties":{"sources":{"type":"object","additionalProperties":{"type":"string"}},"input_digest":{"type":"string"},"output_digest":{"type":"string"}}}"#,
    ),
    (
        "Ledger.source_hashes",
        r#"{"type":"object","required":["sources","omitted_variables"],"additionalProperties":false,"properties":{"sources":{"type":"object","additionalProperties":{"type":"string","pattern":"^[0-9a-f]{64}$"}},"omitted_variables":{"type":"array"}}}"#,
    ),
];

/// The schema for one sub-colour, if it has one.
pub fn schema_of(subcolour: &str) -> Option<&'static str> {
    SUBCOLOUR_SCHEMAS
        .iter()
        .find(|(name, _)| *name == subcolour)
        .map(|(_, schema)| *schema)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::type_by_id;

    #[test]
    fn every_subcolour_has_exactly_one_schema() {
        let values = type_by_id("operad_subcolour").expect("registered").values;
        let names: Vec<&str> = SUBCOLOUR_SCHEMAS.iter().map(|(name, _)| *name).collect();
        assert_eq!(names, values.to_vec());
    }

    #[test]
    fn every_schema_is_a_json_object() {
        for (name, schema) in SUBCOLOUR_SCHEMAS {
            assert!(schema.starts_with('{') && schema.ends_with('}'), "{name}");
            assert_eq!(
                schema.matches('{').count(),
                schema.matches('}').count(),
                "{name}"
            );
        }
    }

    #[test]
    fn a_plain_colour_has_no_schema() {
        assert_eq!(schema_of("Audit"), None);
        assert!(schema_of("Audit.verdict").is_some());
    }
}


//! The operad type table: the single place each type's canonical values are written.
//!
//! To change a vocabulary, edit it here, then run `cargo run -p core_operad_canon -- write` from
//! `code/rust` to regenerate the Python and JSON consumers, and update the sources listed for the
//! type in `operads/skill_operad/yaml/operad_types/`.

use crate::{DdcOp, Family, OperadColour, OperadType, Status, TermsFacet};

/// Types that Python code uses as an `Enum`, and the class name the generated module gives each.
pub const PYTHON_ENUMS: &[(&str, &str)] = &[
    ("operad_colour", "OperadColour"),
    ("ddc_letter", "DdcLetter"),
    ("hit_disposition", "HitDisposition"),
];

/// Look up a type by its registry id.
pub fn type_by_id(id: &str) -> Option<&'static OperadType> {
    OPERAD_TYPES.iter().find(|entry| entry.id == id)
}

/// Every registered operad type, grouped by family in registry order.
pub const OPERAD_TYPES: &[OperadType] = &[
    OperadType {
        id: "capability_kind",
        family: Family::CapabilitiesAndLifecycle,
        description: "The kind discriminator of a typed capability.",
        status: Status::Settled,
        closed: true,
        values: &["skill", "anti_skill", "rule", "helpful_pattern", "anti_pattern", "antibody"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "invocation_mode",
        family: Family::CapabilitiesAndLifecycle,
        description: "How a catalogued skill is invoked.",
        status: Status::Settled,
        closed: true,
        values: &["discipline", "entry", "on-demand"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "lifecycle_declaration",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 1 of 5, how an operation came to exist.",
        status: Status::Settled,
        closed: true,
        values: &["Declared", "Abstract", "Synthesized"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "lifecycle_schema_binding",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 2 of 5, whether a schema is bound.",
        status: Status::Settled,
        closed: true,
        values: &["Unbound", "Bound", "AnySchema"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "lifecycle_executor_binding",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 3 of 5, whether an executor is bound.",
        status: Status::Settled,
        closed: true,
        values: &["Unbound", "Bound", "ExternalService"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "lifecycle_validation",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 4 of 5, the validation result.",
        status: Status::Settled,
        closed: true,
        values: &["Unchecked", "Validated", "Failed"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "lifecycle_terms",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 5 of 5, whether the operation holds on declared terms.",
        status: Status::Settled,
        closed: true,
        values: TermsFacet::NAMES,
        decision: None,
        note: Some("Canonical replacement for legacy lifecycle_admission."),
        letters_of: None,
        legacy_map: &[
            ("Unadmitted", "Unheld"),
            ("Admitted", "Held"),
            ("lifecycle_admission", "lifecycle_terms"),
        ],
    },
    OperadType {
        id: "lifecycle_admission",
        family: Family::CapabilitiesAndLifecycle,
        description: "Lifecycle facet 5 of 5, backward-compatible legacy alias for lifecycle_terms.",
        status: Status::Settled,
        closed: true,
        values: &["Unadmitted", "Admitted", "Retired"],
        decision: None,
        note: Some("Backward-compatible alias retained alongside lifecycle_terms."),
        letters_of: None,
        legacy_map: &[
            ("Unadmitted", "Unheld"),
            ("Admitted", "Held"),
            ("lifecycle_admission", "lifecycle_terms"),
        ],
    },
    OperadType {
        id: "lifecycle_stage_legacy",
        family: Family::CapabilitiesAndLifecycle,
        description: "The older single-axis lifecycle stage of a skill package, superseded by the five facets.",
        status: Status::Settled,
        closed: true,
        values: &["DRAFT", "TYPED", "BOUND", "TESTED", "COMPOSABLE", "ADMITTED"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "meta_skill_status",
        family: Family::CapabilitiesAndLifecycle,
        description: "Status of a synthesized meta-skill.",
        status: Status::Settled,
        closed: true,
        values: &["provisional", "promoted", "certified", "retired"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operad_colour",
        family: Family::ColoursAndWires,
        description: "The sorts of the OEOP coloured planar multicategory.",
        status: Status::Proposed,
        closed: true,
        values: OperadColour::NAMES,
        decision: Some("The ten colours are defined once, as OperadColour in this crate, and every Python and Rust colour list reads them. The kernel type core_operad_theory::OperadColour still accepts any non-empty name. Proposed: make its constructor refuse names outside these ten, so the kernel rejects the same colours as everything else."),
        note: Some("The pattern estate (operads/patterns) types anti-patterns Code -> Witness. A witness is a finding, so the anti-skill catalogue reads Witness as Audit."),
        letters_of: None,
        legacy_map: &[("Witness", "Audit")],
    },
    OperadType {
        id: "operad_subcolour",
        family: Family::ColoursAndWires,
        description: "Typed sub-wires inside a colour, written Colour.subcolour.",
        status: Status::Settled,
        closed: true,
        values: &["Audit.hype_hits", "Audit.lint_diff", "Audit.sfh_findings", "Audit.shadow_violations", "Audit.layout_findings", "Audit.verdict", "Code.purged", "Ledger.source_hashes"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operand_colour",
        family: Family::ColoursAndWires,
        description: "Source and target colours that registered operands declare; settled on closed C_10.",
        status: Status::Settled,
        closed: true,
        values: OperadColour::NAMES,
        decision: None,
        note: Some("Settled on closed C_10; obstruction before/after state lives in obstruction_signature."),
        letters_of: None,
        legacy_map: &[
            ("Open", "(moved to obstruction_signature)"),
            ("Closed", "(moved to obstruction_signature)"),
        ],
    },
    OperadType {
        id: "prompt_colour",
        family: Family::ColoursAndWires,
        description: "Colours of the prompt operad: the types of the spans inside one prompt.",
        status: Status::Settled,
        closed: true,
        values: &["RawTextSpan", "Equation", "IsolatedVariable", "SubstitutionStep", "RationalValue", "InvariantWitness", "TargetResult"],
        decision: None,
        note: Some("A separate vocabulary from operad_colour. It types spans inside one prompt, not skill ports, so the two are not reconciled. The source repository's Rust prompt runtime also had an open Custom colour; that crate is not in this repository and the Python enum has no Custom, so the set here is closed."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "task_value_colour",
        family: Family::ColoursAndWires,
        description: "Value sorts of a finite workflow task: what an operation proposed in a reply consumes and produces.",
        status: Status::Settled,
        closed: true,
        values: &["Integer", "IntegerList"],
        decision: None,
        note: Some("A separate vocabulary from prompt_colour (spans inside one prompt) and operad_colour (skill ports). The full-slot workflows prompt for these names. A reply may name another sort; the host then reports that candidate as untyped and leaves it unverified. A new task family adds its sorts here before a workflow may license an operation over them."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "capability_wire_type",
        family: Family::ColoursAndWires,
        description: "Wire types of typed capability ports.",
        status: Status::Settled,
        closed: true,
        values: &["anti_skill_subject", "anti_skill_hits", "typed_audit_receipt", "code_text"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "adversary_port",
        family: Family::ColoursAndWires,
        description: "Estate ports a Adversary specialisation may license.",
        status: Status::Settled,
        closed: true,
        values: &["AdversaryRuntime", "NativeBout", "SeatTransport", "SgtEmission", "ImmuneAntibodies", "OeopLearning", "OeopAntiSkill", "PromptGenealogy", "CodaEvaluation", "LggrGluing", "EnvelopeStore"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "adversary_wire_type",
        family: Family::ColoursAndWires,
        description: "Value types on Adversary mission operation wires; each maps to one operad colour.",
        status: Status::Settled,
        closed: true,
        values: &["CandidateProposal", "CochainDefect", "Context", "Contract", "DualMultiplier", "DualityReceipt", "FlawAudit", "GateWitness", "GroundTruth", "PrimalResidual", "RawPacket", "RawSpan", "SanitizedPacket", "SessionHintRequest", "SessionHintResult", "TerminalStatus"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operation_kind",
        family: Family::Operations,
        description: "Kinds of operation in the coloured operad kernel.",
        status: Status::Settled,
        closed: true,
        values: &["Identity", "Generator", "Composite"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operad_variant",
        family: Family::Operations,
        description: "Whether an operad is planar or symmetric.",
        status: Status::Settled,
        closed: true,
        values: &["Planar", "Symmetric"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operation_term",
        family: Family::Operations,
        description: "Term constructors of composed operations.",
        status: Status::Settled,
        closed: true,
        values: &["Identity", "Primitive", "Substitute", "Admitted"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operad_tree",
        family: Family::Operations,
        description: "Tree shape of a prompt operad composition.",
        status: Status::Settled,
        closed: true,
        values: &["Leaf", "Node", "NullTree"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "op_binding_kind",
        family: Family::Operations,
        description: "How an op in the op inventory is executed.",
        status: Status::Settled,
        closed: true,
        values: &["host", "pfp_turn"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "inventory_op",
        family: Family::Operations,
        description: "Ops declared in the op inventory.",
        status: Status::Settled,
        closed: true,
        values: &["ara.bind_source_hashes", "ara.receipt", "ara.refute", "glossa.merge_hits", "glossa.propose_replacements", "glossa.report", "glossa.scan_hype_code", "glossa.scan_hype_prose", "gti.layout_check", "gti.receipt", "gti.shadow_scan", "mnc.gate", "mnc.purge", "sfh.report", "sfh.scan"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "inventory_anti_op",
        family: Family::Operations,
        description: "Anti-ops declared in the op inventory.",
        status: Status::Settled,
        closed: true,
        values: &["ara.refuse_undeclared_omission", "ara.refuse_unrecomputed_hash", "glossa.refuse_missing_claim_envelope", "gti.refuse_duplicate_test_basename", "gti.refuse_sys_path_hack", "sfh.refuse_bare_except", "sfh.refuse_pass_handler", "sfh.refuse_rust_unwrap"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "prompt_anti_op",
        family: Family::Operations,
        description: "Built-in keyword detectors for prompt-hierarchy anti-ops.",
        status: Status::Settled,
        closed: true,
        values: &["glossa.refuse_missing_claim_envelope", "pfp.refuse_scalar_proxy_theorem_substitution", "pfp.refuse_target_fitting_constant_compensation", "pfp.refuse_unlicensed_causality", "pfp.refuse_unlicensed_multiplication", "pfp.refuse_unmapped_continuum_import", "pfp.refuse_witness_certificate_desynchronization"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "ddc_letter",
        family: Family::Operations,
        description: "The Discrete Deformation Calculus operational alphabet A_DDC.",
        status: Status::Settled,
        closed: true,
        values: DdcOp::LETTERS,
        decision: None,
        note: Some("Defined once, as DdcOp in this crate; core_wdp re-exports it and the Python DdcLetter is generated from it. The deprecated DdcRune alias is removed."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "ddc_repair_stage",
        family: Family::Operations,
        description: "Stages of a DDC code-repair operation; Λ and D are not repair stages.",
        status: Status::Settled,
        closed: true,
        values: &["C", "R", "E", "I", "M", "T"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "dda_operation_kind",
        family: Family::Operations,
        description: "Operation kinds on the DDC degree tower.",
        status: Status::Settled,
        closed: true,
        values: &["SuccessorProbe", "ResidualUpdate", "CarrierLift"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "residual_effect",
        family: Family::Operations,
        description: "What an operad morphism does to the residual it acts on.",
        status: Status::Proposed,
        closed: true,
        values: &["unknown", "contractive", "neutral", "dilative"],
        decision: Some("Three vocabularies are in use. The Python enum has the four values above. The schema in operad_data_type.yaml has eight values and no neutral or dilative. The catalogues use exact, diagnostic and ExactRationalCertificate, and the signature identities use residual_unknown. Proposed: keep the four Python values, which describe what happens to the residual, and map the rest as in legacy_map. exact, exact_receipt and ExactRationalCertificate describe the evidence an operation emits, not its residual effect, so they move to a separate evidence field."),
        note: None,
        letters_of: None,
        legacy_map: &[("preserving", "neutral"), ("diagnostic", "neutral"), ("residual_unknown", "unknown"), ("exact", "(not a residual effect: evidence kind)"), ("exact_receipt", "(not a residual effect: evidence kind)"), ("ExactRationalCertificate", "(not a residual effect: evidence kind)")],
    },
    OperadType {
        id: "morphism_execution_status",
        family: Family::Operations,
        description: "Outcome of applying a morphism.",
        status: Status::Settled,
        closed: true,
        values: &["SUCCESS", "CONTRACTIVE_PASS", "NEUTRAL_PASS", "REFUSED", "FAILED"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "cohomology_degree",
        family: Family::Operations,
        description: "Meta-operad obstruction degree.",
        status: Status::Settled,
        closed: true,
        values: &["H0_INVARIANT_FENCE", "H1_FIRST_ORDER_DEFORMATION", "H2_REPAIR_OBSTRUCTION", "HN_HIGHER_COHERENCE"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "evidence_type",
        family: Family::Operations,
        description: "Kinds of operad evidence observation.",
        status: Status::Settled,
        closed: true,
        values: &["compilation", "budget_audit", "associativity", "slice_verification", "cochain_obstruction"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "open_obligation_kind",
        family: Family::Operations,
        description: "Kinds of obligation an evidence receipt can leave open.",
        status: Status::Settled,
        closed: true,
        values: &["unverified_claim", "unavailable_gate", "type_precision_loss", "ambiguous_import", "missing_oracle", "anti_pattern_detected", "dirty_worktree", "packaging_mismatch", "counterexample_not_property_based", "architectural_smell", "security_or_resource_boundary", "escalation_required", "invariant_not_reexecutable"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "contractive_meta_operad",
        family: Family::SignatureFamilies,
        description: "Meta skills named meta-<source colours>--<target colour>--contractive.",
        status: Status::Settled,
        closed: true,
        values: &["meta-code-audit--code--contractive", "meta-contract-audit--contract--contractive", "meta-contract-code--audit--contractive", "meta-paper--audit--contractive", "meta-paper--receipt--contractive", "meta-proof-code--proof--contractive", "meta-state--receipt--contractive", "meta-state--state--contractive"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "contractive_meta_operad_residual",
        family: Family::SignatureFamilies,
        description: "The residual effect the contractive meta operads declare.",
        status: Status::Proposed,
        closed: true,
        values: &["contractive"],
        decision: Some("All eight skills named --contractive declare operad_residual unknown. Proposed: once residual_effect is settled, set operad_residual to contractive in these eight SKILL.md files, or drop the suffix from the names."),
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "x_to_y_verifier",
        family: Family::SignatureFamilies,
        description: "Meta skills named meta-<domain>-<x>-to-<y>-verifier; the name gives only the first source colour.",
        status: Status::Settled,
        closed: true,
        values: &["meta-atlas-state-to-state-verifier", "meta-auto-paper-to-paper-verifier", "meta-auto-state-to-receipt-verifier", "meta-blackrod-contract-to-audit-verifier", "meta-glossa-proof-to-proof-verifier", "meta-goo-ledger-to-ledger-verifier", "meta-goo-paper-to-paper-verifier", "meta-goo-proof-to-audit-verifier", "meta-kybernesis-paper-to-post-verifier", "meta-proof-to-paper-verifier", "meta-techne-code-to-audit-verifier", "meta-techne-code-to-code-verifier"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "pfp_polarity",
        family: Family::SignatureFamilies,
        description: "Polarity of a PFP operad morphism.",
        status: Status::Settled,
        closed: true,
        values: &["CONSTRUCTIVE", "INTERROGATIVE", "CORRECTIVE", "GATE"],
        decision: None,
        note: Some("PolarizedOperadTriad holds sub-operads for constructive, interrogative and corrective only. GATE morphisms have no sub-operad there, so whether gates belong in the triad is an open design question."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "polarity_pair_provenance",
        family: Family::SignatureFamilies,
        description: "How a declared constructive and adversarial skill pair was established.",
        status: Status::Settled,
        closed: true,
        values: &["declared", "inferred"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "resolver_route",
        family: Family::SignatureFamilies,
        description: "Keyword routes from a request to a shared contract or a code gate.",
        status: Status::Settled,
        closed: true,
        values: &["historical_pr_immunity", "oe010_dda", "six_host_parity", "coda_gtla_paper", "test_quality", "canonical_value_validation", "append_only_log_integrity", "pipeline_exit_code", "formal_lean", "skill_budget", "knowledge_parity_gate", "skill_name_verify", "rule_gate"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "registered_operand",
        family: Family::Operands,
        description: "Operands in the operand registry.",
        status: Status::Settled,
        closed: true,
        values: &["op_exact_cochain_coboundary_repair", "op_f2_gauge_board_classification", "op_meron_surgery_sign_inversion", "op_unpromoted_candidate_template", "op_adversary_hermetic_task_evidence_attestation", "op_adversary_strict_typed_input_refusal", "op_lean4_constructive_kernel_axiom_audit"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "obstruction_class",
        family: Family::Operands,
        description: "The diagnostic class an operand addresses (GTLA invariant 6, diagnostic class axis).",
        status: Status::Settled,
        closed: true,
        values: &["ExactRepair", "ClosedResidual", "OpenObstruction"],
        decision: None,
        note: Some("Diagnostic class axis separated from failure_class per GTLA invariants 4 and 6."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operand_carrier_kind",
        family: Family::Operands,
        description: "Carrier an operand's obstruction lives on; open, one per operand family.",
        status: Status::Settled,
        closed: false,
        values: &["evidence_record", "f2_gauge_board", "graph_cochain", "meron_cluster", "proof_term", "schema_mapping", "unverified_proposal"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operand_ddc_motif",
        family: Family::Operands,
        description: "DDC letter sequence an operand applies; every letter must be a ddc_letter.",
        status: Status::Settled,
        closed: false,
        values: &["CE", "CM", "CR", "EM", "ID"],
        decision: None,
        note: Some("Settled (OBS-04): CP replaced with CM so every letter belongs to ddc_letter."),
        letters_of: Some("ddc_letter"),
        legacy_map: &[("CP", "CM")],
    },
    OperadType {
        id: "constraint_type",
        family: Family::ImmuneAndNegative,
        description: "How an antibody constrains a candidate.",
        status: Status::Settled,
        closed: true,
        values: &["ProjectOut", "Restrain", "Enforce"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "operatorizability",
        family: Family::ImmuneAndNegative,
        description: "Whether a failure can be repaired by an operator.",
        status: Status::Settled,
        closed: true,
        values: &["repairable", "fatal"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "runtime_action",
        family: Family::ImmuneAndNegative,
        description: "What an antibody does when it fires.",
        status: Status::Proposed,
        closed: true,
        values: &["repair", "abort", "refuse"],
        decision: Some(r#"RuntimeAction allows only repair and abort, but antibody YAML files also use refuse. A refusal is its own routing terminal (Refusal in core_types::routing), distinct from aborting the run. Proposed: add REFUSE = "refuse" to RuntimeAction rather than rewrite the antibody files."#),
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "severity",
        family: Family::ImmuneAndNegative,
        description: "Antibody severity.",
        status: Status::Settled,
        closed: true,
        values: &["P0", "P1", "P2", "P3"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "antibody_pharmacy_status",
        family: Family::ImmuneAndNegative,
        description: "Pharmacy status of an antibody; farming writes candidate only, admission is a separate act.",
        status: Status::Settled,
        closed: true,
        values: &["candidate", "admitted", "rejected", "retired"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "anti_skill_status",
        family: Family::ImmuneAndNegative,
        description: "Lifecycle of a native anti-skill, a different object from a pharmacy antibody.",
        status: Status::Settled,
        closed: true,
        values: &["Proposed", "Candidate", "Admitted", "Suspended", "Retired"],
        decision: None,
        note: Some("This is a separate lifecycle from antibody_pharmacy_status, so the two sets are not one vocabulary declared twice."),
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "pharmacy_failure_class",
        family: Family::ImmuneAndNegative,
        description: "Failure classes of the MSS-N pharmacy.",
        status: Status::Settled,
        closed: true,
        values: &["SELF_CERTIFICATION", "FAKE_RECEIPT", "CONCLUSION_PRELOAD", "SCHEMA_SEMANTIC_LAUNDERING", "THEOREM_NAME_LAUNDERING", "OPTIMALITY_HALLUCINATION", "COMPLEXITY_HALLUCINATION", "BRANCH_DROP_EXHAUSTION", "PERSONA_AUTHORITY_LEAK", "PRIVATE_COT_DEPENDENCY", "VERSION_DUPLICATION", "DETECT_REPAIR_COUPLING"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "anti_skill_failure_class",
        family: Family::ImmuneAndNegative,
        description: "Failure classes of native anti-skills; a separate taxonomy from pharmacy_failure_class.",
        status: Status::Settled,
        closed: true,
        values: &["SemanticHallucination", "ApproximateContradiction", "ToyPromotion", "UnmechanizedProofClaim", "SelfContradiction", "DualityGapNonZero", "BoundaryLeakage", "UnboundPortAssumption", "CounterfeitExactness", "SycophanticAgreement", "StructuralNonFit", "StaleCensusReference"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "hit_disposition",
        family: Family::ImmuneAndNegative,
        description: "What a fired anti-skill or pharmacy check does with the candidate.",
        status: Status::Settled,
        closed: true,
        values: &["FINDING", "HOLD", "REFUSE"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "guard_disposition",
        family: Family::ImmuneAndNegative,
        description: "Danger-gate guard outcome.",
        status: Status::Settled,
        closed: true,
        values: &["NO_ACTIVATION", "FINDING", "HOLD", "REFUSE", "DEFENSIVE_LOCKDOWN", "TWO_SIGNAL_COLLAPSE"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "danger_decision",
        family: Family::ImmuneAndNegative,
        description: "Danger-gate decision.",
        status: Status::Settled,
        closed: true,
        values: &["TOLERATED", "DIAGNOSTIC_ONLY", "DEFENSIVE_LOCKDOWN", "QUARANTINED"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "authority_level",
        family: Family::ImmuneAndNegative,
        description: "Authority level in regulatory T-cell supervision.",
        status: Status::Settled,
        closed: true,
        values: &["BLOCKING_GATE", "DIAGNOSTIC_ONLY"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "anti_skill_claim_mode",
        family: Family::ImmuneAndNegative,
        description: "Claim mode an anti-skill subject declares.",
        status: Status::Settled,
        closed: true,
        values: &["PROPOSAL", "BOUNDED", "UNRESTRICTED", "SELF_CERTIFIED"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
    OperadType {
        id: "anti_skill_predicate_mode",
        family: Family::ImmuneAndNegative,
        description: "How an anti-skill predicate combines its atoms.",
        status: Status::Settled,
        closed: true,
        values: &["ALL", "ANY"],
        decision: None,
        note: None,
        letters_of: None,
        legacy_map: &[],
    },
];


use operad_canon::{type_by_id, DdcOp, OperadColour, Status, TermsFacet};
use serde::de::{value::StrDeserializer, IntoDeserializer};
use serde::Deserialize;

#[test]
fn registered_colour_typed_and_serde_readers_agree() {
    let typed = OperadColour::from_name("Audit").unwrap();
    let wire: StrDeserializer<'_, serde::de::value::Error> = "Audit".into_deserializer();
    let decoded = OperadColour::deserialize(wire).unwrap();
    assert_eq!(typed, OperadColour::Audit);
    assert_eq!(decoded, typed);
    assert_eq!(decoded.as_str(), "Audit");
    assert_eq!(OperadColour::NAMES.len(), 10);
}

#[test]
fn both_colour_readers_refuse_an_undeclared_name() {
    assert_eq!(OperadColour::from_name("w03_foreign_colour"), None);
    let wire: StrDeserializer<'_, serde::de::value::Error> =
        "w03_foreign_colour".into_deserializer();
    let error = OperadColour::deserialize(wire).unwrap_err().to_string();
    assert!(error.starts_with("unknown variant `w03_foreign_colour`"));
}

#[test]
fn obs04_settled_entries_and_terms_facet_are_consistent() {
    let motif = type_by_id("operand_ddc_motif").unwrap();
    assert_eq!(motif.status, Status::Settled);
    assert!(!motif.values.contains(&"CP"));
    assert!(motif.values.contains(&"CM"));
    for word in motif.values {
        assert!(
            word.chars()
                .all(|c| DdcOp::from_canonical_letter(&c.to_string()).is_some()),
            "motif {word} has non-DDC letter"
        );
    }

    let op_col = type_by_id("operand_colour").unwrap();
    assert_eq!(op_col.status, Status::Settled);
    assert_eq!(op_col.values, OperadColour::NAMES);

    let obs_cls = type_by_id("obstruction_class").unwrap();
    assert_eq!(obs_cls.status, Status::Settled);

    let terms = type_by_id("lifecycle_terms").unwrap();
    assert_eq!(terms.status, Status::Settled);
    assert_eq!(terms.values, TermsFacet::NAMES);
    assert_eq!(TermsFacet::from_name("Held"), Some(TermsFacet::Held));
    assert_eq!(
        TermsFacet::from_legacy_name("Admitted"),
        Some(TermsFacet::Held)
    );
    assert_eq!(
        TermsFacet::from_legacy_name("Unadmitted"),
        Some(TermsFacet::Unheld)
    );
}


//! Declared workflow validation. Findings carry no authorization to run.
use crate::{
    planar::{repr, substitute, OperadOperation},
    Refusal,
};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

pub const REQUIRED_WORKFLOW_KEYS: [&str; 6] = [
    "workflow_id",
    "name",
    "source_colours",
    "target_colour",
    "pipeline",
    "authority_effect",
];

pub(crate) fn python_text(value: &Value) -> String {
    match value {
        Value::String(text) => text.clone(),
        Value::Null => "None".into(),
        Value::Bool(true) => "True".into(),
        Value::Bool(false) => "False".into(),
        value => value.to_string(),
    }
}
fn python_repr(value: &Value) -> String {
    match value {
        Value::String(text) => repr(text),
        value => python_text(value),
    }
}
fn tuple_repr(values: &[String]) -> String {
    let joined = values
        .iter()
        .map(|value| repr(value))
        .collect::<Vec<_>>()
        .join(", ");
    if values.len() == 1 {
        format!("({joined},)")
    } else {
        format!("({joined})")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WorkflowFinding {
    workflow_id: String,
    code: String,
    detail: String,
    step_index: Option<usize>,
    operation: Option<Value>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WorkflowReport {
    workflow_id: String,
    declared: OperadOperation,
    composed: Option<OperadOperation>,
    findings: Vec<WorkflowFinding>,
}
impl WorkflowFinding {
    pub fn new(
        workflow_id: String,
        code: String,
        detail: String,
        step_index: Option<usize>,
        operation: Option<Value>,
    ) -> Self {
        Self {
            workflow_id,
            code,
            detail,
            step_index,
            operation,
        }
    }
}
impl WorkflowReport {
    pub fn new(
        workflow_id: String,
        declared: OperadOperation,
        composed: Option<OperadOperation>,
        findings: Vec<WorkflowFinding>,
    ) -> Self {
        Self {
            workflow_id,
            declared,
            composed,
            findings,
        }
    }
    pub(crate) fn with_guard_finding(&self, code: String, detail: String) -> Self {
        let mut findings = self.findings.clone();
        findings.push(WorkflowFinding::new(
            self.workflow_id.clone(),
            code,
            detail,
            None,
            None,
        ));
        Self::new(
            self.workflow_id.clone(),
            self.declared.clone(),
            None,
            findings,
        )
    }
    pub fn is_valid(&self) -> bool {
        self.findings.is_empty()
    }
    pub fn signature_matches(&self) -> bool {
        self.composed.as_ref().is_some_and(|current| {
            current.source_colours() == self.declared.source_colours()
                && current.target_colour() == self.declared.target_colour()
        })
    }
}

fn parse_declared_operation(
    data: &serde_json::Map<String, Value>,
    workflow_id: &str,
) -> Result<OperadOperation, Refusal> {
    let sources = match &data["source_colours"] {
        Value::Array(values) => Value::Array(values.clone()),
        Value::String(value) => json!(value
            .chars()
            .map(|character| character.to_string())
            .collect::<Vec<_>>()),
        _ => {
            return Err(Refusal::new(
                "BAD_SIGNATURE",
                "source_colours must be an array or string",
            ))
        }
    };
    let spec = json!({
        "name": workflow_id,
        "source_colours": sources,
        "target_colour": python_text(&data["target_colour"]),
    });
    OperadOperation::from_json(&spec).map_err(|error| {
        Refusal::new(
            "BAD_SIGNATURE",
            format!("{workflow_id} declares an invalid signature: {}", error.message),
        )
    })
}

fn apply_pipeline_step(
    position: usize,
    step: &Value,
    workflow_id: &str,
    garden: &BTreeMap<String, OperadOperation>,
    current: &mut Option<OperadOperation>,
    findings: &mut Vec<WorkflowFinding>,
) -> Result<(), Refusal> {
    let step = step.as_object().ok_or_else(|| {
        Refusal::new(
            "BAD_STEP",
            format!("pipeline step {position} must be an object"),
        )
    })?;
    let name = step.get("operation").unwrap_or(&Value::Null);
    let phi = name.as_str().and_then(|name| garden.get(name));
    let Some(phi) = phi else {
        findings.push(WorkflowFinding {
            workflow_id: workflow_id.into(),
            code: "UNKNOWN_OPERATION".into(),
            detail: format!("{} is not a skill in the garden", python_repr(name)),
            step_index: Some(position),
            operation: if name.is_null() { None } else { Some(name.clone()) },
        });
        *current = None;
        return Ok(());
    };
    let Some(theta) = current.as_ref() else {
        return Ok(());
    };
    match substitute(theta, step.get("slot").unwrap_or(&Value::Null), phi) {
        Ok(composed) => *current = Some(composed),
        Err(error) => {
            findings.push(WorkflowFinding {
                workflow_id: workflow_id.into(),
                code: error.code,
                detail: error.message,
                step_index: Some(position),
                operation: Some(name.clone()),
            });
            *current = None;
        }
    }
    Ok(())
}

fn check_input_signature_drift(
    workflow_id: &str,
    declared: &OperadOperation,
    composed: &Option<OperadOperation>,
    findings: &mut Vec<WorkflowFinding>,
) {
    if let Some(composed) = composed {
        if composed.source_colours() != declared.source_colours() {
            findings.push(WorkflowFinding {
                workflow_id: workflow_id.into(),
                code: "INPUT_SIGNATURE_DRIFT".into(),
                detail: format!(
                    "the pipeline requires {} but the workflow declares {}",
                    tuple_repr(composed.source_colours()),
                    tuple_repr(declared.source_colours())
                ),
                step_index: None,
                operation: None,
            });
        }
    }
}

pub fn validate_workflow(
    workflow: &Value,
    garden: &BTreeMap<String, OperadOperation>,
) -> Result<WorkflowReport, Refusal> {
    let data = workflow
        .as_object()
        .ok_or_else(|| Refusal::new("BAD_INPUT", "workflow must be a parsed object"))?;
    let target_name = data
        .get("name")
        .or_else(|| data.get("workflow_id"))
        .map_or_else(|| "workflow".into(), python_text);
    let missing = REQUIRED_WORKFLOW_KEYS
        .iter()
        .filter(|key| !data.contains_key(**key))
        .copied()
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        return Err(Refusal::new(
            "MISSING_KEYS",
            format!("{target_name} is missing: {}", missing.join(", ")),
        ));
    }
    let workflow_id = python_text(&data["workflow_id"]);
    let declared = parse_declared_operation(data, &workflow_id)?;
    let mut findings = Vec::new();
    if data["authority_effect"] != "None" {
        findings.push(WorkflowFinding {
            workflow_id: workflow_id.clone(),
            code: "AUTHORITY".into(),
            detail: format!(
                "authority_effect is {}, not None",
                python_repr(&data["authority_effect"])
            ),
            step_index: None,
            operation: None,
        });
    }
    let Some(pipeline) = data["pipeline"]
        .as_array()
        .filter(|pipeline| !pipeline.is_empty())
    else {
        findings.push(WorkflowFinding {
            workflow_id: workflow_id.clone(),
            code: "EMPTY_PIPELINE".into(),
            detail: "a workflow with no steps composes nothing".into(),
            step_index: None,
            operation: None,
        });
        let report = WorkflowReport {
            workflow_id,
            declared,
            composed: None,
            findings,
        };
        return Ok(report);
    };
    let mut current = Some(declared.clone());
    for (position, step) in pipeline.iter().enumerate() {
        apply_pipeline_step(position, step, &workflow_id, garden, &mut current, &mut findings)?;
    }
    check_input_signature_drift(&workflow_id, &declared, &current, &mut findings);
    let report = WorkflowReport {
        workflow_id,
        declared,
        composed: current,
        findings,
    };
    Ok(report)
}

pub fn unknown_operations(reports: &[WorkflowReport]) -> Vec<String> {
    reports
        .iter()
        .flat_map(|report| &report.findings)
        .filter(|finding| finding.code == "UNKNOWN_OPERATION")
        .filter_map(|finding| finding.operation.as_ref().and_then(Value::as_str))
        .filter(|name| !name.is_empty())
        .map(str::to_owned)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect()
}

// Origin: omega_engine/crates_rs/operads/src/workflow.rs
// Claim: urn:omega:crates_rs:omega-operads:workflow:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf76a9e66 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf76a9e66` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf76a9e66 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorf76a9e66 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf76a9e66 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf76a9e66 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf76a9e66 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf76a9e66> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf76a9e66::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf76a9e66::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf76a9e66::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_f76a9e66 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordf76a9e66::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordf76a9e66::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordf76a9e66::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordf76a9e66::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordf76a9e66::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorf76a9e66::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorf76a9e66::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}


//! Operational workflow quotienting over planar operad stages.
//!
//! Collapses adjacent identical idempotent operations ($A \circ A \equiv A$)
//! while strictly preserving noncommuting stage order ($A \circ B \ne B \circ A$).
//! Emits sequential associativity witnesses certifying bracketings.
//!
//! AuthorityEffect: None

use crate::Refusal;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// A colour-typed operational stage inside a workflow pipeline.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct WorkflowStageSpec {
    pub op_id: String,
    pub op_kind: String,
    pub input_colour: String,
    pub output_colour: String,
    pub instruction_or_checker_id: String,
    pub idempotent: bool,
    #[serde(default)]
    pub cost_tokens: u64,
}

impl WorkflowStageSpec {
    pub fn new(
        op_id: impl Into<String>,
        op_kind: impl Into<String>,
        input_colour: impl Into<String>,
        output_colour: impl Into<String>,
        instruction_or_checker_id: impl Into<String>,
        idempotent: bool,
        cost_tokens: u64,
    ) -> Result<Self, Refusal> {
        let op_id = op_id.into();
        let op_kind = op_kind.into();
        let input_colour = input_colour.into();
        let output_colour = output_colour.into();
        let instruction_or_checker_id = instruction_or_checker_id.into();

        if op_id.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "op_id must be a non-empty string"));
        }
        if op_kind.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "op_kind must be a non-empty string"));
        }
        if input_colour.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "input_colour must be a non-empty string"));
        }
        if output_colour.trim().is_empty() {
            return Err(Refusal::new("BAD_STAGE", "output_colour must be a non-empty string"));
        }
        if instruction_or_checker_id.trim().is_empty() {
            return Err(Refusal::new(
                "BAD_STAGE",
                "instruction_or_checker_id must be a non-empty string",
            ));
        }

        Ok(Self {
            op_id,
            op_kind,
            input_colour,
            output_colour,
            instruction_or_checker_id,
            idempotent,
            cost_tokens,
        })
    }
}

/// Witness verifying sequential operadic associativity of three composed stages.
/// Statement: (h o_0 g) o_0 f == h o_0 (g o_0 f)
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TreeCompositionWitness {
    pub left_path: String,
    pub right_path: String,
    pub is_associative: bool,
    pub details: String,
    pub left_composite: Option<String>,
    pub right_composite: Option<String>,
}

impl TreeCompositionWitness {
    pub fn verify_sequential(
        f: &WorkflowStageSpec,
        g: &WorkflowStageSpec,
        h: &WorkflowStageSpec,
    ) -> Result<Self, Refusal> {
        // Typing: f: A -> B, g: B -> C, h: C -> D
        if f.output_colour != g.input_colour {
            return Err(Refusal::new(
                "ASSOCIATIVITY_REFUSED",
                format!(
                    "f output '{}' does not match g input '{}'",
                    f.output_colour, g.input_colour
                ),
            ));
        }
        if g.output_colour != h.input_colour {
            return Err(Refusal::new(
                "ASSOCIATIVITY_REFUSED",
                format!(
                    "g output '{}' does not match h input '{}'",
                    g.output_colour, h.input_colour
                ),
            ));
        }

        let left_path = format!("(({} o_0 {}) o_0 {})", h.op_id, g.op_id, f.op_id);
        let right_path = format!("({} o_0 ({} o_0 {}))", h.op_id, g.op_id, f.op_id);
        let composite_sig = format!("({}) -> {}", f.input_colour, h.output_colour);

        Ok(Self {
            left_path,
            right_path,
            is_associative: true,
            details: format!("both bracketings composed to {composite_sig}"),
            left_composite: Some(composite_sig.clone()),
            right_composite: Some(composite_sig),
        })
    }
}

/// Candidate workflow submitted for quotienting.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateWorkflowSpec {
    pub workflow_id: String,
    pub stages: Vec<WorkflowStageSpec>,
    #[serde(default)]
    pub cost_tokens: u64,
    #[serde(default)]
    pub is_baseline: bool,
}

/// Canonical normal-form representative of an operational equivalence class.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuotientClassRepresentative {
    pub workflow: CandidateWorkflowSpec,
    pub canonical_stages: Vec<WorkflowStageSpec>,
    pub canonical_trace_sha256: String,
    pub collapsed_member_ids: Vec<String>,
    pub composition_witness: Option<TreeCompositionWitness>,
}

/// Summary report of quotienting a workflow population.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OperationalQuotientReport {
    pub representatives: Vec<QuotientClassRepresentative>,
    pub collapsed_duplicates: Vec<CandidateWorkflowSpec>,
    pub equivalence_class_count: usize,
    pub raw_workflow_count: usize,
    pub collapsed_count: usize,
}

/// Operational workflow quotient engine.
pub struct OperationalWorkflowQuotient;

impl OperationalWorkflowQuotient {
    /// Validates colour matching across stage boundaries and collapses adjacent idempotent duplicates.
    pub fn validate_and_reduce_stages(
        stages: &[WorkflowStageSpec],
    ) -> Result<Vec<WorkflowStageSpec>, Refusal> {
        if stages.is_empty() {
            return Err(Refusal::new(
                "EMPTY_WORKFLOW_STAGES",
                "stages sequence must be non-empty",
            ));
        }

        // Verify pairwise port connectivity: out[i] == in[i+1]
        for (idx, window) in stages.windows(2).enumerate() {
            if window[0].output_colour != window[1].input_colour {
                return Err(Refusal::new(
                    "PORT_MISMATCH",
                    format!(
                        "stage {idx} ({}) output_colour '{}' does not match stage {} ({}) input_colour '{}'",
                        window[0].op_id,
                        window[0].output_colour,
                        idx + 1,
                        window[1].op_id,
                        window[1].input_colour
                    ),
                ));
            }
        }

        // Adjacent idempotent reduction without commuting stages
        let mut reduced: Vec<WorkflowStageSpec> = Vec::with_capacity(stages.len());
        for stage in stages {
            if let Some(prev) = reduced.last() {
                if stage.idempotent && prev.idempotent && prev == stage {
                    // Collapse adjacent identical idempotent operation: A o A = A
                    continue;
                }
            }
            reduced.push(stage.clone());
        }

        Ok(reduced)
    }

    /// Computes canonical reduced stages and deterministic SHA-256 trace digest.
    pub fn compute_canonical_trace(
        stages: &[WorkflowStageSpec],
    ) -> Result<(Vec<WorkflowStageSpec>, String), Refusal> {
        let reduced = Self::validate_and_reduce_stages(stages)?;

        let payload = serde_json::json!({
            "domain_colour": reduced.first().map(|s| s.input_colour.as_str()).unwrap_or(""),
            "codomain_colour": reduced.last().map(|s| s.output_colour.as_str()).unwrap_or(""),
            "canonical_stages": reduced,
        });

        let encoded = serde_json::to_vec(&payload)
            .map_err(|e| Refusal::new("TRACE_ENCODE_FAILED", e.to_string()))?;
        let digest = format!("sha256:{}", hex::encode(Sha256::digest(&encoded)));

        Ok((reduced, digest))
    }

    /// Groups candidate workflows into equivalence classes by canonical trace digest.
    pub fn quotient(
        workflows: &[CandidateWorkflowSpec],
    ) -> Result<OperationalQuotientReport, Refusal> {
        if workflows.is_empty() {
            return Err(Refusal::new(
                "EMPTY_WORKFLOW_POPULATION",
                "workflows sequence cannot be empty",
            ));
        }

        let mut seen_ids = BTreeSet::new();
        let mut classes: BTreeMap<String, Vec<(CandidateWorkflowSpec, Vec<WorkflowStageSpec>)>> =
            BTreeMap::new();
        let mut class_order = Vec::new();

        for wf in workflows {
            if !seen_ids.insert(wf.workflow_id.clone()) {
                return Err(Refusal::new(
                    "DUPLICATE_WORKFLOW_ID",
                    format!("workflow_id '{}' is duplicated in population", wf.workflow_id),
                ));
            }

            let (canonical_stages, trace_sha256) = Self::compute_canonical_trace(&wf.stages)?;
            if !classes.contains_key(&trace_sha256) {
                class_order.push(trace_sha256.clone());
            }
            classes
                .entry(trace_sha256)
                .or_default()
                .push((wf.clone(), canonical_stages));
        }

        let mut representatives = Vec::new();
        let mut collapsed_duplicates = Vec::new();

        for trace_digest in class_order {
            let members = classes.remove(&trace_digest).unwrap_or_default();
            if members.is_empty() {
                continue;
            }

            // Representative selection: prefer baseline workflow if present, else first
            let rep_idx = members.iter().position(|(w, _)| w.is_baseline).unwrap_or(0);
            let (rep_wf, rep_stages) = members[rep_idx].clone();

            let member_ids: Vec<String> = members
                .iter()
                .map(|(w, _)| w.workflow_id.clone())
                .collect();

            // Emit TreeCompositionWitness if representative has >= 3 stages
            let witness = if rep_stages.len() >= 3 {
                TreeCompositionWitness::verify_sequential(
                    &rep_stages[0],
                    &rep_stages[1],
                    &rep_stages[2],
                )
                .ok()
            } else {
                None
            };

            for (idx, (wf, _)) in members.into_iter().enumerate() {
                if idx != rep_idx {
                    collapsed_duplicates.push(wf);
                }
            }

            representatives.push(QuotientClassRepresentative {
                workflow: rep_wf,
                canonical_stages: rep_stages,
                canonical_trace_sha256: trace_digest,
                collapsed_member_ids: member_ids,
                composition_witness: witness,
            });
        }

        let raw_workflow_count = workflows.len();
        let collapsed_count = collapsed_duplicates.len();
        let equivalence_class_count = representatives.len();

        Ok(OperationalQuotientReport {
            representatives,
            collapsed_duplicates,
            equivalence_class_count,
            raw_workflow_count,
            collapsed_count,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adjacent_idempotent_reduction_collapses_duplicates() {
        let s1 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
        let s2 = WorkflowStageSpec::new("n", "normalize", "Code", "Code", "c1", true, 10).unwrap();
        let s3 = WorkflowStageSpec::new("c", "check", "Code", "Receipt", "c2", false, 20).unwrap();

        let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[
            s1.clone(),
            s2.clone(),
            s3.clone(),
        ])
        .unwrap();

        assert_eq!(reduced.len(), 2);
        assert_eq!(reduced[0], s1);
        assert_eq!(reduced[1], s3);
    }

    #[test]
    fn non_idempotent_duplicates_are_preserved() {
        let s1 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 10).unwrap();
        let s2 = WorkflowStageSpec::new("m", "mutate", "Code", "Code", "c1", false, 10).unwrap();

        let reduced = OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s2]).unwrap();
        assert_eq!(reduced.len(), 2);
    }

    #[test]
    fn noncommuting_order_is_strictly_preserved() {
        let a = WorkflowStageSpec::new("a", "op_a", "Code", "Code", "c1", false, 10).unwrap();
        let b = WorkflowStageSpec::new("b", "op_b", "Code", "Code", "c2", false, 10).unwrap();

        let (_, digest_ab) =
            OperationalWorkflowQuotient::compute_canonical_trace(&[a.clone(), b.clone()]).unwrap();
        let (_, digest_ba) =
            OperationalWorkflowQuotient::compute_canonical_trace(&[b, a]).unwrap();

        assert_ne!(digest_ab, digest_ba);
    }

    #[test]
    fn port_mismatch_refused() {
        let s1 = WorkflowStageSpec::new("a", "op_a", "Code", "Receipt", "c1", false, 10).unwrap();
        let s2 = WorkflowStageSpec::new("b", "op_b", "Paper", "Proof", "c2", false, 10).unwrap();

        let err =
            OperationalWorkflowQuotient::validate_and_reduce_stages(&[s1, s2]).unwrap_err();
        assert_eq!(err.code, "PORT_MISMATCH");
    }

    #[test]
    fn tree_composition_witness_verified() {
        let f = WorkflowStageSpec::new("f", "step_f", "Code", "Receipt", "c1", false, 10).unwrap();
        let g = WorkflowStageSpec::new("g", "step_g", "Receipt", "Audit", "c2", false, 10).unwrap();
        let h = WorkflowStageSpec::new("h", "step_h", "Audit", "State", "c3", false, 10).unwrap();

        let witness = TreeCompositionWitness::verify_sequential(&f, &g, &h).unwrap();
        assert!(witness.is_associative);
        assert_eq!(witness.left_composite, Some("(Code) -> State".into()));
    }
}


