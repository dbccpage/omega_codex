//! Compact binary DAG archive for statements and schemas
//! (`aleph_ir.schema-dag/v1`, ALEPHIR_REFACTOR_009).
//!
//! AuthorityEffect: None.
//!
//! Every JSON value (expression trees, names, levels, holes, templates,
//! substitution values) is hash-consed into one node table, so a subtree that
//! occurs many times is stored once. The encoding is generic over JSON, so it
//! is exact on any input: `decode(encode(x)) == x` by construction, and the
//! caller re-checks every reconstructed statement anyway.
//!
//! Layout (all integers LEB128 varints):
//!
//! ```text
//! "ASD1" version=1
//! n_strings  { len bytes }*
//! n_nodes    { kind [payload] }*      kind 0 null, 1 false, 2 true,
//!                                     3 uint(v), 4 string(ix), 5 number-text(ix),
//!                                     6 array(len, {self - child}*)
//! n_schemas  { template_node n_holes { 0 closed | 1 pattern depth | 2 level }* }*
//! n_entries  { name_node level_count 0 type_node
//!            | name_node level_count 1 schema_ix {subst_node}* }*
//! ```
//!
//! Child references are backward deltas, so every array refers only to
//! earlier nodes and the table is acyclic by construction.

use super::schema_mine::{Hole, HoleKind, Schema};
use serde_json::{Number, Value};
use std::collections::HashMap;

pub const MAGIC: &[u8; 4] = b"ASD1";
pub const VERSION: u64 = 1;
/// Refuse absurd counts in untrusted archives before allocating.
const MAX_COUNT: u64 = 1 << 28;
/// Expansion budget: a shared DAG can describe a tree exponentially larger
/// than the archive (node k = [k-1, k-1]). Decoding refuses once the trees it
/// would materialize for schemas and entries exceed this many JSON values.
pub const MAX_EXPANDED_VALUES: u64 = 1 << 27;

#[derive(Clone, Debug, PartialEq)]
pub enum EntryBody {
    Literal(Value),
    Instance { schema: usize, subst: Vec<Value> },
}

#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub name: Value,
    pub level_count: u64,
    pub body: EntryBody,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Archive {
    pub schemas: Vec<Schema>,
    pub entries: Vec<Entry>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    Null,
    Bool(bool),
    UInt(u64),
    Str(usize),
    Num(usize),
    Arr(Vec<usize>),
}

#[derive(Default)]
struct Writer {
    strings: Vec<String>,
    string_ix: HashMap<String, usize>,
    nodes: Vec<Node>,
    node_ix: HashMap<Node, usize>,
}

impl Writer {
    fn string(&mut self, s: &str) -> usize {
        if let Some(&i) = self.string_ix.get(s) {
            return i;
        }
        self.strings.push(s.to_owned());
        self.string_ix.insert(s.to_owned(), self.strings.len() - 1);
        self.strings.len() - 1
    }

    fn node(&mut self, n: Node) -> usize {
        if let Some(&i) = self.node_ix.get(&n) {
            return i;
        }
        self.nodes.push(n.clone());
        self.node_ix.insert(n, self.nodes.len() - 1);
        self.nodes.len() - 1
    }

    fn add(&mut self, v: &Value) -> usize {
        let n = match v {
            Value::Null => Node::Null,
            Value::Bool(b) => Node::Bool(*b),
            Value::Number(x) => match x.as_u64() {
                // arbitrary_precision: only canonical decimal text is a UInt
                Some(u) if x.to_string() == u.to_string() => Node::UInt(u),
                _ => Node::Num(self.string(&x.to_string())),
            },
            Value::String(s) => Node::Str(self.string(s)),
            Value::Array(a) => Node::Arr(a.iter().map(|c| self.add(c)).collect()),
            Value::Object(_) => unreachable!("objects are refused before encoding"),
        };
        self.node(n)
    }
}

fn put(out: &mut Vec<u8>, mut x: u64) {
    loop {
        let b = (x & 0x7f) as u8;
        x >>= 7;
        if x == 0 {
            out.push(b);
            return;
        }
        out.push(b | 0x80);
    }
}

fn has_object(v: &Value) -> bool {
    match v {
        Value::Object(_) => true,
        Value::Array(a) => a.iter().any(has_object),
        _ => false,
    }
}

/// Encode an archive. Refuses JSON objects (no ExportIR tree contains one).
pub fn encode(a: &Archive) -> Result<Vec<u8>, String> {
    let mut w = Writer::default();
    let mut schema_refs = vec![];
    for s in &a.schemas {
        if has_object(&s.template) {
            return Err("object in template".into());
        }
        schema_refs.push(w.add(&s.template));
    }
    let mut entry_refs = vec![];
    for e in &a.entries {
        let name = w.add(&e.name);
        let body: Vec<usize> = match &e.body {
            EntryBody::Literal(t) => {
                if has_object(t) {
                    return Err("object in tree".into());
                }
                vec![w.add(t)]
            }
            EntryBody::Instance { subst, .. } => {
                if subst.iter().any(has_object) {
                    return Err("object in substitution".into());
                }
                subst.iter().map(|x| w.add(x)).collect()
            }
        };
        entry_refs.push((name, body));
    }
    let mut out = MAGIC.to_vec();
    put(&mut out, VERSION);
    put(&mut out, w.strings.len() as u64);
    for s in &w.strings {
        put(&mut out, s.len() as u64);
        out.extend_from_slice(s.as_bytes());
    }
    put(&mut out, w.nodes.len() as u64);
    for (i, n) in w.nodes.iter().enumerate() {
        match n {
            Node::Null => out.push(0),
            Node::Bool(false) => out.push(1),
            Node::Bool(true) => out.push(2),
            Node::UInt(u) => {
                out.push(3);
                put(&mut out, *u);
            }
            Node::Str(s) => {
                out.push(4);
                put(&mut out, *s as u64);
            }
            Node::Num(s) => {
                out.push(5);
                put(&mut out, *s as u64);
            }
            Node::Arr(cs) => {
                out.push(6);
                put(&mut out, cs.len() as u64);
                for c in cs {
                    put(&mut out, (i - c) as u64);
                }
            }
        }
    }
    put(&mut out, a.schemas.len() as u64);
    for (s, r) in a.schemas.iter().zip(&schema_refs) {
        put(&mut out, *r as u64);
        put(&mut out, s.holes.len() as u64);
        for h in &s.holes {
            match h.kind {
                HoleKind::Closed => out.push(0),
                HoleKind::Pattern => {
                    out.push(1);
                    put(&mut out, h.depth as u64);
                }
                HoleKind::Level => out.push(2),
            }
        }
    }
    put(&mut out, a.entries.len() as u64);
    for (e, (name, body)) in a.entries.iter().zip(&entry_refs) {
        put(&mut out, *name as u64);
        put(&mut out, e.level_count);
        match &e.body {
            EntryBody::Literal(_) => {
                out.push(0);
                put(&mut out, body[0] as u64);
            }
            EntryBody::Instance { schema, .. } => {
                out.push(1);
                put(&mut out, *schema as u64);
                for b in body {
                    put(&mut out, *b as u64);
                }
            }
        }
    }
    Ok(out)
}

struct Reader<'a> {
    b: &'a [u8],
    p: usize,
}

impl Reader<'_> {
    fn byte(&mut self) -> Result<u8, String> {
        let x = *self.b.get(self.p).ok_or("truncated archive")?;
        self.p += 1;
        Ok(x)
    }
    fn var(&mut self) -> Result<u64, String> {
        let mut x: u64 = 0;
        for shift in (0..64).step_by(7) {
            let b = self.byte()?;
            x |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(x);
            }
        }
        Err("varint too long".into())
    }
    fn count(&mut self) -> Result<usize, String> {
        let n = self.var()?;
        if n > MAX_COUNT || n as usize > self.b.len() - self.p.min(self.b.len()) + 1 {
            return Err(format!("count {n} exceeds the archive"));
        }
        Ok(n as usize)
    }
    fn index(&mut self, len: usize, what: &str) -> Result<usize, String> {
        let i = self.var()?;
        if i as usize >= len {
            return Err(format!("{what} index {i} out of range ({len})"));
        }
        Ok(i as usize)
    }
}

enum Raw {
    Leaf(Value),
    Arr(Vec<usize>),
}

struct Mat {
    raw: Vec<Raw>,
    sizes: Vec<u64>,
    expanded: u64,
}

impl Mat {
    /// Charge the node's expanded size to the archive budget, then build it.
    fn take(&mut self, ix: usize) -> Result<Value, String> {
        self.expanded = self.expanded.saturating_add(self.sizes[ix]);
        if self.expanded > MAX_EXPANDED_VALUES {
            return Err(format!("archive expands past {MAX_EXPANDED_VALUES} values"));
        }
        Ok(self.build(ix))
    }

    /// No memo: building costs exactly the charged expanded size.
    fn build(&self, ix: usize) -> Value {
        match &self.raw[ix] {
            Raw::Leaf(v) => v.clone(),
            Raw::Arr(cs) => Value::Array(cs.iter().map(|c| self.build(*c)).collect()),
        }
    }
}

/// Decode an archive. Fails closed on any malformed or trailing byte.
pub fn decode(bytes: &[u8]) -> Result<Archive, String> {
    if bytes.len() < 4 || &bytes[..4] != MAGIC {
        return Err("bad magic".into());
    }
    let mut r = Reader { b: bytes, p: 4 };
    if r.var()? != VERSION {
        return Err("unsupported version".into());
    }
    let ns = r.count()?;
    let mut strings = Vec::with_capacity(ns);
    for _ in 0..ns {
        let len = r.count()?;
        let end = r.p.checked_add(len).filter(|e| *e <= bytes.len()).ok_or("truncated string")?;
        let s = std::str::from_utf8(&bytes[r.p..end]).map_err(|_| "string is not UTF-8")?;
        strings.push(s.to_owned());
        r.p = end;
    }
    let nn = r.count()?;
    let mut raw: Vec<Raw> = Vec::with_capacity(nn);
    let mut sizes: Vec<u64> = Vec::with_capacity(nn);
    for i in 0..nn {
        let mut size: u64 = 1;
        let v = match r.byte()? {
            0 => Raw::Leaf(Value::Null),
            1 => Raw::Leaf(Value::Bool(false)),
            2 => Raw::Leaf(Value::Bool(true)),
            3 => Raw::Leaf(Value::Number(Number::from(r.var()?))),
            4 => Raw::Leaf(Value::String(strings[r.index(strings.len(), "string")?].clone())),
            5 => {
                let text = &strings[r.index(strings.len(), "string")?];
                let n: Number = serde_json::from_str(text).map_err(|_| "bad number text")?;
                Raw::Leaf(Value::Number(n))
            }
            6 => {
                let len = r.count()?;
                let mut cs = Vec::with_capacity(len);
                for _ in 0..len {
                    let d = r.var()? as usize;
                    if d == 0 || d > i {
                        return Err(format!("node {i}: child delta {d} is not backward"));
                    }
                    size = size.saturating_add(sizes[i - d]);
                    cs.push(i - d);
                }
                Raw::Arr(cs)
            }
            k => return Err(format!("unknown node kind {k}")),
        };
        raw.push(v);
        sizes.push(size);
    }
    // Nothing is materialized until its expanded size has been charged.
    let mut m = Mat { raw, sizes, expanded: 0 };
    let nsch = r.count()?;
    let mut schemas = Vec::with_capacity(nsch);
    for _ in 0..nsch {
        let template = m.take(r.index(nn, "node")?)?;
        let nh = r.count()?;
        let mut holes = Vec::with_capacity(nh);
        for _ in 0..nh {
            holes.push(match r.byte()? {
                0 => Hole { kind: HoleKind::Closed, depth: 0 },
                1 => Hole { kind: HoleKind::Pattern, depth: r.var()? as usize },
                2 => Hole { kind: HoleKind::Level, depth: 0 },
                k => return Err(format!("unknown hole kind {k}")),
            });
        }
        schemas.push(Schema { template, holes });
    }
    let ne = r.count()?;
    let mut entries = Vec::with_capacity(ne);
    for _ in 0..ne {
        let name = m.take(r.index(nn, "node")?)?;
        let level_count = r.var()?;
        let body = match r.byte()? {
            0 => EntryBody::Literal(m.take(r.index(nn, "node")?)?),
            1 => {
                let schema = r.index(schemas.len(), "schema")?;
                let n = schemas[schema].holes.len();
                let mut subst = Vec::with_capacity(n);
                for _ in 0..n {
                    subst.push(m.take(r.index(nn, "node")?)?);
                }
                EntryBody::Instance { schema, subst }
            }
            k => return Err(format!("unknown entry kind {k}")),
        };
        entries.push(Entry { name, level_count, body });
    }
    if r.p != bytes.len() {
        return Err(format!("{} trailing bytes", bytes.len() - r.p));
    }
    Ok(Archive { schemas, entries })
}

/// The decoder's own source, charged as decoder bytes by the accounting.
pub const DECODER_SOURCE: &str = include_str!("schema_codec.rs");

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn sample() -> Archive {
        let big: Value = serde_json::from_str("123456789012345678901234567890").unwrap();
        Archive {
            schemas: vec![Schema {
                template: json!(["@", ["?", 0], ["sort", ["?u", 1]]]),
                holes: vec![Hole { kind: HoleKind::Pattern, depth: 3 }, Hole { kind: HoleKind::Level, depth: 0 }],
            }],
            entries: vec![
                Entry { name: json!([null, "a"]), level_count: 0, body: EntryBody::Literal(json!(["nat", big])) },
                Entry {
                    name: json!([[null, "a"], "b"]),
                    level_count: 2,
                    body: EntryBody::Instance { schema: 0, subst: vec![json!(["v", 2]), json!(["u", 1])] },
                },
                Entry { name: json!([null, "c"]), level_count: 0, body: EntryBody::Literal(json!(["str", "x\u{e9}"])) },
            ],
        }
    }

    #[test]
    fn roundtrip_is_exact() {
        let a = sample();
        let bytes = encode(&a).unwrap();
        assert_eq!(decode(&bytes).unwrap(), a);
    }

    #[test]
    fn malformed_archives_fail_closed() {
        let bytes = encode(&sample()).unwrap();
        assert!(decode(&bytes[..bytes.len() - 1]).is_err());
        let mut extra = bytes.clone();
        extra.push(0);
        assert!(decode(&extra).is_err());
        assert!(decode(b"ASD2\x01").is_err());
        // every single-byte truncation fails closed (never panics)
        for n in 0..bytes.len() {
            let _ = decode(&bytes[..n]);
        }
        // every single-byte corruption either fails or decodes to something (never panics)
        for i in 4..bytes.len() {
            let mut c = bytes.clone();
            c[i] ^= 0x55;
            let _ = decode(&c);
        }
    }

    #[test]
    fn exponential_dag_bomb_is_refused() {
        // node 0 = null, node k = [k-1, k-1]: 2^k values from k nodes
        let mut b = MAGIC.to_vec();
        put(&mut b, VERSION);
        put(&mut b, 0);
        let n = 60u64;
        put(&mut b, n);
        b.push(0);
        for _ in 1..n {
            b.push(6);
            put(&mut b, 2);
            put(&mut b, 1);
            put(&mut b, 1);
        }
        put(&mut b, 0);
        put(&mut b, 1);
        put(&mut b, 0);
        put(&mut b, 0);
        b.push(0);
        put(&mut b, n - 1);
        let e = decode(&b).unwrap_err();
        assert!(e.contains("expands past"), "{e}");
    }

    #[test]
    fn shared_subtrees_are_stored_once() {
        let t = json!(["@", ["c", [null, "f"], []], ["c", [null, "f"], []]]);
        let one = Archive { schemas: vec![], entries: vec![Entry { name: json!(null), level_count: 0, body: EntryBody::Literal(t.clone()) }] };
        let two = Archive { schemas: vec![], entries: vec![one.entries[0].clone(), one.entries[0].clone()] };
        let (a, b) = (encode(&one).unwrap(), encode(&two).unwrap());
        // the second copy costs only its entry row
        assert!(b.len() - a.len() <= 4, "{} vs {}", a.len(), b.len());
    }
}
