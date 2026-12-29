//! A small insertion-ordered JSON value with a printer that matches Python's
//! `json.dumps` layout (`indent=2` or compact with `", "` / `": "`, optional
//! `sort_keys`, ASCII-escaped strings).  The checks print reports whose key
//! order later tools and people read, and `serde_json`'s map is sorted here.

use std::fmt::Write as _;
use std::ops::Index;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum J {
    Null,
    Bool(bool),
    Int(i128),
    /// A number already rendered as decimal digits (arbitrary-size integers).
    Num(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

static NULL: J = J::Null;

impl J {
    pub fn arr<T: Into<J>>(items: impl IntoIterator<Item = T>) -> J {
        J::Arr(items.into_iter().map(Into::into).collect())
    }
    pub fn s(text: impl Into<String>) -> J {
        J::Str(text.into())
    }
    pub fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(items) => items.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn set(&mut self, key: &str, value: J) {
        if let J::Obj(items) = self {
            if let Some(slot) = items.iter_mut().find(|(k, _)| k == key) {
                slot.1 = value;
            } else {
                items.push((key.to_string(), value));
            }
        } else {
            panic!("J::set on a non-object");
        }
    }
    pub fn as_i128(&self) -> Option<i128> {
        match self {
            J::Int(i) => Some(*i),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            J::Bool(b) => Some(*b),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&[J]> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&[(String, J)]> {
        match self {
            J::Obj(a) => Some(a),
            _ => None,
        }
    }
    pub fn len(&self) -> usize {
        match self {
            J::Arr(a) => a.len(),
            J::Obj(a) => a.len(),
            _ => 0,
        }
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `json.dumps(self, indent=indent, sort_keys=sort_keys)`.
    pub fn dumps(&self, indent: Option<usize>, sort_keys: bool) -> String {
        let mut out = String::new();
        self.write(&mut out, indent, sort_keys, 0);
        out
    }

    fn write(&self, out: &mut String, indent: Option<usize>, sort_keys: bool, depth: usize) {
        match self {
            J::Null => out.push_str("null"),
            J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            J::Int(i) => {
                let _ = write!(out, "{i}");
            }
            J::Num(s) => out.push_str(s),
            J::Str(s) => write_str(out, s),
            J::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (n, item) in items.iter().enumerate() {
                    sep(out, indent, depth + 1, n == 0);
                    item.write(out, indent, sort_keys, depth + 1);
                }
                close(out, indent, depth);
                out.push(']');
            }
            J::Obj(items) => {
                if items.is_empty() {
                    out.push_str("{}");
                    return;
                }
                let mut refs: Vec<&(String, J)> = items.iter().collect();
                if sort_keys {
                    refs.sort_by(|a, b| a.0.chars().cmp(b.0.chars()));
                }
                out.push('{');
                for (n, (k, v)) in refs.into_iter().enumerate() {
                    sep(out, indent, depth + 1, n == 0);
                    write_str(out, k);
                    out.push_str(": ");
                    v.write(out, indent, sort_keys, depth + 1);
                }
                close(out, indent, depth);
                out.push('}');
            }
        }
    }

    /// Convert from a parsed `serde_json` value (object keys arrive sorted).
    pub fn from_serde(v: &serde_json::Value) -> J {
        use serde_json::Value as V;
        match v {
            V::Null => J::Null,
            V::Bool(b) => J::Bool(*b),
            V::Number(n) => match n.as_i64() {
                Some(i) => J::Int(i as i128),
                None => J::Num(n.to_string()),
            },
            V::String(s) => J::Str(s.clone()),
            V::Array(a) => J::Arr(a.iter().map(J::from_serde).collect()),
            V::Object(m) => J::Obj(m.iter().map(|(k, v)| (k.clone(), J::from_serde(v))).collect()),
        }
    }
}

fn sep(out: &mut String, indent: Option<usize>, depth: usize, first: bool) {
    match indent {
        Some(w) => {
            if !first {
                out.push(',');
            }
            out.push('\n');
            out.push_str(&" ".repeat(w * depth));
        }
        None => {
            if !first {
                out.push_str(", ");
            }
        }
    }
}

fn close(out: &mut String, indent: Option<usize>, depth: usize) {
    if let Some(w) = indent {
        out.push('\n');
        out.push_str(&" ".repeat(w * depth));
    }
}

fn write_str(out: &mut String, s: &str) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

impl Index<&str> for J {
    type Output = J;
    fn index(&self, key: &str) -> &J {
        self.get(key).unwrap_or(&NULL)
    }
}

impl Index<usize> for J {
    type Output = J;
    fn index(&self, idx: usize) -> &J {
        match self {
            J::Arr(a) => a.get(idx).unwrap_or(&NULL),
            _ => &NULL,
        }
    }
}

impl From<bool> for J {
    fn from(b: bool) -> J {
        J::Bool(b)
    }
}
macro_rules! from_int {
    ($($t:ty),*) => {$(impl From<$t> for J { fn from(i: $t) -> J { J::Int(i as i128) } })*};
}
from_int!(i32, i64, i128, u8, u32, u64, usize);
impl From<&str> for J {
    fn from(s: &str) -> J {
        J::Str(s.to_string())
    }
}
impl From<String> for J {
    fn from(s: String) -> J {
        J::Str(s)
    }
}
impl From<&String> for J {
    fn from(s: &String) -> J {
        J::Str(s.clone())
    }
}
impl From<&num_bigint::BigInt> for J {
    fn from(i: &num_bigint::BigInt) -> J {
        J::Num(i.to_string())
    }
}
impl From<num_bigint::BigInt> for J {
    fn from(i: num_bigint::BigInt) -> J {
        J::Num(i.to_string())
    }
}
impl<T: Into<J>> From<Vec<T>> for J {
    fn from(v: Vec<T>) -> J {
        J::Arr(v.into_iter().map(Into::into).collect())
    }
}
impl<A: Into<J>, B: Into<J>> From<(A, B)> for J {
    fn from(p: (A, B)) -> J {
        J::Arr(vec![p.0.into(), p.1.into()])
    }
}
impl<T: Into<J>> From<Option<T>> for J {
    fn from(v: Option<T>) -> J {
        v.map(Into::into).unwrap_or(J::Null)
    }
}

/// `jobj! { "key" => value, ... }` builds an insertion-ordered object.
#[macro_export]
macro_rules! jobj {
    ($($k:expr => $v:expr),* $(,)?) => {
        $crate::pyjson::J::Obj(vec![$(($k.to_string(), $crate::pyjson::J::from($v))),*])
    };
}
