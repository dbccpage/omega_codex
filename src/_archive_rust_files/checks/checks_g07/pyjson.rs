//! A small JSON value with insertion-ordered objects, written in the layout of
//! Python's `json.dumps` (`", "` and `": "` separators, optional indent, optional
//! key sorting, optional ASCII-only escaping), so the outputs of the ported checks
//! stay byte-identical for the tools and people that read them.

use num_bigint::BigInt;

/// A JSON value. Objects keep insertion order; `Raw` is an already formatted number.
#[derive(Clone, Debug, PartialEq)]
pub enum J {
    Null,
    Bool(bool),
    Int(BigInt),
    Raw(String),
    Str(String),
    Arr(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl From<bool> for J {
    fn from(b: bool) -> J {
        J::Bool(b)
    }
}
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
impl From<BigInt> for J {
    fn from(n: BigInt) -> J {
        J::Int(n)
    }
}
macro_rules! int_from {
    ($($t:ty),*) => {$(impl From<$t> for J { fn from(n: $t) -> J { J::Int(BigInt::from(n)) } })*};
}
int_from!(i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize);
impl<T: Into<J>> From<Vec<T>> for J {
    fn from(v: Vec<T>) -> J {
        J::Arr(v.into_iter().map(Into::into).collect())
    }
}
impl<T: Into<J>> From<Option<T>> for J {
    fn from(v: Option<T>) -> J {
        v.map(Into::into).unwrap_or(J::Null)
    }
}
impl From<&serde_json::Value> for J {
    fn from(v: &serde_json::Value) -> J {
        use serde_json::Value as V;
        match v {
            V::Null => J::Null,
            V::Bool(b) => J::Bool(*b),
            V::Number(n) => {
                if let Some(i) = n.as_i64() {
                    J::Int(BigInt::from(i))
                } else if let Some(u) = n.as_u64() {
                    J::Int(BigInt::from(u))
                } else {
                    J::Raw(n.to_string())
                }
            }
            V::String(s) => J::Str(s.clone()),
            V::Array(a) => J::Arr(a.iter().map(J::from).collect()),
            V::Object(o) => J::Obj(o.iter().map(|(k, v)| (k.clone(), J::from(v))).collect()),
        }
    }
}

/// Build an object from `(key, value)` pairs, keeping their order.
pub fn obj<K: Into<String>>(pairs: Vec<(K, J)>) -> J {
    J::Obj(pairs.into_iter().map(|(k, v)| (k.into(), v)).collect())
}

/// Layout options of `json.dumps`.
#[derive(Clone, Copy, Debug)]
pub struct Style {
    pub sort_keys: bool,
    pub indent: Option<usize>,
    pub ensure_ascii: bool,
}

impl Style {
    /// `json.dumps(x)`.
    pub const PLAIN: Style = Style { sort_keys: false, indent: None, ensure_ascii: true };
    /// `json.dumps(x, sort_keys=True)`.
    pub const SORTED: Style = Style { sort_keys: true, indent: None, ensure_ascii: true };
    /// `json.dumps(x, indent=2, sort_keys=True)`.
    pub const SORTED_INDENT2: Style = Style { sort_keys: true, indent: Some(2), ensure_ascii: true };
    /// `json.dumps(x, indent=2)`.
    pub const INDENT2: Style = Style { sort_keys: false, indent: Some(2), ensure_ascii: true };
}

impl J {
    /// Object member by key (first match), or `None`.
    pub fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(o) => o.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    /// Serialise as `json.dumps` would with the given options.
    pub fn dumps(&self, style: Style) -> String {
        let mut out = String::new();
        self.write(&mut out, style, 0);
        out
    }

    fn write(&self, out: &mut String, st: Style, depth: usize) {
        match self {
            J::Null => out.push_str("null"),
            J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            J::Int(n) => out.push_str(&n.to_string()),
            J::Raw(s) => out.push_str(s),
            J::Str(s) => write_str(out, s, st.ensure_ascii),
            J::Arr(a) => {
                if a.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (i, v) in a.iter().enumerate() {
                    sep(out, st, depth + 1, i == 0);
                    v.write(out, st, depth + 1);
                }
                close(out, st, depth);
                out.push(']');
            }
            J::Obj(o) => {
                if o.is_empty() {
                    out.push_str("{}");
                    return;
                }
                let mut items: Vec<&(String, J)> = o.iter().collect();
                if st.sort_keys {
                    // Python sorts str keys by code point; UTF-8 byte order agrees.
                    items.sort_by(|a, b| a.0.cmp(&b.0));
                }
                out.push('{');
                for (i, (k, v)) in items.into_iter().enumerate() {
                    sep(out, st, depth + 1, i == 0);
                    write_str(out, k, st.ensure_ascii);
                    out.push_str(": ");
                    v.write(out, st, depth + 1);
                }
                close(out, st, depth);
                out.push('}');
            }
        }
    }
}

fn sep(out: &mut String, st: Style, depth: usize, first: bool) {
    match st.indent {
        None => {
            if !first {
                out.push_str(", ");
            }
        }
        Some(n) => {
            if !first {
                out.push(',');
            }
            out.push('\n');
            out.push_str(&" ".repeat(n * depth));
        }
    }
}

fn close(out: &mut String, st: Style, depth: usize) {
    if let Some(n) = st.indent {
        out.push('\n');
        out.push_str(&" ".repeat(n * depth));
    }
}

fn write_str(out: &mut String, s: &str, ensure_ascii: bool) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ensure_ascii && !c.is_ascii() => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_matches_python() {
        let v = obj(vec![
            ("b", J::from(vec![1, 2])),
            ("a", J::from("x\u{e9}\"\n")),
            ("c", obj::<&str>(vec![])),
            ("d", J::Null),
        ]);
        assert_eq!(v.dumps(Style::PLAIN), r#"{"b": [1, 2], "a": "x\u00e9\"\n", "c": {}, "d": null}"#);
        assert_eq!(v.dumps(Style::SORTED), r#"{"a": "x\u00e9\"\n", "b": [1, 2], "c": {}, "d": null}"#);
        assert_eq!(
            v.dumps(Style::INDENT2),
            "{\n  \"b\": [\n    1,\n    2\n  ],\n  \"a\": \"x\\u00e9\\\"\\n\",\n  \"c\": {},\n  \"d\": null\n}"
        );
    }
}
