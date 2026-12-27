//! An ordered JSON value and the receipt text form.
//!
//! AuthorityEffect: None. The receipts were first written by `json.dumps(indent=2)`, with keys
//! in insertion order or sorted, and every non-ASCII character escaped. [`Json::dump`] writes
//! the same bytes, so a rewritten receipt does not churn.

use std::fmt::Write;

/// A JSON value whose objects keep the order their keys were inserted in.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<Json>),
    Obj(Vec<(String, Json)>),
}

impl From<bool> for Json {
    fn from(b: bool) -> Self {
        Json::Bool(b)
    }
}
impl From<i64> for Json {
    fn from(n: i64) -> Self {
        Json::Int(n)
    }
}
impl From<usize> for Json {
    fn from(n: usize) -> Self {
        Json::Int(n as i64)
    }
}
impl From<i32> for Json {
    fn from(n: i32) -> Self {
        Json::Int(n as i64)
    }
}
impl From<&str> for Json {
    fn from(s: &str) -> Self {
        Json::Str(s.to_string())
    }
}
impl From<String> for Json {
    fn from(s: String) -> Self {
        Json::Str(s)
    }
}
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(v: Vec<T>) -> Self {
        Json::Arr(v.into_iter().map(Into::into).collect())
    }
}
impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(v: Option<T>) -> Self {
        v.map_or(Json::Null, Into::into)
    }
}

/// Build an ordered object: `obj![("k", v), ...]`.
#[macro_export]
macro_rules! obj {
    ($(($k:expr, $v:expr)),* $(,)?) => {
        $crate::json::Json::Obj(vec![$(($k.to_string(), $crate::json::Json::from($v))),*])
    };
}

impl Json {
    /// Look up a key of an object.
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }

    /// The text `json.dumps(value, indent=2, sort_keys=sort_keys)` writes, plus a newline.
    pub fn dump(&self, sort_keys: bool) -> String {
        let mut out = String::new();
        self.write(&mut out, 0, sort_keys, true);
        out.push('\n');
        out
    }

    /// The text `json.dumps(value, indent=2, ensure_ascii=False)` writes, plus a newline.
    pub fn dump_unicode(&self) -> String {
        let mut out = String::new();
        self.write(&mut out, 0, false, false);
        out.push('\n');
        out
    }

    fn write(&self, out: &mut String, depth: usize, sort_keys: bool, ascii: bool) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Json::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Json::Str(s) => write_str(out, s, ascii),
            Json::Arr(items) => {
                if items.is_empty() {
                    out.push_str("[]");
                    return;
                }
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    newline(out, depth + 1);
                    item.write(out, depth + 1, sort_keys, ascii);
                }
                newline(out, depth);
                out.push(']');
            }
            Json::Obj(kv) => {
                if kv.is_empty() {
                    out.push_str("{}");
                    return;
                }
                let mut entries: Vec<&(String, Json)> = kv.iter().collect();
                if sort_keys {
                    entries.sort_by(|a, b| a.0.cmp(&b.0));
                }
                out.push('{');
                for (i, (k, v)) in entries.into_iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    newline(out, depth + 1);
                    write_str(out, k, ascii);
                    out.push_str(": ");
                    v.write(out, depth + 1, sort_keys, ascii);
                }
                newline(out, depth);
                out.push('}');
            }
        }
    }

    /// The same value as a `serde_json::Value`, for comparison with a parsed receipt.
    pub fn to_value(&self) -> serde_json::Value {
        match self {
            Json::Null => serde_json::Value::Null,
            Json::Bool(b) => serde_json::Value::Bool(*b),
            Json::Int(n) => serde_json::Value::from(*n),
            Json::Str(s) => serde_json::Value::String(s.clone()),
            Json::Arr(items) => serde_json::Value::Array(items.iter().map(Json::to_value).collect()),
            Json::Obj(kv) => {
                let mut m = serde_json::Map::new();
                for (k, v) in kv {
                    m.insert(k.clone(), v.to_value());
                }
                serde_json::Value::Object(m)
            }
        }
    }
}

fn newline(out: &mut String, depth: usize) {
    out.push('\n');
    for _ in 0..depth {
        out.push_str("  ");
    }
}

/// A JSON string. Control characters are always escaped as `\uXXXX`; with `ascii`, every
/// non-ASCII character is too (UTF-16 surrogate pairs above the Basic Multilingual Plane).
fn write_str(out: &mut String, s: &str, ascii: bool) {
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
            c if (c as u32) < 0x20 || (ascii && (c as u32) > 0x7e) => {
                let mut buf = [0u16; 2];
                for unit in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{:04x}", unit);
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
    fn dump_matches_the_python_layout() {
        let v = obj![("b", 1i64), ("a", vec![true, false]), ("e", Json::Arr(vec![])), ("o", Json::Obj(vec![]))];
        assert_eq!(v.dump(false), "{\n  \"b\": 1,\n  \"a\": [\n    true,\n    false\n  ],\n  \"e\": [],\n  \"o\": {}\n}\n");
        assert_eq!(v.dump(true), "{\n  \"a\": [\n    true,\n    false\n  ],\n  \"b\": 1,\n  \"e\": [],\n  \"o\": {}\n}\n");
    }

    #[test]
    fn non_ascii_is_escaped() {
        let v = Json::Str("Phase 2 \u{2014} \"x\"\\ \u{1F600} \u{7f}".into());
        assert_eq!(v.dump(false), "\"Phase 2 \\u2014 \\\"x\\\"\\\\ \\ud83d\\ude00 \\u007f\"\n");
    }

    #[test]
    fn unicode_dump_keeps_non_ascii() {
        let v = Json::Str("f\u{2080} \u{7f} \"x\"\n".into());
        assert_eq!(v.dump_unicode(), "\"f\u{2080} \u{7f} \\\"x\\\"\\n\"\n");
    }

    #[test]
    fn value_comparison_ignores_key_order() {
        let a = obj![("x", 1i64), ("y", "z")];
        let b: serde_json::Value = serde_json::from_str("{\"y\": \"z\", \"x\": 1}").unwrap();
        assert_eq!(a.to_value(), b);
    }
}
