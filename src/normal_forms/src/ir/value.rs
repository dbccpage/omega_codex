//! Exact integer/JSON value helpers for the NF-IR micro-kernel.
//!
//! Uses Python-compatible equality on booleans and integers (`true == 1`,
//! `false == 0`) and deterministic string rendering without floating-point
//! operations or panics.
//!
//! AuthorityEffect: None.

use serde_json::Value;

/// Exact integer value for JSON booleans and integers.
fn as_exact_i128(v: &Value) -> Option<i128> {
    match v {
        Value::Bool(b) => Some(if *b { 1 } else { 0 }),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Some(i128::from(i))
            } else {
                n.as_u64().map(i128::from)
            }
        }
        _ => None,
    }
}

/// Equality over JSON values matching Python `==` for booleans and integers,
/// and structural equality for all other variants.
pub fn val_eq(a: &Value, b: &Value) -> bool {
    if let (Some(ia), Some(ib)) = (as_exact_i128(a), as_exact_i128(b)) {
        return ia == ib;
    }
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::String(sa), Value::String(sb)) => sa == sb,
        (Value::Number(na), Value::Number(nb)) => na == nb,
        (Value::Array(xa), Value::Array(xb)) => {
            xa.len() == xb.len() && xa.iter().zip(xb).all(|(x, y)| val_eq(x, y))
        }
        (Value::Object(ma), Value::Object(mb)) => {
            ma.len() == mb.len()
                && ma
                    .iter()
                    .all(|(k, va)| mb.get(k).is_some_and(|vb| val_eq(va, vb)))
        }
        _ => false,
    }
}

/// Python-like `str()` rendering for JSON values.
pub fn val_str(v: &Value) -> String {
    match v {
        Value::Null => "None".to_string(),
        Value::Bool(true) => "True".to_string(),
        Value::Bool(false) => "False".to_string(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => s.clone(),
        other => val_repr(other),
    }
}

/// Python-like single-quoted string `repr()` with deterministic escaping.
pub fn str_repr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('\'');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\'' => out.push_str("\\'"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('\'');
    out
}

/// Python-like `repr()` rendering for JSON values.
pub fn val_repr(v: &Value) -> String {
    match v {
        Value::Null => "None".to_string(),
        Value::Bool(true) => "True".to_string(),
        Value::Bool(false) => "False".to_string(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => str_repr(s),
        Value::Array(items) => {
            let parts: Vec<String> = items.iter().map(val_repr).collect();
            format!("[{}]", parts.join(", "))
        }
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            let parts: Vec<String> = keys
                .into_iter()
                .filter_map(|k| map.get(k).map(|val| format!("{}: {}", str_repr(k), val_repr(val))))
                .collect();
            format!("{{{}}}", parts.join(", "))
        }
    }
}

/// Python-like `repr()` of a list of strings.
pub fn str_list_repr(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| str_repr(s)).collect();
    format!("[{}]", parts.join(", "))
}

/// Python-like `repr()` of a tuple of already-rendered strings (preserving 1-tuple trailing comma).
pub fn tuple_repr(parts: &[String]) -> String {
    if parts.len() == 1 {
        format!("({},)", parts[0])
    } else {
        format!("({})", parts.join(", "))
    }
}

/// Python-like `repr()` of a tuple of raw strings.
pub fn str_tuple_repr(items: &[String]) -> String {
    let parts: Vec<String> = items.iter().map(|s| str_repr(s)).collect();
    tuple_repr(&parts)
}

/// Python-like truthiness predicate for JSON values.
pub fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => {
            if let Some(i) = as_exact_i128(v) {
                i != 0
            } else {
                let s = n.to_string();
                s != "0" && s != "-0" && s != "0.0" && s != "-0.0"
            }
        }
        Value::String(s) => !s.is_empty(),
        Value::Array(items) => !items.is_empty(),
        Value::Object(map) => !map.is_empty(),
    }
}
