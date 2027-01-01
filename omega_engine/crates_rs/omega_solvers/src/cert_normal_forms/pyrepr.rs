//! Python-style renderings used in refusal and violation messages.
//! AuthorityEffect: None.
//!
//! Sets render sorted, so a message no longer depends on hash order.

use serde_json::Value;
use std::collections::BTreeSet;

/// `repr(str)` for the common cases: single quotes unless the text holds a
/// single quote and no double quote.
pub fn str_repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(text.len() + 2);
    out.push(quote);
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// `repr(set_of_str)` with sorted members; the empty set is `set()`.
pub fn set_repr(items: &BTreeSet<String>) -> String {
    if items.is_empty() {
        return "set()".to_owned();
    }
    let inner: Vec<String> = items.iter().map(|s| str_repr(s)).collect();
    format!("{{{}}}", inner.join(", "))
}

/// `repr(list_of_str)`.
pub fn list_repr<'a>(items: impl IntoIterator<Item = &'a String>) -> String {
    let inner: Vec<String> = items.into_iter().map(|s| str_repr(s)).collect();
    format!("[{}]", inner.join(", "))
}

/// `repr` of a JSON value read as the Python value it came from.
pub fn value_repr(value: &Value) -> String {
    match value {
        Value::Null => "None".to_owned(),
        Value::Bool(true) => "True".to_owned(),
        Value::Bool(false) => "False".to_owned(),
        Value::Number(n) => n.to_string(),
        Value::String(s) => str_repr(s),
        Value::Array(items) => {
            let inner: Vec<String> = items.iter().map(value_repr).collect();
            format!("[{}]", inner.join(", "))
        }
        Value::Object(map) => {
            let inner: Vec<String> = map
                .iter()
                .map(|(k, v)| format!("{}: {}", str_repr(k), value_repr(v)))
                .collect();
            format!("{{{}}}", inner.join(", "))
        }
    }
}

/// `str` of a JSON value read as the Python value it came from.
pub fn value_str(value: &Value) -> String {
    match value {
        Value::String(s) => s.clone(),
        other => value_repr(other),
    }
}

/// `repr(tuple_of_int)`.
pub fn int_tuple_repr(items: &[i64]) -> String {
    if items.len() == 1 {
        return format!("({},)", items[0]);
    }
    let inner: Vec<String> = items.iter().map(i64::to_string).collect();
    format!("({})", inner.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_like_python() {
        let set: BTreeSet<String> = ["B", "A"].iter().map(|s| s.to_string()).collect();
        assert_eq!(set_repr(&set), "{'A', 'B'}");
        assert_eq!(str_repr("it's"), "\"it's\"");
        assert_eq!(int_tuple_repr(&[1, 0]), "(1, 0)");
        assert_eq!(value_repr(&serde_json::json!(null)), "None");
    }
}
