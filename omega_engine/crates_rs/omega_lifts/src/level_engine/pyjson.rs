//! The Level Engine's canonical bytes. AuthorityEffect: None.
//!
//! The bytes Python wrote with `json.dumps(obj, sort_keys=True, indent=2,
//! ensure_ascii=True) + "\n"`: sorted keys, two-space indent, ASCII with
//! lowercase `\uXXXX` escapes, final newline. Numbers must be integers; any
//! other number is refused as `RR-FLOAT`, as the Python writer refused it.
//! Digests are `sha256:<hex>` over those bytes.

use serde_json::Value;
use sha2::{Digest, Sha256};

/// A refusal with the stable code the Python engine raised.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub code: String,
    pub detail: String,
}

impl Refusal {
    pub fn new(code: &str, detail: impl Into<String>) -> Self {
        Self {
            code: code.to_owned(),
            detail: detail.into(),
        }
    }
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.detail.is_empty() {
            write!(f, "{}", self.code)
        } else {
            write!(f, "{}: {}", self.code, self.detail)
        }
    }
}

impl std::error::Error for Refusal {}

/// The integer text of a JSON number, or `RR-FLOAT`.
pub fn integer_text(number: &serde_json::Number) -> Result<String, Refusal> {
    if let Some(value) = number.as_i64() {
        return Ok(value.to_string());
    }
    if let Some(value) = number.as_u64() {
        return Ok(value.to_string());
    }
    let text = number.to_string();
    let digits = text.strip_prefix('-').unwrap_or(&text);
    if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(text);
    }
    Err(Refusal::new("RR-FLOAT", format!("float {text}")))
}

fn push_string(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(ch),
            _ => {
                let mut units = [0u16; 2];
                for unit in ch.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
        }
    }
    out.push('"');
}

fn push_value(out: &mut String, value: &Value, depth: usize) -> Result<(), Refusal> {
    match value {
        Value::Null => out.push_str("null"),
        Value::Bool(true) => out.push_str("true"),
        Value::Bool(false) => out.push_str("false"),
        Value::Number(number) => {
            let text = integer_text(number)?;
            out.push_str(if text == "-0" { "0" } else { &text });
        }
        Value::String(text) => push_string(out, text),
        Value::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return Ok(());
            }
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push('\n');
                out.push_str(&"  ".repeat(depth + 1));
                push_value(out, item, depth + 1)?;
            }
            out.push('\n');
            out.push_str(&"  ".repeat(depth));
            out.push(']');
        }
        Value::Object(fields) => {
            if fields.is_empty() {
                out.push_str("{}");
                return Ok(());
            }
            let mut keys: Vec<&String> = fields.keys().collect();
            keys.sort();
            out.push('{');
            for (index, key) in keys.into_iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push('\n');
                out.push_str(&"  ".repeat(depth + 1));
                push_string(out, key);
                out.push_str(": ");
                push_value(out, &fields[key], depth + 1)?;
            }
            out.push('\n');
            out.push_str(&"  ".repeat(depth));
            out.push('}');
        }
    }
    Ok(())
}

/// The canonical bytes of one value, with the final newline.
pub fn dumps(value: &Value) -> Result<Vec<u8>, Refusal> {
    let mut out = String::new();
    push_value(&mut out, value, 0)?;
    out.push('\n');
    Ok(out.into_bytes())
}

/// Lowercase hex SHA-256 of bytes.
pub fn sha256_hex(data: &[u8]) -> String {
    let digest = Sha256::digest(data);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

/// `sha256:<hex>` of bytes.
pub fn sha256_tag(data: &[u8]) -> String {
    format!("sha256:{}", sha256_hex(data))
}

/// `sha256:<hex>` of a value's canonical bytes.
pub fn digest_of(value: &Value) -> Result<String, Refusal> {
    Ok(sha256_tag(&dumps(value)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn layout_matches_the_python_writer() {
        let value = json!({"b": [1, {"x": []}], "a": {}, "s": "é\u{7f}\"\n😀"});
        let text = String::from_utf8(dumps(&value).unwrap()).unwrap();
        let want = "{\n  \"a\": {},\n  \"b\": [\n    1,\n    {\n      \"x\": []\n    }\n  ],\n  \"s\": \"\\u00e9\\u007f\\\"\\n\\ud83d\\ude00\"\n}\n";
        assert_eq!(text, want);
    }

    #[test]
    fn non_integers_are_refused() {
        let value: Value = serde_json::from_str("[1.5]").unwrap();
        assert_eq!(dumps(&value).unwrap_err().code, "RR-FLOAT");
    }

    #[test]
    fn digest_is_tagged() {
        assert_eq!(
            digest_of(&json!([])).unwrap(),
            "sha256:".to_owned() + &sha256_hex(b"[]\n")
        );
    }
}
