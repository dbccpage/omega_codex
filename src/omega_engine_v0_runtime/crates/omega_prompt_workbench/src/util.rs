//! Small shared helpers: digests, canonical JSON text, integer-only checks,
//! secret-shaped string scan. No clock, no environment. AuthorityEffect: None.

use serde_json::{Number, Value};
use sha2::{Digest, Sha256};
use std::sync::OnceLock;

pub fn sha256_hex(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Write `value` as JSON text with every object's keys in byte order. This does
/// not depend on serde_json's map type, so output is stable whatever features
/// other crates in the build enable. Numbers keep their exact lexeme.
pub fn canonical_json(value: &Value, pretty: bool) -> String {
    let mut out = String::new();
    write_value(value, pretty, 0, &mut out);
    out
}

/// Pretty canonical JSON plus a trailing newline: the bytes written to files.
pub fn canonical_file_bytes(value: &Value) -> Vec<u8> {
    let mut text = canonical_json(value, true);
    text.push('\n');
    text.into_bytes()
}

fn indent(depth: usize, out: &mut String) {
    for _ in 0..depth {
        out.push_str("  ");
    }
}

fn write_string(s: &str, out: &mut String) {
    // serde_json::to_string on a &str cannot fail.
    out.push_str(&serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned()));
}

fn write_value(value: &Value, pretty: bool, depth: usize, out: &mut String) {
    match value {
        Value::Object(map) => {
            if map.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            out.push('{');
            for (i, key) in keys.into_iter().enumerate() {
                if i != 0 {
                    out.push(',');
                }
                if pretty {
                    out.push('\n');
                    indent(depth + 1, out);
                }
                write_string(key, out);
                out.push(':');
                if pretty {
                    out.push(' ');
                }
                write_value(&map[key], pretty, depth + 1, out);
            }
            if pretty {
                out.push('\n');
                indent(depth, out);
            }
            out.push('}');
        }
        Value::Array(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i != 0 {
                    out.push(',');
                }
                if pretty {
                    out.push('\n');
                    indent(depth + 1, out);
                }
                write_value(item, pretty, depth + 1, out);
            }
            if pretty {
                out.push('\n');
                indent(depth, out);
            }
            out.push(']');
        }
        Value::String(s) => write_string(s, out),
        other => out.push_str(&other.to_string()),
    }
}

/// True when the number is written as a plain integer that fits `i64`.
pub fn is_integer_number(n: &Number) -> bool {
    let lexeme = n.to_string();
    let digits = lexeme.strip_prefix('-').unwrap_or(&lexeme);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) && n.as_i64().is_some()
}

/// Path of the first number in `value` that is not a plain integer.
pub fn first_non_integer(value: &Value, path: &str) -> Option<String> {
    match value {
        Value::Number(n) if !is_integer_number(n) => Some(format!("{path} = {n}")),
        Value::Array(items) => items
            .iter()
            .enumerate()
            .find_map(|(i, v)| first_non_integer(v, &format!("{path}[{i}]"))),
        Value::Object(map) => {
            let mut keys: Vec<&String> = map.keys().collect();
            keys.sort();
            keys.into_iter()
                .find_map(|k| first_non_integer(&map[k], &format!("{path}.{k}")))
        }
        _ => None,
    }
}

/// Names of secret-shaped strings found in `text` (values, not variable names).
pub fn secret_shapes(text: &str) -> Vec<&'static str> {
    static PATTERNS: OnceLock<Vec<(&'static str, regex::Regex)>> = OnceLock::new();
    let patterns = PATTERNS.get_or_init(|| {
        [
            ("openrouter_key", r"sk-or-[A-Za-z0-9_\-]{8,}"),
            ("api_key", r"\bsk-[A-Za-z0-9_\-]{20,}"),
            ("bearer_token", r"(?i)\bbearer\s+[A-Za-z0-9._~+/\-]{20,}"),
            ("private_key", r"-----BEGIN [A-Z ]*PRIVATE KEY-----"),
            ("github_token", r"\bgh[pousr]_[A-Za-z0-9]{20,}"),
            ("aws_access_key", r"\bAKIA[0-9A-Z]{16}\b"),
            ("clerk_secret", r"\bsk_(?:live|test)_[A-Za-z0-9]{8,}"),
        ]
        .into_iter()
        .filter_map(|(name, re)| regex::Regex::new(re).ok().map(|r| (name, r)))
        .collect()
    });
    patterns
        .iter()
        .filter(|(_, re)| re.is_match(text))
        .map(|(name, _)| *name)
        .collect()
}

/// `1234567` -> `1,234,567`.
pub fn group_digits(n: i64) -> String {
    let digits = n.unsigned_abs().to_string();
    let mut out = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i != 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    if n < 0 {
        format!("-{out}")
    } else {
        out
    }
}

/// Replace each `{{NAME}}` in `template` with the value for NAME in one pass.
/// A name with no value is an unresolved placeholder and refuses. Replacement
/// text is never rescanned, so a value may itself contain `{{`.
pub fn fill_template(
    template: &str,
    values: &[(&str, &str)],
) -> Result<String, omega_symbol_game_runtime::refusal::Refusal> {
    let mut out = String::with_capacity(template.len());
    let mut rest = template;
    while let Some(open) = rest.find("{{") {
        out.push_str(&rest[..open]);
        let after = &rest[open + 2..];
        let Some(close) = after.find("}}") else {
            return Err(crate::refuse(
                "UNRESOLVED_PLACEHOLDER",
                "a template placeholder is not closed",
            ));
        };
        let name = &after[..close];
        match values.iter().find(|(k, _)| *k == name) {
            Some((_, v)) => out.push_str(v),
            None => {
                return Err(crate::refuse(
                    "UNRESOLVED_PLACEHOLDER",
                    format!("template placeholder {{{{{name}}}}} has no value"),
                ))
            }
        }
        rest = &after[close + 2..];
    }
    out.push_str(rest);
    Ok(out)
}

/// First `{{...}}` left in `text`, with its byte span.
pub fn find_placeholder(text: &str) -> Option<(usize, usize)> {
    static RE: OnceLock<Option<regex::Regex>> = OnceLock::new();
    let re = RE.get_or_init(|| regex::Regex::new(r"\{\{[^{}]*\}\}").ok());
    re.as_ref()?.find(text).map(|m| (m.start(), m.end()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn digits_group_in_threes() {
        assert_eq!(group_digits(0), "0");
        assert_eq!(group_digits(999), "999");
        assert_eq!(group_digits(1000), "1,000");
        assert_eq!(group_digits(97000), "97,000");
        assert_eq!(group_digits(-1234567), "-1,234,567");
    }

    #[test]
    fn fill_template_is_single_pass_and_refuses_unknown_names() {
        let out = fill_template("a {{X}} b", &[("X", "{{Y}}")]).unwrap();
        assert_eq!(out, "a {{Y}} b");
        assert_eq!(
            fill_template("a {{Z}}", &[("X", "1")]).unwrap_err().code,
            "UNRESOLVED_PLACEHOLDER"
        );
        assert_eq!(
            fill_template("a {{X", &[("X", "1")]).unwrap_err().code,
            "UNRESOLVED_PLACEHOLDER"
        );
    }

    #[test]
    fn placeholder_span_is_byte_exact() {
        let t = "ab {{TOPIC}} cd";
        let (s, e) = find_placeholder(t).unwrap();
        assert_eq!(&t[s..e], "{{TOPIC}}");
        assert!(find_placeholder("no braces").is_none());
    }

    #[test]
    fn canonical_json_sorts_keys_and_sha_is_stable() {
        let a = serde_json::json!({"b": 1, "a": 2});
        let b = serde_json::json!({"a": 2, "b": 1});
        assert_eq!(canonical_json(&a, false), canonical_json(&b, false));
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
    }

    #[test]
    fn secret_shapes_are_found_in_values() {
        assert!(secret_shapes("plain words only").is_empty());
        assert!(!secret_shapes("key sk-abcdefghijklmnopqrstuvwxyz0123456789").is_empty());
    }
}
