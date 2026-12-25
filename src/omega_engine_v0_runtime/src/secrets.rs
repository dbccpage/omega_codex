//! `.env` secret loader and redaction boundary.
//!
//! Matches the contract from `src/omega_engine/woland/providers/credentials.rs`:
//! - Explicit `.env` file first, inherited process environment second.
//! - `SecretString` intentionally derives neither `Clone`, `Debug`, nor
//!   `Serialize`. Its `Debug`/`Display` always print `"[REDACTED]"`.
//! - Memory is overwritten with zero bytes on `Drop`.
//! AuthorityEffect: None.

use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

pub const KEY_OPENROUTER: &str = "OPENROUTER_API_KEY";
pub const KEY_NVIDIA: &str = "NVIDIA_API_KEY";
pub const KEY_GEMINI: &str = "GEMINI_API_KEY";

pub struct SecretString(String);

impl SecretString {
    pub fn new(raw: String) -> Self {
        Self(raw)
    }

    pub(crate) fn expose(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for SecretString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[REDACTED]")
    }
}

impl fmt::Display for SecretString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[REDACTED]")
    }
}

impl Drop for SecretString {
    fn drop(&mut self) {
        // SAFETY: overwriting UTF-8 bytes with ASCII 0 preserves valid UTF-8.
        let bytes = unsafe { self.0.as_bytes_mut() };
        for b in bytes.iter_mut() {
            *b = 0;
        }
    }
}

pub fn parse_env_text(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for raw in text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let line = line.strip_prefix("export ").unwrap_or(line);
        let Some((k, v)) = line.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        let val = if val.len() >= 2
            && ((val.starts_with('"') && val.ends_with('"'))
                || (val.starts_with('\'') && val.ends_with('\'')))
        {
            &val[1..val.len() - 1]
        } else {
            val
        };
        if !key.is_empty() && !val.is_empty() {
            out.insert(key.to_string(), val.to_string());
        }
    }
    out
}

pub fn load_secret(env_file: Option<&Path>, key_name: &str) -> Option<SecretString> {
    if let Some(path) = env_file {
        if let Ok(bytes) = std::fs::read(path) {
            let bytes = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(&bytes);
            if let Ok(text) = std::str::from_utf8(bytes) {
                if let Some(val) = parse_env_text(text).get(key_name) {
                    if !val.trim().is_empty() {
                        return Some(SecretString::new(val.trim().to_string()));
                    }
                }
            }
        }
    }
    std::env::var(key_name)
        .ok()
        .map(|v| v.trim().to_string())
        .filter(|v| !v.is_empty())
        .map(SecretString::new)
}

pub fn key_name_for_provider(provider: &str) -> Option<&'static str> {
    match provider {
        "openrouter" => Some(KEY_OPENROUTER),
        "nvidia" => Some(KEY_NVIDIA),
        "gemini" | "google" => Some(KEY_GEMINI),
        _ => None,
    }
}

/// Scrub every non-empty secret value from any output, error, trace, or narrative.
pub fn redact_secrets(text: &str, secrets: &[&SecretString]) -> String {
    let mut out = text.to_string();
    for s in secrets {
        let raw = s.expose();
        if !raw.is_empty() {
            out = out.replace(raw, "[REDACTED]");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn secret_string_debug_and_display_are_redacted() {
        let sec = SecretString::new("sk-or-canary-99999".to_string());
        assert_eq!(format!("{sec:?}"), "[REDACTED]");
        assert_eq!(format!("{sec}"), "[REDACTED]");
        let scrubbed = redact_secrets("error bearer sk-or-canary-99999 leaked", &[&sec]);
        assert!(!scrubbed.contains("sk-or-canary-99999"));
        assert!(scrubbed.contains("[REDACTED]"));
    }

    #[test]
    fn parse_env_handles_quotes_comments_and_export() {
        let parsed = parse_env_text(
            "# comment\nOPENROUTER_API_KEY=\"sk-or-test\"\nexport NVIDIA_API_KEY='nvapi-test'\nEMPTY=\n",
        );
        assert_eq!(parsed.get(KEY_OPENROUTER).map(String::as_str), Some("sk-or-test"));
        assert_eq!(parsed.get(KEY_NVIDIA).map(String::as_str), Some("nvapi-test"));
        assert!(!parsed.contains_key("EMPTY"));
    }
}
