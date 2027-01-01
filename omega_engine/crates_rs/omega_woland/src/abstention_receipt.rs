//! Typed receipts, witnesses, and number-free JSON envelopes for the
//! Woland report-descent and F_2 parity obstruction gate.
//!
//! All numeric quantities in wire envelopes are encoded as canonical
//! nonnegative decimal strings (`0|[1-9][0-9]*`) with checked integer
//! conversions (`checked_*` / `try_from`) and zero floating-point operations.
//! Every positive certificate and abstention receipt carries enum-enforced
//! `authority_effect: "None"` and a domain-separated SHA-256 envelope digest:
//!
//! ```text
//! SHA-256(fixed_type_version_tag || 0x00 || canonical_bytes(body_without_envelope_sha256))
//! ```
//!
//! The `envelope_sha256` is always kept strictly distinct from raw
//! `payload_sha256` digests of underlying `ClaimReceipt` check files on disk.
//! AuthorityEffect: None.

// Origin: omega_engine/crates_rs/omega_woland/src/abstention_receipt.rs
// Claim: urn:omega:crates_rs:omega-woland:abstention-receipt:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Typed finite gate envelopes and abstention receipts; grants no authority.

use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fmt;

/// Pinned pre-link SHA-256 of `omega_codex@17dab78b:dag/derivation_dag.json` (post-#337 `origin/main`).
/// Pre-#337 `2f2a266f` digest was `cb7f6d0277f4a512da1f1923229b0cf8de73b0ca7dfa9ee1a7af21d60852c621`.
/// Configurable via `PinnedTermsSnapshot::new` so a future snapshot can be pinned explicitly.
pub const PINNED_DERIVATION_DAG_SHA256: &str =
    "ad9b0b08a0c6b45d9cd47a03ab0bfe4577712a1827e242fbb05373707484a640";

pub const FACTOR_WITNESS_TAG: &str = "omega.woland.factor-witness.v1";
pub const PARITY_SOLUTION_TAG: &str = "omega.woland.parity-solution-witness.v1";
pub const CONJUNCTION_WITNESS_TAG: &str = "omega.woland.descent-conjunction-witness.v1";
pub const ABSTENTION_RECEIPT_TAG: &str = "omega.woland.abstention-receipt.v1";
pub const REPAIR_PROGRESS_TAG: &str = "omega.woland.obstruction-repair-progress.v1";
pub const REPORT_DESCENT_INPUT_TAG: &str = "omega.woland.report-descent-input.v1";
pub const PARITY_SYSTEM_INPUT_TAG: &str = "omega.woland.parity-system-input.v1";
pub const ALLOWED_CHANNEL_TAG: &str = "omega.woland.allowed-channel.v1";
/// Domain tag for the full normalized acceptance-request commitment (`request_sha256`).
pub const REQUEST_COMMITMENT_TAG: &str = "omega.woland.descent-request-commitment.v1";
/// Domain tag for the normalized semantic-task commitment used by repair receipts.
pub const SEMANTIC_TASK_INPUT_TAG: &str = "omega.woland.semantic-task-input.v1";
/// Sentinel `request_sha256` used only when no request could be parsed (operational refusal).
pub const UNPARSED_REQUEST_SHA256: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

pub const MAX_STRICT_JCS_BYTES: usize = 4 * 1024 * 1024;
pub const MAX_STRICT_JCS_DEPTH: u32 = 64;
pub const MAX_STRICT_JCS_NODES: u32 = 65_536;

/// Enum-enforced `AuthorityEffect: None`. No other variant exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AuthorityEffect {
    #[serde(rename = "None")]
    None,
}

impl AuthorityEffect {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "None",
        }
    }
}

/// A failure while parsing or encoding a number-free receipt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJcsError {
    InputTooLarge,
    Utf8BomForbidden,
    InvalidUtf8,
    SyntaxError(String),
    NumberTokenForbidden(String),
    UnpairedSurrogate,
    DuplicateKey(String),
    DepthLimitExceeded,
    NodeLimitExceeded,
    InvalidDecimalString(String),
    IntegerOverflow(String),
    InvalidDomainTag(String),
    BodyMustBeObject,
    ReservedEnvelopeDigestKey,
}

impl StrictJcsError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::InputTooLarge => "JCS_INPUT_TOO_LARGE",
            Self::Utf8BomForbidden => "JCS_UTF8_BOM_FORBIDDEN",
            Self::InvalidUtf8 => "JCS_INVALID_UTF8",
            Self::SyntaxError(_) => "JCS_SYNTAX_ERROR",
            Self::NumberTokenForbidden(_) => "JCS_NUMBER_TOKEN_FORBIDDEN",
            Self::UnpairedSurrogate => "JCS_UNPAIRED_SURROGATE",
            Self::DuplicateKey(_) => "JCS_DUPLICATE_KEY",
            Self::DepthLimitExceeded => "JCS_DEPTH_LIMIT_EXCEEDED",
            Self::NodeLimitExceeded => "JCS_NODE_LIMIT_EXCEEDED",
            Self::InvalidDecimalString(_) => "JCS_INVALID_DECIMAL_STRING",
            Self::IntegerOverflow(_) => "JCS_INTEGER_OVERFLOW",
            Self::InvalidDomainTag(_) => "JCS_INVALID_DOMAIN_TAG",
            Self::BodyMustBeObject => "JCS_BODY_MUST_BE_OBJECT",
            Self::ReservedEnvelopeDigestKey => "JCS_RESERVED_ENVELOPE_DIGEST_KEY",
        }
    }
}

impl fmt::Display for StrictJcsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

impl std::error::Error for StrictJcsError {}

/// Receipt value tree. Numeric quantities travel as decimal strings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJcsValue {
    Null,
    Bool(bool),
    String(String),
    Array(Vec<StrictJcsValue>),
    Object(Vec<(String, StrictJcsValue)>),
}

impl StrictJcsValue {
    pub fn string(value: impl Into<String>) -> Self {
        Self::String(value.into())
    }

    pub fn opt_string(value: &Option<String>) -> Self {
        match value {
            Some(text) => Self::String(text.clone()),
            None => Self::Null,
        }
    }

    pub fn to_serde_value(&self) -> Value {
        match self {
            Self::Null => Value::Null,
            Self::Bool(b) => Value::Bool(*b),
            Self::String(s) => Value::String(s.clone()),
            Self::Array(items) => Value::Array(items.iter().map(Self::to_serde_value).collect()),
            Self::Object(pairs) => {
                let mut ordered = pairs.clone();
                ordered.sort_by(|left, right| left.0.encode_utf16().cmp(right.0.encode_utf16()));
                let mut map = Map::new();
                for (k, v) in ordered {
                    map.insert(k, v.to_serde_value());
                }
                Value::Object(map)
            }
        }
    }
}

/// Checks whether `text` matches `0|[1-9][0-9]*` exactly.
pub fn is_canonical_nonneg_decimal(text: &str) -> bool {
    let bytes = text.as_bytes();
    if bytes.is_empty() {
        return false;
    }
    if bytes == b"0" {
        return true;
    }
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !matches!(first, b'1'..=b'9') {
        return false;
    }
    bytes.iter().all(u8::is_ascii_digit)
}

/// Encodes a `u64` as a canonical nonnegative decimal string (`0|[1-9][0-9]*`).
pub fn encode_u64_decimal(value: u64) -> String {
    value.to_string()
}

/// Encodes a `usize` via checked `u64::try_from` into a canonical decimal string.
pub fn encode_usize_decimal(value: usize) -> Result<String, StrictJcsError> {
    let as_u64 = u64::try_from(value)
        .map_err(|_| StrictJcsError::IntegerOverflow("usize exceeds u64".into()))?;
    Ok(encode_u64_decimal(as_u64))
}

/// Parses a canonical decimal string (`0|[1-9][0-9]*`) into `u64` with checked arithmetic.
pub fn parse_u64_decimal(text: &str) -> Result<u64, StrictJcsError> {
    if !is_canonical_nonneg_decimal(text) {
        return Err(StrictJcsError::InvalidDecimalString(text.to_owned()));
    }
    let mut acc = 0u64;
    for &byte in text.as_bytes() {
        let digit = u64::from(
            byte.checked_sub(b'0')
                .ok_or_else(|| StrictJcsError::InvalidDecimalString(text.to_owned()))?,
        );
        acc = acc
            .checked_mul(10)
            .and_then(|v| v.checked_add(digit))
            .ok_or_else(|| StrictJcsError::IntegerOverflow(text.to_owned()))?;
    }
    Ok(acc)
}

/// Parses a canonical decimal string (`0|[1-9][0-9]*`) into `usize` with checked arithmetic.
pub fn parse_usize_decimal(text: &str) -> Result<usize, StrictJcsError> {
    let value = parse_u64_decimal(text)?;
    usize::try_from(value).map_err(|_| StrictJcsError::IntegerOverflow(text.to_owned()))
}

/// Raw lowercase hex SHA-256 over arbitrary payload bytes (distinct from envelope digests).
pub fn raw_payload_sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Checks whether a string is a lowercase 64-hex SHA-256 digest.
pub fn is_lowercase_sha256_hex(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}

/// Parses the receipt profile from UTF-8 bytes.
/// - Rejects UTF-8 BOM, malformed UTF-8, and unpaired UTF-16 surrogates.
/// - Rejects ALL JSON number tokens (integers must be canonical decimal strings).
/// - Rejects duplicate object keys after unescaping (e.g. `{"a":"1","\u0061":"2"}`).
pub fn parse_strict_jcs_bytes(bytes: &[u8]) -> Result<StrictJcsValue, StrictJcsError> {
    if bytes.len() > MAX_STRICT_JCS_BYTES {
        return Err(StrictJcsError::InputTooLarge);
    }
    if bytes.starts_with(&[0xEF, 0xBB, 0xBF]) {
        return Err(StrictJcsError::Utf8BomForbidden);
    }
    let text = std::str::from_utf8(bytes).map_err(|_| StrictJcsError::InvalidUtf8)?;
    let mut parser = StrictJcsParser {
        src: text,
        pos: 0,
        depth: 0,
        nodes: 0,
    };
    parser.skip_ws();
    let value = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.src.len() {
        return Err(StrictJcsError::SyntaxError(format!(
            "trailing bytes at offset {}",
            parser.pos
        )));
    }
    Ok(value)
}

struct StrictJcsParser<'a> {
    src: &'a str,
    pos: usize,
    depth: u32,
    nodes: u32,
}

impl<'a> StrictJcsParser<'a> {
    fn rest(&self) -> &'a str {
        self.src.get(self.pos..).unwrap_or("")
    }

    fn peek(&self) -> Option<char> {
        self.rest().chars().next()
    }

    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos = self.pos.checked_add(ch.len_utf8())?;
        Some(ch)
    }

    fn eat(&mut self, expected: char) -> bool {
        if self.peek() == Some(expected) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\t' | '\n' | '\r')) {
            self.bump();
        }
    }

    fn enter(&mut self) -> Result<(), StrictJcsError> {
        let next = self
            .depth
            .checked_add(1)
            .ok_or(StrictJcsError::DepthLimitExceeded)?;
        if next > MAX_STRICT_JCS_DEPTH {
            return Err(StrictJcsError::DepthLimitExceeded);
        }
        self.depth = next;
        Ok(())
    }

    fn leave(&mut self) -> Result<(), StrictJcsError> {
        self.depth = self
            .depth
            .checked_sub(1)
            .ok_or_else(|| StrictJcsError::SyntaxError("depth underflow".into()))?;
        Ok(())
    }

    fn parse_value(&mut self) -> Result<StrictJcsValue, StrictJcsError> {
        let next_nodes = self
            .nodes
            .checked_add(1)
            .ok_or(StrictJcsError::NodeLimitExceeded)?;
        if next_nodes > MAX_STRICT_JCS_NODES {
            return Err(StrictJcsError::NodeLimitExceeded);
        }
        self.nodes = next_nodes;
        match self.peek() {
            Some('n') => self.parse_literal("null").map(|()| StrictJcsValue::Null),
            Some('t') => self
                .parse_literal("true")
                .map(|()| StrictJcsValue::Bool(true)),
            Some('f') => self
                .parse_literal("false")
                .map(|()| StrictJcsValue::Bool(false)),
            Some('"') => self.parse_string().map(StrictJcsValue::String),
            Some('[') => self.parse_array(),
            Some('{') => self.parse_object(),
            Some('-' | '0'..='9') => Err(StrictJcsError::NumberTokenForbidden(format!(
                "JSON number token forbidden at byte {}",
                self.pos
            ))),
            _ => Err(StrictJcsError::SyntaxError(format!(
                "unexpected token at byte {}",
                self.pos
            ))),
        }
    }

    fn parse_literal(&mut self, literal: &str) -> Result<(), StrictJcsError> {
        if self.rest().starts_with(literal) {
            self.pos = self
                .pos
                .checked_add(literal.len())
                .ok_or(StrictJcsError::InputTooLarge)?;
            Ok(())
        } else {
            Err(StrictJcsError::SyntaxError(format!(
                "expected {literal} at byte {}",
                self.pos
            )))
        }
    }

    fn parse_array(&mut self) -> Result<StrictJcsValue, StrictJcsError> {
        self.bump();
        self.enter()?;
        self.skip_ws();
        let mut items = Vec::new();
        if self.eat(']') {
            self.leave()?;
            return Ok(StrictJcsValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            if self.eat(',') {
                self.skip_ws();
                continue;
            }
            if self.eat(']') {
                self.leave()?;
                return Ok(StrictJcsValue::Array(items));
            }
            return Err(StrictJcsError::SyntaxError(format!(
                "expected ',' or ']' at byte {}",
                self.pos
            )));
        }
    }

    fn parse_object(&mut self) -> Result<StrictJcsValue, StrictJcsError> {
        self.bump();
        self.enter()?;
        self.skip_ws();
        let mut pairs = Vec::new();
        if self.eat('}') {
            self.leave()?;
            return Ok(StrictJcsValue::Object(pairs));
        }
        let mut seen = BTreeSet::new();
        loop {
            if self.peek() != Some('"') {
                return Err(StrictJcsError::SyntaxError(format!(
                    "expected object key string at byte {}",
                    self.pos
                )));
            }
            let key = self.parse_string()?;
            if !seen.insert(key.clone()) {
                return Err(StrictJcsError::DuplicateKey(key));
            }
            self.skip_ws();
            if !self.eat(':') {
                return Err(StrictJcsError::SyntaxError(format!(
                    "expected ':' at byte {}",
                    self.pos
                )));
            }
            self.skip_ws();
            let value = self.parse_value()?;
            pairs.push((key, value));
            self.skip_ws();
            if self.eat(',') {
                self.skip_ws();
                continue;
            }
            if self.eat('}') {
                self.leave()?;
                return Ok(StrictJcsValue::Object(pairs));
            }
            return Err(StrictJcsError::SyntaxError(format!(
                "expected ',' or '}}' at byte {}",
                self.pos
            )));
        }
    }

    fn parse_string(&mut self) -> Result<String, StrictJcsError> {
        if !self.eat('"') {
            return Err(StrictJcsError::SyntaxError(format!(
                "expected '\"' at byte {}",
                self.pos
            )));
        }
        let mut out = String::new();
        loop {
            match self.bump() {
                None => {
                    return Err(StrictJcsError::SyntaxError(
                        "unterminated JSON string".into(),
                    ))
                }
                Some('"') => return Ok(out),
                Some('\\') => {
                    let esc = self.bump().ok_or_else(|| {
                        StrictJcsError::SyntaxError("unterminated string escape".into())
                    })?;
                    match esc {
                        '"' | '\\' | '/' => out.push(esc),
                        'b' => out.push('\u{0008}'),
                        'f' => out.push('\u{000c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => out.push(self.parse_unicode_escape()?),
                        _ => {
                            return Err(StrictJcsError::SyntaxError(format!(
                                "invalid escape \\{esc}"
                            )))
                        }
                    }
                }
                Some(ch) if (ch as u32) < 0x20 => {
                    return Err(StrictJcsError::SyntaxError(
                        "unescaped control character in string".into(),
                    ))
                }
                Some(ch) => out.push(ch),
            }
        }
    }

    fn parse_unicode_escape(&mut self) -> Result<char, StrictJcsError> {
        let unit = self.parse_hex4()?;
        let scalar: u32 = if (0xD800..=0xDBFF).contains(&unit) {
            if self.bump() != Some('\\') || self.bump() != Some('u') {
                return Err(StrictJcsError::UnpairedSurrogate);
            }
            let low = self.parse_hex4()?;
            if !(0xDC00..=0xDFFF).contains(&low) {
                return Err(StrictJcsError::UnpairedSurrogate);
            }
            let hi_part = u32::from(
                unit.checked_sub(0xD800)
                    .ok_or(StrictJcsError::UnpairedSurrogate)?,
            );
            let lo_part = u32::from(
                low.checked_sub(0xDC00)
                    .ok_or(StrictJcsError::UnpairedSurrogate)?,
            );
            let shifted = hi_part
                .checked_mul(1024)
                .ok_or(StrictJcsError::UnpairedSurrogate)?;
            0x10000u32
                .checked_add(shifted)
                .and_then(|v| v.checked_add(lo_part))
                .ok_or(StrictJcsError::UnpairedSurrogate)?
        } else if (0xDC00..=0xDFFF).contains(&unit) {
            return Err(StrictJcsError::UnpairedSurrogate);
        } else {
            u32::from(unit)
        };
        char::from_u32(scalar).ok_or(StrictJcsError::UnpairedSurrogate)
    }

    fn parse_hex4(&mut self) -> Result<u16, StrictJcsError> {
        let mut acc = 0u16;
        for _ in 0..4 {
            let ch = self
                .bump()
                .ok_or_else(|| StrictJcsError::SyntaxError("truncated \\uXXXX escape".into()))?;
            let digit = ch.to_digit(16).ok_or_else(|| {
                StrictJcsError::SyntaxError("non-hex digit in \\uXXXX escape".into())
            })?;
            let digit_u16 = u16::try_from(digit)
                .map_err(|_| StrictJcsError::SyntaxError("hex digit overflow".into()))?;
            acc = acc
                .checked_mul(16)
                .and_then(|v| v.checked_add(digit_u16))
                .ok_or_else(|| StrictJcsError::SyntaxError("hex escape overflow".into()))?;
        }
        Ok(acc)
    }
}

/// Write a quoted JSON string with short control escapes and lowercase hex for other controls.
fn write_quoted_json_string(value: &str, out: &mut Vec<u8>) {
    use std::io::Write;
    out.push(b'"');
    for ch in value.chars() {
        match ch {
            '"' => out.extend_from_slice(br#"\""#),
            '\\' => out.extend_from_slice(br#"\\"#),
            '\u{0008}' => out.extend_from_slice(br#"\b"#),
            '\u{000c}' => out.extend_from_slice(br#"\f"#),
            '\n' => out.extend_from_slice(br#"\n"#),
            '\r' => out.extend_from_slice(br#"\r"#),
            '\t' => out.extend_from_slice(br#"\t"#),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => {
                let mut buf = [0u8; 4];
                out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            }
        }
    }
    out.push(b'"');
}

/// Encode a number-free receipt as UTF-8. Object keys follow UTF-16 code-unit order.
/// Duplicate keys are refused and the writer emits no inter-token whitespace.
pub fn canonicalize_strict_jcs(value: &StrictJcsValue) -> Result<Vec<u8>, StrictJcsError> {
    let mut out = Vec::new();
    write_strict_jcs(value, &mut out)?;
    Ok(out)
}

fn write_strict_jcs(value: &StrictJcsValue, out: &mut Vec<u8>) -> Result<(), StrictJcsError> {
    match value {
        StrictJcsValue::Null => out.extend_from_slice(b"null"),
        StrictJcsValue::Bool(true) => out.extend_from_slice(b"true"),
        StrictJcsValue::Bool(false) => out.extend_from_slice(b"false"),
        StrictJcsValue::String(text) => write_quoted_json_string(text, out),
        StrictJcsValue::Array(items) => {
            out.push(b'[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(b',');
                }
                write_strict_jcs(item, out)?;
            }
            out.push(b']');
        }
        StrictJcsValue::Object(pairs) => {
            let mut ordered = pairs.clone();
            ordered.sort_by(|left, right| left.0.encode_utf16().cmp(right.0.encode_utf16()));
            out.push(b'{');
            for (index, (key, item)) in ordered.iter().enumerate() {
                if index > 0 {
                    let prev_idx = index
                        .checked_sub(1)
                        .ok_or_else(|| StrictJcsError::SyntaxError("index underflow".into()))?;
                    if let Some((prev_key, _)) = ordered.get(prev_idx) {
                        if prev_key == key {
                            return Err(StrictJcsError::DuplicateKey(key.clone()));
                        }
                    }
                    out.push(b',');
                }
                write_quoted_json_string(key, out);
                out.push(b':');
                write_strict_jcs(item, out)?;
            }
            out.push(b'}');
        }
    }
    Ok(())
}

/// Parse the number-free receipt and return its canonical UTF-8 encoding.
pub fn canonicalize_strict_jcs_bytes(bytes: &[u8]) -> Result<Vec<u8>, StrictJcsError> {
    let parsed = parse_strict_jcs_bytes(bytes)?;
    canonicalize_strict_jcs(&parsed)
}

/// Hash the tag, one zero byte and the canonical receipt body with SHA-256.
/// Refuses non-object bodies or bodies already containing `envelope_sha256`.
pub fn domain_separated_envelope_sha256(
    tag: &str,
    body: &StrictJcsValue,
) -> Result<String, StrictJcsError> {
    if tag.is_empty() || tag.as_bytes().contains(&0x00) {
        return Err(StrictJcsError::InvalidDomainTag(tag.to_owned()));
    }
    let StrictJcsValue::Object(pairs) = body else {
        return Err(StrictJcsError::BodyMustBeObject);
    };
    if pairs.iter().any(|(k, _)| k == "envelope_sha256") {
        return Err(StrictJcsError::ReservedEnvelopeDigestKey);
    }
    let canonical = canonicalize_strict_jcs(body)?;
    let mut hasher = Sha256::new();
    hasher.update(tag.as_bytes());
    hasher.update([0x00u8]);
    hasher.update(&canonical);
    Ok(hex::encode(hasher.finalize()))
}

/// Expose the Rust receipt encoding and its domain-separated digest through
/// `woland_support` for cross-language checks.
pub fn canonicalize_and_digest_wire(
    tag: &str,
    raw_json_bytes: &[u8],
) -> Result<Value, StrictJcsError> {
    let parsed = parse_strict_jcs_bytes(raw_json_bytes)?;
    let canonical = canonicalize_strict_jcs(&parsed)?;
    let canonical_utf8 = String::from_utf8(canonical).map_err(|_| StrictJcsError::InvalidUtf8)?;
    let digest = domain_separated_envelope_sha256(tag, &parsed)?;
    Ok(serde_json::json!({
        "tag": tag,
        "canonical_jcs": canonical_utf8,
        "envelope_sha256": digest,
        "authority_effect": AuthorityEffect::None.as_str(),
    }))
}

// ---------------------------------------------------------------------------
// Positive Certificates, Semantic Obstructions, and Abstention Receipts
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactorRow {
    pub report: String,
    pub readout: String,
}

impl FactorRow {
    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            ("readout".into(), StrictJcsValue::string(&self.readout)),
            ("report".into(), StrictJcsValue::string(&self.report)),
        ])
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotDigestRecord {
    pub claim_id: String,
    pub receipt_role: String,
    pub payload_sha256: Option<String>,
}

impl SlotDigestRecord {
    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            ("claim_id".into(), StrictJcsValue::string(&self.claim_id)),
            (
                "payload_sha256".into(),
                StrictJcsValue::opt_string(&self.payload_sha256),
            ),
            (
                "receipt_role".into(),
                StrictJcsValue::string(&self.receipt_role),
            ),
        ])
    }
}

/// Image-scoped positive factor certificate for report descent (`DER-13002`).
///
/// `rows` stores `(report, readout)` in first-occurrence order with unique keys.
/// On a validated empty inventory (`n = 0`), `rows` is empty (`[]`).
/// Lookup outside observed `rows` returns `None` and never licenses unseen reports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FactorWitnessV1 {
    pub schema_version: String,
    pub authority_effect: AuthorityEffect,
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    pub task_input_sha256: String,
    /// Commitment to the full normalized acceptance request (see `compute_request_sha256`).
    pub request_sha256: String,
    pub inventory_len: String,
    pub rows: Vec<FactorRow>,
    pub payload_sha256s: Vec<SlotDigestRecord>,
    pub envelope_sha256: String,
}

fn slot_digests_well_formed(slots: &[SlotDigestRecord]) -> bool {
    for slot in slots {
        if slot.claim_id.trim().is_empty() || slot.receipt_role.trim().is_empty() {
            return false;
        }
        if let Some(ref sha) = slot.payload_sha256 {
            if !is_lowercase_sha256_hex(sha) {
                return false;
            }
        }
    }
    true
}

impl FactorWitnessV1 {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        run_id: String,
        task_scope: String,
        pinned_dag_sha256: String,
        task_input_sha256: String,
        request_sha256: String,
        inventory_len: usize,
        rows: Vec<FactorRow>,
        payload_sha256s: Vec<SlotDigestRecord>,
    ) -> Result<Self, StrictJcsError> {
        if !is_lowercase_sha256_hex(&task_input_sha256) {
            return Err(StrictJcsError::InvalidDomainTag(
                "task_input_sha256 must be lowercase 64-hex".into(),
            ));
        }
        if !is_lowercase_sha256_hex(&request_sha256) {
            return Err(StrictJcsError::InvalidDomainTag(
                "request_sha256 must be lowercase 64-hex".into(),
            ));
        }
        let len_dec = encode_usize_decimal(inventory_len)?;
        let mut witness = Self {
            schema_version: FACTOR_WITNESS_TAG.into(),
            authority_effect: AuthorityEffect::None,
            run_id,
            task_scope,
            pinned_dag_sha256,
            task_input_sha256,
            request_sha256,
            inventory_len: len_dec,
            rows,
            payload_sha256s,
            envelope_sha256: String::new(),
        };
        let body = witness.to_strict_jcs_body();
        witness.envelope_sha256 = domain_separated_envelope_sha256(FACTOR_WITNESS_TAG, &body)?;
        Ok(witness)
    }

    /// Image-scoped lookup: returns `Some(readout)` iff `report` is present in `rows`,
    /// and `None` for any unseen report (including all lookups when `n = 0`).
    pub fn lookup(&self, report: &str) -> Option<&str> {
        self.rows
            .iter()
            .find(|row| row.report == report)
            .map(|row| row.readout.as_str())
    }

    pub fn to_strict_jcs_body(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "authority_effect".into(),
                StrictJcsValue::string(self.authority_effect.as_str()),
            ),
            (
                "inventory_len".into(),
                StrictJcsValue::string(&self.inventory_len),
            ),
            (
                "payload_sha256s".into(),
                StrictJcsValue::Array(
                    self.payload_sha256s
                        .iter()
                        .map(SlotDigestRecord::to_strict_jcs)
                        .collect(),
                ),
            ),
            (
                "pinned_dag_sha256".into(),
                StrictJcsValue::string(&self.pinned_dag_sha256),
            ),
            (
                "request_sha256".into(),
                StrictJcsValue::string(&self.request_sha256),
            ),
            (
                "rows".into(),
                StrictJcsValue::Array(self.rows.iter().map(FactorRow::to_strict_jcs).collect()),
            ),
            ("run_id".into(), StrictJcsValue::string(&self.run_id)),
            (
                "schema_version".into(),
                StrictJcsValue::string(&self.schema_version),
            ),
            (
                "task_input_sha256".into(),
                StrictJcsValue::string(&self.task_input_sha256),
            ),
            (
                "task_scope".into(),
                StrictJcsValue::string(&self.task_scope),
            ),
        ])
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let StrictJcsValue::Object(mut fields) = self.to_strict_jcs_body() else {
            return StrictJcsValue::Null;
        };
        fields.push((
            "envelope_sha256".into(),
            StrictJcsValue::string(&self.envelope_sha256),
        ));
        StrictJcsValue::Object(fields)
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        if self.schema_version != FACTOR_WITNESS_TAG
            || self.authority_effect != AuthorityEffect::None
            || self.run_id.trim().is_empty()
            || self.task_scope.trim().is_empty()
            || !is_lowercase_sha256_hex(&self.pinned_dag_sha256)
            || !is_lowercase_sha256_hex(&self.task_input_sha256)
            || !is_lowercase_sha256_hex(&self.request_sha256)
            || !is_lowercase_sha256_hex(&self.envelope_sha256)
            || !slot_digests_well_formed(&self.payload_sha256s)
        {
            return Ok(false);
        }
        let Ok(inv_len) = parse_usize_decimal(&self.inventory_len) else {
            return Ok(false);
        };
        if self.rows.len() > inv_len {
            return Ok(false);
        }
        let mut seen_reports = BTreeSet::new();
        for row in &self.rows {
            if !seen_reports.insert(row.report.as_str()) {
                return Ok(false);
            }
        }
        let expected =
            domain_separated_envelope_sha256(FACTOR_WITNESS_TAG, &self.to_strict_jcs_body())?;
        Ok(expected == self.envelope_sha256)
    }
}

/// Positive certificate for a solvable F_2 parity system (`A x = b`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParitySolutionWitnessV1 {
    pub schema_version: String,
    pub authority_effect: AuthorityEffect,
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    pub task_input_sha256: String,
    /// Commitment to the full normalized acceptance request (see `compute_request_sha256`).
    pub request_sha256: String,
    pub num_rows: String,
    pub num_cols: String,
    pub solution_bits: Vec<String>,
    pub payload_sha256s: Vec<SlotDigestRecord>,
    pub envelope_sha256: String,
}

impl ParitySolutionWitnessV1 {
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        run_id: String,
        task_scope: String,
        pinned_dag_sha256: String,
        task_input_sha256: String,
        request_sha256: String,
        num_rows: usize,
        num_cols: usize,
        solution_bits: &[u8],
        payload_sha256s: Vec<SlotDigestRecord>,
    ) -> Result<Self, StrictJcsError> {
        if !is_lowercase_sha256_hex(&task_input_sha256) {
            return Err(StrictJcsError::InvalidDomainTag(
                "task_input_sha256 must be lowercase 64-hex".into(),
            ));
        }
        if !is_lowercase_sha256_hex(&request_sha256) {
            return Err(StrictJcsError::InvalidDomainTag(
                "request_sha256 must be lowercase 64-hex".into(),
            ));
        }
        let mut bits = Vec::with_capacity(solution_bits.len());
        for &b in solution_bits {
            if b > 1 {
                return Err(StrictJcsError::InvalidDecimalString(format!(
                    "parity bit must be 0 or 1, got {b}"
                )));
            }
            bits.push(if b == 0 { "0".into() } else { "1".into() });
        }
        let mut witness = Self {
            schema_version: PARITY_SOLUTION_TAG.into(),
            authority_effect: AuthorityEffect::None,
            run_id,
            task_scope,
            pinned_dag_sha256,
            task_input_sha256,
            request_sha256,
            num_rows: encode_usize_decimal(num_rows)?,
            num_cols: encode_usize_decimal(num_cols)?,
            solution_bits: bits,
            payload_sha256s,
            envelope_sha256: String::new(),
        };
        let body = witness.to_strict_jcs_body();
        witness.envelope_sha256 = domain_separated_envelope_sha256(PARITY_SOLUTION_TAG, &body)?;
        Ok(witness)
    }

    pub fn to_strict_jcs_body(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "authority_effect".into(),
                StrictJcsValue::string(self.authority_effect.as_str()),
            ),
            ("num_cols".into(), StrictJcsValue::string(&self.num_cols)),
            ("num_rows".into(), StrictJcsValue::string(&self.num_rows)),
            (
                "payload_sha256s".into(),
                StrictJcsValue::Array(
                    self.payload_sha256s
                        .iter()
                        .map(SlotDigestRecord::to_strict_jcs)
                        .collect(),
                ),
            ),
            (
                "pinned_dag_sha256".into(),
                StrictJcsValue::string(&self.pinned_dag_sha256),
            ),
            (
                "request_sha256".into(),
                StrictJcsValue::string(&self.request_sha256),
            ),
            ("run_id".into(), StrictJcsValue::string(&self.run_id)),
            (
                "schema_version".into(),
                StrictJcsValue::string(&self.schema_version),
            ),
            (
                "solution_bits".into(),
                StrictJcsValue::Array(
                    self.solution_bits
                        .iter()
                        .map(StrictJcsValue::string)
                        .collect(),
                ),
            ),
            (
                "task_input_sha256".into(),
                StrictJcsValue::string(&self.task_input_sha256),
            ),
            (
                "task_scope".into(),
                StrictJcsValue::string(&self.task_scope),
            ),
        ])
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let StrictJcsValue::Object(mut fields) = self.to_strict_jcs_body() else {
            return StrictJcsValue::Null;
        };
        fields.push((
            "envelope_sha256".into(),
            StrictJcsValue::string(&self.envelope_sha256),
        ));
        StrictJcsValue::Object(fields)
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        if self.schema_version != PARITY_SOLUTION_TAG
            || self.authority_effect != AuthorityEffect::None
            || self.run_id.trim().is_empty()
            || self.task_scope.trim().is_empty()
            || !is_lowercase_sha256_hex(&self.pinned_dag_sha256)
            || !is_lowercase_sha256_hex(&self.task_input_sha256)
            || !is_lowercase_sha256_hex(&self.request_sha256)
            || !is_lowercase_sha256_hex(&self.envelope_sha256)
            || !slot_digests_well_formed(&self.payload_sha256s)
        {
            return Ok(false);
        }
        if parse_usize_decimal(&self.num_rows).is_err() {
            return Ok(false);
        }
        let Ok(cols) = parse_usize_decimal(&self.num_cols) else {
            return Ok(false);
        };
        if self.solution_bits.len() != cols
            || !self.solution_bits.iter().all(|b| b == "0" || b == "1")
        {
            return Ok(false);
        }
        let expected =
            domain_separated_envelope_sha256(PARITY_SOLUTION_TAG, &self.to_strict_jcs_body())?;
        Ok(expected == self.envelope_sha256)
    }
}

/// Positive certificate for the declared conjunction of report descent and parity consistency.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConjunctionWitnessV1 {
    pub schema_version: String,
    pub authority_effect: AuthorityEffect,
    /// Commitment to the full normalized acceptance request; equal to both components'.
    pub request_sha256: String,
    pub factor: FactorWitnessV1,
    pub parity: ParitySolutionWitnessV1,
    pub envelope_sha256: String,
}

impl ConjunctionWitnessV1 {
    /// Builds the conjunction; both components must commit to the same `request_sha256`.
    pub fn build(
        factor: FactorWitnessV1,
        parity: ParitySolutionWitnessV1,
    ) -> Result<Self, StrictJcsError> {
        if factor.request_sha256 != parity.request_sha256
            || !is_lowercase_sha256_hex(&factor.request_sha256)
        {
            return Err(StrictJcsError::InvalidDomainTag(
                "conjunction components must share one lowercase 64-hex request_sha256".into(),
            ));
        }
        let mut witness = Self {
            schema_version: CONJUNCTION_WITNESS_TAG.into(),
            authority_effect: AuthorityEffect::None,
            request_sha256: factor.request_sha256.clone(),
            factor,
            parity,
            envelope_sha256: String::new(),
        };
        let body = witness.to_strict_jcs_body();
        witness.envelope_sha256 = domain_separated_envelope_sha256(CONJUNCTION_WITNESS_TAG, &body)?;
        Ok(witness)
    }

    pub fn to_strict_jcs_body(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "authority_effect".into(),
                StrictJcsValue::string(self.authority_effect.as_str()),
            ),
            ("factor".into(), self.factor.to_strict_jcs()),
            ("parity".into(), self.parity.to_strict_jcs()),
            (
                "request_sha256".into(),
                StrictJcsValue::string(&self.request_sha256),
            ),
            (
                "schema_version".into(),
                StrictJcsValue::string(&self.schema_version),
            ),
        ])
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let StrictJcsValue::Object(mut fields) = self.to_strict_jcs_body() else {
            return StrictJcsValue::Null;
        };
        fields.push((
            "envelope_sha256".into(),
            StrictJcsValue::string(&self.envelope_sha256),
        ));
        StrictJcsValue::Object(fields)
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        if self.schema_version != CONJUNCTION_WITNESS_TAG
            || self.authority_effect != AuthorityEffect::None
            || !is_lowercase_sha256_hex(&self.envelope_sha256)
            || !is_lowercase_sha256_hex(&self.request_sha256)
            || self.factor.request_sha256 != self.request_sha256
            || self.parity.request_sha256 != self.request_sha256
            || self.factor.run_id != self.parity.run_id
            || self.factor.task_scope != self.parity.task_scope
            || self.factor.pinned_dag_sha256 != self.parity.pinned_dag_sha256
            || self.factor.payload_sha256s != self.parity.payload_sha256s
        {
            return Ok(false);
        }
        let expected =
            domain_separated_envelope_sha256(CONJUNCTION_WITNESS_TAG, &self.to_strict_jcs_body())?;
        Ok(expected == self.envelope_sha256
            && self.factor.verify_envelope()?
            && self.parity.verify_envelope()?)
    }
}

/// Separate positive certificates for report descent, F_2 parity, and their conjunction.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "certificate_kind")]
pub enum PositiveCertificate {
    ReportFactor(FactorWitnessV1),
    ParitySolution(ParitySolutionWitnessV1),
    Conjunction(ConjunctionWitnessV1),
}

impl PositiveCertificate {
    pub const fn variant_name(&self) -> &'static str {
        match self {
            Self::ReportFactor(_) => "PositiveCertificate::ReportFactor",
            Self::ParitySolution(_) => "PositiveCertificate::ParitySolution",
            Self::Conjunction(_) => "PositiveCertificate::Conjunction",
        }
    }

    pub fn authority_effect(&self) -> AuthorityEffect {
        match self {
            Self::ReportFactor(w) => w.authority_effect,
            Self::ParitySolution(w) => w.authority_effect,
            Self::Conjunction(w) => w.authority_effect,
        }
    }

    pub fn envelope_sha256(&self) -> &str {
        match self {
            Self::ReportFactor(w) => &w.envelope_sha256,
            Self::ParitySolution(w) => &w.envelope_sha256,
            Self::Conjunction(w) => &w.envelope_sha256,
        }
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        match self {
            Self::ReportFactor(w) => w.verify_envelope(),
            Self::ParitySolution(w) => w.verify_envelope(),
            Self::Conjunction(w) => w.verify_envelope(),
        }
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        match self {
            Self::ReportFactor(w) => {
                let StrictJcsValue::Object(mut fields) = w.to_strict_jcs() else {
                    return StrictJcsValue::Null;
                };
                fields.push((
                    "certificate_kind".into(),
                    StrictJcsValue::string("ReportFactor"),
                ));
                StrictJcsValue::Object(fields)
            }
            Self::ParitySolution(w) => {
                let StrictJcsValue::Object(mut fields) = w.to_strict_jcs() else {
                    return StrictJcsValue::Null;
                };
                fields.push((
                    "certificate_kind".into(),
                    StrictJcsValue::string("ParitySolution"),
                ));
                StrictJcsValue::Object(fields)
            }
            Self::Conjunction(w) => {
                let StrictJcsValue::Object(mut fields) = w.to_strict_jcs() else {
                    return StrictJcsValue::Null;
                };
                fields.push((
                    "certificate_kind".into(),
                    StrictJcsValue::string("Conjunction"),
                ));
                StrictJcsValue::Object(fields)
            }
        }
    }
}

/// Lexicographically first colliding pair `(i, j)` (`i < j`) with `q(i) = q(j)` and `a(i) != a(j)`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MinResidueWitness {
    pub left_index: String,
    pub right_index: String,
    pub left_record_id: String,
    pub right_record_id: String,
    pub shared_report: String,
    pub left_readout: String,
    pub right_readout: String,
}

impl MinResidueWitness {
    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "left_index".into(),
                StrictJcsValue::string(&self.left_index),
            ),
            (
                "left_readout".into(),
                StrictJcsValue::string(&self.left_readout),
            ),
            (
                "left_record_id".into(),
                StrictJcsValue::string(&self.left_record_id),
            ),
            (
                "right_index".into(),
                StrictJcsValue::string(&self.right_index),
            ),
            (
                "right_readout".into(),
                StrictJcsValue::string(&self.right_readout),
            ),
            (
                "right_record_id".into(),
                StrictJcsValue::string(&self.right_record_id),
            ),
            (
                "shared_report".into(),
                StrictJcsValue::string(&self.shared_report),
            ),
        ])
    }
}

/// Lexicographically first dual row mask `w` in `{0, 1}^m` (`0 < 1`) satisfying
/// `w^T A = 0` and `w^T b = 1` over `F_2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParityDualMaskWitness {
    pub num_rows: String,
    pub num_cols: String,
    pub mask_bits: Vec<String>,
    pub active_row_indices: Vec<String>,
}

impl ParityDualMaskWitness {
    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "active_row_indices".into(),
                StrictJcsValue::Array(
                    self.active_row_indices
                        .iter()
                        .map(StrictJcsValue::string)
                        .collect(),
                ),
            ),
            (
                "mask_bits".into(),
                StrictJcsValue::Array(self.mask_bits.iter().map(StrictJcsValue::string).collect()),
            ),
            ("num_cols".into(), StrictJcsValue::string(&self.num_cols)),
            ("num_rows".into(), StrictJcsValue::string(&self.num_rows)),
        ])
    }
}

/// Checked Stage B semantic obstructions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "obstruction_kind")]
pub enum SemanticObstruction {
    ReportResidue(MinResidueWitness),
    ParityDualMask(ParityDualMaskWitness),
}

impl SemanticObstruction {
    pub const fn reason_variant(&self) -> &'static str {
        match self {
            Self::ReportResidue(_) => "SemanticObstruction::ReportResidue",
            Self::ParityDualMask(_) => "SemanticObstruction::ParityDualMask",
        }
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        match self {
            Self::ReportResidue(w) => {
                let StrictJcsValue::Object(mut fields) = w.to_strict_jcs() else {
                    return StrictJcsValue::Null;
                };
                fields.push((
                    "obstruction_kind".into(),
                    StrictJcsValue::string("ReportResidue"),
                ));
                StrictJcsValue::Object(fields)
            }
            Self::ParityDualMask(w) => {
                let StrictJcsValue::Object(mut fields) = w.to_strict_jcs() else {
                    return StrictJcsValue::Null;
                };
                fields.push((
                    "obstruction_kind".into(),
                    StrictJcsValue::string("ParityDualMask"),
                ));
                StrictJcsValue::Object(fields)
            }
        }
    }
}

/// Strict separation of Stage A input/binding/replay/terms faults from Stage B
/// mathematical obstructions. A Stage A refusal never fabricates a residue pair.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum AbstentionReason {
    ClaimOrBindingError {
        code: String,
        detail: String,
        claim_id: Option<String>,
        receipt_role: Option<String>,
    },
    OperationalRefused {
        code: String,
        detail: String,
    },
    SemanticObstruction {
        obstruction: SemanticObstruction,
    },
}

impl AbstentionReason {
    pub const fn stage(&self) -> &'static str {
        match self {
            Self::ClaimOrBindingError { .. } | Self::OperationalRefused { .. } => "STAGE_A",
            Self::SemanticObstruction { .. } => "STAGE_B",
        }
    }

    pub const fn reason_variant(&self) -> &'static str {
        match self {
            Self::ClaimOrBindingError { .. } => "ClaimOrBindingError",
            Self::OperationalRefused { .. } => "OperationalRefused",
            Self::SemanticObstruction { obstruction } => obstruction.reason_variant(),
        }
    }

    pub fn code(&self) -> &str {
        match self {
            Self::ClaimOrBindingError { code, .. } | Self::OperationalRefused { code, .. } => {
                code.as_str()
            }
            Self::SemanticObstruction { obstruction } => match obstruction {
                SemanticObstruction::ReportResidue(_) => "REPORT_DESCENT_RESIDUE",
                SemanticObstruction::ParityDualMask(_) => "PARITY_DUAL_MASK_OBSTRUCTION",
            },
        }
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        match self {
            Self::ClaimOrBindingError {
                code,
                detail,
                claim_id,
                receipt_role,
            } => StrictJcsValue::Object(vec![
                ("claim_id".into(), StrictJcsValue::opt_string(claim_id)),
                ("code".into(), StrictJcsValue::string(code)),
                ("detail".into(), StrictJcsValue::string(detail)),
                ("kind".into(), StrictJcsValue::string("ClaimOrBindingError")),
                (
                    "receipt_role".into(),
                    StrictJcsValue::opt_string(receipt_role),
                ),
            ]),
            Self::OperationalRefused { code, detail } => StrictJcsValue::Object(vec![
                ("code".into(), StrictJcsValue::string(code)),
                ("detail".into(), StrictJcsValue::string(detail)),
                ("kind".into(), StrictJcsValue::string("OperationalRefused")),
            ]),
            Self::SemanticObstruction { obstruction } => StrictJcsValue::Object(vec![
                ("kind".into(), StrictJcsValue::string("SemanticObstruction")),
                ("obstruction".into(), obstruction.to_strict_jcs()),
            ]),
        }
    }
}

/// Fail-closed abstention receipt emitted whenever Stage A or Stage B refuses collapse.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbstentionReceiptV1 {
    pub schema_version: String,
    pub authority_effect: AuthorityEffect,
    pub stage: String,
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    /// Commitment to the full normalized acceptance request, or
    /// [`UNPARSED_REQUEST_SHA256`] when no request could be parsed.
    pub request_sha256: String,
    pub reason_variant: String,
    pub reason: AbstentionReason,
    pub observed_payload_sha256: Option<String>,
    pub envelope_sha256: String,
}

impl AbstentionReceiptV1 {
    pub fn build(
        run_id: String,
        task_scope: String,
        pinned_dag_sha256: String,
        request_sha256: String,
        reason: AbstentionReason,
        observed_payload_sha256: Option<String>,
    ) -> Result<Self, StrictJcsError> {
        if !is_lowercase_sha256_hex(&request_sha256) {
            return Err(StrictJcsError::InvalidDomainTag(
                "request_sha256 must be lowercase 64-hex".into(),
            ));
        }
        let mut receipt = Self {
            schema_version: ABSTENTION_RECEIPT_TAG.into(),
            authority_effect: AuthorityEffect::None,
            stage: reason.stage().into(),
            run_id,
            task_scope,
            pinned_dag_sha256,
            request_sha256,
            reason_variant: reason.reason_variant().into(),
            reason,
            observed_payload_sha256,
            envelope_sha256: String::new(),
        };
        let body = receipt.to_strict_jcs_body();
        receipt.envelope_sha256 = domain_separated_envelope_sha256(ABSTENTION_RECEIPT_TAG, &body)?;
        Ok(receipt)
    }

    pub fn to_strict_jcs_body(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "authority_effect".into(),
                StrictJcsValue::string(self.authority_effect.as_str()),
            ),
            (
                "observed_payload_sha256".into(),
                StrictJcsValue::opt_string(&self.observed_payload_sha256),
            ),
            (
                "pinned_dag_sha256".into(),
                StrictJcsValue::string(&self.pinned_dag_sha256),
            ),
            ("reason".into(), self.reason.to_strict_jcs()),
            (
                "reason_variant".into(),
                StrictJcsValue::string(&self.reason_variant),
            ),
            (
                "request_sha256".into(),
                StrictJcsValue::string(&self.request_sha256),
            ),
            ("run_id".into(), StrictJcsValue::string(&self.run_id)),
            (
                "schema_version".into(),
                StrictJcsValue::string(&self.schema_version),
            ),
            ("stage".into(), StrictJcsValue::string(&self.stage)),
            (
                "task_scope".into(),
                StrictJcsValue::string(&self.task_scope),
            ),
        ])
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let StrictJcsValue::Object(mut fields) = self.to_strict_jcs_body() else {
            return StrictJcsValue::Null;
        };
        fields.push((
            "envelope_sha256".into(),
            StrictJcsValue::string(&self.envelope_sha256),
        ));
        StrictJcsValue::Object(fields)
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        if self.schema_version != ABSTENTION_RECEIPT_TAG
            || self.authority_effect != AuthorityEffect::None
            || self.stage != self.reason.stage()
            || self.reason_variant != self.reason.reason_variant()
            || self.reason.code().trim().is_empty()
            || !is_lowercase_sha256_hex(&self.request_sha256)
            || !is_lowercase_sha256_hex(&self.envelope_sha256)
        {
            return Ok(false);
        }
        let expected =
            domain_separated_envelope_sha256(ABSTENTION_RECEIPT_TAG, &self.to_strict_jcs_body())?;
        Ok(expected == self.envelope_sha256)
    }
}

/// Authoritative decision returned by the descent/parity gate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "decision")]
pub enum GateDecision {
    Admitted { certificate: PositiveCertificate },
    Refused { receipt: AbstentionReceiptV1 },
}

impl GateDecision {
    pub fn is_admitted(&self) -> bool {
        matches!(self, Self::Admitted { .. })
    }

    pub fn authority_effect(&self) -> AuthorityEffect {
        match self {
            Self::Admitted { certificate } => certificate.authority_effect(),
            Self::Refused { receipt } => receipt.authority_effect,
        }
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        match self {
            Self::Admitted { certificate } => certificate.verify_envelope(),
            Self::Refused { receipt } => receipt.verify_envelope(),
        }
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        match self {
            Self::Admitted { certificate } => StrictJcsValue::Object(vec![
                ("certificate".into(), certificate.to_strict_jcs()),
                ("decision".into(), StrictJcsValue::string("Admitted")),
            ]),
            Self::Refused { receipt } => StrictJcsValue::Object(vec![
                ("decision".into(), StrictJcsValue::string("Refused")),
                ("receipt".into(), receipt.to_strict_jcs()),
            ]),
        }
    }
}

/// Progress receipt for a complete live obstruction-to-repair cycle:
/// conflicting table -> checked `MinResidue` -> allowed separating channel ->
/// re-checked refined presentation -> `FactorWitnessV1` (or remaining obstruction).
///
/// The receipt commits to the initial request (`initial_request_sha256`,
/// `initial_task_input_sha256`), the full selected channel (`selected_channel`, whose
/// digest must equal `selected_channel_sha256`), and the refined request
/// (`refined_request_sha256`, `refined_task_input_sha256`), so it cannot be replayed
/// against a different semantic task.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepairProgressReceiptV1 {
    pub schema_version: String,
    pub authority_effect: AuthorityEffect,
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    pub initial_request_sha256: String,
    pub initial_task_input_sha256: String,
    pub initial_residue_count: String,
    pub initial_obstruction: MinResidueWitness,
    pub selected_channel_id: String,
    pub selected_channel_rule: String,
    pub selected_channel_sha256: String,
    pub selected_channel: crate::descent_gate::AllowedChannel,
    pub refined_request_sha256: String,
    pub refined_task_input_sha256: String,
    pub refined_residue_count: String,
    pub strict_progress: bool,
    pub refined_decision: GateDecision,
    pub envelope_sha256: String,
}

/// Inputs for [`RepairProgressReceiptV1::build`].
#[derive(Clone, Debug)]
pub struct RepairProgressInputs {
    pub run_id: String,
    pub task_scope: String,
    pub pinned_dag_sha256: String,
    pub initial_request_sha256: String,
    pub initial_task_input_sha256: String,
    pub initial_residue_count: u64,
    pub initial_obstruction: MinResidueWitness,
    pub selected_channel: crate::descent_gate::AllowedChannel,
    pub refined_request_sha256: String,
    pub refined_task_input_sha256: String,
    pub refined_residue_count: u64,
    pub refined_decision: GateDecision,
}

impl RepairProgressReceiptV1 {
    pub fn build(inputs: RepairProgressInputs) -> Result<Self, StrictJcsError> {
        for (label, digest) in [
            ("initial_request_sha256", &inputs.initial_request_sha256),
            (
                "initial_task_input_sha256",
                &inputs.initial_task_input_sha256,
            ),
            ("refined_request_sha256", &inputs.refined_request_sha256),
            (
                "refined_task_input_sha256",
                &inputs.refined_task_input_sha256,
            ),
        ] {
            if !is_lowercase_sha256_hex(digest) {
                return Err(StrictJcsError::InvalidDomainTag(format!(
                    "{label} must be lowercase 64-hex"
                )));
            }
        }
        let selected_channel_sha256 =
            crate::descent_gate::compute_allowed_channel_sha256(&inputs.selected_channel)?;
        let strict_progress = inputs.refined_residue_count < inputs.initial_residue_count;
        let mut receipt = Self {
            schema_version: REPAIR_PROGRESS_TAG.into(),
            authority_effect: AuthorityEffect::None,
            run_id: inputs.run_id,
            task_scope: inputs.task_scope,
            pinned_dag_sha256: inputs.pinned_dag_sha256,
            initial_request_sha256: inputs.initial_request_sha256,
            initial_task_input_sha256: inputs.initial_task_input_sha256,
            initial_residue_count: encode_u64_decimal(inputs.initial_residue_count),
            initial_obstruction: inputs.initial_obstruction,
            selected_channel_id: inputs.selected_channel.channel_id.clone(),
            selected_channel_rule: inputs.selected_channel.rule_name.clone(),
            selected_channel_sha256,
            selected_channel: inputs.selected_channel,
            refined_request_sha256: inputs.refined_request_sha256,
            refined_task_input_sha256: inputs.refined_task_input_sha256,
            refined_residue_count: encode_u64_decimal(inputs.refined_residue_count),
            strict_progress,
            refined_decision: inputs.refined_decision,
            envelope_sha256: String::new(),
        };
        let body = receipt.to_strict_jcs_body();
        receipt.envelope_sha256 = domain_separated_envelope_sha256(REPAIR_PROGRESS_TAG, &body)?;
        Ok(receipt)
    }

    pub fn to_strict_jcs_body(&self) -> StrictJcsValue {
        StrictJcsValue::Object(vec![
            (
                "authority_effect".into(),
                StrictJcsValue::string(self.authority_effect.as_str()),
            ),
            (
                "initial_obstruction".into(),
                self.initial_obstruction.to_strict_jcs(),
            ),
            (
                "initial_request_sha256".into(),
                StrictJcsValue::string(&self.initial_request_sha256),
            ),
            (
                "initial_residue_count".into(),
                StrictJcsValue::string(&self.initial_residue_count),
            ),
            (
                "initial_task_input_sha256".into(),
                StrictJcsValue::string(&self.initial_task_input_sha256),
            ),
            (
                "pinned_dag_sha256".into(),
                StrictJcsValue::string(&self.pinned_dag_sha256),
            ),
            (
                "refined_decision".into(),
                self.refined_decision.to_strict_jcs(),
            ),
            (
                "refined_request_sha256".into(),
                StrictJcsValue::string(&self.refined_request_sha256),
            ),
            (
                "refined_residue_count".into(),
                StrictJcsValue::string(&self.refined_residue_count),
            ),
            (
                "refined_task_input_sha256".into(),
                StrictJcsValue::string(&self.refined_task_input_sha256),
            ),
            ("run_id".into(), StrictJcsValue::string(&self.run_id)),
            (
                "schema_version".into(),
                StrictJcsValue::string(&self.schema_version),
            ),
            (
                "selected_channel".into(),
                self.selected_channel.to_strict_jcs(),
            ),
            (
                "selected_channel_id".into(),
                StrictJcsValue::string(&self.selected_channel_id),
            ),
            (
                "selected_channel_rule".into(),
                StrictJcsValue::string(&self.selected_channel_rule),
            ),
            (
                "selected_channel_sha256".into(),
                StrictJcsValue::string(&self.selected_channel_sha256),
            ),
            (
                "strict_progress".into(),
                StrictJcsValue::Bool(self.strict_progress),
            ),
            (
                "task_scope".into(),
                StrictJcsValue::string(&self.task_scope),
            ),
        ])
    }

    pub fn to_strict_jcs(&self) -> StrictJcsValue {
        let StrictJcsValue::Object(mut fields) = self.to_strict_jcs_body() else {
            return StrictJcsValue::Null;
        };
        fields.push((
            "envelope_sha256".into(),
            StrictJcsValue::string(&self.envelope_sha256),
        ));
        StrictJcsValue::Object(fields)
    }

    pub fn verify_envelope(&self) -> Result<bool, StrictJcsError> {
        if self.schema_version != REPAIR_PROGRESS_TAG
            || self.authority_effect != AuthorityEffect::None
            || self.run_id.trim().is_empty()
            || self.task_scope.trim().is_empty()
            || !is_lowercase_sha256_hex(&self.pinned_dag_sha256)
            || !is_lowercase_sha256_hex(&self.initial_request_sha256)
            || !is_lowercase_sha256_hex(&self.initial_task_input_sha256)
            || !is_lowercase_sha256_hex(&self.refined_request_sha256)
            || !is_lowercase_sha256_hex(&self.refined_task_input_sha256)
            || self.selected_channel_id.trim().is_empty()
            || self.selected_channel_rule.trim().is_empty()
            || self.selected_channel.channel_id != self.selected_channel_id
            || self.selected_channel.rule_name != self.selected_channel_rule
            || !is_lowercase_sha256_hex(&self.selected_channel_sha256)
            || !is_lowercase_sha256_hex(&self.envelope_sha256)
        {
            return Ok(false);
        }
        if crate::descent_gate::compute_allowed_channel_sha256(&self.selected_channel)?
            != self.selected_channel_sha256
        {
            return Ok(false);
        }
        let Ok(init_cnt) = parse_u64_decimal(&self.initial_residue_count) else {
            return Ok(false);
        };
        let Ok(ref_cnt) = parse_u64_decimal(&self.refined_residue_count) else {
            return Ok(false);
        };
        if self.strict_progress != (ref_cnt < init_cnt) {
            return Ok(false);
        }
        let expected =
            domain_separated_envelope_sha256(REPAIR_PROGRESS_TAG, &self.to_strict_jcs_body())?;
        Ok(expected == self.envelope_sha256 && self.refined_decision.verify_envelope()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_jcs_rejects_numbers_duplicates_and_unpaired_surrogates() {
        assert_eq!(
            parse_strict_jcs_bytes(br#"{"n":9007199254740992}"#)
                .unwrap_err()
                .code(),
            "JCS_NUMBER_TOKEN_FORBIDDEN"
        );
        assert_eq!(
            parse_strict_jcs_bytes(br#"{"a":"1","\u0061":"2"}"#)
                .unwrap_err()
                .code(),
            "JCS_DUPLICATE_KEY"
        );
        assert_eq!(
            parse_strict_jcs_bytes(br#"{"a":"\uD800"}"#)
                .unwrap_err()
                .code(),
            "JCS_UNPAIRED_SURROGATE"
        );
        assert_eq!(
            parse_strict_jcs_bytes(&[0xEF, 0xBB, 0xBF, b'{', b'}'])
                .unwrap_err()
                .code(),
            "JCS_UTF8_BOM_FORBIDDEN"
        );
    }

    #[test]
    fn canonical_decimal_distinguishes_large_64bit_integers() {
        let a = parse_u64_decimal("9007199254740992").expect("2^53");
        let b = parse_u64_decimal("9007199254740993").expect("2^53 + 1");
        assert_ne!(a, b);
        assert_eq!(b.checked_sub(a), Some(1));
        let j1 = parse_strict_jcs_bytes(br#"{"b":"9007199254740992","a":"1"}"#).unwrap();
        let j2 = parse_strict_jcs_bytes(br#"{"b":"9007199254740993","a":"1"}"#).unwrap();
        let d1 = domain_separated_envelope_sha256("test.v1", &j1).unwrap();
        let d2 = domain_separated_envelope_sha256("test.v1", &j2).unwrap();
        assert_ne!(d1, d2);
        assert!(!is_canonical_nonneg_decimal("01"));
        assert!(!is_canonical_nonneg_decimal("-0"));
        assert!(is_canonical_nonneg_decimal("0"));
    }

    #[test]
    fn envelope_digest_excludes_envelope_sha256_and_differs_from_payload_sha256() {
        let raw_bytes = b"fn check_claim_bytes() { assert_eq!(1 + 1, 2); }";
        let payload_digest = raw_payload_sha256(raw_bytes);
        let empty_input_sha = domain_separated_envelope_sha256(
            REPORT_DESCENT_INPUT_TAG,
            &StrictJcsValue::Object(vec![("records".into(), StrictJcsValue::Array(vec![]))]),
        )
        .unwrap();
        let witness = FactorWitnessV1::build(
            "run-001".into(),
            "scope-alpha".into(),
            PINNED_DERIVATION_DAG_SHA256.into(),
            empty_input_sha.clone(),
            empty_input_sha,
            0,
            vec![],
            vec![SlotDigestRecord {
                claim_id: "DER-15050".into(),
                receipt_role: "primary".into(),
                payload_sha256: Some(payload_digest.clone()),
            }],
        )
        .unwrap();
        assert_eq!(witness.authority_effect, AuthorityEffect::None);
        assert_ne!(witness.envelope_sha256, payload_digest);
        assert!(witness.verify_envelope().unwrap());
        assert_eq!(witness.lookup("unseen"), None);
    }
}
