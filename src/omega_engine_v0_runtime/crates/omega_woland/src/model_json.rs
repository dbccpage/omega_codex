//! Strict decoder for JSON that arrives in model text (ticket WH-05).
//!
//! One duplicate-key screen, moved here from `intergates.rs`, serves two
//! profiles:
//!
//! - [`MODEL_TEXT`]: critique blocks and checker receipts. Duplicate keys,
//!   nesting deeper than the declared bound, decimal or exponent numerals,
//!   `-0`, and integers outside +-(2^53-1) are refused with typed codes.
//! - [`GATE_PAYLOAD`]: host gate payloads. Duplicate keys and the depth bound
//!   are refused; numerals are left as text because several gates read exact
//!   decimals through `stage::exact::rational` (`intergates.rs` `rational`
//!   fields), and refusing them here would change those gates.
//!
//! Numerals are judged on their source text and never converted to floats.
//! The crate enables serde_json `arbitrary_precision`, so a number reaches
//! the visitor as its text; the visitor has no float method at all, so a
//! float that ever reached it would be refused by serde. AuthorityEffect: None.

use omega_types::labeled::{Capacity, Labeled, ModelTextParser, SourceId};
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::Value;
use std::cell::RefCell;
use std::collections::HashSet;
use std::fmt;

/// Duplicate object key inside one object.
pub const DUPLICATE_KEY: &str = "MODEL_JSON_DUPLICATE_KEY";
/// Nesting deeper than the profile's declared bound.
pub const TOO_DEEP: &str = "MODEL_JSON_TOO_DEEP";
/// A decimal, exponent, `-0` or out-of-range integer numeral.
pub const NUMERAL_REFUSED: &str = "MODEL_JSON_NUMERAL_REFUSED";
/// The decoded value could not carry the requested label.
pub const LABEL_REFUSED: &str = "MODEL_JSON_LABEL_REFUSED";
/// A literal object key that serde would reinterpret as a number.
pub const RESERVED_KEY: &str = "MODEL_JSON_RESERVED_KEY";
/// The bytes are not JSON (serde's own syntax error, kept verbatim).
pub const SYNTAX: &str = "MODEL_JSON_SYNTAX";

/// Largest integer magnitude admitted, the same bound as `jcs_subset.rs`.
pub const SAFE_INTEGER: u64 = (1 << 53) - 1;

/// serde_json's private token for an `arbitrary_precision` number.
const NUMBER_TOKEN: &str = "$serde_json::private::Number";

/// What one decode admits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Profile {
    /// Containers deeper than this are refused (the top-level value is depth 1).
    pub max_depth: u32,
    /// Refuse every numeral that is not an integer within +-(2^53-1).
    pub integers_only: bool,
}

/// Critique blocks and checker receipts written by a model or a checker.
pub const MODEL_TEXT: Profile = Profile {
    max_depth: 32,
    integers_only: true,
};

/// Host gate payloads: duplicate keys refused, numerals left to exact readers.
/// The depth bound equals serde_json's own recursion limit, so it refuses
/// nothing that decoded before.
pub const GATE_PAYLOAD: Profile = Profile {
    max_depth: 128,
    integers_only: false,
};

/// A typed refusal from [`decode`] or [`screen`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelJsonRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl fmt::Display for ModelJsonRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for ModelJsonRefusal {}

struct Node<'a> {
    profile: Profile,
    depth: u32,
    refusal: &'a RefCell<Option<ModelJsonRefusal>>,
}

impl Node<'_> {
    fn refuse<E: de::Error>(&self, code: &'static str, detail: String) -> E {
        let message = format!("{code}: {detail}");
        self.refusal
            .borrow_mut()
            .get_or_insert(ModelJsonRefusal { code, detail });
        E::custom(message)
    }

    /// A container at this node's depth must lie within the bound.
    fn enter<E: de::Error>(&self) -> Result<(), E> {
        if self.depth > self.profile.max_depth {
            return Err(self.refuse(
                TOO_DEEP,
                format!(
                    "nesting exceeds the declared bound {}",
                    self.profile.max_depth
                ),
            ));
        }
        Ok(())
    }

    fn child(&self) -> Node<'_> {
        Node {
            profile: self.profile,
            depth: self.depth.saturating_add(1),
            refusal: self.refusal,
        }
    }

    fn numeral<E: de::Error>(&self, text: &str) -> Result<(), E> {
        if !self.profile.integers_only {
            return Ok(());
        }
        let magnitude = text.strip_prefix('-').unwrap_or(text);
        if magnitude.is_empty() || !magnitude.bytes().all(|b| b.is_ascii_digit()) {
            return Err(self.refuse(NUMERAL_REFUSED, format!("numeral {text} is not an integer")));
        }
        if text == "-0" {
            return Err(self.refuse(NUMERAL_REFUSED, "numeral -0 is refused".into()));
        }
        // 2^53-1 has 16 digits; a longer magnitude is out of range without
        // any conversion, a shorter one fits u64 exactly.
        let in_range = magnitude.len() <= 16
            && magnitude
                .parse::<u64>()
                .is_ok_and(|value| value <= SAFE_INTEGER);
        if !in_range {
            return Err(self.refuse(
                NUMERAL_REFUSED,
                format!("integer {text} is outside +-(2^53-1)"),
            ));
        }
        Ok(())
    }
}

impl<'de> DeserializeSeed<'de> for Node<'_> {
    type Value = ();
    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Node<'_> {
    type Value = ();
    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("JSON without duplicate keys")
    }
    fn visit_bool<E: de::Error>(self, _: bool) -> Result<(), E> {
        Ok(())
    }
    fn visit_i64<E: de::Error>(self, v: i64) -> Result<(), E> {
        self.numeral(&v.to_string())
    }
    fn visit_u64<E: de::Error>(self, v: u64) -> Result<(), E> {
        self.numeral(&v.to_string())
    }
    fn visit_str<E: de::Error>(self, _: &str) -> Result<(), E> {
        Ok(())
    }
    fn visit_string<E: de::Error>(self, _: String) -> Result<(), E> {
        Ok(())
    }
    fn visit_unit<E: de::Error>(self) -> Result<(), E> {
        Ok(())
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<(), A::Error> {
        self.enter()?;
        while seq.next_element_seed(self.child())?.is_some() {}
        Ok(())
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<(), A::Error> {
        let mut next = map.next_key::<String>()?;
        if next.as_deref() == Some(NUMBER_TOKEN) {
            // An arbitrary-precision number, a leaf: its text is the only value.
            let text = map.next_value::<NumberTextOwned>()?.0;
            return self.numeral(&text);
        }
        self.enter()?;
        let mut keys = HashSet::new();
        while let Some(key) = next {
            if !keys.insert(key.clone()) {
                return Err(self.refuse(DUPLICATE_KEY, format!("duplicate key {key:?}")));
            }
            map.next_value_seed(self.child())?;
            next = map.next_key::<String>()?;
        }
        Ok(())
    }
}

struct NumberTextOwned(String);
impl<'de> Deserialize<'de> for NumberTextOwned {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct V;
        impl Visitor<'_> for V {
            type Value = String;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("numeral text")
            }
            fn visit_str<E: de::Error>(self, v: &str) -> Result<String, E> {
                Ok(v.to_owned())
            }
            fn visit_string<E: de::Error>(self, v: String) -> Result<String, E> {
                Ok(v)
            }
        }
        deserializer.deserialize_str(V).map(NumberTextOwned)
    }
}

/// serde_json hands `-0` to the visitor as the integer 0, so the sign is
/// lost before the visitor sees it. Find a `-0` numeral in the source text,
/// outside strings.
fn has_negative_zero(bytes: &[u8]) -> bool {
    let mut quoted = false;
    let mut escaped = false;
    for (index, &byte) in bytes.iter().enumerate() {
        if quoted {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                quoted = false;
            }
            continue;
        }
        if byte == b'"' {
            quoted = true;
        } else if byte == b'-'
            && bytes.get(index + 1) == Some(&b'0')
            && !bytes
                .get(index + 2)
                .is_some_and(|next| next.is_ascii_digit() || matches!(next, b'.' | b'e' | b'E'))
        {
            return true;
        }
    }
    false
}

// With arbitrary_precision, serde uses a synthetic one-field map for a
// numeral. A literal JSON object with the same key must not become a number
// on the second decode. Check decoded key text, including Unicode escapes.
fn has_reserved_number_key(bytes: &[u8]) -> bool {
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] != b'"' {
            index += 1;
            continue;
        }
        let start = index;
        index += 1;
        while index < bytes.len() {
            match bytes[index] {
                b'\\' => index = (index + 2).min(bytes.len()),
                b'"' => {
                    index += 1;
                    break;
                }
                _ => index += 1,
            }
        }
        let end = index;
        let next = bytes[end..]
            .iter()
            .copied()
            .find(|b| !b.is_ascii_whitespace());
        if next == Some(b':')
            && serde_json::from_slice::<String>(&bytes[start..end])
                .ok()
                .as_deref()
                == Some(NUMBER_TOKEN)
        {
            return true;
        }
    }
    false
}

/// Screen `bytes` under `profile` without building a value.
pub fn screen(bytes: &[u8], profile: Profile) -> Result<(), ModelJsonRefusal> {
    if has_reserved_number_key(bytes) {
        return Err(ModelJsonRefusal {
            code: RESERVED_KEY,
            detail: "reserved serde number key in a JSON object".into(),
        });
    }
    let refusal = RefCell::new(None);
    let root = Node {
        profile,
        depth: 1,
        refusal: &refusal,
    };
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    let outcome = root.deserialize(&mut decoder).and_then(|()| decoder.end());
    match outcome {
        Ok(()) if profile.integers_only && has_negative_zero(bytes) => Err(ModelJsonRefusal {
            code: NUMERAL_REFUSED,
            detail: "numeral -0 is refused".into(),
        }),
        Ok(()) => Ok(()),
        Err(error) => Err(refusal.into_inner().unwrap_or(ModelJsonRefusal {
            code: SYNTAX,
            detail: error.to_string(),
        })),
    }
}

/// Screen, then decode. The value is built only from bytes the screen admitted.
pub fn decode(bytes: &[u8], profile: Profile) -> Result<Value, ModelJsonRefusal> {
    screen(bytes, profile)?;
    serde_json::from_slice(bytes).map_err(|error| ModelJsonRefusal {
        code: SYNTAX,
        detail: error.to_string(),
    })
}

/// Decode model text and label the result Untrusted from `source` (LBL-01).
/// This is the one production caller of `Labeled::mint_untrusted`; the
/// declared `capacity` comes from the consumer's pinned schema and the value
/// must fit it.
pub fn decode_labeled(
    bytes: &[u8],
    profile: Profile,
    source: SourceId,
    capacity: Capacity,
) -> Result<Labeled<Value>, ModelJsonRefusal> {
    let value = decode(bytes, profile)?;
    Labeled::mint_untrusted(value, source, capacity, ModelTextParser).map_err(|refusal| {
        ModelJsonRefusal {
            code: LABEL_REFUSED,
            detail: refusal.to_string(),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn code(bytes: &str, profile: Profile) -> Option<&'static str> {
        screen(bytes.as_bytes(), profile).err().map(|r| r.code)
    }

    #[test]
    fn model_text_refusals_are_typed() {
        assert_eq!(code(r#"{"a":1,"a":2}"#, MODEL_TEXT), Some(DUPLICATE_KEY));
        assert_eq!(code(r#"{"a":1.5}"#, MODEL_TEXT), Some(NUMERAL_REFUSED));
        assert_eq!(code(r#"{"a":1e3}"#, MODEL_TEXT), Some(NUMERAL_REFUSED));
        assert_eq!(code(r#"[-0]"#, MODEL_TEXT), Some(NUMERAL_REFUSED));
        assert_eq!(code(r#"{"a": -0}"#, MODEL_TEXT), Some(NUMERAL_REFUSED));
        assert_eq!(code(r#"["-0", -1, 0]"#, MODEL_TEXT), None);
        assert_eq!(
            code(r#"[9007199254740992]"#, MODEL_TEXT),
            Some(NUMERAL_REFUSED)
        );
        assert_eq!(
            code(r#"[-9007199254740992]"#, MODEL_TEXT),
            Some(NUMERAL_REFUSED)
        );
        assert_eq!(
            code(r#"[123456789012345678901234567890]"#, MODEL_TEXT),
            Some(NUMERAL_REFUSED)
        );
        assert_eq!(
            code(&"[".repeat(33).to_string(), MODEL_TEXT),
            Some(TOO_DEEP)
        );
        assert_eq!(code("{NaN}", MODEL_TEXT), Some(SYNTAX));
        let deep_object = format!("{}1{}", "{\"a\":".repeat(33), "}".repeat(33));
        assert_eq!(code(&deep_object, MODEL_TEXT), Some(TOO_DEEP));
        let deep_empty = format!("{}{{}}{}", "[".repeat(32), "]".repeat(32));
        assert_eq!(code(&deep_empty, MODEL_TEXT), Some(TOO_DEEP));
    }

    #[test]
    fn model_text_admits_bounded_integers_and_crlf_whitespace() {
        assert_eq!(
            code(
                "\r\n{\"a\":[9007199254740991,-9007199254740991,0]}\r\n",
                MODEL_TEXT
            ),
            None
        );
        let nested = format!("{}{}", "[".repeat(32), "]".repeat(32));
        assert_eq!(code(&nested, MODEL_TEXT), None);
    }

    #[test]
    fn gate_payload_keeps_exact_decimals_and_refuses_duplicates() {
        assert_eq!(
            code(r#"{"rate":"1/3","cost":0.25,"big":1e400}"#, GATE_PAYLOAD),
            None
        );
        assert_eq!(
            code(r#"{"a":{"b":1,"b":1}}"#, GATE_PAYLOAD),
            Some(DUPLICATE_KEY)
        );
    }

    #[test]
    fn decoded_model_text_is_labeled_untrusted() {
        use omega_types::labeled::{Integrity, SeatId};
        let seat = SourceId::FreeModel(SeatId::new("begemot").unwrap());
        let labeled =
            decode_labeled(br#"{"a":1}"#, MODEL_TEXT, seat.clone(), Capacity::FreeText).unwrap();
        assert_eq!(labeled.integrity(), Integrity::Untrusted);
        assert!(labeled.sources().contains(&seat));
        let refused = decode_labeled(
            br#"{"a":1}"#,
            MODEL_TEXT,
            SourceId::UserPrompt,
            Capacity::FreeText,
        );
        assert_eq!(refused.err().map(|r| r.code), Some(LABEL_REFUSED));
        let mismatch = decode_labeled(br#"{"a":1}"#, MODEL_TEXT, seat, Capacity::Bool);
        assert_eq!(mismatch.err().map(|r| r.code), Some(LABEL_REFUSED));
    }

    #[test]
    fn unicode_escaped_duplicate_is_still_a_duplicate() {
        assert_eq!(code(r#"{"a":1,"a":2}"#, MODEL_TEXT), Some(DUPLICATE_KEY));
    }
}
