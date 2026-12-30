//! Error type and Python text rendering used by the tower port, so that
//! refusal messages equal the Python ones.
//!
//! AuthorityEffect: None.

use std::fmt;

use num_rational::BigRational;
use num_traits::One;

/// The Python exception class a domain error stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    /// `ValueError`.
    Value,
    /// `TypeError`.
    Type,
    /// `KeyError`.
    Key,
    /// `IndexError`.
    Index,
}

/// A failure raised by a domain function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DomainError {
    /// Which Python exception class this error ports.
    pub kind: ErrorKind,
    /// The message text, identical to the Python message where it is fixed.
    pub message: String,
}

impl DomainError {
    /// A `ValueError` with the given message.
    pub fn value(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Value,
            message: message.into(),
        }
    }

    /// A `TypeError` with the given message.
    pub fn type_error(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Type,
            message: message.into(),
        }
    }

    /// A `KeyError` with the given message.
    pub fn key(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Key,
            message: message.into(),
        }
    }

    /// An `IndexError` with the given message.
    pub fn index(message: impl Into<String>) -> Self {
        Self {
            kind: ErrorKind::Index,
            message: message.into(),
        }
    }

    /// The Python class name of this error.
    pub fn class_name(&self) -> &'static str {
        match self.kind {
            ErrorKind::Value => "ValueError",
            ErrorKind::Type => "TypeError",
            ErrorKind::Key => "KeyError",
            ErrorKind::Index => "IndexError",
        }
    }
}

impl fmt::Display for DomainError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for DomainError {}

/// Result alias for the domain ports.
pub type DomainResult<T> = Result<T, DomainError>;

/// `repr(s)` for a Python `str`.
pub fn repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20
                || (c as u32) == 0x7f
                || ((c as u32) >= 0x80 && (c as u32) < 0xa0) =>
            {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// `str(Fraction)`: `"n/d"`, or `"n"` when the denominator is one.
pub fn fraction_str(x: &BigRational) -> String {
    if x.denom().is_one() {
        x.numer().to_string()
    } else {
        format!("{}/{}", x.numer(), x.denom())
    }
}

/// `repr(list_of_str)`.
pub fn list_repr_str<S: AsRef<str>>(items: &[S]) -> String {
    let parts: Vec<String> = items.iter().map(|s| repr_str(s.as_ref())).collect();
    format!("[{}]", parts.join(", "))
}
