//! Python value semantics over `serde_json::Value`, shared by the cochain ports.
//!
//! The Python sources (sn_forms.py, sn_dispatch.py, domain/bqnf_validator.py,
//! domain/bqnf_fsign.py, rop/refusal.py) read dynamically typed fixtures. This
//! module reproduces the Python behaviour those files rely on: truthiness,
//! `len`, iteration, `==` across int/float/bool, ordering comparisons,
//! `str()`/`repr()`, `float()`, `int()`, `Fraction(str)`, hashing for set
//! membership, and `str.strip()`. Failures are reported as [`PyError`] values
//! that carry the Python exception class and message.
//!
//! Known limits: JSON objects iterate in key order (serde_json without
//! `preserve_order`), not file order; Unicode digits outside ASCII are not
//! accepted by the numeric parsers; `repr` of non-ASCII text escapes only
//! control and non-space whitespace characters.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/pyval.rs
//! (port of simplex-normal-forms 17a9adf the Python value semantics that normal_forms/domain/bqnf_fsign.py and the other dynamic-fixture modules rely on; no single Python file).
//! AuthorityEffect: None.

use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use num_traits::{One, ToPrimitive, Zero};
use serde_json::{Map, Value};
use std::cmp::Ordering;
use std::fmt;

/// The Python exception class a failure corresponds to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PyErrorKind {
    TypeError,
    ValueError,
    IndexError,
    KeyError,
    OverflowError,
    ZeroDivisionError,
    /// sqlite3.IntegrityError raised by a constraint of the source schema.
    IntegrityError,
    FileNotFoundError,
    AttributeError,
}

impl PyErrorKind {
    pub fn name(self) -> &'static str {
        match self {
            PyErrorKind::TypeError => "TypeError",
            PyErrorKind::ValueError => "ValueError",
            PyErrorKind::IndexError => "IndexError",
            PyErrorKind::KeyError => "KeyError",
            PyErrorKind::OverflowError => "OverflowError",
            PyErrorKind::ZeroDivisionError => "ZeroDivisionError",
            PyErrorKind::IntegrityError => "IntegrityError",
            PyErrorKind::FileNotFoundError => "FileNotFoundError",
            PyErrorKind::AttributeError => "AttributeError",
        }
    }
}

/// A raised Python exception: its class and `str(exc)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PyError {
    pub kind: PyErrorKind,
    pub message: String,
}

impl PyError {
    pub fn new(kind: PyErrorKind, message: impl Into<String>) -> Self {
        PyError { kind, message: message.into() }
    }
    pub fn type_error(message: impl Into<String>) -> Self {
        Self::new(PyErrorKind::TypeError, message)
    }
    pub fn value_error(message: impl Into<String>) -> Self {
        Self::new(PyErrorKind::ValueError, message)
    }
    pub fn integrity(message: impl Into<String>) -> Self {
        Self::new(PyErrorKind::IntegrityError, message)
    }
    pub fn overflow(message: impl Into<String>) -> Self {
        Self::new(PyErrorKind::OverflowError, message)
    }
}

impl fmt::Display for PyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for PyError {}

/// A JSON value seen as the Python object `json.loads` would build.
#[derive(Clone, Debug)]
pub enum Py<'a> {
    None,
    Bool(bool),
    Int(BigInt),
    Float(f64),
    Str(&'a str),
    List(&'a [Value]),
    Dict(&'a Map<String, Value>),
}

/// Classify a JSON value. Integers stay integers at any size when serde_json
/// carries them exactly; numbers with a fraction or exponent are floats.
pub fn view(v: &Value) -> Py<'_> {
    match v {
        Value::Null => Py::None,
        Value::Bool(b) => Py::Bool(*b),
        Value::Number(n) => {
            if let Some(i) = n.as_i64() {
                Py::Int(BigInt::from(i))
            } else if let Some(u) = n.as_u64() {
                Py::Int(BigInt::from(u))
            } else {
                let text = n.to_string();
                let integral = !text.contains(['.', 'e', 'E']);
                match (integral, text.parse::<BigInt>()) {
                    (true, Ok(i)) => Py::Int(i),
                    _ => Py::Float(n.as_f64().unwrap_or_else(|| text.parse::<f64>().unwrap_or(f64::NAN))),
                }
            }
        }
        Value::String(s) => Py::Str(s.as_str()),
        Value::Array(a) => Py::List(a.as_slice()),
        Value::Object(m) => Py::Dict(m),
    }
}

/// Python `type(x).__name__`.
pub fn type_name(v: &Value) -> &'static str {
    match view(v) {
        Py::None => "NoneType",
        Py::Bool(_) => "bool",
        Py::Int(_) => "int",
        Py::Float(_) => "float",
        Py::Str(_) => "str",
        Py::List(_) => "list",
        Py::Dict(_) => "dict",
    }
}

/// Python `bool(x)`.
pub fn truthy(v: &Value) -> bool {
    match view(v) {
        Py::None => false,
        Py::Bool(b) => b,
        Py::Int(i) => !i.is_zero(),
        Py::Float(f) => f != 0.0,
        Py::Str(s) => !s.is_empty(),
        Py::List(a) => !a.is_empty(),
        Py::Dict(m) => !m.is_empty(),
    }
}

/// Python `len(x)`.
pub fn py_len(v: &Value) -> Result<usize, PyError> {
    match view(v) {
        Py::Str(s) => Ok(s.chars().count()),
        Py::List(a) => Ok(a.len()),
        Py::Dict(m) => Ok(m.len()),
        _ => Err(PyError::type_error(format!("object of type '{}' has no len()", type_name(v)))),
    }
}

/// Python `list(iter(x))`: a str yields its characters, a dict its keys.
pub fn py_iter(v: &Value) -> Result<Vec<Value>, PyError> {
    match view(v) {
        Py::Str(s) => Ok(s.chars().map(|c| Value::String(c.to_string())).collect()),
        Py::List(a) => Ok(a.to_vec()),
        Py::Dict(m) => Ok(m.keys().map(|k| Value::String(k.clone())).collect()),
        _ => Err(PyError::type_error(format!("'{}' object is not iterable", type_name(v)))),
    }
}

/// Python `x[i]` for a small non-negative integer index.
pub fn py_index(v: &Value, i: usize) -> Result<Value, PyError> {
    match view(v) {
        Py::Str(s) => s
            .chars()
            .nth(i)
            .map(|c| Value::String(c.to_string()))
            .ok_or_else(|| PyError::new(PyErrorKind::IndexError, "string index out of range")),
        Py::List(a) => a
            .get(i)
            .cloned()
            .ok_or_else(|| PyError::new(PyErrorKind::IndexError, "list index out of range")),
        // JSON object keys are strings, so an integer subscript always misses.
        Py::Dict(_) => Err(PyError::new(PyErrorKind::KeyError, i.to_string())),
        _ => Err(PyError::type_error(format!("'{}' object is not subscriptable", type_name(v)))),
    }
}

enum Num {
    Int(BigInt),
    Float(f64),
}

fn as_num(v: &Value) -> Option<Num> {
    match view(v) {
        Py::Bool(b) => Some(Num::Int(BigInt::from(b as u8))),
        Py::Int(i) => Some(Num::Int(i)),
        Py::Float(f) => Some(Num::Float(f)),
        _ => None,
    }
}

/// Exact comparison of a Python int with a Python float (None when the float is NaN).
fn cmp_int_float(i: &BigInt, f: f64) -> Option<Ordering> {
    if f.is_nan() {
        return None;
    }
    if f.is_infinite() {
        return Some(if f > 0.0 { Ordering::Less } else { Ordering::Greater });
    }
    let fl = f.floor();
    let fi = BigInt::from_f64_exact(fl);
    match i.cmp(&fi) {
        Ordering::Equal => Some(if f > fl { Ordering::Less } else { Ordering::Equal }),
        other => Some(other),
    }
}

trait FromF64Exact {
    fn from_f64_exact(f: f64) -> BigInt;
}

impl FromF64Exact for BigInt {
    /// Exact conversion of an integral finite float.
    fn from_f64_exact(f: f64) -> BigInt {
        num_traits::FromPrimitive::from_f64(f).unwrap_or_else(BigInt::zero)
    }
}

fn cmp_num(a: &Num, b: &Num) -> Option<Ordering> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => Some(x.cmp(y)),
        (Num::Float(x), Num::Float(y)) => x.partial_cmp(y),
        (Num::Int(x), Num::Float(y)) => cmp_int_float(x, *y),
        (Num::Float(x), Num::Int(y)) => cmp_int_float(y, *x).map(Ordering::reverse),
    }
}

/// Python `a == b` on JSON-built objects (1 == 1.0 == True).
pub fn py_eq(a: &Value, b: &Value) -> bool {
    if let (Some(x), Some(y)) = (as_num(a), as_num(b)) {
        return cmp_num(&x, &y) == Some(Ordering::Equal);
    }
    match (a, b) {
        (Value::Null, Value::Null) => true,
        (Value::String(x), Value::String(y)) => x == y,
        (Value::Array(x), Value::Array(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| py_eq(p, q)),
        (Value::Object(x), Value::Object(y)) => {
            x.len() == y.len() && x.iter().all(|(k, v)| y.get(k).is_some_and(|w| py_eq(v, w)))
        }
        _ => false,
    }
}

/// An ordering comparison operator, for Python's rich comparisons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    fn symbol(self) -> &'static str {
        match self {
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }
    fn holds(self, ord: Option<Ordering>) -> bool {
        match (self, ord) {
            (_, None) => false,
            (CmpOp::Lt, Some(o)) => o == Ordering::Less,
            (CmpOp::Le, Some(o)) => o != Ordering::Greater,
            (CmpOp::Gt, Some(o)) => o == Ordering::Greater,
            (CmpOp::Ge, Some(o)) => o != Ordering::Less,
        }
    }
}

/// Python `a <op> b`, raising TypeError for unorderable operands.
pub fn py_compare(a: &Value, b: &Value, op: CmpOp) -> Result<bool, PyError> {
    if let (Some(x), Some(y)) = (as_num(a), as_num(b)) {
        return Ok(op.holds(cmp_num(&x, &y)));
    }
    match (a, b) {
        (Value::String(x), Value::String(y)) => Ok(op.holds(Some(x.chars().cmp(y.chars())))),
        (Value::Array(x), Value::Array(y)) => {
            for (p, q) in x.iter().zip(y) {
                if !py_eq(p, q) {
                    return py_compare(p, q, op);
                }
            }
            Ok(op.holds(Some(x.len().cmp(&y.len()))))
        }
        _ => Err(PyError::type_error(format!(
            "'{}' not supported between instances of '{}' and '{}'",
            op.symbol(),
            type_name(a),
            type_name(b)
        ))),
    }
}

/// Python `repr(float)`: shortest round-trip digits, scientific outside 1e-4 <= |x| < 1e16.
pub fn float_repr(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf".into() } else { "-inf".into() };
    }
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if x == 0.0 {
        return format!("{sign}0.0");
    }
    let sci = format!("{:e}", x.abs());
    let (mant, exp) = sci.split_once('e').unwrap_or((&sci, "0"));
    let exp: i32 = exp.parse().unwrap_or(0);
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    if !(-4..16).contains(&exp) {
        let (first, rest) = digits.split_at(1);
        let mantissa = if rest.is_empty() { first.to_string() } else { format!("{first}.{rest}") };
        let esign = if exp < 0 { '-' } else { '+' };
        return format!("{sign}{mantissa}e{esign}{:02}", exp.abs());
    }
    if exp >= 0 {
        let int_len = (exp + 1) as usize;
        if digits.len() <= int_len {
            format!("{sign}{digits}{}.0", "0".repeat(int_len - digits.len()))
        } else {
            format!("{sign}{}.{}", &digits[..int_len], &digits[int_len..])
        }
    } else {
        format!("{sign}0.{}{digits}", "0".repeat((-exp - 1) as usize))
    }
}

fn needs_escape(c: char) -> bool {
    c.is_control()
        || (c.is_whitespace() && c != ' ')
        || matches!(c, '\u{ad}' | '\u{200b}'..='\u{200f}' | '\u{2060}'..='\u{2064}' | '\u{feff}')
}

/// Python `repr(str)`.
pub fn str_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if needs_escape(c) => {
                let n = c as u32;
                if n < 0x100 {
                    out.push_str(&format!("\\x{n:02x}"));
                } else if n < 0x10000 {
                    out.push_str(&format!("\\u{n:04x}"));
                } else {
                    out.push_str(&format!("\\U{n:08x}"));
                }
            }
            c => out.push(c),
        }
    }
    out.push(quote);
    out
}

/// Python `repr(x)`.
pub fn py_repr(v: &Value) -> String {
    match view(v) {
        Py::Str(s) => str_repr(s),
        _ => py_str(v),
    }
}

/// Python `str(x)`.
pub fn py_str(v: &Value) -> String {
    match view(v) {
        Py::None => "None".into(),
        Py::Bool(b) => if b { "True".into() } else { "False".into() },
        Py::Int(i) => i.to_string(),
        Py::Float(f) => float_repr(f),
        Py::Str(s) => s.to_string(),
        Py::List(a) => format!("[{}]", a.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        Py::Dict(m) => format!(
            "{{{}}}",
            m.iter().map(|(k, v)| format!("{}: {}", str_repr(k), py_repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// Python `repr` of a list of strings, as f-strings print a list.
pub fn str_list_repr(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|s| str_repr(s)).collect::<Vec<_>>().join(", "))
}

/// Python `str.isspace` for one character.
pub fn is_py_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// Python `str.strip()`.
pub fn py_strip(s: &str) -> &str {
    s.trim_matches(is_py_space)
}

/// Digit groups `\d+(_\d+)*` starting at `pos`; returns the digits without
/// underscores and the end position.
fn digit_groups(s: &[u8], pos: usize) -> Option<(String, usize)> {
    let mut i = pos;
    let mut out = String::new();
    if i >= s.len() || !s[i].is_ascii_digit() {
        return None;
    }
    loop {
        while i < s.len() && s[i].is_ascii_digit() {
            out.push(s[i] as char);
            i += 1;
        }
        if i + 1 < s.len() && s[i] == b'_' && s[i + 1].is_ascii_digit() {
            i += 1;
            continue;
        }
        return Some((out, i));
    }
}

/// Python `float(str)`.
pub fn parse_py_float(text: &str) -> Result<f64, PyError> {
    let fail = || PyError::value_error(format!("could not convert string to float: {}", str_repr(text)));
    let t = py_strip(text);
    let b = t.as_bytes();
    let mut i = 0;
    let mut neg = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    let rest = &t[i..];
    let lower = rest.to_ascii_lowercase();
    if lower == "inf" || lower == "infinity" {
        return Ok(if neg { f64::NEG_INFINITY } else { f64::INFINITY });
    }
    if lower == "nan" {
        return Ok(f64::NAN);
    }
    let mut clean = String::new();
    if neg {
        clean.push('-');
    }
    let mut saw_digits = false;
    if let Some((d, j)) = digit_groups(b, i) {
        clean.push_str(&d);
        i = j;
        saw_digits = true;
    }
    if i < b.len() && b[i] == b'.' {
        clean.push('.');
        i += 1;
        if let Some((d, j)) = digit_groups(b, i) {
            clean.push_str(&d);
            i = j;
            saw_digits = true;
        }
    }
    if !saw_digits {
        return Err(fail());
    }
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        clean.push('e');
        i += 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            clean.push(b[i] as char);
            i += 1;
        }
        let (d, j) = digit_groups(b, i).ok_or_else(fail)?;
        clean.push_str(&d);
        i = j;
    }
    if i != b.len() {
        return Err(fail());
    }
    clean.parse::<f64>().map_err(|_| fail())
}

/// Python `int(str)` in base 10.
pub fn parse_py_int(text: &str) -> Result<BigInt, PyError> {
    let fail = || PyError::value_error(format!("invalid literal for int() with base 10: {}", str_repr(text)));
    let t = py_strip(text);
    let b = t.as_bytes();
    let mut i = 0;
    let mut neg = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    let (d, j) = digit_groups(b, i).ok_or_else(fail)?;
    if j != b.len() {
        return Err(fail());
    }
    let n: BigInt = d.parse().map_err(|_| fail())?;
    Ok(if neg { -n } else { n })
}

/// Correctly rounded conversion of a Python int to float; OverflowError when too large.
pub fn bigint_to_f64(i: &BigInt) -> Result<f64, PyError> {
    let mag = i.magnitude();
    let bits = mag.bits();
    let value = if bits <= 64 {
        mag.to_u64().unwrap_or(0) as f64
    } else {
        let shift = bits - 64;
        let top = (mag >> shift).to_u64().unwrap_or(u64::MAX);
        let lost_nonzero = mag.trailing_zeros().is_some_and(|tz| tz < shift);
        let top = top | u64::from(lost_nonzero);
        let base = top as f64;
        if shift > 2000 {
            f64::INFINITY
        } else {
            base * 2f64.powi(shift as i32)
        }
    };
    if value.is_infinite() {
        return Err(PyError::overflow("int too large to convert to float"));
    }
    Ok(if i.sign() == Sign::Minus { -value } else { value })
}

/// Python `float(x)`.
pub fn py_float(v: &Value) -> Result<f64, PyError> {
    match view(v) {
        Py::Bool(b) => Ok(if b { 1.0 } else { 0.0 }),
        Py::Int(i) => bigint_to_f64(&i),
        Py::Float(f) => Ok(f),
        Py::Str(s) => parse_py_float(s),
        _ => Err(PyError::type_error(format!(
            "float() argument must be a string or a real number, not '{}'",
            type_name(v)
        ))),
    }
}

/// Python `int(x)`.
pub fn py_int(v: &Value) -> Result<BigInt, PyError> {
    match view(v) {
        Py::Bool(b) => Ok(BigInt::from(b as u8)),
        Py::Int(i) => Ok(i),
        Py::Float(f) => {
            if f.is_nan() {
                Err(PyError::value_error("cannot convert float NaN to integer"))
            } else if f.is_infinite() {
                Err(PyError::overflow("cannot convert float infinity to integer"))
            } else {
                Ok(BigInt::from_f64_exact(f.trunc()))
            }
        }
        Py::Str(s) => parse_py_int(s),
        _ => Err(PyError::type_error(format!(
            "int() argument must be a string, a bytes-like object or a real number, not '{}'",
            type_name(v)
        ))),
    }
}

/// Python `Fraction(str)`.
pub fn parse_fraction(text: &str) -> Result<BigRational, PyError> {
    let fail = || PyError::value_error(format!("Invalid literal for Fraction: {}", str_repr(text)));
    let t = py_strip(text);
    let b = t.as_bytes();
    let mut i = 0;
    let mut neg = false;
    if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    let lookahead = (i < b.len() && b[i].is_ascii_digit())
        || (i + 1 < b.len() && b[i] == b'.' && b[i + 1].is_ascii_digit());
    if !lookahead {
        return Err(fail());
    }
    let (num_digits, j) = digit_groups(b, i).unwrap_or((String::new(), i));
    i = j;
    let mut numerator: BigInt = if num_digits.is_empty() { BigInt::zero() } else { num_digits.parse().map_err(|_| fail())? };
    let mut denominator = BigInt::one();
    // Denominator branch: \s*/\s*digits
    let mut k = i;
    while k < t.len() && t[k..].chars().next().is_some_and(is_py_space) {
        k += t[k..].chars().next().map_or(1, char::len_utf8);
    }
    if k < b.len() && b[k] == b'/' {
        k += 1;
        while k < t.len() && t[k..].chars().next().is_some_and(is_py_space) {
            k += t[k..].chars().next().map_or(1, char::len_utf8);
        }
        let (d, j) = digit_groups(b, k).ok_or_else(fail)?;
        if j != b.len() {
            return Err(fail());
        }
        denominator = d.parse().map_err(|_| fail())?;
        if denominator.is_zero() {
            let shown = if neg { -numerator } else { numerator };
            return Err(PyError::new(PyErrorKind::ZeroDivisionError, format!("Fraction({shown}, 0)")));
        }
    } else {
        if i < b.len() && b[i] == b'.' {
            i += 1;
            if let Some((d, j)) = digit_groups(b, i) {
                let scale = num_traits::pow(BigInt::from(10u8), d.len());
                numerator = numerator * &scale + d.parse::<BigInt>().map_err(|_| fail())?;
                denominator *= scale;
                i = j;
            }
        }
        if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
            i += 1;
            let mut eneg = false;
            if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
                eneg = b[i] == b'-';
                i += 1;
            }
            let (d, j) = digit_groups(b, i).ok_or_else(fail)?;
            i = j;
            let e: usize = d.parse().map_err(|_| PyError::overflow("exponent too large"))?;
            let p = num_traits::pow(BigInt::from(10u8), e);
            if eneg {
                denominator *= p;
            } else {
                numerator *= p;
            }
        }
        if i != b.len() {
            return Err(fail());
        }
    }
    if neg {
        numerator = -numerator;
    }
    Ok(BigRational::new(numerator, denominator))
}

/// Python `str(Fraction)`: `n` when the denominator is 1, else `n/d`.
pub fn fraction_str(q: &BigRational) -> String {
    if q.denom().is_one() {
        q.numer().to_string()
    } else {
        format!("{}/{}", q.numer(), q.denom())
    }
}

/// A hashable Python object built from JSON, with Python's equality (1 == 1.0 == True).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PyKey {
    None,
    Int(BigInt),
    /// A float with no integer equal to it, keyed by its bits.
    Float(u64),
    Str(String),
}

/// Python `hash(x)` admissibility: lists and dicts are unhashable.
pub fn py_key(v: &Value) -> Result<PyKey, PyError> {
    match view(v) {
        Py::None => Ok(PyKey::None),
        Py::Bool(b) => Ok(PyKey::Int(BigInt::from(b as u8))),
        Py::Int(i) => Ok(PyKey::Int(i)),
        Py::Float(f) => {
            if f.is_finite() && f.fract() == 0.0 {
                Ok(PyKey::Int(BigInt::from_f64_exact(f)))
            } else {
                let f = if f == 0.0 { 0.0 } else { f };
                Ok(PyKey::Float(f.to_bits()))
            }
        }
        Py::Str(s) => Ok(PyKey::Str(s.to_string())),
        Py::List(_) | Py::Dict(_) => {
            Err(PyError::type_error(format!("unhashable type: '{}'", type_name(v))))
        }
    }
}

/// `bool` of a Python comparison result `x <= 0`, `x > 1` and similar with an int literal.
pub fn py_compare_int(a: &Value, literal: i64, op: CmpOp) -> Result<bool, PyError> {
    py_compare(a, &Value::from(literal), op)
}
