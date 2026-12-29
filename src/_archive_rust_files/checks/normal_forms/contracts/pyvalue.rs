//! Python-semantics value for contract documents.
//!
//! Supports the ports of `contract_model.py`, `validate_v0.py`, `validate_v1.py`,
//! `nf_contract_parser.py` and `nf_evaluator.py`. Those Python files operate on
//! the plain objects returned by `yaml.safe_load`: dicts that keep document
//! order, ints distinct from floats, and Python truthiness, equality, `in`,
//! `str()` and `repr()`. `serde_json::Value` sorts object keys (this crate does
//! not enable `preserve_order`), so this module supplies an order-keeping value
//! type that deserializes through serde_json and carries those semantics.

use std::fmt;

use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};

use super::ContractError;

/// A decoded document value with Python object semantics.
#[derive(Clone, Debug)]
pub enum PyValue {
    /// Python `None` (JSON `null`).
    None,
    /// Python `bool`.
    Bool(bool),
    /// Python `int` (JSON integers fit in `i128`).
    Int(i128),
    /// Python `float`.
    Float(f64),
    /// Python `str`.
    Str(String),
    /// Python `list`.
    List(Vec<PyValue>),
    /// Python `dict` with string keys, in insertion order.
    Dict(PyDict),
}

/// The shared `None` value, used where Python's `dict.get` returns `None`.
pub static NONE: PyValue = PyValue::None;

/// An insertion-ordered mapping from string keys to values (a Python `dict`
/// as produced by a YAML or JSON loader).
#[derive(Clone, Debug, Default)]
pub struct PyDict {
    entries: Vec<(String, PyValue)>,
}

impl PyDict {
    /// An empty dict.
    pub fn new() -> Self {
        PyDict { entries: Vec::new() }
    }

    /// `key in d`.
    pub fn contains_key(&self, key: &str) -> bool {
        self.entries.iter().any(|(k, _)| k == key)
    }

    /// `d.get(key)`, `None` when absent.
    pub fn get(&self, key: &str) -> Option<&PyValue> {
        self.entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// `d.get(key)` with Python's `None` for a missing key.
    pub fn get_or_none(&self, key: &str) -> &PyValue {
        self.get(key).unwrap_or(&NONE)
    }

    /// Mutable lookup.
    pub fn get_mut(&mut self, key: &str) -> Option<&mut PyValue> {
        self.entries.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    /// `d[key] = value`: replaces in place, or appends a new key at the end.
    pub fn insert(&mut self, key: impl Into<String>, value: PyValue) {
        let key = key.into();
        match self.get_mut(&key) {
            Some(slot) => *slot = value,
            None => self.entries.push((key, value)),
        }
    }

    /// `d.setdefault(key, value)`.
    pub fn setdefault(&mut self, key: &str, value: PyValue) {
        if !self.contains_key(key) {
            self.entries.push((key.to_string(), value));
        }
    }

    /// `d.pop(key, None)`.
    pub fn remove(&mut self, key: &str) -> Option<PyValue> {
        let at = self.entries.iter().position(|(k, _)| k == key)?;
        Some(self.entries.remove(at).1)
    }

    /// Keys in insertion order.
    pub fn keys(&self) -> impl Iterator<Item = &str> {
        self.entries.iter().map(|(k, _)| k.as_str())
    }

    /// Entries in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = (&str, &PyValue)> {
        self.entries.iter().map(|(k, v)| (k.as_str(), v))
    }

    /// Number of entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True for `{}`.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl FromIterator<(String, PyValue)> for PyDict {
    fn from_iter<T: IntoIterator<Item = (String, PyValue)>>(iter: T) -> Self {
        let mut d = PyDict::new();
        for (k, v) in iter {
            d.insert(k, v);
        }
        d
    }
}

impl PartialEq for PyValue {
    /// Python `==`.
    fn eq(&self, other: &Self) -> bool {
        py_eq(self, other)
    }
}

impl PartialEq for PyDict {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len()
            && self
                .iter()
                .all(|(k, v)| other.get(k).is_some_and(|w| py_eq(v, w)))
    }
}

impl From<&str> for PyValue {
    fn from(s: &str) -> Self {
        PyValue::Str(s.to_string())
    }
}

impl From<String> for PyValue {
    fn from(s: String) -> Self {
        PyValue::Str(s)
    }
}

impl From<bool> for PyValue {
    fn from(b: bool) -> Self {
        PyValue::Bool(b)
    }
}

impl From<i64> for PyValue {
    fn from(i: i64) -> Self {
        PyValue::Int(i as i128)
    }
}

impl From<f64> for PyValue {
    fn from(f: f64) -> Self {
        PyValue::Float(f)
    }
}

impl From<PyDict> for PyValue {
    fn from(d: PyDict) -> Self {
        PyValue::Dict(d)
    }
}

impl From<Vec<PyValue>> for PyValue {
    fn from(v: Vec<PyValue>) -> Self {
        PyValue::List(v)
    }
}

impl From<&serde_json::Value> for PyValue {
    /// Converts a serde_json value; object keys arrive in serde_json's order.
    fn from(v: &serde_json::Value) -> Self {
        match v {
            serde_json::Value::Null => PyValue::None,
            serde_json::Value::Bool(b) => PyValue::Bool(*b),
            serde_json::Value::Number(n) => {
                if let Some(i) = n.as_i64() {
                    PyValue::Int(i as i128)
                } else if let Some(u) = n.as_u64() {
                    PyValue::Int(u as i128)
                } else {
                    PyValue::Float(n.as_f64().unwrap_or(f64::NAN))
                }
            }
            serde_json::Value::String(s) => PyValue::Str(s.clone()),
            serde_json::Value::Array(a) => PyValue::List(a.iter().map(PyValue::from).collect()),
            serde_json::Value::Object(o) => PyValue::Dict(
                o.iter().map(|(k, v)| (k.clone(), PyValue::from(v))).collect(),
            ),
        }
    }
}

impl PyValue {
    /// Parses JSON text, keeping object key order.
    pub fn from_json_str(text: &str) -> Result<PyValue, super::json::JsonError> {
        super::json::parse(text)
    }

    /// Converts to a `serde_json::Value` (key order then follows serde_json).
    /// Ints outside `i64`/`u64` and non-finite floats become `null`.
    pub fn to_json(&self) -> serde_json::Value {
        match self {
            PyValue::None => serde_json::Value::Null,
            PyValue::Bool(b) => serde_json::Value::Bool(*b),
            PyValue::Int(i) => {
                if let Ok(x) = i64::try_from(*i) {
                    serde_json::Value::from(x)
                } else if let Ok(x) = u64::try_from(*i) {
                    serde_json::Value::from(x)
                } else {
                    serde_json::Value::Null
                }
            }
            PyValue::Float(f) => serde_json::Number::from_f64(*f)
                .map(serde_json::Value::Number)
                .unwrap_or(serde_json::Value::Null),
            PyValue::Str(s) => serde_json::Value::String(s.clone()),
            PyValue::List(a) => serde_json::Value::Array(a.iter().map(|v| v.to_json()).collect()),
            PyValue::Dict(d) => serde_json::Value::Object(
                d.iter().map(|(k, v)| (k.to_string(), v.to_json())).collect(),
            ),
        }
    }

    /// The dict inside, if this is a dict (`isinstance(v, dict)`).
    pub fn as_dict(&self) -> Option<&PyDict> {
        match self {
            PyValue::Dict(d) => Some(d),
            _ => None,
        }
    }

    /// The string inside, if this is a str.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            PyValue::Str(s) => Some(s),
            _ => None,
        }
    }

    /// The list inside, if this is a list.
    pub fn as_list(&self) -> Option<&[PyValue]> {
        match self {
            PyValue::List(l) => Some(l),
            _ => None,
        }
    }

    /// True for `None`.
    pub fn is_none(&self) -> bool {
        matches!(self, PyValue::None)
    }

    /// Python `type(v).__name__`.
    pub fn type_name(&self) -> &'static str {
        match self {
            PyValue::None => "NoneType",
            PyValue::Bool(_) => "bool",
            PyValue::Int(_) => "int",
            PyValue::Float(_) => "float",
            PyValue::Str(_) => "str",
            PyValue::List(_) => "list",
            PyValue::Dict(_) => "dict",
        }
    }

    /// Python `bool(v)`.
    pub fn truthy(&self) -> bool {
        match self {
            PyValue::None => false,
            PyValue::Bool(b) => *b,
            PyValue::Int(i) => *i != 0,
            PyValue::Float(f) => *f != 0.0,
            PyValue::Str(s) => !s.is_empty(),
            PyValue::List(l) => !l.is_empty(),
            PyValue::Dict(d) => !d.is_empty(),
        }
    }

    /// True when Python can hash the value (lists and dicts cannot be hashed).
    pub fn hashable(&self) -> bool {
        !matches!(self, PyValue::List(_) | PyValue::Dict(_))
    }

    /// `v.get(key)` on a value that must be a dict, else Python's AttributeError.
    pub fn attr_get(&self, key: &str) -> Result<&PyValue, ContractError> {
        match self {
            PyValue::Dict(d) => Ok(d.get_or_none(key)),
            other => Err(ContractError::Type(format!(
                "'{}' object has no attribute 'get'",
                other.type_name()
            ))),
        }
    }

    /// `v.get(key, default)` on a value that must be a dict.
    pub fn attr_get_or<'a>(
        &'a self,
        key: &str,
        default: &'a PyValue,
    ) -> Result<&'a PyValue, ContractError> {
        match self {
            PyValue::Dict(d) => Ok(d.get(key).unwrap_or(default)),
            other => Err(ContractError::Type(format!(
                "'{}' object has no attribute 'get'",
                other.type_name()
            ))),
        }
    }

    /// `v[key]` on a value that must be a dict holding the key.
    pub fn index(&self, key: &str) -> Result<&PyValue, ContractError> {
        match self {
            PyValue::Dict(d) => d.get(key).ok_or_else(|| ContractError::Key(format!("'{key}'"))),
            other => Err(ContractError::Type(format!(
                "'{}' object is not subscriptable",
                other.type_name()
            ))),
        }
    }

    /// Python iteration `for x in v`: list items, str characters, dict keys.
    pub fn py_iter(&self) -> Result<Vec<PyValue>, ContractError> {
        match self {
            PyValue::List(l) => Ok(l.clone()),
            PyValue::Str(s) => Ok(s.chars().map(|c| PyValue::Str(c.to_string())).collect()),
            PyValue::Dict(d) => Ok(d.keys().map(PyValue::from).collect()),
            other => Err(ContractError::Type(format!(
                "'{}' object is not iterable",
                other.type_name()
            ))),
        }
    }

    /// Python `item in self` for list, str and dict containers.
    pub fn py_contains(&self, item: &PyValue) -> Result<bool, ContractError> {
        match self {
            PyValue::List(l) => Ok(l.iter().any(|x| py_eq(x, item))),
            PyValue::Str(s) => match item {
                PyValue::Str(sub) => Ok(s.contains(sub.as_str())),
                other => Err(ContractError::Type(format!(
                    "'in <string>' requires string as left operand, not {}",
                    other.type_name()
                ))),
            },
            PyValue::Dict(d) => {
                if !item.hashable() {
                    return Err(unhashable(item));
                }
                Ok(match item {
                    PyValue::Str(k) => d.contains_key(k),
                    _ => false,
                })
            }
            other => Err(ContractError::Type(format!(
                "argument of type '{}' is not iterable",
                other.type_name()
            ))),
        }
    }
}

/// Python's TypeError for hashing a list or dict.
pub fn unhashable(item: &PyValue) -> ContractError {
    ContractError::Type(format!("unhashable type: '{}'", item.type_name()))
}

/// Python set membership `item in {..}` over a set given by its members.
pub fn set_contains(set: &[PyValue], item: &PyValue) -> Result<bool, ContractError> {
    if !item.hashable() {
        return Err(unhashable(item));
    }
    Ok(set.iter().any(|x| py_eq(x, item)))
}

fn as_number(v: &PyValue) -> Option<Num> {
    match v {
        PyValue::Bool(b) => Some(Num::I(*b as i128)),
        PyValue::Int(i) => Some(Num::I(*i)),
        PyValue::Float(f) => Some(Num::F(*f)),
        _ => None,
    }
}

enum Num {
    I(i128),
    F(f64),
}

fn int_eq_float(i: i128, f: f64) -> bool {
    if !f.is_finite() || f.fract() != 0.0 {
        return false;
    }
    // 2^127 bounds the i128 range; floats beyond cannot equal any i128.
    if f.abs() >= 1.7014118346046923e38 {
        return false;
    }
    (f as i128) == i
}

/// Python `a == b` over decoded documents.
pub fn py_eq(a: &PyValue, b: &PyValue) -> bool {
    if let (Some(x), Some(y)) = (as_number(a), as_number(b)) {
        return match (x, y) {
            (Num::I(i), Num::I(j)) => i == j,
            (Num::F(f), Num::F(g)) => f == g,
            (Num::I(i), Num::F(f)) | (Num::F(f), Num::I(i)) => int_eq_float(i, f),
        };
    }
    match (a, b) {
        (PyValue::None, PyValue::None) => true,
        (PyValue::Str(x), PyValue::Str(y)) => x == y,
        (PyValue::List(x), PyValue::List(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| py_eq(p, q))
        }
        (PyValue::Dict(x), PyValue::Dict(y)) => x == y,
        _ => false,
    }
}

/// Python `a is b` for decoded values: `None`, `True` and `False` are
/// singletons; other decoded objects are treated as distinct objects.
pub fn py_is(a: &PyValue, b: &PyValue) -> bool {
    match (a, b) {
        (PyValue::None, PyValue::None) => true,
        (PyValue::Bool(x), PyValue::Bool(y)) => x == y,
        _ => false,
    }
}

/// Python `str.isspace` for one character.
pub fn py_is_space(c: char) -> bool {
    matches!(
        c,
        '\t' | '\n' | '\x0b' | '\x0c' | '\r' | '\x1c' | '\x1d' | '\x1e' | '\x1f' | ' '
            | '\u{85}' | '\u{a0}' | '\u{1680}' | '\u{2000}'..='\u{200a}' | '\u{2028}'
            | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}'
    )
}

/// Python `s.strip()`.
pub fn py_strip(s: &str) -> &str {
    s.trim_matches(py_is_space)
}

/// Python `repr(float)`.
pub fn float_repr(f: f64) -> String {
    if f.is_nan() {
        return "nan".to_string();
    }
    if f.is_infinite() {
        return if f > 0.0 { "inf".into() } else { "-inf".into() };
    }
    if f == 0.0 {
        return if f.is_sign_negative() { "-0.0".into() } else { "0.0".into() };
    }
    let sci = format!("{:e}", f);
    let (mant, exp) = sci.split_once('e').unwrap_or((sci.as_str(), "0"));
    let exp: i32 = exp.parse().unwrap_or(0);
    let negative = mant.starts_with('-');
    let digits: String = mant.chars().filter(|c| c.is_ascii_digit()).collect();
    let sign = if negative { "-" } else { "" };
    if (-4..16).contains(&exp) {
        let n = digits.len() as i32;
        if exp >= 0 {
            let int_len = exp + 1;
            let (int_part, frac_part) = if n <= int_len {
                (format!("{}{}", digits, "0".repeat((int_len - n) as usize)), String::new())
            } else {
                (digits[..int_len as usize].to_string(), digits[int_len as usize..].to_string())
            };
            let frac = if frac_part.is_empty() { "0".to_string() } else { frac_part };
            format!("{sign}{int_part}.{frac}")
        } else {
            format!("{sign}0.{}{}", "0".repeat((-exp - 1) as usize), digits)
        }
    } else {
        let m = if digits.len() > 1 {
            format!("{}.{}", &digits[..1], &digits[1..])
        } else {
            digits.clone()
        };
        let esign = if exp < 0 { '-' } else { '+' };
        format!("{sign}{m}e{esign}{:02}", exp.abs())
    }
}

/// Python `str.isprintable` for one character, for the characters that
/// occur in practice: controls, separators other than the ASCII space, and
/// the common format characters are not printable. (Unassigned and
/// private-use code points, which Python also escapes, are kept as is.)
pub fn py_printable(c: char) -> bool {
    let n = c as u32;
    !(n < 0x20
        || (0x7f..0xa0).contains(&n)
        || n == 0xad
        || (c != ' ' && py_is_space(c))
        || (0x200b..=0x200f).contains(&n)
        || (0x202a..=0x202e).contains(&n)
        || (0x2060..=0x2064).contains(&n)
        || (0x2066..=0x206f).contains(&n)
        || n == 0xfeff
        || (0xfff9..=0xfffb).contains(&n)
        || n == 0x061c
        || n == 0x180e)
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
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c if !py_printable(c) => {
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

/// Python `repr(v)`.
pub fn py_repr(v: &PyValue) -> String {
    match v {
        PyValue::Str(s) => str_repr(s),
        other => py_str(other),
    }
}

/// Python `str(v)`.
pub fn py_str(v: &PyValue) -> String {
    match v {
        PyValue::None => "None".into(),
        PyValue::Bool(true) => "True".into(),
        PyValue::Bool(false) => "False".into(),
        PyValue::Int(i) => i.to_string(),
        PyValue::Float(f) => float_repr(*f),
        PyValue::Str(s) => s.clone(),
        PyValue::List(l) => {
            let items: Vec<String> = l.iter().map(py_repr).collect();
            format!("[{}]", items.join(", "))
        }
        PyValue::Dict(d) => {
            let items: Vec<String> = d
                .iter()
                .map(|(k, v)| format!("{}: {}", str_repr(k), py_repr(v)))
                .collect();
            format!("{{{}}}", items.join(", "))
        }
    }
}

impl fmt::Display for PyValue {
    /// Formats as Python `str(v)`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&py_str(self))
    }
}

struct PyValueVisitor;

impl<'de> Visitor<'de> for PyValueVisitor {
    type Value = PyValue;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("a JSON value")
    }
    fn visit_bool<E>(self, v: bool) -> Result<PyValue, E> {
        Ok(PyValue::Bool(v))
    }
    fn visit_i64<E>(self, v: i64) -> Result<PyValue, E> {
        Ok(PyValue::Int(v as i128))
    }
    fn visit_u64<E>(self, v: u64) -> Result<PyValue, E> {
        Ok(PyValue::Int(v as i128))
    }
    fn visit_f64<E>(self, v: f64) -> Result<PyValue, E> {
        Ok(PyValue::Float(v))
    }
    fn visit_str<E: de::Error>(self, v: &str) -> Result<PyValue, E> {
        Ok(PyValue::Str(v.to_string()))
    }
    fn visit_string<E>(self, v: String) -> Result<PyValue, E> {
        Ok(PyValue::Str(v))
    }
    fn visit_unit<E>(self) -> Result<PyValue, E> {
        Ok(PyValue::None)
    }
    fn visit_none<E>(self) -> Result<PyValue, E> {
        Ok(PyValue::None)
    }
    fn visit_some<D: Deserializer<'de>>(self, d: D) -> Result<PyValue, D::Error> {
        PyValue::deserialize(d)
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<PyValue, A::Error> {
        let mut out = Vec::new();
        while let Some(v) = seq.next_element::<PyValue>()? {
            out.push(v);
        }
        Ok(PyValue::List(out))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<PyValue, A::Error> {
        // A repeated key keeps its first position and takes the last value,
        // as a Python dict built from the pairs would.
        let mut out = PyDict::new();
        while let Some((k, v)) = map.next_entry::<String, PyValue>()? {
            out.insert(k, v);
        }
        Ok(PyValue::Dict(out))
    }
}

impl<'de> Deserialize<'de> for PyValue {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<PyValue, D::Error> {
        d.deserialize_any(PyValueVisitor)
    }
}

/// Python `set(v)`: the members of an iterable, failing on unhashable members.
pub fn py_set(v: &PyValue) -> Result<Vec<PyValue>, ContractError> {
    let items = v.py_iter()?;
    if let Some(bad) = items.iter().find(|i| !i.hashable()) {
        return Err(unhashable(bad));
    }
    Ok(items)
}
