//! A small JSON value that keeps object key order, with a parser and a serializer that
//! reproduce the text Python's `json.dumps` writes (separators, `ensure_ascii`, `indent`,
//! `sort_keys`), and a Python `repr` for the case details the text reports print.

use std::fmt::Write as _;

#[derive(Clone, Debug)]
pub enum J {
    Null,
    Bool(bool),
    Int(i64),
    /// A number kept as its source text (anything that is not a plain i64).
    Num(String),
    Str(String),
    Arr(Vec<J>),
    /// Serialized as an array; printed as a tuple by `py_repr`.
    Tuple(Vec<J>),
    Obj(Vec<(String, J)>),
}

impl PartialEq for J {
    fn eq(&self, o: &J) -> bool {
        match (self, o) {
            (J::Null, J::Null) => true,
            (J::Bool(a), J::Bool(b)) => a == b,
            (J::Int(a), J::Int(b)) => a == b,
            (J::Num(a), J::Num(b)) => a == b,
            (J::Str(a), J::Str(b)) => a == b,
            (J::Arr(a) | J::Tuple(a), J::Arr(b) | J::Tuple(b)) => a == b,
            (J::Obj(a), J::Obj(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| o.get(k).map_or(false, |w| v == w))
            }
            _ => false,
        }
    }
}

pub fn s(x: impl Into<String>) -> J {
    J::Str(x.into())
}

pub fn obj<K: Into<String>>(items: Vec<(K, J)>) -> J {
    J::Obj(items.into_iter().map(|(k, v)| (k.into(), v)).collect())
}

impl From<bool> for J {
    fn from(b: bool) -> J {
        J::Bool(b)
    }
}
impl From<i64> for J {
    fn from(b: i64) -> J {
        J::Int(b)
    }
}
impl From<usize> for J {
    fn from(b: usize) -> J {
        J::Int(b as i64)
    }
}
impl From<&str> for J {
    fn from(b: &str) -> J {
        J::Str(b.to_string())
    }
}
impl From<String> for J {
    fn from(b: String) -> J {
        J::Str(b)
    }
}

static NULL: J = J::Null;

impl J {
    pub fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(items) => items.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Indexing that yields `Null` for a missing key or a non-object.
    pub fn at(&self, key: &str) -> &J {
        self.get(key).unwrap_or(&NULL)
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut J> {
        match self {
            J::Obj(items) => items.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn set(&mut self, key: &str, value: J) {
        if let J::Obj(items) = self {
            if let Some(slot) = items.iter_mut().find(|(k, _)| k == key) {
                slot.1 = value;
            } else {
                items.push((key.to_string(), value));
            }
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(x) => Some(x),
            _ => None,
        }
    }
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            J::Int(x) => Some(*x),
            _ => None,
        }
    }
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            J::Bool(x) => Some(*x),
            _ => None,
        }
    }
    pub fn arr(&self) -> &[J] {
        match self {
            J::Arr(x) | J::Tuple(x) => x,
            _ => &[],
        }
    }
    pub fn items(&self) -> &[(String, J)] {
        match self {
            J::Obj(x) => x,
            _ => &[],
        }
    }
    pub fn is_null(&self) -> bool {
        matches!(self, J::Null)
    }
    /// Python truthiness of the decoded value.
    pub fn truthy(&self) -> bool {
        match self {
            J::Null => false,
            J::Bool(b) => *b,
            J::Int(i) => *i != 0,
            J::Num(t) => t.parse::<f64>().map_or(true, |f| f != 0.0),
            J::Str(x) => !x.is_empty(),
            J::Arr(x) | J::Tuple(x) => !x.is_empty(),
            J::Obj(x) => !x.is_empty(),
        }
    }
    pub fn str_list(&self) -> Vec<String> {
        self.arr().iter().filter_map(|x| x.as_str().map(str::to_string)).collect()
    }
}

// ------------------------------------------------------------------ parsing

pub fn parse(text: &str) -> Result<J, String> {
    let chars: Vec<char> = text.chars().collect();
    let mut p = Parser { c: &chars, i: 0 };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != chars.len() {
        return Err(format!("trailing data at character {}", p.i));
    }
    Ok(v)
}

struct Parser<'a> {
    c: &'a [char],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.c.len() && matches!(self.c[self.i], ' ' | '\n' | '\r' | '\t' | '\u{feff}') {
            self.i += 1;
        }
    }
    fn lit(&mut self, word: &str, v: J) -> Result<J, String> {
        let w: Vec<char> = word.chars().collect();
        if self.c[self.i..].starts_with(&w) {
            self.i += w.len();
            Ok(v)
        } else {
            Err(format!("bad literal at character {}", self.i))
        }
    }
    fn value(&mut self) -> Result<J, String> {
        match self.c.get(self.i) {
            None => Err("unexpected end of JSON".into()),
            Some('{') => {
                self.i += 1;
                let mut items: Vec<(String, J)> = Vec::new();
                self.ws();
                if self.c.get(self.i) == Some(&'}') {
                    self.i += 1;
                    return Ok(J::Obj(items));
                }
                loop {
                    self.ws();
                    let k = self.string()?;
                    self.ws();
                    if self.c.get(self.i) != Some(&':') {
                        return Err(format!("expected ':' at character {}", self.i));
                    }
                    self.i += 1;
                    self.ws();
                    let v = self.value()?;
                    // json.loads keeps the last value of a repeated key, at the first position
                    if let Some(slot) = items.iter_mut().find(|slot| slot.0 == k) {
                        slot.1 = v;
                    } else {
                        items.push((k, v));
                    }
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some('}') => {
                            self.i += 1;
                            return Ok(J::Obj(items));
                        }
                        _ => return Err(format!("expected ',' or '}}' at character {}", self.i)),
                    }
                }
            }
            Some('[') => {
                self.i += 1;
                let mut items = Vec::new();
                self.ws();
                if self.c.get(self.i) == Some(&']') {
                    self.i += 1;
                    return Ok(J::Arr(items));
                }
                loop {
                    self.ws();
                    items.push(self.value()?);
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some(']') => {
                            self.i += 1;
                            return Ok(J::Arr(items));
                        }
                        _ => return Err(format!("expected ',' or ']' at character {}", self.i)),
                    }
                }
            }
            Some('"') => Ok(J::Str(self.string()?)),
            Some('t') => self.lit("true", J::Bool(true)),
            Some('f') => self.lit("false", J::Bool(false)),
            Some('n') => self.lit("null", J::Null),
            Some(_) => {
                let start = self.i;
                while self.i < self.c.len() && matches!(self.c[self.i], '0'..='9' | '-' | '+' | '.' | 'e' | 'E') {
                    self.i += 1;
                }
                let t: String = self.c[start..self.i].iter().collect();
                if t.is_empty() {
                    return Err(format!("unexpected character at {}", start));
                }
                match t.parse::<i64>() {
                    Ok(n) => Ok(J::Int(n)),
                    Err(_) => {
                        if t.parse::<f64>().is_err() {
                            return Err(format!("bad number {t:?}"));
                        }
                        Ok(J::Num(t))
                    }
                }
            }
        }
    }
    fn hex4(&mut self) -> Result<u32, String> {
        if self.i + 4 > self.c.len() {
            return Err("truncated \\u escape".into());
        }
        let t: String = self.c[self.i..self.i + 4].iter().collect();
        self.i += 4;
        u32::from_str_radix(&t, 16).map_err(|_| format!("bad \\u escape {t:?}"))
    }
    fn string(&mut self) -> Result<String, String> {
        if self.c.get(self.i) != Some(&'"') {
            return Err(format!("expected string at character {}", self.i));
        }
        self.i += 1;
        let mut out = String::new();
        loop {
            let ch = *self.c.get(self.i).ok_or("unterminated string")?;
            self.i += 1;
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let e = *self.c.get(self.i).ok_or("unterminated escape")?;
                    self.i += 1;
                    match e {
                        'n' => out.push('\n'),
                        't' => out.push('\t'),
                        'r' => out.push('\r'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'u' => {
                            let mut cp = self.hex4()?;
                            if (0xD800..0xDC00).contains(&cp)
                                && self.c.get(self.i) == Some(&'\\')
                                && self.c.get(self.i + 1) == Some(&'u')
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                cp = 0x10000 + ((cp - 0xD800) << 10) + (lo.wrapping_sub(0xDC00) & 0x3FF);
                            }
                            out.push(char::from_u32(cp).unwrap_or('\u{fffd}'));
                        }
                        other => out.push(other),
                    }
                }
                other => out.push(other),
            }
        }
    }
}

// ------------------------------------------------------------------ serializing

#[derive(Clone, Copy)]
pub struct Dump {
    pub indent: Option<usize>,
    pub sort_keys: bool,
    pub ensure_ascii: bool,
}

/// `json.dumps(x)`.
pub const COMPACT: Dump = Dump { indent: None, sort_keys: false, ensure_ascii: true };
/// `json.dumps(x, sort_keys=True)`.
pub const SORTED: Dump = Dump { indent: None, sort_keys: true, ensure_ascii: true };

pub fn indent(n: usize) -> Dump {
    Dump { indent: Some(n), sort_keys: false, ensure_ascii: true }
}

pub fn quote(text: &str, ensure_ascii: bool) -> String {
    let mut out = String::with_capacity(text.len() + 2);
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
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c if ensure_ascii && (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    let _ = write!(out, "\\u{:04x}", u);
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn dumps(v: &J, d: Dump) -> String {
    let mut out = String::new();
    write_value(v, d, 0, &mut out);
    out
}

fn newline(d: Dump, level: usize, out: &mut String) {
    if let Some(n) = d.indent {
        out.push('\n');
        for _ in 0..n * level {
            out.push(' ');
        }
    }
}

fn write_value(v: &J, d: Dump, level: usize, out: &mut String) {
    let item_sep = if d.indent.is_some() { "," } else { ", " };
    match v {
        J::Null => out.push_str("null"),
        J::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        J::Int(i) => {
            let _ = write!(out, "{i}");
        }
        J::Num(t) => out.push_str(t),
        J::Str(x) => out.push_str(&quote(x, d.ensure_ascii)),
        J::Arr(items) | J::Tuple(items) => {
            if items.is_empty() {
                out.push_str("[]");
                return;
            }
            out.push('[');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push_str(item_sep);
                }
                newline(d, level + 1, out);
                write_value(item, d, level + 1, out);
            }
            newline(d, level, out);
            out.push(']');
        }
        J::Obj(items) => {
            if items.is_empty() {
                out.push_str("{}");
                return;
            }
            let mut order: Vec<&(String, J)> = items.iter().collect();
            if d.sort_keys {
                order.sort_by(|a, b| a.0.chars().cmp(b.0.chars()));
            }
            out.push('{');
            for (k, (key, item)) in order.into_iter().enumerate() {
                if k > 0 {
                    out.push_str(item_sep);
                }
                newline(d, level + 1, out);
                out.push_str(&quote(key, d.ensure_ascii));
                out.push_str(": ");
                write_value(item, d, level + 1, out);
            }
            newline(d, level, out);
            out.push('}');
        }
    }
}

/// Python `repr` of a string (the quote choice and the escapes of `str.__repr__` for the
/// characters these reports contain; other characters are written as they are).
pub fn repr_str(text: &str) -> String {
    let q = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let mut out = String::new();
    out.push(q);
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c => out.push(c),
        }
    }
    out.push(q);
    out
}

/// Python `str()` of the decoded value: strings bare at top level, `repr` inside containers.
pub fn py_str(v: &J) -> String {
    match v {
        J::Str(x) => x.clone(),
        other => py_repr(other),
    }
}

pub fn py_repr(v: &J) -> String {
    match v {
        J::Null => "None".into(),
        J::Bool(b) => if *b { "True" } else { "False" }.into(),
        J::Int(i) => i.to_string(),
        J::Num(t) => t.clone(),
        J::Str(x) => repr_str(x),
        J::Arr(items) => format!("[{}]", items.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        J::Tuple(items) => {
            if items.len() == 1 {
                format!("({},)", py_repr(&items[0]))
            } else {
                format!("({})", items.iter().map(py_repr).collect::<Vec<_>>().join(", "))
            }
        }
        J::Obj(items) => format!(
            "{{{}}}",
            items.iter().map(|(k, v)| format!("{}: {}", repr_str(k), py_repr(v))).collect::<Vec<_>>().join(", ")
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trip_keeps_order_and_python_spacing() {
        let v = parse(r#"{"b": [1, 2.5, "x\u00e9"], "a": {"k": null, "t": true}}"#).unwrap();
        assert_eq!(dumps(&v, COMPACT), r#"{"b": [1, 2.5, "x\u00e9"], "a": {"k": null, "t": true}}"#);
        assert_eq!(dumps(&v, SORTED), r#"{"a": {"k": null, "t": true}, "b": [1, 2.5, "x\u00e9"]}"#);
        assert_eq!(dumps(&parse("{\"a\": [], \"b\": [1]}").unwrap(), indent(1)), "{\n \"a\": [],\n \"b\": [\n  1\n ]\n}");
    }

    #[test]
    fn repr_matches_python_for_the_shapes_used() {
        let v = obj(vec![("a", J::Tuple(vec![J::Int(1), J::Int(2)])), ("b", s("it's")), ("c", J::Arr(vec![J::Bool(true)]))]);
        assert_eq!(py_repr(&v), "{'a': (1, 2), 'b': \"it's\", 'c': [True]}");
    }
}
