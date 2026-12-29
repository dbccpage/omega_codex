//! Reading side of `jsonw::J`: an order-keeping JSON parser, accessors that follow
//! Python's `dict.get` habits, and Python `repr`/`str` of loaded values (the ported
//! scripts print lists and values with Python formatting).

use crate::jsonw::J;
use num_bigint::BigInt;

pub static NULL: J = J::Null;

impl J {
    /// Object member, or `None` when absent or when `self` is not an object.
    pub fn get(&self, key: &str) -> Option<&J> {
        match self {
            J::Obj(m) => m.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Object member, or JSON null when absent (Python `d.get(key)`).
    pub fn g(&self, key: &str) -> &J {
        self.get(key).unwrap_or(&NULL)
    }
    pub fn get_mut(&mut self, key: &str) -> Option<&mut J> {
        match self {
            J::Obj(m) => m.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    /// Python `d[key] = value`: replaces in place or appends. No effect on a non-object.
    pub fn set(&mut self, key: &str, value: J) {
        if let J::Obj(m) = self {
            if let Some(slot) = m.iter_mut().find(|(k, _)| k == key) {
                slot.1 = value;
            } else {
                m.push((key.to_string(), value));
            }
        }
    }
    pub fn remove(&mut self, key: &str) -> Option<J> {
        if let J::Obj(m) = self {
            if let Some(pos) = m.iter().position(|(k, _)| k == key) {
                return Some(m.remove(pos).1);
            }
        }
        None
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            J::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn as_int(&self) -> Option<&BigInt> {
        match self {
            J::Int(i) => Some(i),
            _ => None,
        }
    }
    pub fn as_arr(&self) -> Option<&Vec<J>> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_arr_mut(&mut self) -> Option<&mut Vec<J>> {
        match self {
            J::Arr(a) => Some(a),
            _ => None,
        }
    }
    pub fn as_obj(&self) -> Option<&Vec<(String, J)>> {
        match self {
            J::Obj(m) => Some(m),
            _ => None,
        }
    }
    /// The items of an array; empty for anything else.
    pub fn items(&self) -> &[J] {
        match self {
            J::Arr(a) => a,
            _ => &[],
        }
    }
    /// The strings of an array (non-strings skipped); empty for anything else.
    pub fn str_items(&self) -> Vec<&str> {
        self.items().iter().filter_map(|x| x.as_str()).collect()
    }
    /// The text of a string; "" for anything else.
    pub fn text(&self) -> &str {
        self.as_str().unwrap_or("")
    }
    /// Python truthiness of the value.
    pub fn truthy(&self) -> bool {
        match self {
            J::Null => false,
            J::Bool(b) => *b,
            J::Int(i) => *i != BigInt::from(0),
            J::Num(t) => t.chars().take_while(|c| *c != 'e' && *c != 'E').any(|c| c.is_ascii_digit() && c != '0'),
            J::Str(s) => !s.is_empty(),
            J::Arr(a) => !a.is_empty(),
            J::Obj(m) => !m.is_empty(),
        }
    }
}

/// Parse JSON text, keeping object key order. A repeated key keeps its first position
/// and its last value, as a Python dict does.
pub fn parse(text: &str) -> Result<J, String> {
    let chars: Vec<char> = text.chars().collect();
    let mut p = Parser { c: &chars, i: 0 };
    p.ws();
    let v = p.value()?;
    p.ws();
    if p.i != chars.len() {
        return Err(format!("extra data at character {}", p.i));
    }
    Ok(v)
}

/// Read and parse a JSON file.
pub fn parse_file(path: &std::path::Path) -> Result<J, String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    parse(&text).map_err(|e| format!("{}: {e}", path.display()))
}

struct Parser<'a> {
    c: &'a [char],
    i: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.i < self.c.len() && matches!(self.c[self.i], ' ' | '\t' | '\n' | '\r') {
            self.i += 1;
        }
    }
    fn lit(&mut self, word: &str, v: J) -> Result<J, String> {
        let w: Vec<char> = word.chars().collect();
        if self.c[self.i..].starts_with(&w) {
            self.i += w.len();
            Ok(v)
        } else {
            Err(format!("unexpected text at character {}", self.i))
        }
    }
    fn value(&mut self) -> Result<J, String> {
        match self.c.get(self.i) {
            None => Err("unexpected end of JSON text".into()),
            Some('{') => {
                self.i += 1;
                let mut m: Vec<(String, J)> = Vec::new();
                // Key lookup for the repeated-key rule; large objects (the catalog's node map)
                // would make a linear scan quadratic.
                let mut seen: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
                self.ws();
                if self.c.get(self.i) == Some(&'}') {
                    self.i += 1;
                    return Ok(J::Obj(m));
                }
                loop {
                    self.ws();
                    if self.c.get(self.i) != Some(&'"') {
                        return Err(format!("expected an object key at character {}", self.i));
                    }
                    let k = self.string()?;
                    self.ws();
                    if self.c.get(self.i) != Some(&':') {
                        return Err(format!("expected ':' at character {}", self.i));
                    }
                    self.i += 1;
                    self.ws();
                    let v = self.value()?;
                    match seen.get(&k) {
                        Some(&pos) => m[pos].1 = v,
                        None => {
                            seen.insert(k.clone(), m.len());
                            m.push((k, v));
                        }
                    }
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some('}') => {
                            self.i += 1;
                            return Ok(J::Obj(m));
                        }
                        _ => return Err(format!("expected ',' or '}}' at character {}", self.i)),
                    }
                }
            }
            Some('[') => {
                self.i += 1;
                let mut a = Vec::new();
                self.ws();
                if self.c.get(self.i) == Some(&']') {
                    self.i += 1;
                    return Ok(J::Arr(a));
                }
                loop {
                    self.ws();
                    a.push(self.value()?);
                    self.ws();
                    match self.c.get(self.i) {
                        Some(',') => self.i += 1,
                        Some(']') => {
                            self.i += 1;
                            return Ok(J::Arr(a));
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
                let digits = t.strip_prefix('-').unwrap_or(&t);
                if !digits.starts_with(|c: char| c.is_ascii_digit()) {
                    return Err(format!("unexpected text at character {start}"));
                }
                if digits.chars().all(|c| c.is_ascii_digit()) {
                    Ok(J::Int(t.parse::<BigInt>().map_err(|_| format!("bad number at character {start}"))?))
                } else {
                    Ok(J::Num(t))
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
        u32::from_str_radix(&t, 16).map_err(|_| format!("bad \\u escape {t}"))
    }
    fn string(&mut self) -> Result<String, String> {
        self.i += 1; // opening quote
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
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{08}'),
                        'f' => out.push('\u{0c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xd800..0xdc00).contains(&hi)
                                && self.c.get(self.i) == Some(&'\\')
                                && self.c.get(self.i + 1) == Some(&'u')
                            {
                                self.i += 2;
                                let lo = self.hex4()?;
                                0x10000 + ((hi - 0xd800) << 10) + (lo.wrapping_sub(0xdc00) & 0x3ff)
                            } else {
                                hi
                            };
                            out.push(char::from_u32(cp).unwrap_or('\u{fffd}'));
                        }
                        other => return Err(format!("bad escape \\{other}")),
                    }
                }
                c => out.push(c),
            }
        }
    }
}

/// Python `repr` of a str: single quotes unless the text holds a `'` and no `"`.
/// Control characters are written as `\xNN`; other characters are kept.
pub fn py_repr_str(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::new();
    out.push(q);
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c if (c as u32) < 0x20 || c as u32 == 0x7f => out.push_str(&format!("\\x{:02x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push(q);
    out
}

/// Python `repr` of a value loaded by `json.loads` (None, True, 'text', [..], {..}).
pub fn py_repr(v: &J) -> String {
    match v {
        J::Null => "None".into(),
        J::Bool(true) => "True".into(),
        J::Bool(false) => "False".into(),
        J::Int(i) => i.to_string(),
        J::Num(t) => t.clone(),
        J::Str(s) => py_repr_str(s),
        J::Arr(a) => format!("[{}]", a.iter().map(py_repr).collect::<Vec<_>>().join(", ")),
        J::Obj(m) => format!(
            "{{{}}}",
            m.iter().map(|(k, x)| format!("{}: {}", py_repr_str(k), py_repr(x))).collect::<Vec<_>>().join(", ")
        ),
    }
}

/// Python `str` of a loaded value: the text itself for a str, else its `repr`.
pub fn py_str(v: &J) -> String {
    match v {
        J::Str(s) => s.clone(),
        other => py_repr(other),
    }
}

// ---------------------------------------------------------------- text scanning
/// A word character in the sense of Python's `\w` on str: alphanumeric or underscore.
pub fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Python's `\b` at index `i` of `t`.
pub fn boundary(t: &[char], i: usize) -> bool {
    let before = i > 0 && is_word(t[i - 1]);
    let after = i < t.len() && is_word(t[i]);
    before != after
}

/// Does `lit` occur at index `i` of `t` (optionally ignoring ASCII case)? Returns the end index.
pub fn lit_at(t: &[char], i: usize, lit: &str, ignore_case: bool) -> Option<usize> {
    let mut j = i;
    for want in lit.chars() {
        let have = *t.get(j)?;
        let same = if ignore_case { have.eq_ignore_ascii_case(&want) } else { have == want };
        if !same {
            return None;
        }
        j += 1;
    }
    Some(j)
}

/// `\b<lit>\b` at index `i`: the end index when the literal sits there between word boundaries.
pub fn word_at(t: &[char], i: usize, lit: &str, ignore_case: bool) -> Option<usize> {
    if !boundary(t, i) {
        return None;
    }
    let end = lit_at(t, i, lit, ignore_case)?;
    boundary(t, end).then_some(end)
}

/// End of a run of ASCII digits starting at `i` (`None` when there is no digit).
pub fn digits_at(t: &[char], i: usize) -> Option<usize> {
    let mut j = i;
    while j < t.len() && t[j].is_ascii_digit() {
        j += 1;
    }
    (j > i).then_some(j)
}

/// Index after any whitespace starting at `i`.
pub fn skip_ws(t: &[char], mut i: usize) -> usize {
    while i < t.len() && t[i].is_whitespace() {
        i += 1;
    }
    i
}

/// All non-overlapping matches, scanning left to right, of a matcher that returns the end
/// index of a match starting at `i` (as `re.finditer`; an empty match advances by one).
pub fn find_all(t: &[char], at: impl Fn(&[char], usize) -> Option<usize>) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i <= t.len() {
        match at(t, i) {
            Some(end) => {
                out.push((i, end));
                i = if end > i { end } else { i + 1 };
            }
            None => i += 1,
        }
    }
    out
}

/// The first match of `at` in `t` (as `re.search`).
pub fn find_first(t: &[char], at: impl Fn(&[char], usize) -> Option<usize>) -> Option<(usize, usize)> {
    (0..=t.len()).find_map(|i| at(t, i).map(|end| (i, end)))
}

pub fn chars(s: &str) -> Vec<char> {
    s.chars().collect()
}

pub fn text_of(t: &[char]) -> String {
    t.iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jsonw::{dumps, Opts};

    #[test]
    fn parse_keeps_order_and_round_trips() {
        let text = "{\"b\": [1, -2, 1.5, \"\\u00e9\\ud83d\\ude00\"], \"a\": {\"x\": null}, \"b2\": true}";
        let v = parse(text).unwrap();
        assert_eq!(v.as_obj().unwrap().iter().map(|(k, _)| k.as_str()).collect::<Vec<_>>(), ["b", "a", "b2"]);
        assert_eq!(dumps(&v, Opts::default()), text);
        assert!(parse("{\"a\": 1,}").is_err());
        assert!(parse("[1] x").is_err());
        assert_eq!(parse("{\"a\": 1, \"b\": 2, \"a\": 3}").unwrap(), parse("{\"a\": 3, \"b\": 2}").unwrap());
        assert_eq!(py_repr(v.g("a")), "{'x': None}");
        assert_eq!(py_repr_str("it's"), "\"it's\"");
        assert!(!v.g("missing").truthy() && v.g("b").truthy());
    }

    #[test]
    fn word_scanning() {
        let t = chars("zero sorry, Zero Sorry; nozero sorry");
        assert_eq!(find_all(&t, |t, i| word_at(t, i, "zero sorry", false)), vec![(0, 10)]);
        assert_eq!(find_all(&t, |t, i| word_at(t, i, "zero sorry", true)).len(), 2);
        assert_eq!(digits_at(&chars("12a"), 0), Some(2));
    }
}
