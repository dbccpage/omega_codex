//! A recursive-descent parser for Grammar-000.
//!
//! Ports `normal_forms/tower/grammar.py`. The grammar (doc section 2):
//!
//! ```text
//! packet  ::= diff | atom | app
//! diff    ::= <>
//! atom    ::= <word>
//! app     ::= op<packet*>
//! word    ::= alnum+
//! alnum   ::= 0|1|...|9|a|b|...|z
//! ```
//!
//! One character of lookahead decides every choice point: a packet position
//! begins either with `op<` (an application) or with `<` (a diff or an atom).
//! Positions count Unicode scalar values, as Python string indices do.

use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigUint;

use super::golden_corpus::in_sigma_36;
use super::support::{self, DomainError, DomainResult};

/// The deepest nesting of applications that the parsers accept.
///
/// Python stops near its recursion limit with a `RecursionError`. A Rust stack
/// overflow aborts the process, so both parsers refuse earlier with an error.
pub const MAX_NESTING: usize = 512;

/// A named atom `<word>`; `word` is a nonempty string over Sigma36.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Atom {
    word: String,
}

impl Atom {
    /// Build an atom, refusing an empty word or glyphs outside Sigma36.
    pub fn new(word: impl Into<String>) -> DomainResult<Self> {
        let word = word.into();
        if word.is_empty() {
            return Err(DomainError::value(
                "Atom.word must be nonempty (use Diff() for <>)",
            ));
        }
        let bad: BTreeSet<String> = word
            .chars()
            .filter(|c| !in_sigma_36(*c))
            .map(|c| c.to_string())
            .collect();
        if !bad.is_empty() {
            let bad: Vec<String> = bad.into_iter().collect();
            return Err(DomainError::value(format!(
                "Atom.word contains glyphs outside Sigma36: {}",
                support::list_repr_str(&bad)
            )));
        }
        Ok(Self { word })
    }

    /// The atom's word.
    pub fn word(&self) -> &str {
        &self.word
    }

    /// The atom payload as used by typed packet contracts.
    pub fn value(&self) -> &str {
        &self.word
    }

    /// Canonical wire text `<word>`.
    pub fn serialize(&self) -> String {
        format!("<{}>", self.word)
    }

    /// True when the word uses only `0` and `1`.
    pub fn is_binary(&self) -> bool {
        self.word.chars().all(|c| c == '0' || c == '1')
    }

    /// The word read as a binary integer.
    pub fn as_binary_int(&self) -> DomainResult<BigUint> {
        if !self.is_binary() {
            return Err(DomainError::value("atom is not binary"));
        }
        BigUint::parse_bytes(self.word.as_bytes(), 2)
            .ok_or_else(|| DomainError::value("atom is not binary"))
    }
}

/// An application `op<child1 child2 ...>` with zero or more children.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct App {
    /// The children, in wire order. The first child, when an atom, is the opcode.
    pub children: Vec<Packet>,
}

impl App {
    /// Build an application from its children.
    pub fn new(children: Vec<Packet>) -> Self {
        Self { children }
    }

    /// The opcode word, when the first child is an atom.
    pub fn opcode(&self) -> Option<&str> {
        match self.children.first() {
            Some(Packet::Atom(a)) => Some(a.word()),
            _ => None,
        }
    }

    /// The first child; an untyped (childless) application has none.
    pub fn opcode_node(&self) -> DomainResult<&Packet> {
        self.children
            .first()
            .ok_or_else(|| DomainError::value("untyped application has no opcode"))
    }

    /// Every child after the opcode.
    pub fn arguments(&self) -> &[Packet] {
        if self.children.is_empty() {
            &[]
        } else {
            &self.children[1..]
        }
    }

    /// The number of arguments.
    pub fn arity(&self) -> usize {
        self.arguments().len()
    }

    /// Canonical wire text.
    pub fn serialize(&self) -> String {
        let mut out = String::from("op<");
        for c in &self.children {
            out.push_str(&c.serialize());
        }
        out.push('>');
        out
    }
}

/// A Grammar-000 packet.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Packet {
    /// The unique empty atom `<>`, the genesis distinction (doc section 3.1).
    Diff,
    /// A named atom.
    Atom(Atom),
    /// An application.
    App(App),
}

impl Packet {
    /// Canonical wire text.
    pub fn serialize(&self) -> String {
        serialize(self)
    }

    /// The Python class name of the node (`Diff`, `Atom` or `App`).
    pub fn type_name(&self) -> &'static str {
        match self {
            Packet::Diff => "Diff",
            Packet::Atom(_) => "Atom",
            Packet::App(_) => "App",
        }
    }
}

impl fmt::Display for Packet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.serialize())
    }
}

/// A Grammar-000 syntax error: this parser's own first point of failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarError {
    /// The human message.
    pub message: String,
    /// The mechanical diagnosis.
    pub reason: String,
    /// Character position of the failure.
    pub position: usize,
}

impl fmt::Display for GrammarError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} (at position {}): {}",
            self.message, self.position, self.reason
        )
    }
}

impl std::error::Error for GrammarError {}

pub(crate) struct Cursor {
    pub(crate) text: Vec<char>,
    pub(crate) pos: usize,
}

impl Cursor {
    pub(crate) fn new(text: &str) -> Self {
        Self {
            text: text.chars().collect(),
            pos: 0,
        }
    }

    pub(crate) fn eof(&self) -> bool {
        self.pos >= self.text.len()
    }

    pub(crate) fn peek_is(&self, s: &str) -> bool {
        let want: Vec<char> = s.chars().collect();
        self.text.len() >= self.pos + want.len()
            && self.text[self.pos..self.pos + want.len()] == want[..]
    }

    pub(crate) fn peek_char(&self) -> Option<char> {
        self.text.get(self.pos).copied()
    }

    pub(crate) fn rest(&self) -> String {
        self.text[self.pos.min(self.text.len())..].iter().collect()
    }

    pub(crate) fn alnum_run(&mut self) -> String {
        let start = self.pos;
        while let Some(c) = self.peek_char() {
            if !in_sigma_36(c) {
                break;
            }
            self.pos += 1;
        }
        self.text[start..self.pos].iter().collect()
    }
}

fn fail(cur: &Cursor, message: String, reason: String) -> GrammarError {
    GrammarError {
        message,
        reason,
        position: cur.pos,
    }
}

fn bad_char_repr(cur: &Cursor) -> String {
    match cur.peek_char() {
        Some(c) => support::repr_str(&c.to_string()),
        None => support::repr_str("<end of input>"),
    }
}

fn parse_one(cur: &mut Cursor, depth: usize) -> Result<Packet, GrammarError> {
    if cur.peek_is("op<") {
        if depth == MAX_NESTING {
            return Err(fail(
                cur,
                format!("applications nested deeper than {MAX_NESTING}"),
                "nesting limit exceeded".to_string(),
            ));
        }
        cur.pos += 3;
        let mut children = Vec::new();
        loop {
            if cur.eof() {
                return Err(fail(
                    cur,
                    "reached end of input while inside an application".to_string(),
                    "unclosed application".to_string(),
                ));
            }
            if cur.peek_char() == Some('>') {
                cur.pos += 1;
                return Ok(Packet::App(App::new(children)));
            }
            children.push(parse_one(cur, depth + 1)?);
        }
    }
    if cur.peek_char() == Some('<') {
        cur.pos += 1;
        let word = cur.alnum_run();
        if cur.peek_char() != Some('>') {
            let bad = bad_char_repr(cur);
            return Err(fail(
                cur,
                format!("expected '>' to close an atom/diff, found {bad}"),
                format!("unterminated atom/diff before {bad}"),
            ));
        }
        cur.pos += 1;
        return Ok(if word.is_empty() {
            Packet::Diff
        } else {
            Packet::Atom(Atom { word })
        });
    }
    let bad = bad_char_repr(cur);
    Err(fail(
        cur,
        format!(
            "expected a packet ('<...' or 'op<...') but found bare content starting with {bad}"
        ),
        format!("unwrapped/bare content starting with {bad}"),
    ))
}

/// Parse a complete input as exactly one outer packet (parsing law 1).
pub fn parse(text: &str) -> Result<Packet, GrammarError> {
    let mut cur = Cursor::new(text);
    let packet = parse_one(&mut cur, 0)?;
    if !cur.eof() {
        return Err(fail(
            &cur,
            format!(
                "trailing content after the outer packet: {}",
                support::repr_str(&cur.rest())
            ),
            "more than one outer packet (parsing law 1 violation)".to_string(),
        ));
    }
    Ok(packet)
}

/// The inverse of [`parse`].
pub fn serialize(packet: &Packet) -> String {
    match packet {
        Packet::Diff => "<>".to_string(),
        Packet::Atom(a) => a.serialize(),
        Packet::App(app) => app.serialize(),
    }
}

/// The active data alphabet declared at each MSS level; only level 1 is declared.
pub fn active_alphabet_by_level(level: i64) -> Option<&'static str> {
    match level {
        1 => Some("01"),
        _ => None,
    }
}

/// Is `packet` semantically legal at MSS level `level`?
///
/// Level 0 admits only the bare genesis distinction `<>`. Level n >= 1
/// requires every atom anywhere in the packet to use only that level's
/// declared alphabet; any other level has no declared alphabet and is an error.
pub fn is_active_at_level(packet: &Packet, level: i64) -> DomainResult<bool> {
    if level == 0 {
        return Ok(matches!(packet, Packet::Diff));
    }
    let active = active_alphabet_by_level(level).ok_or_else(|| {
        DomainError::value(format!(
            "no declared active alphabet for level {level} (only level 0 and level 1 are modeled by this module -- see ACTIVE_ALPHABET_BY_LEVEL's docstring)"
        ))
    })?;
    fn walk(p: &Packet, active: &str) -> bool {
        match p {
            Packet::Diff => true,
            Packet::Atom(a) => a.word().chars().all(|c| active.contains(c)),
            Packet::App(app) => app.children.iter().all(|c| walk(c, active)),
        }
    }
    Ok(walk(packet, active))
}
