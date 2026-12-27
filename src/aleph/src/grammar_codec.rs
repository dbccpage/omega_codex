//! MSS-N 22-start AST codec, `Gamma_38 <-> Gamma_100` retraction codec,
//! pre-genesis case validator, and EBNF subset recognizer
//! (`mssn_codec.py`, `mssn_extended_codec.py`, `check_grammars.py`,
//! `check_pre_genesis.py`, `check_mssn.py`).
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

// ============================================================================
// 1. EBNF Subset Recognizer (`check_grammars.py` port)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum EbnfNode {
    Lit(String),
    Ref(String),
    Seq(Vec<EbnfNode>),
    Alt(Vec<EbnfNode>),
    Opt(Box<EbnfNode>),
    Rep(Box<EbnfNode>),
}

#[derive(Debug, Clone)]
pub struct EbnfGrammar {
    rules: BTreeMap<String, EbnfNode>,
}

impl EbnfGrammar {
    pub fn rule_names(&self) -> Vec<&str> {
        self.rules.keys().map(String::as_str).collect()
    }
}

fn is_ident_start(c: char) -> bool {
    c.is_ascii_lowercase()
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'
}

fn tokenize_ebnf(source: &str) -> Result<Vec<String>, AlephError> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let rest = &source[pos..];
        let Some(first) = rest.chars().next() else {
            break;
        };
        if first.is_whitespace() {
            pos += first.len_utf8();
            continue;
        }
        if let Some(after_open) = rest.strip_prefix("(*") {
            if let Some(end_off) = after_open.find("*)") {
                pos += 2 + end_off + 2;
                continue;
            }
            return Err(AlephError::MalformedInput(
                "unclosed EBNF comment (* ... *)".to_string(),
            ));
        }
        if first == '"' {
            let mut cur = 1usize;
            let mut escaped = false;
            let mut closed = false;
            for (idx, ch) in rest[1..].char_indices() {
                if escaped {
                    escaped = false;
                    continue;
                }
                if ch == '\\' {
                    escaped = true;
                    continue;
                }
                if ch == '"' {
                    cur = 1 + idx + 1;
                    closed = true;
                    break;
                }
            }
            if !closed {
                return Err(AlephError::MalformedInput(
                    "unclosed EBNF string literal".to_string(),
                ));
            }
            tokens.push(rest[..cur].to_string());
            pos += cur;
            continue;
        }
        if matches!(
            first,
            '=' | ';' | ',' | '|' | '{' | '}' | '[' | ']' | '(' | ')'
        ) {
            tokens.push(first.to_string());
            pos += 1;
            continue;
        }
        if is_ident_start(first) {
            let mut len = 0usize;
            for ch in rest.chars() {
                if is_ident_char(ch) {
                    len += ch.len_utf8();
                } else {
                    break;
                }
            }
            tokens.push(rest[..len].to_string());
            pos += len;
            continue;
        }
        let preview: String = rest.chars().take(24).collect();
        return Err(AlephError::MalformedInput(format!(
            "unsupported EBNF syntax at offset {pos}: {preview:?}"
        )));
    }
    Ok(tokens)
}

fn collect_refs(node: &EbnfNode, out: &mut BTreeSet<String>) {
    match node {
        EbnfNode::Lit(_) => {}
        EbnfNode::Ref(r) => {
            out.insert(r.clone());
        }
        EbnfNode::Seq(items) | EbnfNode::Alt(items) => {
            for item in items {
                collect_refs(item, out);
            }
        }
        EbnfNode::Opt(inner) | EbnfNode::Rep(inner) => collect_refs(inner, out),
    }
}

struct EbnfParser {
    tokens: Vec<String>,
    pos: usize,
}

impl EbnfParser {
    fn peek(&self) -> Option<&str> {
        self.tokens.get(self.pos).map(String::as_str)
    }

    fn take(&mut self, expected: Option<&str>) -> Result<String, AlephError> {
        let tok = self
            .tokens
            .get(self.pos)
            .cloned()
            .ok_or_else(|| AlephError::MalformedInput("unexpected end of EBNF".to_string()))?;
        self.pos += 1;
        if let Some(exp) = expected {
            if tok != exp {
                return Err(AlephError::MalformedInput(format!(
                    "expected {exp:?}, got {tok:?}"
                )));
            }
        }
        Ok(tok)
    }

    fn parse_expression(&mut self) -> Result<EbnfNode, AlephError> {
        let mut alts = vec![self.parse_sequence()?];
        while self.peek() == Some("|") {
            self.take(Some("|"))?;
            alts.push(self.parse_sequence()?);
        }
        if alts.len() == 1 {
            Ok(alts.remove(0))
        } else {
            Ok(EbnfNode::Alt(alts))
        }
    }

    fn parse_sequence(&mut self) -> Result<EbnfNode, AlephError> {
        let mut items = vec![self.parse_factor()?];
        while self.peek() == Some(",") {
            self.take(Some(","))?;
            items.push(self.parse_factor()?);
        }
        if items.len() == 1 {
            Ok(items.remove(0))
        } else {
            Ok(EbnfNode::Seq(items))
        }
    }

    fn parse_factor(&mut self) -> Result<EbnfNode, AlephError> {
        let tok = self.take(None)?;
        if tok.starts_with('"') {
            let unescaped: String = serde_json::from_str(&tok)
                .map_err(|e| AlephError::MalformedInput(format!("bad literal {tok}: {e}")))?;
            return Ok(EbnfNode::Lit(unescaped));
        }
        if tok == "[" || tok == "{" || tok == "(" {
            let inner = self.parse_expression()?;
            let close = match tok.as_str() {
                "[" => "]",
                "{" => "}",
                _ => ")",
            };
            self.take(Some(close))?;
            return match tok.as_str() {
                "[" => Ok(EbnfNode::Opt(Box::new(inner))),
                "{" => Ok(EbnfNode::Rep(Box::new(inner))),
                _ => Ok(inner),
            };
        }
        if tok.chars().next().is_some_and(is_ident_start) && tok.chars().all(is_ident_char) {
            return Ok(EbnfNode::Ref(tok));
        }
        Err(AlephError::MalformedInput(format!(
            "unsupported EBNF factor: {tok:?}"
        )))
    }
}

impl EbnfGrammar {
    pub fn parse(source: &str) -> Result<Self, AlephError> {
        let tokens = tokenize_ebnf(source)?;
        let mut parser = EbnfParser { tokens, pos: 0 };
        let mut rules = BTreeMap::new();
        while parser.pos < parser.tokens.len() {
            let name = parser.take(None)?;
            if !name.chars().next().is_some_and(is_ident_start)
                || !name.chars().all(is_ident_char)
                || rules.contains_key(&name)
            {
                return Err(AlephError::MalformedInput(format!(
                    "invalid or duplicate EBNF rule: {name:?}"
                )));
            }
            parser.take(Some("="))?;
            let expr = parser.parse_expression()?;
            parser.take(Some(";"))?;
            rules.insert(name, expr);
        }

        let mut refs = BTreeSet::new();
        for node in rules.values() {
            collect_refs(node, &mut refs);
        }
        let missing: Vec<String> = refs
            .into_iter()
            .filter(|r| !rules.contains_key(r))
            .collect();
        if !missing.is_empty() {
            return Err(AlephError::MalformedInput(format!(
                "undefined EBNF rules: {missing:?}"
            )));
        }

        Ok(Self { rules })
    }

    fn eval_node(
        &self,
        node: &EbnfNode,
        text: &str,
        pos: usize,
        memo: &mut HashMap<(usize, usize), BTreeSet<usize>>,
        node_ptr: usize,
    ) -> Result<BTreeSet<usize>, AlephError> {
        match node {
            EbnfNode::Lit(lit) => {
                let mut out = BTreeSet::new();
                if text[pos..].starts_with(lit.as_str()) {
                    out.insert(pos + lit.len());
                }
                Ok(out)
            }
            EbnfNode::Ref(name) => {
                if let Some(cached) = memo.get(&(node_ptr, pos)) {
                    return Ok(cached.clone());
                }
                let target = self.rules.get(name).ok_or_else(|| {
                    AlephError::MalformedInput(format!("unknown EBNF start rule: {name}"))
                })?;
                let target_ptr = (target as *const EbnfNode) as usize;
                let res = self.eval_node(target, text, pos, memo, target_ptr)?;
                memo.insert((node_ptr, pos), res.clone());
                Ok(res)
            }
            EbnfNode::Alt(children) => {
                let mut out = BTreeSet::new();
                for child in children {
                    let cptr = (child as *const EbnfNode) as usize;
                    out.extend(self.eval_node(child, text, pos, memo, cptr)?);
                }
                Ok(out)
            }
            EbnfNode::Seq(children) => {
                let mut positions = BTreeSet::from([pos]);
                for child in children {
                    let cptr = (child as *const EbnfNode) as usize;
                    let mut next = BTreeSet::new();
                    for p in positions {
                        next.extend(self.eval_node(child, text, p, memo, cptr)?);
                    }
                    positions = next;
                }
                Ok(positions)
            }
            EbnfNode::Opt(inner) => {
                let iptr = (&**inner as *const EbnfNode) as usize;
                let mut out = self.eval_node(inner, text, pos, memo, iptr)?;
                out.insert(pos);
                Ok(out)
            }
            EbnfNode::Rep(inner) => {
                let iptr = (&**inner as *const EbnfNode) as usize;
                let mut seen = BTreeSet::from([pos]);
                let mut todo = vec![pos];
                while let Some(p) = todo.pop() {
                    let next_positions = self.eval_node(inner, text, p, memo, iptr)?;
                    if next_positions.contains(&p) {
                        return Err(AlephError::MalformedInput(
                            "nullable repetition is outside EBNF checker subset".to_string(),
                        ));
                    }
                    for end in next_positions {
                        if seen.insert(end) {
                            todo.push(end);
                        }
                    }
                }
                Ok(seen)
            }
        }
    }

    pub fn accepts(&self, start: &str, text: &str) -> Result<bool, AlephError> {
        let root = EbnfNode::Ref(start.to_string());
        let ptr = (&root as *const EbnfNode) as usize;
        let mut memo = HashMap::new();
        let ends = self.eval_node(&root, text, 0, &mut memo, ptr)?;
        Ok(ends.contains(&text.len()))
    }
}

// ============================================================================
// 2. MSS-N 22-Start AST Codec (`mssn_codec.py` port)
// ============================================================================

pub fn is_sigma36(c: char) -> bool {
    c.is_ascii_lowercase() || c.is_ascii_digit()
}

pub fn is_gamma38(c: char) -> bool {
    is_sigma36(c) || c == '<' || c == '>'
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MssnGlyph(pub char);

impl MssnGlyph {
    pub fn try_new(c: char) -> Result<Self, AlephError> {
        if is_sigma36(c) {
            Ok(Self(c))
        } else {
            Err(AlephError::MalformedInput(format!(
                "Glyph must be [a-z0-9], got {c:?}"
            )))
        }
    }

    pub fn to_wire(self) -> String {
        self.0.to_string()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MssnWord(pub Vec<MssnGlyph>);

impl MssnWord {
    pub fn try_new(chars: Vec<MssnGlyph>) -> Result<Self, AlephError> {
        if chars.is_empty() {
            return Err(AlephError::MalformedInput("Word cannot be empty".to_string()));
        }
        Ok(Self(chars))
    }

    pub fn parse(s: &str) -> Result<Self, AlephError> {
        let glyphs: Result<Vec<_>, _> = s.chars().map(MssnGlyph::try_new).collect();
        Self::try_new(glyphs?)
    }

    pub fn to_wire(&self) -> String {
        self.0.iter().map(|g| g.0).collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MssnScalar {
    pub sign: Option<char>,
    pub whole: String,
    pub frac_or_ratio: Option<(char, String)>,
}

impl MssnScalar {
    pub fn try_new(
        sign: Option<char>,
        whole: String,
        frac_or_ratio: Option<(char, String)>,
    ) -> Result<Self, AlephError> {
        if let Some(s) = sign {
            if s != '+' && s != '-' {
                return Err(AlephError::MalformedInput(format!(
                    "Scalar sign must be '+' or '-', got {s:?}"
                )));
            }
        }
        if whole.is_empty() || !whole.chars().all(|c| c.is_ascii_digit()) {
            return Err(AlephError::MalformedInput(format!(
                "Scalar whole must be ASCII digits, got {whole:?}"
            )));
        }
        if let Some((sep, ref d)) = frac_or_ratio {
            if sep != '.' && sep != '/' {
                return Err(AlephError::MalformedInput(format!(
                    "Scalar separator must be '.' or '/', got {sep:?}"
                )));
            }
            if d.is_empty() || !d.chars().all(|c| c.is_ascii_digit()) {
                return Err(AlephError::MalformedInput(format!(
                    "Scalar fractional part must be ASCII digits, got {d:?}"
                )));
            }
        }
        Ok(Self {
            sign,
            whole,
            frac_or_ratio,
        })
    }

    pub fn parse(text: &str) -> Result<Self, AlephError> {
        let mut rest = text;
        let sign = if let Some(after) = rest.strip_prefix('+') {
            rest = after;
            Some('+')
        } else if let Some(after) = rest.strip_prefix('-') {
            rest = after;
            Some('-')
        } else {
            None
        };
        if let Some(sep_idx) = rest.find(['.', '/']) {
            let sep = rest[sep_idx..].chars().next().unwrap_or('.');
            let whole = rest[..sep_idx].to_string();
            let frac = rest[sep_idx + 1..].to_string();
            Self::try_new(sign, whole, Some((sep, frac)))
        } else {
            Self::try_new(sign, rest.to_string(), None)
        }
    }

    pub fn to_wire(&self) -> String {
        let mut out = String::new();
        if let Some(s) = self.sign {
            out.push(s);
        }
        out.push_str(&self.whole);
        if let Some((sep, ref d)) = self.frac_or_ratio {
            out.push(sep);
            out.push_str(d);
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SuffixVertex {
    pub label: char,
    pub digits: String,
}

impl SuffixVertex {
    pub fn try_new(label: char, digits: String) -> Result<Self, AlephError> {
        if !label.is_ascii_lowercase() {
            return Err(AlephError::MalformedInput(format!(
                "SuffixVertex label must be lowercase ASCII, got {label:?}"
            )));
        }
        if digits.is_empty() || !digits.chars().all(|c| c.is_ascii_digit()) {
            return Err(AlephError::MalformedInput(format!(
                "SuffixVertex digits must be non-empty ASCII digits, got {digits:?}"
            )));
        }
        Ok(Self { label, digits })
    }

    pub fn parse(s: &str) -> Result<Self, AlephError> {
        let mut chars = s.chars();
        let label = chars
            .next()
            .ok_or_else(|| AlephError::MalformedInput("empty suffix vertex".to_string()))?;
        let digits: String = chars.collect();
        Self::try_new(label, digits)
    }

    pub fn to_wire(&self) -> String {
        format!("{}{}", self.label, self.digits)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarVertex {
    pub label: char,
    pub scalar: MssnScalar,
}

impl ScalarVertex {
    pub fn try_new(label: char, scalar: MssnScalar) -> Result<Self, AlephError> {
        if !label.is_ascii_lowercase() {
            return Err(AlephError::MalformedInput(format!(
                "ScalarVertex label must be lowercase ASCII, got {label:?}"
            )));
        }
        Ok(Self { label, scalar })
    }

    pub fn to_wire(&self) -> String {
        format!("{}:{}", self.label, self.scalar.to_wire())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VectorVertex {
    pub label: char,
    pub coords: Vec<MssnScalar>,
}

impl VectorVertex {
    pub fn try_new(label: char, coords: Vec<MssnScalar>) -> Result<Self, AlephError> {
        if !label.is_ascii_lowercase() {
            return Err(AlephError::MalformedInput(format!(
                "VectorVertex label must be lowercase ASCII, got {label:?}"
            )));
        }
        if coords.is_empty() {
            return Err(AlephError::MalformedInput(
                "VectorVertex coords cannot be empty".to_string(),
            ));
        }
        Ok(Self { label, coords })
    }

    pub fn to_wire(&self) -> String {
        let joined: Vec<String> = self.coords.iter().map(MssnScalar::to_wire).collect();
        format!("{}[{}]", self.label, joined.join(","))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum PrefixTree {
    Leaf(MssnGlyph),
    Branch {
        dir: char,
        left: Box<PrefixTree>,
        right: Box<PrefixTree>,
    },
}

impl PrefixTree {
    pub fn to_wire(&self) -> String {
        match self {
            Self::Leaf(g) => g.to_wire(),
            Self::Branch { dir, left, right } => {
                format!("{dir}{}{}", left.to_wire(), right.to_wire())
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PostfixTree {
    pub head: MssnGlyph,
    pub steps: Vec<(PostfixTree, char)>,
}

impl PostfixTree {
    pub fn to_wire(&self) -> String {
        let mut out = self.head.to_wire();
        for (child, dir) in &self.steps {
            out.push_str(&child.to_wire());
            out.push(*dir);
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum NestedTree {
    Leaf(MssnGlyph),
    Group(Vec<NestedTree>),
}

impl NestedTree {
    pub fn to_wire(&self) -> String {
        match self {
            Self::Leaf(g) => g.to_wire(),
            Self::Group(children) => {
                let parts: Vec<String> = children.iter().map(NestedTree::to_wire).collect();
                format!("({})", parts.join(","))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HeadTerm {
    Atom(MssnWord),
    App {
        word: MssnWord,
        args: Vec<HeadTerm>,
    },
}

impl HeadTerm {
    pub fn to_wire(&self) -> String {
        match self {
            Self::Atom(w) => w.to_wire(),
            Self::App { word, args } => {
                let parts: Vec<String> = args.iter().map(HeadTerm::to_wire).collect();
                format!("{}({})", word.to_wire(), parts.join(","))
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct IncidenceItem {
    pub src: Vec<MssnGlyph>,
    pub tgt: Vec<MssnGlyph>,
}

impl IncidenceItem {
    pub fn to_wire(&self) -> String {
        let s: Vec<String> = self.src.iter().map(|g| g.to_wire()).collect();
        let t: Vec<String> = self.tgt.iter().map(|g| g.to_wire()).collect();
        format!("[{}]>[{}]", s.join(","), t.join(","))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MssnNode {
    RawGlyphs(String),
    Word(MssnWord),
    GlyphPath {
        head: MssnGlyph,
        steps: Vec<(char, MssnGlyph)>,
    },
    LabelPath {
        head: MssnWord,
        steps: Vec<(char, MssnWord)>,
    },
    SuffixPath {
        head: SuffixVertex,
        steps: Vec<(char, SuffixVertex)>,
    },
    PathList(Vec<(MssnGlyph, Vec<(char, MssnGlyph)>)>),
    SuffixList(Vec<(SuffixVertex, Vec<(char, SuffixVertex)>)>),
    ScalarPath {
        head: ScalarVertex,
        steps: Vec<(char, ScalarVertex)>,
    },
    VectorPath {
        head: VectorVertex,
        steps: Vec<(char, VectorVertex)>,
    },
    EdgeWeightPath {
        head: char,
        steps: Vec<(char, MssnScalar, char)>,
    },
    LabelledPath {
        head: char,
        steps: Vec<(MssnWord, char)>,
    },
    PrefixTree(PrefixTree),
    PostfixTree(PostfixTree),
    Sequence(Vec<MssnGlyph>),
    NestedTree(NestedTree),
    HeadTerm(HeadTerm),
    Incidence(Vec<IncidenceItem>),
    UnicodePath {
        head: String,
        steps: Vec<(char, String)>,
    },
    ArrowPath {
        head: MssnGlyph,
        steps: Vec<(char, MssnGlyph)>,
    },
    Bitstream(String),
    Octets(String),
    RewriteRule {
        lhs: Vec<MssnGlyph>,
        rhs: Vec<MssnGlyph>,
    },
}

impl MssnNode {
    pub fn profile(&self) -> &'static str {
        match self {
            Self::RawGlyphs(_) => "raw_glyphs",
            Self::Word(_) => "word",
            Self::GlyphPath { .. } => "glyph_path",
            Self::LabelPath { .. } => "label_path",
            Self::SuffixPath { .. } => "suffix_path",
            Self::PathList(_) => "path_list",
            Self::SuffixList(_) => "suffix_list",
            Self::ScalarPath { .. } => "scalar_path",
            Self::VectorPath { .. } => "vector_path",
            Self::EdgeWeightPath { .. } => "edge_weight_path",
            Self::LabelledPath { .. } => "labelled_path",
            Self::PrefixTree(_) => "prefix_tree",
            Self::PostfixTree(_) => "postfix_tree",
            Self::Sequence(_) => "sequence",
            Self::NestedTree(_) => "nested_tree",
            Self::HeadTerm(_) => "head_term",
            Self::Incidence(_) => "incidence",
            Self::UnicodePath { .. } => "unicode_path",
            Self::ArrowPath { .. } => "arrow_path",
            Self::Bitstream(_) => "bitstream",
            Self::Octets(_) => "octets",
            Self::RewriteRule { .. } => "rewrite_rule",
        }
    }

    pub fn to_wire(&self) -> String {
        match self {
            Self::RawGlyphs(s) => s.clone(),
            Self::Word(w) => w.to_wire(),
            Self::GlyphPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, g) in steps {
                    out.push(*d);
                    out.push(g.0);
                }
                out
            }
            Self::LabelPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, w) in steps {
                    out.push(*d);
                    out.push_str(&w.to_wire());
                }
                out
            }
            Self::SuffixPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, v) in steps {
                    out.push(*d);
                    out.push_str(&v.to_wire());
                }
                out
            }
            Self::PathList(paths) => paths
                .iter()
                .map(|(h, st)| Self::GlyphPath {
                    head: *h,
                    steps: st.clone(),
                }.to_wire())
                .collect::<Vec<_>>()
                .join(";"),
            Self::SuffixList(paths) => paths
                .iter()
                .map(|(h, st)| Self::SuffixPath {
                    head: h.clone(),
                    steps: st.clone(),
                }.to_wire())
                .collect::<Vec<_>>()
                .join(";"),
            Self::ScalarPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, v) in steps {
                    out.push(*d);
                    out.push_str(&v.to_wire());
                }
                out
            }
            Self::VectorPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, v) in steps {
                    out.push(*d);
                    out.push_str(&v.to_wire());
                }
                out
            }
            Self::EdgeWeightPath { head, steps } => {
                let mut out = head.to_string();
                for (d, w, lat) in steps {
                    out.push(*d);
                    out.push_str(&w.to_wire());
                    out.push(*d);
                    out.push(*lat);
                }
                out
            }
            Self::LabelledPath { head, steps } => {
                let mut out = head.to_string();
                for (w, lat) in steps {
                    out.push('-');
                    out.push_str(&w.to_wire());
                    out.push('>');
                    out.push(*lat);
                }
                out
            }
            Self::PrefixTree(t) => t.to_wire(),
            Self::PostfixTree(t) => t.to_wire(),
            Self::Sequence(gs) => gs
                .iter()
                .map(|g| g.to_wire())
                .collect::<Vec<_>>()
                .join(","),
            Self::NestedTree(t) => t.to_wire(),
            Self::HeadTerm(t) => t.to_wire(),
            Self::Incidence(items) => items
                .iter()
                .map(IncidenceItem::to_wire)
                .collect::<Vec<_>>()
                .join(";"),
            Self::UnicodePath { head, steps } => {
                let mut out = head.clone();
                for (d, g) in steps {
                    out.push(*d);
                    out.push_str(g);
                }
                out
            }
            Self::ArrowPath { head, steps } => {
                let mut out = head.to_wire();
                for (d, g) in steps {
                    out.push(*d);
                    out.push(g.0);
                }
                out
            }
            Self::Bitstream(b) => b.clone(),
            Self::Octets(o) => o.clone(),
            Self::RewriteRule { lhs, rhs } => {
                let l: String = lhs.iter().map(|g| g.0).collect();
                let r: String = rhs.iter().map(|g| g.0).collect();
                format!("{l}=>{r}")
            }
        }
    }
}

fn split_delims(wire: &str, d1: char, d2: char) -> (String, Vec<(char, String)>) {
    let mut first = String::new();
    let mut steps = Vec::new();
    let mut cur_dir: Option<char> = None;
    let mut cur = String::new();
    for ch in wire.chars() {
        if ch == d1 || ch == d2 {
            if let Some(d) = cur_dir {
                steps.push((d, cur.clone()));
                cur.clear();
            } else {
                first = cur.clone();
                cur.clear();
            }
            cur_dir = Some(ch);
        } else {
            cur.push(ch);
        }
    }
    if let Some(d) = cur_dir {
        steps.push((d, cur));
    } else {
        first = cur;
    }
    (first, steps)
}

fn parse_prefix_tree(chars: &[char], pos: usize) -> Result<(PrefixTree, usize), AlephError> {
    if pos >= chars.len() {
        return Err(AlephError::MalformedInput(
            "unexpected end in prefix_tree".to_string(),
        ));
    }
    let ch = chars[pos];
    if ch == '>' || ch == '<' {
        let (left, p2) = parse_prefix_tree(chars, pos + 1)?;
        let (right, p3) = parse_prefix_tree(chars, p2)?;
        return Ok((
            PrefixTree::Branch {
                dir: ch,
                left: Box::new(left),
                right: Box::new(right),
            },
            p3,
        ));
    }
    Ok((PrefixTree::Leaf(MssnGlyph::try_new(ch)?), pos + 1))
}

fn parse_postfix_tree(chars: &[char], mut pos: usize) -> Result<(PostfixTree, usize), AlephError> {
    if pos >= chars.len() {
        return Err(AlephError::MalformedInput(
            "unexpected end in postfix_tree".to_string(),
        ));
    }
    let head = MssnGlyph::try_new(chars[pos])?;
    pos += 1;
    let mut steps = Vec::new();
    while pos < chars.len() && is_sigma36(chars[pos]) {
        let saved = pos;
        if let Ok((child, p2)) = parse_postfix_tree(chars, pos) {
            if p2 < chars.len() && (chars[p2] == '>' || chars[p2] == '<') {
                steps.push((child, chars[p2]));
                pos = p2 + 1;
                continue;
            }
        }
        pos = saved;
        break;
    }
    Ok((PostfixTree { head, steps }, pos))
}

fn parse_nested_tree(chars: &[char], mut pos: usize) -> Result<(NestedTree, usize), AlephError> {
    if pos >= chars.len() {
        return Err(AlephError::MalformedInput(
            "unexpected end in nested_tree".to_string(),
        ));
    }
    if chars[pos] == '(' {
        pos += 1;
        if pos < chars.len() && chars[pos] == ')' {
            return Ok((NestedTree::Group(Vec::new()), pos + 1));
        }
        let mut children = Vec::new();
        let (first, p1) = parse_nested_tree(chars, pos)?;
        children.push(first);
        pos = p1;
        while pos < chars.len() && chars[pos] == ',' {
            let (next, p2) = parse_nested_tree(chars, pos + 1)?;
            children.push(next);
            pos = p2;
        }
        if pos >= chars.len() || chars[pos] != ')' {
            return Err(AlephError::MalformedInput(format!(
                "expected ')' in nested_tree at {pos}"
            )));
        }
        return Ok((NestedTree::Group(children), pos + 1));
    }
    Ok((NestedTree::Leaf(MssnGlyph::try_new(chars[pos])?), pos + 1))
}

fn parse_head_term(chars: &[char], mut pos: usize) -> Result<(HeadTerm, usize), AlephError> {
    let start = pos;
    let mut glyphs = Vec::new();
    while pos < chars.len() && is_sigma36(chars[pos]) {
        glyphs.push(MssnGlyph::try_new(chars[pos])?);
        pos += 1;
    }
    if pos == start {
        return Err(AlephError::MalformedInput(format!(
            "expected word at {pos}"
        )));
    }
    let word = MssnWord::try_new(glyphs)?;
    if pos < chars.len() && chars[pos] == '(' {
        pos += 1;
        if pos < chars.len() && chars[pos] == ')' {
            return Ok((HeadTerm::App { word, args: Vec::new() }, pos + 1));
        }
        let mut args = Vec::new();
        let (first, p1) = parse_head_term(chars, pos)?;
        args.push(first);
        pos = p1;
        while pos < chars.len() && chars[pos] == ',' {
            let (next, p2) = parse_head_term(chars, pos + 1)?;
            args.push(next);
            pos = p2;
        }
        if pos >= chars.len() || chars[pos] != ')' {
            return Err(AlephError::MalformedInput(format!(
                "expected ')' in head_term at {pos}"
            )));
        }
        return Ok((HeadTerm::App { word, args }, pos + 1));
    }
    Ok((HeadTerm::Atom(word), pos))
}

const UNICODE_PATH_GLYPHS: [&str; 8] = ["α", "β", "γ", "□", "●", "𓀀", "𓂀", "👩‍💻"];

pub fn serialize_mssn(node: &MssnNode) -> Result<String, AlephError> {
    let wire = node.to_wire();
    let reconstructed = deserialize_mssn(node.profile(), &wire)?;
    if &reconstructed != node {
        return Err(AlephError::MalformedInput(format!(
            "AST is not a valid canonical {} construction",
            node.profile()
        )));
    }
    Ok(wire)
}

pub fn deserialize_mssn(start: &str, wire: &str) -> Result<MssnNode, AlephError> {
    match start {
        "raw_glyphs" => {
            if !wire.chars().all(is_gamma38) {
                return Err(AlephError::MalformedInput(
                    "Raw glyphs must belong to the declared 38-glyph alphabet".to_string(),
                ));
            }
            Ok(MssnNode::RawGlyphs(wire.to_string()))
        }
        "word" => Ok(MssnNode::Word(MssnWord::parse(wire)?)),
        "glyph_path" => {
            let (head_s, rest) = split_delims(wire, '>', '<');
            let mut hchars = head_s.chars();
            let hc = hchars
                .next()
                .filter(|_| hchars.next().is_none())
                .ok_or_else(|| AlephError::MalformedInput(format!("invalid glyph path: {wire:?}")))?;
            let head = MssnGlyph::try_new(hc)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                let mut sc = seg.chars();
                let gc = sc.next().filter(|_| sc.next().is_none()).ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid glyph path step: {seg:?}"))
                })?;
                steps.push((d, MssnGlyph::try_new(gc)?));
            }
            Ok(MssnNode::GlyphPath { head, steps })
        }
        "label_path" => {
            let (head_s, rest) = split_delims(wire, '>', '<');
            let head = MssnWord::parse(&head_s)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                steps.push((d, MssnWord::parse(&seg)?));
            }
            Ok(MssnNode::LabelPath { head, steps })
        }
        "suffix_path" => {
            let (head_s, rest) = split_delims(wire, '>', '<');
            let head = SuffixVertex::parse(&head_s)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                steps.push((d, SuffixVertex::parse(&seg)?));
            }
            Ok(MssnNode::SuffixPath { head, steps })
        }
        "path_list" => {
            let mut paths = Vec::new();
            for seg in wire.split(';') {
                match deserialize_mssn("glyph_path", seg)? {
                    MssnNode::GlyphPath { head, steps } => paths.push((head, steps)),
                    _ => {
                        return Err(AlephError::InternalInvariant(
                            "glyph_path deserialized unexpected node".to_string(),
                        ))
                    }
                }
            }
            Ok(MssnNode::PathList(paths))
        }
        "suffix_list" => {
            let mut paths = Vec::new();
            for seg in wire.split(';') {
                match deserialize_mssn("suffix_path", seg)? {
                    MssnNode::SuffixPath { head, steps } => paths.push((head, steps)),
                    _ => {
                        return Err(AlephError::InternalInvariant(
                            "suffix_path deserialized unexpected node".to_string(),
                        ))
                    }
                }
            }
            Ok(MssnNode::SuffixList(paths))
        }
        "scalar_path" => {
            let parse_scv = |s: &str| -> Result<ScalarVertex, AlephError> {
                let (lhs, rhs) = s.split_once(':').ok_or_else(|| {
                    AlephError::MalformedInput(format!("expected ':' in scalar vertex: {s:?}"))
                })?;
                let mut lc = lhs.chars();
                let label = lc.next().filter(|_| lc.next().is_none()).ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid scalar vertex label: {lhs:?}"))
                })?;
                ScalarVertex::try_new(label, MssnScalar::parse(rhs)?)
            };
            let (head_s, rest) = split_delims(wire, '>', '<');
            let head = parse_scv(&head_s)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                steps.push((d, parse_scv(&seg)?));
            }
            Ok(MssnNode::ScalarPath { head, steps })
        }
        "vector_path" => {
            let parse_vv = |s: &str| -> Result<VectorVertex, AlephError> {
                let mut chars = s.chars();
                let label = chars.next().ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid vector vertex: {s:?}"))
                })?;
                let rest: String = chars.collect();
                let inner = rest
                    .strip_prefix('[')
                    .and_then(|x| x.strip_suffix(']'))
                    .ok_or_else(|| {
                        AlephError::MalformedInput(format!("invalid vector vertex brackets: {s:?}"))
                    })?;
                let coords: Result<Vec<_>, _> = inner.split(',').map(MssnScalar::parse).collect();
                VectorVertex::try_new(label, coords?)
            };
            let (head_s, rest) = split_delims(wire, '>', '<');
            let head = parse_vv(&head_s)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                steps.push((d, parse_vv(&seg)?));
            }
            Ok(MssnNode::VectorPath { head, steps })
        }
        "edge_weight_path" => {
            let chars: Vec<char> = wire.chars().collect();
            let head = *chars
                .first()
                .filter(|c| c.is_ascii_lowercase())
                .ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid edge weight path: {wire:?}"))
                })?;
            let mut pos = 1usize;
            let mut steps = Vec::new();
            while pos < chars.len() {
                let d1 = chars[pos];
                if d1 != '>' && d1 != '<' {
                    return Err(AlephError::MalformedInput(format!(
                        "invalid edge weight path direction at {pos}: {wire:?}"
                    )));
                }
                pos += 1;
                let sc_start = pos;
                while pos < chars.len() && chars[pos] != '>' && chars[pos] != '<' {
                    pos += 1;
                }
                if pos >= chars.len() || pos == sc_start {
                    return Err(AlephError::MalformedInput(format!(
                        "missing closing direction in edge weight path: {wire:?}"
                    )));
                }
                let d2 = chars[pos];
                if d1 != d2 {
                    return Err(AlephError::MalformedInput(format!(
                        "mismatched link directions: {d1} != {d2}"
                    )));
                }
                let sc_str: String = chars[sc_start..pos].iter().collect();
                let scalar = MssnScalar::parse(&sc_str)?;
                pos += 1;
                let lat = *chars.get(pos).filter(|c| c.is_ascii_lowercase()).ok_or_else(|| {
                    AlephError::MalformedInput(format!(
                        "expected target latin letter in edge weight path: {wire:?}"
                    ))
                })?;
                pos += 1;
                steps.push((d1, scalar, lat));
            }
            Ok(MssnNode::EdgeWeightPath { head, steps })
        }
        "labelled_path" => {
            let mut chars = wire.chars();
            let head = chars.next().filter(|c| c.is_ascii_lowercase()).ok_or_else(|| {
                AlephError::MalformedInput(format!("invalid labelled path: {wire:?}"))
            })?;
            let mut rest: &str = chars.as_str();
            let mut steps = Vec::new();
            while !rest.is_empty() {
                let after_dash = rest.strip_prefix('-').ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid labelled path: {wire:?}"))
                })?;
                let (word_s, after_gt) = after_dash.split_once('>').ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid labelled path: {wire:?}"))
                })?;
                let w = MssnWord::parse(word_s)?;
                let mut ac = after_gt.chars();
                let lat = ac.next().filter(|c| c.is_ascii_lowercase()).ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid labelled path: {wire:?}"))
                })?;
                steps.push((w, lat));
                rest = ac.as_str();
            }
            Ok(MssnNode::LabelledPath { head, steps })
        }
        "prefix_tree" => {
            let chars: Vec<char> = wire.chars().collect();
            let (tree, consumed) = parse_prefix_tree(&chars, 0)?;
            if consumed != chars.len() {
                return Err(AlephError::MalformedInput(
                    "unconsumed tokens in prefix_tree".to_string(),
                ));
            }
            Ok(MssnNode::PrefixTree(tree))
        }
        "postfix_tree" => {
            let chars: Vec<char> = wire.chars().collect();
            let (tree, consumed) = parse_postfix_tree(&chars, 0)?;
            if consumed != chars.len() {
                return Err(AlephError::MalformedInput(
                    "unconsumed tokens in postfix_tree".to_string(),
                ));
            }
            Ok(MssnNode::PostfixTree(tree))
        }
        "sequence" => {
            let mut glyphs = Vec::new();
            for seg in wire.split(',') {
                let mut sc = seg.chars();
                let gc = sc.next().filter(|_| sc.next().is_none()).ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid sequence element: {seg:?}"))
                })?;
                glyphs.push(MssnGlyph::try_new(gc)?);
            }
            if glyphs.is_empty() {
                return Err(AlephError::MalformedInput(
                    "Sequence cannot be empty".to_string(),
                ));
            }
            Ok(MssnNode::Sequence(glyphs))
        }
        "nested_tree" => {
            let chars: Vec<char> = wire.chars().collect();
            let (tree, consumed) = parse_nested_tree(&chars, 0)?;
            if consumed != chars.len() {
                return Err(AlephError::MalformedInput(
                    "unconsumed tokens in nested_tree".to_string(),
                ));
            }
            Ok(MssnNode::NestedTree(tree))
        }
        "head_term" => {
            let chars: Vec<char> = wire.chars().collect();
            let (term, consumed) = parse_head_term(&chars, 0)?;
            if consumed != chars.len() {
                return Err(AlephError::MalformedInput(
                    "unconsumed tokens in head_term".to_string(),
                ));
            }
            Ok(MssnNode::HeadTerm(term))
        }
        "incidence" => {
            let mut items = Vec::new();
            for seg in wire.split(';') {
                let (lhs, rhs) = seg.split_once('>').ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid incidence item: {seg:?}"))
                })?;
                let parse_grp = |gstr: &str| -> Result<Vec<MssnGlyph>, AlephError> {
                    let inner = gstr
                        .strip_prefix('[')
                        .and_then(|x| x.strip_suffix(']'))
                        .ok_or_else(|| {
                            AlephError::MalformedInput(format!("invalid incidence group: {gstr:?}"))
                        })?;
                    let mut out = Vec::new();
                    for tok in inner.split(',') {
                        let mut tc = tok.chars();
                        let ch = tc.next().filter(|_| tc.next().is_none()).ok_or_else(|| {
                            AlephError::MalformedInput(format!("invalid incidence glyph: {tok:?}"))
                        })?;
                        out.push(MssnGlyph::try_new(ch)?);
                    }
                    Ok(out)
                };
                items.push(IncidenceItem {
                    src: parse_grp(lhs)?,
                    tgt: parse_grp(rhs)?,
                });
            }
            Ok(MssnNode::Incidence(items))
        }
        "unicode_path" => {
            let (head, rest) = split_delims(wire, '→', '←');
            if !UNICODE_PATH_GLYPHS.contains(&head.as_str()) {
                return Err(AlephError::MalformedInput(
                    "Unicode path head uses an undeclared glyph".to_string(),
                ));
            }
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                if !UNICODE_PATH_GLYPHS.contains(&seg.as_str()) {
                    return Err(AlephError::MalformedInput(
                        "Unicode path step uses an undeclared glyph".to_string(),
                    ));
                }
                steps.push((d, seg));
            }
            Ok(MssnNode::UnicodePath { head, steps })
        }
        "arrow_path" => {
            let (head_s, rest) = split_delims(wire, '→', '←');
            let mut hchars = head_s.chars();
            let hc = hchars.next().filter(|_| hchars.next().is_none()).ok_or_else(|| {
                AlephError::MalformedInput(format!("invalid arrow path: {wire:?}"))
            })?;
            let head = MssnGlyph::try_new(hc)?;
            let mut steps = Vec::with_capacity(rest.len());
            for (d, seg) in rest {
                let mut sc = seg.chars();
                let gc = sc.next().filter(|_| sc.next().is_none()).ok_or_else(|| {
                    AlephError::MalformedInput(format!("invalid arrow path step: {seg:?}"))
                })?;
                steps.push((d, MssnGlyph::try_new(gc)?));
            }
            Ok(MssnNode::ArrowPath { head, steps })
        }
        "bitstream" => {
            if wire.is_empty() || !wire.chars().all(|c| c == '0' || c == '1') {
                return Err(AlephError::MalformedInput(format!(
                    "Bitstream must be non-empty '0' and '1', got {wire:?}"
                )));
            }
            Ok(MssnNode::Bitstream(wire.to_string()))
        }
        "octets" => {
            if wire.len() < 2
                || !wire.len().is_multiple_of(2)
                || !wire
                    .chars()
                    .all(|c| c.is_ascii_digit() || ('a'..='f').contains(&c))
            {
                return Err(AlephError::MalformedInput(format!(
                    "Octets must be even-length lowercase hex >= 2, got {wire:?}"
                )));
            }
            Ok(MssnNode::Octets(wire.to_string()))
        }
        "rewrite_rule" => {
            let (lhs_s, rhs_s) = wire.split_once("=>").ok_or_else(|| {
                AlephError::MalformedInput(format!("expected '=>' in rewrite rule: {wire:?}"))
            })?;
            let lhs: Result<Vec<_>, _> = lhs_s.chars().map(MssnGlyph::try_new).collect();
            let rhs: Result<Vec<_>, _> = rhs_s.chars().map(MssnGlyph::try_new).collect();
            Ok(MssnNode::RewriteRule {
                lhs: lhs?,
                rhs: rhs?,
            })
        }
        other => Err(AlephError::MalformedInput(format!(
            "unsupported MSS-N start profile: {other:?}"
        ))),
    }
}

// ============================================================================
// 3. Gamma_38 <-> Gamma_100 Retraction Codec (`mssn_extended_codec.py` port)
// ============================================================================

pub const GAMMA_38: [&str; 38] = [
    "a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s",
    "t", "u", "v", "w", "x", "y", "z", "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "<", ">",
];

pub const SIGMA_PUNCT: [&str; 12] = ["!", "=", "+", "-", "*", "/", "[", "]", "(", ")", ":", ";"];

pub const SIGMA_GREEK: [&str; 24] = [
    "α", "β", "γ", "δ", "ε", "ζ", "η", "θ", "λ", "μ", "ν", "ξ", "π", "ρ", "σ", "τ", "φ", "χ", "ψ",
    "ω", "Ω", "Δ", "∇", "∂",
];

pub const SIGMA_EMOJI: [&str; 26] = [
    "🎯", "🔒", "📦", "⚖️", "🧭", "🧩", "⚡", "🛡️", "🔍", "📜", "🛑", "🚪", "🔑", "🔗", "🏷️", "📐", "🔬", "🧪",
    "🔮", "💡", "💎", "⏳", "🏁", "🚀", "🌟", "⚙️",
];

pub const RETRACTION_TABLE: [(&str, &str); 62] = [
    ("!", "bang"),
    ("=", "eq"),
    ("+", "add"),
    ("-", "sub"),
    ("*", "mul"),
    ("/", "div"),
    ("[", "<lbrak>"),
    ("]", "<rbrak>"),
    ("(", "<lparen>"),
    (")", "<rparen>"),
    (":", "<colon>"),
    (";", "<semi>"),
    ("α", "alpha"),
    ("β", "beta"),
    ("γ", "gamma"),
    ("δ", "delta"),
    ("ε", "eps"),
    ("ζ", "zeta"),
    ("η", "eta"),
    ("θ", "theta"),
    ("λ", "lambda"),
    ("μ", "mu"),
    ("ν", "nu"),
    ("ξ", "xi"),
    ("π", "pi"),
    ("ρ", "rho"),
    ("σ", "sigma"),
    ("τ", "tau"),
    ("φ", "phi"),
    ("χ", "chi"),
    ("ψ", "psi"),
    ("ω", "omega"),
    ("Ω", "<omega>"),
    ("Δ", "<delta>"),
    ("∇", "<nabla>"),
    ("∂", "<del>"),
    ("🎯", "<goal>"),
    ("🔒", "<lock>"),
    ("📦", "<pack>"),
    ("⚖️", "<eqv>"),
    ("🧭", "<dir>"),
    ("🧩", "<comp>"),
    ("⚡", "<step>"),
    ("🛡️", "<guard>"),
    ("🔍", "<wit>"),
    ("📜", "<trace>"),
    ("🛑", "<halt>"),
    ("🚪", "<gate>"),
    ("🔑", "<key>"),
    ("🔗", "<link>"),
    ("🏷️", "<tag>"),
    ("📐", "<geom>"),
    ("🔬", "<obs>"),
    ("🧪", "<trial>"),
    ("🔮", "<pred>"),
    ("💡", "<idea>"),
    ("💎", "<pure>"),
    ("⏳", "<wait>"),
    ("🏁", "<term>"),
    ("🚀", "<lift>"),
    ("🌟", "<lead>"),
    ("⚙️", "<engine>"),
];

pub fn is_in_gamma38_str(text: &str) -> bool {
    text.chars().all(is_gamma38)
}

pub fn tokenize_gamma100(text: &str) -> Vec<String> {
    let mut multi: Vec<&str> = SIGMA_EMOJI
        .iter()
        .chain(SIGMA_GREEK.iter())
        .chain(SIGMA_PUNCT.iter())
        .copied()
        .collect();
    multi.sort_by_key(|a| std::cmp::Reverse(a.len()));

    let mut tokens = Vec::new();
    let mut pos = 0usize;
    while pos < text.len() {
        let rest = &text[pos..];
        if let Some(&sym) = multi.iter().find(|&&m| rest.starts_with(m)) {
            tokens.push(sym.to_string());
            pos += sym.len();
        } else if let Some(ch) = rest.chars().next() {
            tokens.push(ch.to_string());
            pos += ch.len_utf8();
        } else {
            break;
        }
    }
    tokens
}

pub fn is_in_gamma100(text: &str) -> bool {
    let tokens = tokenize_gamma100(text);
    tokens.iter().all(|t| {
        GAMMA_38.contains(&t.as_str()) || RETRACTION_TABLE.iter().any(|&(k, _)| k == t.as_str())
    })
}

pub fn inclusion_38_to_100(wire38: &str) -> Result<String, AlephError> {
    if !is_in_gamma38_str(wire38) {
        return Err(AlephError::MalformedInput(
            "input contains characters outside Gamma_38".to_string(),
        ));
    }
    Ok(wire38.to_string())
}

pub fn retraction_100_to_38(wire100: &str) -> Result<String, AlephError> {
    let tokens = tokenize_gamma100(wire100);
    let mut out = String::new();
    for tok in tokens {
        if GAMMA_38.contains(&tok.as_str()) {
            out.push_str(&tok);
        } else if let Some(&(_, rep)) = RETRACTION_TABLE.iter().find(|&&(k, _)| k == tok.as_str())
        {
            out.push_str(rep);
        } else {
            return Err(AlephError::MalformedInput(format!(
                "character {tok:?} is not in Gamma_100"
            )));
        }
    }
    Ok(out)
}

pub fn entropy_gamma38() -> f64 {
    38.0_f64.log2()
}

pub fn entropy_gamma100() -> f64 {
    100.0_f64.log2()
}

pub fn theoretical_compression_ratio_100_over_38() -> f64 {
    entropy_gamma100() / entropy_gamma38()
}

// ============================================================================
// 4. Pre-Genesis Conformance Validator (`check_pre_genesis.py` port)
// ============================================================================

pub const PRE_GENESIS_PUBLIC_STARTS: [&str; 3] =
    ["ground_token", "inscription", "pre_genesis_regime"];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreGenesisCase {
    pub id: String,
    pub start: String,
    pub text: String,
    pub accept: bool,
}

pub fn validate_pre_genesis_cases(payload: &Value) -> Result<Vec<PreGenesisCase>, AlephError> {
    let arr = payload.as_array().ok_or_else(|| {
        AlephError::MalformedInput("conformance cases must be a nonempty list".to_string())
    })?;
    if arr.is_empty() {
        return Err(AlephError::MalformedInput(
            "conformance cases must be a nonempty list".to_string(),
        ));
    }

    let mut out = Vec::with_capacity(arr.len());
    let mut seen_ids = HashSet::new();
    let mut coverage: HashSet<(&str, bool)> = HashSet::new();

    for (index, item) in arr.iter().enumerate() {
        let obj = item.as_object().ok_or_else(|| {
            AlephError::MalformedInput(format!(
                "case {index}: expected id, start, text and accept fields"
            ))
        })?;
        if obj.len() != 4
            || !obj.contains_key("id")
            || !obj.contains_key("start")
            || !obj.contains_key("text")
            || !obj.contains_key("accept")
        {
            return Err(AlephError::MalformedInput(format!(
                "case {index}: expected id, start, text and accept fields"
            )));
        }
        let id = obj["id"].as_str().filter(|s| !s.is_empty()).ok_or_else(|| {
            AlephError::MalformedInput(format!("case {index}: id must be a unique nonempty string"))
        })?;
        if !seen_ids.insert(id.to_string()) {
            return Err(AlephError::MalformedInput(format!(
                "case {index}: id must be a unique nonempty string"
            )));
        }
        let start = obj["start"].as_str().ok_or_else(|| {
            AlephError::MalformedInput(format!("case {id}: unknown public start"))
        })?;
        let Some(&canon_start) = PRE_GENESIS_PUBLIC_STARTS.iter().find(|&&s| s == start) else {
            return Err(AlephError::MalformedInput(format!(
                "case {id}: unknown public start"
            )));
        };
        let text = obj["text"].as_str().ok_or_else(|| {
            AlephError::MalformedInput(format!(
                "case {id}: text must be a string and accept a Boolean"
            ))
        })?;
        let accept = obj["accept"].as_bool().ok_or_else(|| {
            AlephError::MalformedInput(format!(
                "case {id}: text must be a string and accept a Boolean"
            ))
        })?;
        coverage.insert((canon_start, accept));
        out.push(PreGenesisCase {
            id: id.to_string(),
            start: start.to_string(),
            text: text.to_string(),
            accept,
        });
    }

    for &start in &PRE_GENESIS_PUBLIC_STARTS {
        for accept in [false, true] {
            if !coverage.contains(&(start, accept)) {
                return Err(AlephError::MalformedInput(format!(
                    "missing positive/negative public-start controls for ({start}, {accept})"
                )));
            }
        }
    }

    Ok(out)
}
