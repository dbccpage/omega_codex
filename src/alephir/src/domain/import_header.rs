//! Lean 4.35 import-header grammar: port of `parse_import_facts` and its
//! tokenizer `_HeaderTokens` in
//! `omega_engine/alephir/aleph_ir/domain/module_identity.py`.
//!
//! AuthorityEffect: None. Syntactic extraction only: a target means the
//! header grammar names that module, not that Lean accepts the file.
//! Pure domain module: no I/O.
//!
//! Exactness: the parser walks the text by byte offset. Every delimiter
//! the Python reference compares is ASCII except `«`, `»` and the BOM,
//! which are matched as whole UTF-8 sequences, so byte offsets and the
//! Python code-point offsets select the same tokens. Character classes:
//! Python `\w` is `str.isalnum() or "_"` and `\d` is Unicode `Nd`. Rust
//! has no `Nd` predicate, so `\d` is approximated by `char::is_numeric`
//! (Nd, Nl, No) and `\w` by `char::is_alphanumeric` (Alphabetic or
//! Numeric). The two can differ only on non-ASCII letter-numbers (Nl/No
//! used as the first character of an identifier) and on combining marks
//! carrying `Other_Alphabetic`. This is a named divergence; the shared
//! cases file and the corpus parity run check that it does not arise.

use std::collections::{BTreeMap, BTreeSet};

/// Mirrors `IMPORT_PARSER_VERSION`. Bump on any grammar change.
pub const IMPORT_PARSER_VERSION: &str = "import-parser/v3";

const BODY_COMMANDS: &[&str] = &[
    "abbrev",
    "add_decl_doc",
    "alias",
    "axiom",
    "binder_predicate",
    "builtin_cbv_simproc",
    "builtin_dsimproc",
    "builtin_initialize",
    "builtin_simproc",
    "cbv_simproc",
    "class",
    "coinductive",
    "def",
    "declare_config_elab",
    "dsimproc",
    "elab",
    "elab_rules",
    "end",
    "example",
    "export",
    "grind_pattern",
    "inductive",
    "initialize",
    "instance",
    "irreducible_def",
    "lemma",
    "local",
    "macro",
    "macro_rules",
    "mutual",
    "namespace",
    "noncomputable",
    "notation",
    "opaque",
    "open",
    "partial",
    "protected",
    "scoped",
    "section",
    "set_option",
    "simproc",
    "structure",
    "syntax",
    "theorem",
    "unif_hint",
    "universe",
    "unsafe",
    "variable",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "attribute",
    "where",
    "deriving",
];
const MODIFIERS: &[&str] = &["public", "private", "meta"];

fn is_body_command(word: &str) -> bool {
    BODY_COMMANDS.contains(&word)
}

fn is_modifier(word: &str) -> bool {
    MODIFIERS.contains(&word)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Name,
    Doc,
    Comment,
    Str,
    Punct,
}

#[derive(Clone, Debug)]
struct Tok<'a> {
    kind: Kind,
    text: &'a str,
}

impl Tok<'_> {
    fn is_name(&self, word: &str) -> bool {
        self.kind == Kind::Name && self.text == word
    }
}

/// Python `\w` (approximation, see module docs).
fn is_word(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_'
}

/// Python `[^\W\d]` (approximation, see module docs).
fn is_ident_start(ch: char) -> bool {
    is_word(ch) && !ch.is_numeric()
}

fn char_at(text: &str, i: usize) -> Option<char> {
    text.get(i..).and_then(|s| s.chars().next())
}

/// `_COMPONENT = «[^»\n]+» | [^\W\d][\w']*[?!]*`; returns the end offset.
fn match_component(text: &str, i: usize) -> Option<usize> {
    let ch = char_at(text, i)?;
    if ch == '«' {
        let mut j = i + ch.len_utf8();
        let start = j;
        while let Some(c) = char_at(text, j) {
            if c == '»' {
                if j > start {
                    return Some(j + c.len_utf8());
                }
                break;
            }
            if c == '\n' {
                break;
            }
            j += c.len_utf8();
        }
        // The quoted alternative failed; the plain one cannot start
        // with `«` either.
        return None;
    }
    if !is_ident_start(ch) {
        return None;
    }
    let mut j = i + ch.len_utf8();
    while let Some(c) = char_at(text, j) {
        if is_word(c) || c == '\'' {
            j += c.len_utf8();
        } else {
            break;
        }
    }
    while let Some(c) = char_at(text, j) {
        if c == '?' || c == '!' {
            j += 1;
        } else {
            break;
        }
    }
    Some(j)
}

/// `_MODULE_NAME = COMPONENT ( "." COMPONENT )*` (greedy, backtracks
/// over a trailing `.` that is not followed by a component).
fn match_module_name(text: &str, i: usize) -> Option<usize> {
    let mut end = match_component(text, i)?;
    loop {
        if text.as_bytes().get(end) == Some(&b'.') {
            if let Some(next) = match_component(text, end + 1) {
                end = next;
                continue;
            }
        }
        return Some(end);
    }
}

struct HeaderTokens<'a> {
    text: &'a str,
    lean: bool,
    i: usize,
    anomalies: usize,
    cr_counted: bool,
}

impl<'a> HeaderTokens<'a> {
    fn new(text: &'a str, lean: bool) -> Self {
        let mut toks = Self {
            text,
            lean,
            i: 0,
            anomalies: 0,
            cr_counted: false,
        };
        if text.starts_with('\u{feff}') {
            if lean {
                toks.anomalies += 1;
            }
            toks.i = '\u{feff}'.len_utf8();
        }
        toks
    }

    fn next_tok(&mut self) -> Option<Tok<'a>> {
        let text = self.text;
        let bytes = text.as_bytes();
        let n = bytes.len();
        let mut i = self.i;
        while i < n && matches!(bytes[i], b' ' | b'\t' | b'\n' | b'\r' | 0x0c | 0x0b) {
            if bytes[i] == b'\r' && self.lean && !self.cr_counted && !text[i..].starts_with("\r\n")
            {
                self.anomalies += 1;
                self.cr_counted = true;
            }
            i += 1;
        }
        if i >= n {
            self.i = i;
            return None;
        }
        let rest = &text[i..];
        let tok = |kind, end: usize| Tok {
            kind,
            text: &text[i..end],
        };
        if rest.starts_with("--") {
            let end = rest.find('\n').map_or(n, |j| i + j);
            self.i = end;
            return Some(tok(Kind::Comment, end));
        }
        if rest.starts_with("/-") {
            let doc = rest.starts_with("/--") || rest.starts_with("/-!");
            let mut depth = 0usize;
            let mut j = i;
            while j < n {
                if bytes[j..].starts_with(b"/-") {
                    depth += 1;
                    j += 2;
                } else if bytes[j..].starts_with(b"-/") {
                    depth -= 1;
                    j += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    j += 1;
                }
            }
            if depth != 0 {
                self.anomalies += 1;
                j = n;
            }
            // `j` may sit inside a multibyte char only if a `/-` or `-/`
            // pair straddled it, which ASCII bytes cannot do.
            self.i = j;
            return Some(tok(if doc { Kind::Doc } else { Kind::Comment }, j));
        }
        let ch = char_at(text, i).unwrap_or('\0');
        if ch == 'r' {
            let after = &rest[1..];
            let hashes = after.bytes().take_while(|b| *b == b'#').count();
            if after[hashes..].starts_with('"') && (hashes > 0 || after.starts_with('"')) {
                let mut close = String::from("\"");
                close.push_str(&"#".repeat(hashes));
                let from = i + hashes + 2;
                let end = text
                    .get(from..)
                    .and_then(|s| s.find(&close))
                    .map(|j| from + j);
                match end {
                    None => {
                        self.anomalies += 1;
                        self.i = n;
                    }
                    Some(e) => self.i = e + hashes + 1,
                }
                let end = self.i;
                return Some(tok(Kind::Str, end));
            }
        }
        if ch == '"' {
            let mut j = i + 1;
            while j < n && bytes[j] != b'"' {
                if bytes[j] == b'\\' {
                    j += 1;
                    j += char_at(text, j).map_or(1, char::len_utf8);
                } else {
                    j += char_at(text, j).map_or(1, char::len_utf8);
                }
            }
            if j >= n || bytes[j] != b'"' {
                self.anomalies += 1;
                self.i = j.min(n);
            } else {
                self.i = j + 1;
            }
            let end = self.i;
            return Some(tok(Kind::Str, end));
        }
        if ch == '\'' {
            // char literal 'x' (x not ' or newline)
            if let Some(c1) = char_at(text, i + 1) {
                let k = i + 1 + c1.len_utf8();
                if c1 != '\'' && c1 != '\n' && bytes.get(k) == Some(&b'\'') {
                    self.i = k + 1;
                    let end = self.i;
                    return Some(tok(Kind::Str, end));
                }
            }
            // escaped char literal '\x'
            if rest.starts_with("'\\") {
                if let Some(c2) = char_at(text, i + 2) {
                    let k = i + 2 + c2.len_utf8();
                    if bytes.get(k) == Some(&b'\'') {
                        self.i = k + 1;
                        let end = self.i;
                        return Some(tok(Kind::Str, end));
                    }
                }
            }
        }
        if ch == '«' || is_word(ch) {
            if let Some(end) = match_module_name(text, i) {
                self.i = end;
                return Some(tok(Kind::Name, end));
            }
        }
        if ch == '«' {
            self.anomalies += 1;
            let end = rest.find('\n').map_or(n, |j| i + j);
            self.i = end;
            return Some(tok(Kind::Punct, end));
        }
        self.i = i + ch.len_utf8();
        let end = self.i;
        Some(tok(Kind::Punct, end))
    }
}

/// One-token lookahead over `HeaderTokens`, the `pending` list of the
/// Python reference (whose extra pushes are always consumed together).
struct Cursor<'a> {
    toks: HeaderTokens<'a>,
    pending: Option<Option<Tok<'a>>>,
}

impl<'a> Cursor<'a> {
    fn peek(&mut self) -> Option<Tok<'a>> {
        if self.pending.is_none() {
            let next = self.toks.next_tok();
            self.pending = Some(next);
        }
        self.pending.clone().flatten()
    }

    fn take(&mut self) -> Option<Tok<'a>> {
        let tok = self.peek();
        self.pending = None;
        tok
    }

    fn unread(&mut self, tok: Tok<'a>) {
        if self.pending.is_none() {
            self.pending = Some(Some(tok));
        }
    }

    fn skip_comments(&mut self) -> Option<Tok<'a>> {
        loop {
            match self.peek() {
                Some(t) if t.kind == Kind::Comment => {
                    self.take();
                }
                other => return other,
            }
        }
    }
}

/// `(targets, modifiers, anomaly_count)`, the result of `parse_import_facts`.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ImportFacts {
    pub targets: Vec<String>,
    pub modifiers: BTreeMap<String, Vec<String>>,
    pub anomalies: usize,
}

struct Acc {
    found: BTreeSet<String>,
    modifiers: BTreeMap<String, BTreeSet<String>>,
    anomalies: usize,
}

impl Acc {
    /// Parse `import [all] Name`; `import` not yet consumed.
    fn record(&mut self, cur: &mut Cursor<'_>, mods: &BTreeSet<String>) -> bool {
        cur.take();
        let mut mods = mods.clone();
        let mut tok = cur.skip_comments();
        if tok.as_ref().is_some_and(|t| t.is_name("all")) {
            cur.take();
            mods.insert("all".to_owned());
            tok = cur.skip_comments();
        }
        let ok = match &tok {
            Some(t) if t.kind == Kind::Name => {
                !(matches!(t.text, "import" | "module" | "prelude" | "all")
                    || is_modifier(t.text)
                    || is_body_command(t.text))
            }
            _ => false,
        };
        if !ok {
            self.anomalies += 1;
            return false;
        }
        cur.take();
        let name = tok.map(|t| t.text.to_owned()).unwrap_or_default();
        self.found.insert(name.clone());
        if !mods.is_empty() {
            self.modifiers.entry(name).or_default().extend(mods);
        }
        true
    }

    fn finish(self, tokens_anomalies: usize) -> ImportFacts {
        ImportFacts {
            targets: self.found.into_iter().collect(),
            modifiers: self
                .modifiers
                .into_iter()
                .filter(|(_, v)| !v.is_empty())
                .map(|(k, v)| (k, v.into_iter().collect()))
                .collect(),
            anomalies: self.anomalies + tokens_anomalies,
        }
    }
}

/// Exact port of `parse_import_facts(text, lean_header_only=...)`.
pub fn parse_import_facts(text: &str, lean_header_only: bool) -> ImportFacts {
    let mut cur = Cursor {
        toks: HeaderTokens::new(text, lean_header_only),
        pending: None,
    };
    let mut acc = Acc {
        found: BTreeSet::new(),
        modifiers: BTreeMap::new(),
        anomalies: 0,
    };

    if !lean_header_only {
        while let Some(first) = cur.take() {
            if first.kind != Kind::Name {
                continue;
            }
            let mut mods: BTreeSet<String> = BTreeSet::new();
            let mut tok = Some(first.clone());
            if first.text == "public" || first.text == "private" {
                mods.insert(first.text.to_owned());
                tok = cur.skip_comments();
                if tok.as_ref().is_some_and(|t| t.is_name("meta")) {
                    mods.insert("meta".to_owned());
                    // Python re-peeks without consuming `meta`: tok stays `meta`.
                    tok = cur.skip_comments();
                }
            } else if first.text == "meta" {
                mods.insert("meta".to_owned());
                tok = cur.skip_comments();
            }
            if let Some(t) = tok {
                if t.is_name("import") {
                    cur.unread(t);
                    acc.record(&mut cur, &mods);
                }
            }
        }
        let extra = cur.toks.anomalies;
        return acc.finish(extra);
    }

    let (mut seen_module, mut seen_prelude, mut seen_import) = (false, false, false);
    loop {
        let Some(tok0) = cur.skip_comments() else {
            break;
        };
        if tok0.kind == Kind::Doc {
            break;
        }
        if tok0.kind != Kind::Name {
            if tok0.text != "@" && tok0.text != "#" {
                acc.anomalies += 1;
            }
            break;
        }
        let word = tok0.text;
        if word == "module" && !(seen_module || seen_prelude || seen_import) {
            seen_module = true;
            cur.take();
            continue;
        }
        if word == "prelude" && !(seen_prelude || seen_import) {
            seen_prelude = true;
            cur.take();
            continue;
        }
        let mut mods: BTreeSet<String> = BTreeSet::new();
        let mut tok = Some(tok0.clone());
        if word == "public" || word == "private" {
            mods.insert(word.to_owned());
            cur.take();
            tok = cur.skip_comments();
            if tok.as_ref().is_some_and(|t| t.is_name("meta")) {
                mods.insert("meta".to_owned());
                cur.take();
                tok = cur.skip_comments();
            }
        } else if word == "meta" {
            mods.insert("meta".to_owned());
            cur.take();
            tok = cur.skip_comments();
        }
        if tok.as_ref().is_some_and(|t| t.is_name("import")) {
            seen_import = true;
            if !acc.record(&mut cur, &mods) {
                let nxt = cur.skip_comments();
                if let Some(n) = &nxt {
                    if n.is_name("import") || (n.kind == Kind::Name && is_modifier(n.text)) {
                        continue;
                    }
                    if !(n.kind == Kind::Doc
                        || is_body_command(n.text)
                        || n.kind == Kind::Punct
                        || n.kind == Kind::Str)
                    {
                        acc.anomalies += 1;
                    }
                }
                break;
            }
            continue;
        }
        if !mods.is_empty() {
            if let Some(t) = &tok {
                if t.kind == Kind::Name && !is_body_command(t.text) {
                    acc.anomalies += 1;
                }
            }
            break;
        }
        if is_body_command(word) {
            break;
        }
        acc.anomalies += 1;
        break;
    }
    let extra = cur.toks.anomalies;
    acc.finish(extra)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn facts(text: &str) -> (Vec<String>, usize) {
        let f = parse_import_facts(text, true);
        (f.targets, f.anomalies)
    }

    #[test]
    fn simple_header() {
        assert_eq!(
            facts("import A.B\nimport C\n\ntheorem x : True := trivial"),
            (vec!["A.B".into(), "C".into()], 0)
        );
    }

    #[test]
    fn doc_comment_ends_header() {
        assert_eq!(facts("import A\n/-- d -/\nimport B"), (vec!["A".into()], 0));
    }

    #[test]
    fn quoted_component_and_modifiers() {
        let f = parse_import_facts("module\npublic meta import all Aleph.«0.0.1.Mark»\n", true);
        assert_eq!(f.targets, vec!["Aleph.«0.0.1.Mark»".to_owned()]);
        assert_eq!(
            f.modifiers["Aleph.«0.0.1.Mark»"],
            vec!["all".to_owned(), "meta".to_owned(), "public".to_owned()]
        );
        assert_eq!(f.anomalies, 0);
    }

    #[test]
    fn malformed_and_bom() {
        assert_eq!(facts("\u{feff}import A B"), (vec!["A".into()], 2));
        assert_eq!(facts("import 123"), (vec![], 1));
    }
}
