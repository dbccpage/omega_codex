//! Text scans over Lean source used by the receipt verifier.
//!
//! Hand-written equivalents of the regular expressions in
//! `code/python/src/wdp/standalone_calculi/receipt_verifiers.py` (the crate has
//! no `regex` dependency). Each function names the Python pattern it replaces.
//! These are text scans; they do not parse or elaborate Lean.

/// Python `\w` on `str`: Unicode alphanumeric or underscore.
pub(crate) fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Python `\s` on `str`.
fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

/// Python `str.splitlines()` (without line ends).
pub(crate) fn splitlines(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut iter = text.char_indices().peekable();
    while let Some((i, c)) = iter.next() {
        let is_break = matches!(
            c,
            '\n' | '\r' | '\u{b}' | '\u{c}' | '\u{1c}' | '\u{1d}' | '\u{1e}' | '\u{85}' | '\u{2028}' | '\u{2029}'
        );
        if is_break {
            out.push(&text[start..i]);
            let mut end = i + c.len_utf8();
            if c == '\r' {
                if let Some(&(j, '\n')) = iter.peek() {
                    iter.next();
                    end = j + 1;
                }
            }
            start = end;
        }
    }
    if start < text.len() {
        out.push(&text[start..]);
    }
    out
}

/// Python `_strip_lean_comments`: removes `--` line comments and nested `/- -/`
/// block comments, writes one space where a block comment opens, and keeps the
/// newlines inside block comments.
pub fn strip_lean_comments(text: &str) -> String {
    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let at = |i: usize, a: char, b: char| i + 1 < n && chars[i] == a && chars[i + 1] == b;
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let mut depth = 0usize;
    while i < n {
        if depth == 0 && at(i, '-', '-') {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if at(i, '/', '-') {
            if depth == 0 {
                out.push(' ');
            }
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && at(i, '-', '/') {
            depth -= 1;
            i += 2;
            continue;
        }
        if depth == 0 {
            out.push(chars[i]);
        } else if chars[i] == '\n' {
            out.push('\n');
        }
        i += 1;
    }
    out
}

/// Byte offsets where Python's `^` matches in `re.MULTILINE` mode.
fn line_starts(text: &str) -> Vec<usize> {
    let mut v = vec![0];
    v.extend(text.match_indices('\n').map(|(i, _)| i + 1));
    v
}

fn skip_space(text: &str, mut i: usize) -> usize {
    while let Some(c) = text[i..].chars().next() {
        if !is_space(c) {
            break;
        }
        i += c.len_utf8();
    }
    i
}

/// Skip `\s+`; `None` if no whitespace at `i`.
fn skip_space1(text: &str, i: usize) -> Option<usize> {
    let j = skip_space(text, i);
    (j > i).then_some(j)
}

fn starts_space(text: &str, i: usize) -> bool {
    text[i..].chars().next().is_some_and(is_space)
}

fn char_before(text: &str, i: usize) -> Option<char> {
    text[..i].chars().next_back()
}

/// `\bword\b` occurs somewhere in `text`.
pub(crate) fn has_word(text: &str, word: &str) -> bool {
    text.match_indices(word).any(|(i, _)| {
        let before_ok = !char_before(text, i).is_some_and(is_word);
        let after_ok = !text[i + word.len()..].chars().next().is_some_and(is_word);
        before_ok && after_ok
    })
}

/// Python `_UNTRUSTED_SOURCE_RE.search(text)` on comment-stripped source:
/// a line-initial `axiom`/`opaque`/`constant` declaration (after optional
/// attribute and modifiers), an `axiom`/`opaque` keyword followed by a name
/// anywhere not after a word character or `.`, or one of the words `sorry`,
/// `admit`, `native_decide`, `implemented_by`, `extern`.
pub fn has_untrusted_construct(text: &str) -> bool {
    // Alternative 1.
    for start in line_starts(text) {
        let mut i = skip_space(text, start);
        if text[i..].starts_with("@[") {
            if let Some(close) = text[i + 2..].find(']') {
                i = skip_space(text, i + 2 + close + 1);
            }
        }
        loop {
            let mut advanced = false;
            for m in ["private", "protected", "noncomputable", "unsafe"] {
                if text[i..].starts_with(m) {
                    if let Some(j) = skip_space1(text, i + m.len()) {
                        i = j;
                        advanced = true;
                        break;
                    }
                }
            }
            if !advanced {
                break;
            }
        }
        for kw in ["axiom", "opaque", "constant"] {
            if text[i..].starts_with(kw) && starts_space(text, i + kw.len()) {
                return true;
            }
        }
    }
    // Alternative 2.
    for kw in ["axiom", "opaque"] {
        for (i, _) in text.match_indices(kw) {
            let prev_ok = !char_before(text, i).is_some_and(|c| is_word(c) || c == '.');
            if !prev_ok {
                continue;
            }
            if let Some(j) = skip_space1(text, i + kw.len()) {
                if text[j..]
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                {
                    return true;
                }
            }
        }
    }
    // Alternative 3.
    ["sorry", "admit", "native_decide", "implemented_by", "extern"]
        .iter()
        .any(|w| has_word(text, w))
}

/// Python `_IMPORT_RE.findall(text)` (`^\s*import\s+([^\r\n]+)`, multiline):
/// the captured remainder of each import line.
pub fn import_lines(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut resume = 0usize;
    for start in line_starts(text) {
        if start < resume {
            continue;
        }
        let i = skip_space(text, start);
        if !text[i..].starts_with("import") {
            continue;
        }
        let after = i + "import".len();
        let run_end = skip_space(text, after);
        if run_end == after {
            continue;
        }
        // Greedy `\s+` with backtracking: the capture starts at the last position
        // p in (after, run_end] whose character is not a line end.
        let mut cap_start = None;
        let mut p = run_end;
        while p > after {
            if let Some(c) = text[p..].chars().next() {
                if c != '\r' && c != '\n' {
                    cap_start = Some(p);
                    break;
                }
            }
            p = text[..p].char_indices().next_back().map(|(k, _)| k).unwrap_or(after);
        }
        let Some(cs) = cap_start else { continue };
        let ce = text[cs..]
            .find(['\r', '\n'])
            .map(|k| cs + k)
            .unwrap_or(text.len());
        out.push(text[cs..ce].to_string());
        resume = ce;
    }
    out
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '.'
}

fn take_name(s: &str) -> &str {
    let end = s.find(|c: char| !is_name_char(c)).unwrap_or(s.len());
    &s[..end]
}

fn ends_with_any(s: &str, suffixes: &[&str]) -> bool {
    suffixes.iter().any(|x| s.ends_with(x))
}

/// First normalisation in Python `_declared_theorem_full_names`: a run of
/// spaces/tabs not preceded by `private`, `protected` or `]`, and followed by an
/// optional `private`/`protected` modifier and `theorem` plus whitespace, is
/// replaced with a newline.
fn split_before_theorems(s: &str) -> String {
    let lookahead = |j: usize| -> bool {
        let mut k = j;
        for m in ["private", "protected"] {
            if s[k..].starts_with(m) {
                let mut q = k + m.len();
                let run_start = q;
                while s[q..].starts_with([' ', '\t']) {
                    q += 1;
                }
                if q > run_start {
                    k = q;
                    break;
                }
            }
        }
        s[k..].starts_with("theorem") && starts_space(s, k + "theorem".len())
    };
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let c = s[i..].chars().next().expect("in range");
        if (c == ' ' || c == '\t') && !ends_with_any(&s[..i], &["private", "protected", "]"]) {
            let mut j = i;
            while s[j..].starts_with([' ', '\t']) {
                j += 1;
            }
            if lookahead(j) {
                out.push('\n');
                i = j;
                continue;
            }
        }
        out.push(c);
        i += c.len_utf8();
    }
    out
}

/// Second normalisation: a run of spaces/tabs followed by `namespace` or `end`,
/// spaces/tabs, and a letter or `_` is replaced with a newline.
fn split_before_scopes(s: &str) -> String {
    let lookahead = |j: usize| -> bool {
        for kw in ["namespace", "end"] {
            if s[j..].starts_with(kw) {
                let mut q = j + kw.len();
                let run_start = q;
                while s[q..].starts_with([' ', '\t']) {
                    q += 1;
                }
                if q > run_start
                    && s[q..]
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                {
                    return true;
                }
            }
        }
        false
    };
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        let c = s[i..].chars().next().expect("in range");
        if c == ' ' || c == '\t' {
            let mut j = i;
            while s[j..].starts_with([' ', '\t']) {
                j += 1;
            }
            if lookahead(j) {
                out.push('\n');
                i = j;
                continue;
            }
            out.push_str(&s[i..j]);
            i = j;
            continue;
        }
        out.push(c);
        i += c.len_utf8();
    }
    out
}

/// `^\s*kw` followed by a word boundary; returns the index after `kw`.
fn keyword_at_line_start(line: &str, kw: &str) -> Option<usize> {
    let i = skip_space(line, 0);
    if !line[i..].starts_with(kw) {
        return None;
    }
    let j = i + kw.len();
    (!line[j..].chars().next().is_some_and(is_word)).then_some(j)
}

/// Python `_declared_theorem_full_names(clean_source, public_only=...)`:
/// fully qualified theorem names, tracking `namespace`/`section`/`mutual`/`end`.
pub fn declared_theorem_full_names(clean_source: &str, public_only: bool) -> Vec<String> {
    let normalized = split_before_scopes(&split_before_theorems(clean_source));
    let mut scopes: Vec<(&'static str, String)> = Vec::new();
    let mut names: Vec<String> = Vec::new();
    for line in splitlines(&normalized) {
        // `^\s*namespace\s+([A-Za-z0-9_'.]+)`
        {
            let i = skip_space(line, 0);
            if line[i..].starts_with("namespace") {
                if let Some(j) = skip_space1(line, i + "namespace".len()) {
                    let name = take_name(&line[j..]);
                    if !name.is_empty() {
                        scopes.push(("namespace", name.to_string()));
                        continue;
                    }
                }
            }
        }
        // `^\s*section\b\s*([A-Za-z0-9_'.]*)`
        if let Some(j) = keyword_at_line_start(line, "section") {
            let k = skip_space(line, j);
            scopes.push(("section", take_name(&line[k..]).to_string()));
            continue;
        }
        // `^\s*mutual\b`
        if keyword_at_line_start(line, "mutual").is_some() {
            scopes.push(("mutual", String::new()));
            continue;
        }
        // `^\s*end\b...` pops a scope when there is one.
        if keyword_at_line_start(line, "end").is_some() && !scopes.is_empty() {
            scopes.pop();
            continue;
        }
        // `^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_'.]+)`
        let i = skip_space(line, 0);
        let mut k = i;
        for m in ["private", "protected"] {
            if line[k..].starts_with(m) {
                if let Some(j) = skip_space1(line, k + m.len()) {
                    k = j;
                    break;
                }
            }
        }
        if line[k..].starts_with("theorem") {
            if let Some(j) = skip_space1(line, k + "theorem".len()) {
                let name = take_name(&line[j..]);
                if !name.is_empty() && !(public_only && line.trim_start().starts_with("private")) {
                    let prefix: Vec<&str> = scopes
                        .iter()
                        .filter(|(kind, _)| *kind == "namespace")
                        .map(|(_, n)| n.as_str())
                        .collect();
                    let full = if prefix.is_empty() {
                        name.to_string()
                    } else {
                        format!("{}.{}", prefix.join("."), name)
                    };
                    if !names.contains(&full) {
                        names.push(full);
                    }
                }
            }
        }
    }
    names
}
