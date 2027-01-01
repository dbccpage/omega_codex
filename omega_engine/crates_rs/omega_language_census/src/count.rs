//! Code-line counting for Python and Rust sources.
//!
//! A line counts as code when it holds at least one character that is
//! neither whitespace nor part of a comment. Python docstrings (a triple-quoted
//! string that begins a line) count as comments. Other strings count as code.
//! Blank lines never count. The rules are the census's own and are fixed here so
//! that two runs on the same tree give the same numbers; they are close to, but
//! not identical with, tokei's.
//! AuthorityEffect: None.

/// Source language of a counted file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Language {
    Python,
    Rust,
}

impl Language {
    pub fn of_path(path: &str) -> Option<Self> {
        if path.ends_with(".py") {
            Some(Self::Python)
        } else if path.ends_with(".rs") {
            Some(Self::Rust)
        } else {
            None
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Python => "python",
            Self::Rust => "rust",
        }
    }
}

/// Count the code lines of `text` written in `language`.
pub fn code_lines(language: Language, text: &str) -> u64 {
    match language {
        Language::Python => python_code_lines(text),
        Language::Rust => rust_code_lines(text),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PyState {
    Normal,
    Single(char),
    Triple { quote: char, doc: bool },
}

fn python_code_lines(text: &str) -> u64 {
    let mut state = PyState::Normal;
    let mut count = 0u64;
    for line in text.lines() {
        let chars: Vec<char> = line.chars().collect();
        let mut code = false;
        let mut at_line_start = state == PyState::Normal;
        let mut i = 0usize;
        while i < chars.len() {
            let c = chars[i];
            match state {
                PyState::Normal => {
                    if c.is_whitespace() {
                        i += 1;
                        continue;
                    }
                    if c == '#' {
                        break;
                    }
                    let prefix = string_prefix_len(&chars, i);
                    let q = i + prefix;
                    if q < chars.len() && (chars[q] == '"' || chars[q] == '\'') {
                        let quote = chars[q];
                        if q + 2 < chars.len() && chars[q + 1] == quote && chars[q + 2] == quote {
                            let doc = at_line_start;
                            if !doc {
                                code = true;
                            }
                            state = PyState::Triple { quote, doc };
                            i = q + 3;
                        } else {
                            code = true;
                            state = PyState::Single(quote);
                            i = q + 1;
                        }
                        at_line_start = false;
                        continue;
                    }
                    code = true;
                    at_line_start = false;
                    i += 1;
                }
                PyState::Single(quote) => {
                    code = true;
                    if c == '\\' {
                        i += 2;
                        continue;
                    }
                    if c == quote {
                        state = PyState::Normal;
                    }
                    i += 1;
                }
                PyState::Triple { quote, doc } => {
                    if !doc && !c.is_whitespace() {
                        code = true;
                    }
                    if c == '\\' {
                        i += 2;
                        continue;
                    }
                    if c == quote
                        && i + 2 < chars.len()
                        && chars[i + 1] == quote
                        && chars[i + 2] == quote
                    {
                        state = PyState::Normal;
                        i += 3;
                        continue;
                    }
                    i += 1;
                }
            }
        }
        // A single-quoted string cannot cross a line without a backslash; close it
        // so one malformed line cannot swallow the rest of the file.
        if let PyState::Single(_) = state {
            if !line.ends_with('\\') {
                state = PyState::Normal;
            }
        }
        if code {
            count += 1;
        }
    }
    count
}

/// Length of a Python string prefix (`r`, `b`, `f`, `u`, `rb`, `br`, `fr`, `rf`)
/// at `i`, when it is followed by a quote and not part of a longer name.
fn string_prefix_len(chars: &[char], i: usize) -> usize {
    if i > 0 && (chars[i - 1].is_alphanumeric() || chars[i - 1] == '_') {
        return 0;
    }
    let mut n = 0usize;
    while n < 2 && i + n < chars.len() && "rRbBfFuU".contains(chars[i + n]) {
        n += 1;
    }
    if n > 0 && i + n < chars.len() && (chars[i + n] == '"' || chars[i + n] == '\'') {
        n
    } else {
        0
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RsState {
    Normal,
    Block(u32),
    Str,
    Raw(usize),
}

fn rust_code_lines(text: &str) -> u64 {
    let mut state = RsState::Normal;
    let mut count = 0u64;
    for line in text.lines() {
        let chars: Vec<char> = line.chars().collect();
        let mut code = false;
        let mut i = 0usize;
        while i < chars.len() {
            let c = chars[i];
            match state {
                RsState::Normal => {
                    if c.is_whitespace() {
                        i += 1;
                        continue;
                    }
                    if c == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
                        break;
                    }
                    if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
                        state = RsState::Block(1);
                        i += 2;
                        continue;
                    }
                    code = true;
                    if c == '"' {
                        state = RsState::Str;
                        i += 1;
                        continue;
                    }
                    if c == 'r' && (i == 0 || !is_ident(chars[i - 1])) {
                        let mut j = i + 1;
                        while j < chars.len() && chars[j] == '#' {
                            j += 1;
                        }
                        if j < chars.len() && chars[j] == '"' {
                            state = RsState::Raw(j - i - 1);
                            i = j + 1;
                            continue;
                        }
                    }
                    if c == '\'' {
                        // Char literal ('x', '\n', '\'', '"'); a lifetime has no closing quote.
                        if i + 2 < chars.len() && chars[i + 1] == '\\' {
                            let mut j = i + 3;
                            while j < chars.len() && chars[j] != '\'' {
                                j += 1;
                            }
                            i = j + 1;
                            continue;
                        }
                        if i + 2 < chars.len() && chars[i + 2] == '\'' {
                            i += 3;
                            continue;
                        }
                    }
                    i += 1;
                }
                RsState::Block(depth) => {
                    if c == '*' && i + 1 < chars.len() && chars[i + 1] == '/' {
                        state = if depth == 1 { RsState::Normal } else { RsState::Block(depth - 1) };
                        i += 2;
                        continue;
                    }
                    if c == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
                        state = RsState::Block(depth + 1);
                        i += 2;
                        continue;
                    }
                    i += 1;
                }
                RsState::Str => {
                    code = true;
                    if c == '\\' {
                        i += 2;
                        continue;
                    }
                    if c == '"' {
                        state = RsState::Normal;
                    }
                    i += 1;
                }
                RsState::Raw(hashes) => {
                    code = true;
                    if c == '"'
                        && i + hashes < chars.len()
                        && chars[i + 1..=i + hashes].iter().all(|h| *h == '#')
                    {
                        state = RsState::Normal;
                        i += hashes + 1;
                        continue;
                    }
                    i += 1;
                }
            }
        }
        if code {
            count += 1;
        }
    }
    count
}

fn is_ident(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn python_blank_comment_and_docstring_are_not_code() {
        let src = "\"\"\"Module doc.\n\nMore doc.\n\"\"\"\n\n# comment\nimport os\n\n\ndef f():\n    '''Doc.'''\n    return 1  # trailing\n";
        assert_eq!(code_lines(Language::Python, src), 3);
    }

    #[test]
    fn python_assigned_triple_string_is_code() {
        let src = "X = \"\"\"\nabc\n\n\"\"\"\ny = 2\n";
        // `X = """`, `abc`, the closing `"""` line and `y = 2`; the blank line inside is not.
        assert_eq!(code_lines(Language::Python, src), 4);
    }

    #[test]
    fn python_hash_inside_string_is_code() {
        assert_eq!(code_lines(Language::Python, "s = '# not a comment'\n"), 1);
        assert_eq!(code_lines(Language::Python, "s = r\"\\d+\"  # re\n"), 1);
    }

    #[test]
    fn python_prefixed_docstring_is_doc() {
        assert_eq!(code_lines(Language::Python, "r\"\"\"raw doc\n\\d\n\"\"\"\nx = 1\n"), 1);
    }

    #[test]
    fn rust_comments_are_not_code() {
        let src = "//! crate doc\n/// item doc\nfn f() {}\n/* block\n   /* nested */\n still */\nlet s = \"// not\";\n";
        assert_eq!(code_lines(Language::Rust, src), 2);
    }

    #[test]
    fn rust_raw_string_and_char_literals() {
        let src = "let a = r#\"x \"/* y\"#;\nlet c = '\"';\nlet l: &'a str = \"\";\nlet b = 1;\n";
        assert_eq!(code_lines(Language::Rust, src), 4);
    }

    #[test]
    fn rust_multiline_string_counts_each_line() {
        let src = "let s = \"a\n\nb\";\n// c\n";
        assert_eq!(code_lines(Language::Rust, src), 2);
    }
}
