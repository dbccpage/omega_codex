//! The fixed text patterns the checks search for, written out by hand (the
//! workspace has no regular-expression crate).

/// A word character in the sense of `\w`: alphanumeric or underscore.
pub fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Lines of `text`, splitting on `\r\n`, `\n` and `\r`, without a trailing empty line.
pub fn split_lines(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let b = text.as_bytes();
    let (mut start, mut i) = (0, 0);
    while i < b.len() {
        if b[i] == b'\n' || b[i] == b'\r' {
            out.push(&text[start..i]);
            if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n') {
                i += 1;
            }
            start = i + 1;
        }
        i += 1;
    }
    if start < b.len() {
        out.push(&text[start..]);
    }
    out
}

/// Universal-newline reading: `\r\n` and lone `\r` become `\n`.
pub fn normalize_newlines(text: &str) -> String {
    text.replace("\r\n", "\n").replace('\r', "\n")
}

/// Leftmost match of `template` in `text`, where each `{}` in the template stands
/// for one run of ASCII digits and everything else is literal. Returns the numbers.
/// No literal piece after a `{}` may begin with a digit (the digit runs are greedy).
pub fn find_counts(text: &str, template: &str) -> Option<Vec<u64>> {
    let lits: Vec<&str> = template.split("{}").collect();
    assert!(lits.iter().skip(1).all(|l| !l.starts_with(|c: char| c.is_ascii_digit())));
    let b = text.as_bytes();
    'start: for s in 0..=text.len() {
        if !text.is_char_boundary(s) || !text[s..].starts_with(lits[0]) {
            continue;
        }
        let mut pos = s + lits[0].len();
        let mut nums = Vec::new();
        for lit in &lits[1..] {
            let d = pos;
            while pos < b.len() && b[pos].is_ascii_digit() {
                pos += 1;
            }
            if pos == d || !text[pos..].starts_with(lit) {
                continue 'start;
            }
            match text[d..pos].parse() {
                Ok(n) => nums.push(n),
                Err(_) => continue 'start,
            }
            pos += lit.len();
        }
        return Some(nums);
    }
    None
}

/// Leftmost `before` + (text without `)`) + `after`; returns the middle part.
/// `after` must begin with `)`.
pub fn parenthesised_between<'a>(text: &'a str, before: &str, after: &str) -> Option<&'a str> {
    assert!(after.starts_with(')'));
    let mut from = 0;
    while let Some(k) = text[from..].find(before) {
        let start = from + k + before.len();
        let rest = &text[start..];
        if let Some(close) = rest.find(')') {
            if rest[close..].starts_with(after) {
                return Some(&rest[..close]);
            }
        }
        from = from + k + 1;
        while !text.is_char_boundary(from) {
            from += 1;
        }
    }
    None
}

/// Every identifier of the form `` `LETTERS-digits` `` (capital ASCII letters), in order.
pub fn backticked_ids(text: &str) -> Vec<String> {
    let b = text.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'`' {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_uppercase() {
                j += 1;
            }
            let letters_end = j;
            if letters_end > i + 1 && b.get(j) == Some(&b'-') {
                j += 1;
                let digits_start = j;
                while j < b.len() && b[j].is_ascii_digit() {
                    j += 1;
                }
                if j > digits_start && b.get(j) == Some(&b'`') {
                    out.push(text[i + 1..j].to_string());
                    i = j + 1;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

/// Line numbers of every `<prefix>:<line>:<column>: error` in compiler output.
pub fn located_errors(out: &str, prefix: &str) -> Vec<usize> {
    let b = out.as_bytes();
    let head = format!("{prefix}:");
    let mut found = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if out.is_char_boundary(i) && out[i..].starts_with(&head) {
            let line_start = i + head.len();
            let mut j = line_start;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            let line_end = j;
            if line_end > line_start && b.get(j) == Some(&b':') {
                j += 1;
                let col_start = j;
                while j < b.len() && b[j].is_ascii_digit() {
                    j += 1;
                }
                if j > col_start && out[j..].starts_with(": error") {
                    if let Ok(n) = out[line_start..line_end].parse() {
                        found.push(n);
                    }
                    i = j + ": error".len();
                    continue;
                }
            }
        }
        i += 1;
    }
    found
}

/// The first of `phrases` that occurs in `text` as whole words, ignoring ASCII
/// case, at the earliest position; `None` when none occurs. Each phrase must
/// begin and end with a word character.
pub fn first_whole_word_phrase(text: &str, phrases: &[&str]) -> Option<String> {
    let lower = text.to_ascii_lowercase();
    let mut best: Option<(usize, &str)> = None;
    for phrase in phrases {
        let p = phrase.to_ascii_lowercase();
        let mut from = 0;
        while let Some(k) = lower[from..].find(&p) {
            let (s, e) = (from + k, from + k + p.len());
            let before_ok = !lower[..s].chars().next_back().is_some_and(is_word_char);
            let after_ok = !lower[e..].chars().next().is_some_and(is_word_char);
            if before_ok && after_ok {
                if best.is_none_or(|(at, _)| s < at) {
                    best = Some((s, phrase));
                }
                break;
            }
            from = s + 1;
            while !lower.is_char_boundary(from) {
                from += 1;
            }
        }
    }
    best.map(|(_, p)| p.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_template() {
        let t = "x 12 nodes (3 `A`, 45 `B`) and 7 nodes (8 `A`, 9 `B`)";
        assert_eq!(find_counts(t, "{} nodes ({} `A`, {} `B`)"), Some(vec![12, 3, 45]));
        assert_eq!(find_counts(t, "and {} nodes"), Some(vec![7]));
        assert_eq!(find_counts(t, "{} edges"), None);
    }

    #[test]
    fn parenthesised_group_and_ids() {
        let t = "assumption (none) x; assumption (`DER-12`, `DER-3` and `der-4`) carry `status";
        let g = parenthesised_between(t, "assumption (", ") carry `status").unwrap();
        assert_eq!(backticked_ids(g), vec!["DER-12", "DER-3"]);
        assert!(parenthesised_between(t, "assumption (", ") never").is_none());
    }

    #[test]
    fn error_locations() {
        let out = "C:\\t\\FooMutant.lean:12:3: error: x\nFooMutant.lean:40:0: warning\nFooMutant.lean:7:10: error";
        assert_eq!(located_errors(out, "FooMutant.lean"), vec![12, 7]);
        assert_eq!(located_errors(out, ""), vec![12, 7]);
        assert_eq!(located_errors(":1:2:3: error", ""), vec![2]);
    }

    #[test]
    fn whole_word_phrases() {
        let phrases = ["prove", "simply", "true intelligence"];
        assert_eq!(first_whole_word_phrase("an improvement, proven", &phrases), None);
        assert_eq!(first_whole_word_phrase("We Prove it simply", &phrases), Some("prove".into()));
        assert_eq!(first_whole_word_phrase("no True  Intelligence; True Intelligence.", &phrases),
                   Some("true intelligence".into()));
        assert_eq!(first_whole_word_phrase("simply_put", &phrases), None);
    }

    #[test]
    fn lines() {
        assert_eq!(split_lines("a\r\nb\nc\r"), vec!["a", "b", "c"]);
        assert_eq!(split_lines("a\n\nb"), vec!["a", "", "b"]);
        assert_eq!(normalize_newlines("a\r\nb\rc"), "a\nb\nc");
    }
}
