//! Existence search for the antibody `regex` kind.
//!
//! Supported: literals, `.`, `*`, `+`, `?`, `^` at the start, `$` at the end,
//! and `\` escapes. Other metacharacters are refused so a pattern cannot
//! silently match a different language.

pub fn regex_find(pattern: &str, text: &str) -> Result<bool, String> {
    let pat: Vec<char> = pattern.chars().collect();
    check_supported(&pat)?;
    let chars: Vec<char> = text.chars().collect();
    if pat.first() == Some(&'^') {
        return Ok(match_here(&pat[1..], &chars));
    }
    for start in 0..=chars.len() {
        if match_here(&pat, &chars[start..]) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn check_supported(pat: &[char]) -> Result<(), String> {
    let mut index = 0;
    let mut atom = false;
    while index < pat.len() {
        let ch = pat[index];
        if ch == '\\' {
            if index + 1 >= pat.len() {
                return Err("unsupported regex: trailing escape".to_string());
            }
            index += 2;
            atom = true;
            continue;
        }
        if matches!(ch, '(' | ')' | '[' | ']' | '|' | '{' | '}') {
            return Err(format!("unsupported regex: {ch}"));
        }
        if ch == '^' && index != 0 {
            atom = true;
            index += 1;
            continue;
        }
        if ch == '$' {
            if index + 1 != pat.len() {
                return Err("unsupported regex: $ only at end".to_string());
            }
            index += 1;
            continue;
        }
        if matches!(ch, '*' | '+' | '?') {
            if !atom {
                return Err(format!("unsupported regex: {ch} without an atom"));
            }
            atom = false;
            index += 1;
            continue;
        }
        atom = true;
        index += 1;
    }
    Ok(())
}

enum Atom {
    Lit(char),
    Any,
    End,
}

enum Quant {
    One,
    Star,
    Plus,
    Question,
}

fn next_piece(pat: &[char]) -> Option<(Atom, Quant, usize)> {
    if pat.is_empty() {
        return None;
    }
    if pat[0] == '$' && pat.len() == 1 {
        return Some((Atom::End, Quant::One, 1));
    }
    let (atom, mut consumed) = if pat[0] == '\\' {
        (Atom::Lit(pat[1]), 2)
    } else if pat[0] == '.' {
        (Atom::Any, 1)
    } else {
        (Atom::Lit(pat[0]), 1)
    };
    let quant = if consumed < pat.len() {
        match pat[consumed] {
            '*' => {
                consumed += 1;
                Quant::Star
            }
            '+' => {
                consumed += 1;
                Quant::Plus
            }
            '?' => {
                consumed += 1;
                Quant::Question
            }
            _ => Quant::One,
        }
    } else {
        Quant::One
    };
    Some((atom, quant, consumed))
}

fn match_here(pat: &[char], text: &[char]) -> bool {
    let Some((atom, quant, consumed)) = next_piece(pat) else {
        return true;
    };
    let rest = &pat[consumed..];
    match quant {
        Quant::One => step_one(&atom, text, rest),
        Quant::Star => match_repeat(&atom, rest, text, true),
        Quant::Plus => step_one(&atom, text, &[]) && match_repeat(&atom, rest, &text[1..], true),
        Quant::Question => match_here(rest, text) || step_one(&atom, text, rest),
    }
}

fn step_one(atom: &Atom, text: &[char], rest: &[char]) -> bool {
    match atom {
        Atom::End => text.is_empty() && rest.is_empty(),
        Atom::Any => !text.is_empty() && match_here(rest, &text[1..]),
        Atom::Lit(ch) => text.first() == Some(ch) && match_here(rest, &text[1..]),
    }
}

fn match_repeat(atom: &Atom, rest: &[char], text: &[char], allow_empty: bool) -> bool {
    if allow_empty && match_here(rest, text) {
        return true;
    }
    let mut index = 0;
    while index < text.len() && atom_matches(atom, text[index]) {
        index += 1;
        if match_here(rest, &text[index..]) {
            return true;
        }
    }
    false
}

fn atom_matches(atom: &Atom, ch: char) -> bool {
    match atom {
        Atom::Any => true,
        Atom::Lit(expected) => *expected == ch,
        Atom::End => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_dot_and_anchors() {
        assert!(regex_find("UNIQUE", "xx UNIQUEyy").unwrap());
        assert!(!regex_find("UNIQUE", "other").unwrap());
        assert!(regex_find("a.c", "abc").unwrap());
        assert!(regex_find("^ab", "abc").unwrap());
        assert!(!regex_find("^ab", "zab").unwrap());
        assert!(regex_find("bc$", "abc").unwrap());
        assert!(regex_find("f.*bar", "foo bar").unwrap());
        assert!(regex_find(r"a\.c", "a.c").unwrap());
        assert!(!regex_find(r"a\.c", "abc").unwrap());
        assert!(regex_find("(nope", "x").is_err());
    }
}
