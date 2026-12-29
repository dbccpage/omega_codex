//! The small YAML subset the derivation papers use in their front matter: top-level
//! `key: "text"`, `key: []`, and `key:` followed by indented `- "text"` items, an indented
//! `[]`, or indented `sub: "text"` pairs. Anything else is an error, not a guess.

use crate::pyjson::J;

fn scalar(text: &str) -> Result<J, String> {
    let t = text.trim();
    if t == "[]" {
        return Ok(J::Arr(Vec::new()));
    }
    if let Some(inner) = t.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
        let mut out = String::new();
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            match c {
                '\\' => match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('t') => out.push('\t'),
                    Some(e @ ('"' | '\\' | '/')) => out.push(e),
                    other => return Err(format!("unsupported escape \\{}", other.map(String::from).unwrap_or_default())),
                },
                '"' => return Err(format!("unescaped quote in {t}")),
                c => out.push(c),
            }
        }
        return Ok(J::Str(out));
    }
    let plain = !t.is_empty()
        && t.chars().all(|c| c.is_alphanumeric() || "_-./ ".contains(c))
        && !matches!(t, "true" | "false" | "null" | "yes" | "no" | "~")
        && t.parse::<f64>().is_err();
    if plain {
        return Ok(J::Str(t.to_string()));
    }
    Err(format!("unsupported front-matter value: {t}"))
}

fn key_of(line: &str) -> Result<(&str, &str), String> {
    let (k, v) = line.split_once(':').ok_or_else(|| format!("expected `key:` in {line:?}"))?;
    if k.is_empty() || !k.chars().all(|c| c.is_alphanumeric() || c == '_') {
        return Err(format!("unsupported key in {line:?}"));
    }
    Ok((k, v))
}

/// Parse the text between the two `---` lines into an object.
pub fn parse(block: &str) -> Result<J, String> {
    let lines: Vec<&str> = block.lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).collect();
    let mut out = J::Obj(Vec::new());
    let mut i = 0;
    while i < lines.len() {
        let line = lines[i];
        if line.starts_with(' ') {
            return Err(format!("unexpected indentation: {line:?}"));
        }
        let (key, rest) = key_of(line)?;
        i += 1;
        if !rest.trim().is_empty() {
            out.set(key, scalar(rest)?);
            continue;
        }
        let mut list: Vec<J> = Vec::new();
        let mut map: Vec<(String, J)> = Vec::new();
        let mut empty_list = false;
        while i < lines.len() && lines[i].starts_with(' ') {
            let inner = lines[i].trim();
            if inner == "[]" {
                empty_list = true;
            } else if let Some(item) = inner.strip_prefix("- ") {
                list.push(scalar(item)?);
            } else {
                let (k, v) = key_of(inner)?;
                map.push((k.to_string(), scalar(v)?));
            }
            i += 1;
        }
        let kinds = (!list.is_empty()) as u8 + (!map.is_empty()) as u8 + empty_list as u8;
        if kinds > 1 {
            return Err(format!("mixed block under {key}"));
        }
        out.set(key, if !map.is_empty() { J::Obj(map) } else if kinds == 0 { J::Null } else { J::Arr(list) });
    }
    Ok(out)
}

/// The front matter of a paper: the text between the first two `---`.
pub fn of_document(text: &str) -> Result<J, String> {
    let mut parts = text.splitn(3, "---");
    let (_, block, body) = (parts.next(), parts.next(), parts.next());
    match (block, body) {
        (Some(block), Some(_)) => parse(block),
        _ => Err("malformed front matter".into()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_the_subset_and_refuses_the_rest() {
        let fm = of_document("---\nid: \"T-1\"\nparents:\n  - \"A\"\n  - \"B\"\nchildren: []\nrows:\n  []\ntiers:\n  unit: \"u\"\n---\nbody --- more\n").unwrap();
        assert_eq!(fm["id"].as_str(), Some("T-1"));
        assert_eq!(fm["parents"], J::arr(["A", "B"]));
        assert_eq!(fm["children"], J::Arr(vec![]));
        assert_eq!(fm["rows"], J::Arr(vec![]));
        assert_eq!(fm["tiers"]["unit"].as_str(), Some("u"));
        assert!(of_document("no front matter").is_err());
        assert!(parse("a: {x: 1}").is_err());
        assert!(parse("a: 3").is_err());
        assert!(parse("a: |\n  text").is_err());
    }
}
