//! Multi-level compression that refuses to lose a protected fact.
//!
//! `symbol_wire::renormalize` keeps `key=value` lines. Free text needs facts
//! read out of the prose first, and a record of which level lost what.

use super::QuipRefusal;
use crate::symbol_wire::Demand;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LevelRecord {
    pub words: usize,
    /// Protected facts still readable at this level.
    pub kept: usize,
}

const NEGATIONS: [&str; 7] = ["not", "no", "never", "without", "neither", "nor", "none"];
const LIMITS: [&str; 7] = ["must", "only", "except", "unless", "always", "forbidden", "required"];
/// The only words a protected statement may lose.
const FILLER: [&str; 5] = ["a", "an", "the", "please", "kindly"];

/// Lower-case words, with `n't` and `cannot` written out as `not`.
fn words(statement: &str) -> Vec<String> {
    let mut out = Vec::new();
    for raw in statement.split_whitespace() {
        let w = raw.to_lowercase().replace('\u{2019}', "'");
        let w = w.trim_matches(|c: char| matches!(c, ',' | ':' | '"' | '\'' | '(' | ')' | '[' | ']'));
        let split = match w {
            "cannot" | "can't" => Some("can"),
            "won't" => Some("will"),
            "shan't" => Some("shall"),
            _ => w.strip_suffix("n't"),
        };
        if let Some(verb) = split {
            out.push(verb.to_string());
            out.push("not".to_string());
        } else if !w.is_empty() && !FILLER.contains(&w) {
            out.push(w.to_string());
        }
    }
    out
}

/// Statements end at a line break, or at `.`, `;`, `!` or `?` before a space.
fn statements(text: &str) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    for line in text.lines() {
        let mut current = String::new();
        for token in line.split_whitespace() {
            let bare = token.trim_end_matches(|c: char| matches!(c, '.' | ';' | '!' | '?' | '"' | ')'));
            let ends = token[bare.len()..].contains(['.', ';', '!', '?']);
            current.push_str(if ends { bare } else { token });
            current.push(' ');
            if ends {
                out.push(words(&current));
                current.clear();
            }
        }
        out.push(words(&current));
    }
    out.retain(|s| !s.is_empty());
    out
}

/// Every statement that holds a number, a negation or a limit, in order, word
/// for word apart from [`FILLER`]. Keeping whole statements ties each negation
/// to what it negates: counts alone would let "do not publish 14, publish 27"
/// become its opposite.
///
/// This is a word check. It refuses harmless paraphrases, such as "fourteen"
/// for 14, and it does not protect a statement that has none of these words,
/// nor what a pronoun or a heading in a protected statement refers to.
pub fn literal_demand(text: &str) -> Demand {
    let kept: Vec<String> = statements(text)
        .into_iter()
        .filter(|s| {
            s.iter().any(|w| {
                w.chars().any(|c| c.is_ascii_digit()) || NEGATIONS.contains(&w.as_str()) || LIMITS.contains(&w.as_str())
            })
        })
        .map(|s| s.join(" "))
        .collect();
    let mut demand = Demand::new();
    // The count refuses an added statement, such as a later "never mind".
    demand.insert("statements".into(), kept.len().to_string());
    for (i, s) in kept.into_iter().enumerate() {
        demand.insert(format!("statement:{:03}", i + 1), s);
    }
    demand
}

/// Check a chain of ever shorter texts against `demand`.
///
/// `read` extracts facts from a text. A level that fails to give a demanded
/// value back is refused, and so is a level that is longer than the one before.
pub fn renormalize_levels(
    levels: &[&str],
    demand: &Demand,
    read: impl Fn(&str) -> Demand,
) -> Result<Vec<LevelRecord>, QuipRefusal> {
    let mut out: Vec<LevelRecord> = Vec::with_capacity(levels.len());
    for (level, text) in levels.iter().enumerate() {
        let words = text.split_whitespace().count();
        if words == 0 {
            return Err(QuipRefusal::BadText("empty level"));
        }
        if out.last().is_some_and(|prev| words > prev.words) {
            return Err(QuipRefusal::BadText("a level grew"));
        }
        let got = read(text);
        let facts: Vec<String> = demand.iter().filter(|(k, v)| got.get(*k) != Some(*v)).map(|(k, _)| k.clone()).collect();
        if !facts.is_empty() {
            return Err(QuipRefusal::LostFacts { level, facts });
        }
        out.push(LevelRecord { words, kept: demand.len() });
    }
    Ok(out)
}
