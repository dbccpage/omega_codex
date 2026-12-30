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

const NEGATIONS: [&str; 7] = ["not", "no", "never", "without", "cannot", "neither", "nor"];
const LIMITS: [&str; 7] = ["must", "only", "except", "unless", "always", "forbidden", "required"];

fn tokens(text: &str) -> Vec<String> {
    text.split_whitespace()
        .map(|w| w.trim_matches(|c: char| !c.is_alphanumeric() && c != '-' && c != '%').to_lowercase())
        .map(|w| w.trim_end_matches('-').replace('\u{2019}', "'"))
        .filter(|w| !w.is_empty())
        .collect()
}

/// Literal facts of a text: each number, and how often negations and limits
/// occur. This is a word check, so it misses facts stated in other ways and it
/// refuses a paraphrase such as "fourteen" for 14. Callers may add to it.
pub fn literal_demand(text: &str) -> Demand {
    let mut demand = Demand::new();
    for t in tokens(text) {
        let class = if t.chars().any(|c| c.is_ascii_digit()) {
            "number"
        } else if NEGATIONS.contains(&t.as_str()) || t.ends_with("n't") {
            "negation"
        } else if LIMITS.contains(&t.as_str()) {
            "limit"
        } else {
            continue;
        };
        // Negations are pooled so that "don't" may become "do not".
        let key = if class == "negation" { class.to_string() } else { format!("{class}:{t}") };
        let n = demand.get(&key).and_then(|v| v.parse::<u32>().ok()).unwrap_or(0) + 1;
        demand.insert(key, n.to_string());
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
