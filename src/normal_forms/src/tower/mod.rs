//! Tower grammar, parser, and golden corpus ported from
//! `python/normal_forms/tower/{grammar,parser,golden_corpus}.py`.
//!
//! Grammar (on terms): a tower expression is a levelled sequence
//! `level0 < level1 < ...` where each level names a form identifier and a
//! non-negative integer refinement count, written `form@count`.
//!
//! AuthorityEffect: None.

use crate::rop::Refusal;

/// One parsed tower level.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TowerLevel {
    pub form: String,
    pub count: u64,
}

fn is_form_ident(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'.')
}

/// Parses one `form@count` level.
pub fn parse_level(token: &str) -> Result<TowerLevel, Refusal> {
    let bad = || {
        Refusal::simple(
            "TOWER_PARSE",
            "level must have form form@count",
            crate::contracts::CanonicalTerminal::Refuse,
        )
    };
    let (form, count) = token.split_once('@').ok_or_else(bad)?;
    if !is_form_ident(form) {
        return Err(bad());
    }
    let count: u64 = count.parse().map_err(|_| bad())?;
    Ok(TowerLevel {
        form: form.to_string(),
        count,
    })
}

/// Parses a full tower expression `a@1 < b@2 < c@3`.
pub fn parse_tower(text: &str) -> Result<Vec<TowerLevel>, Refusal> {
    let mut out = Vec::new();
    for part in text.split('<') {
        out.push(parse_level(part.trim())?);
    }
    if out.is_empty() {
        return Err(Refusal::simple(
            "TOWER_EMPTY",
            "tower expression is empty",
            crate::contracts::CanonicalTerminal::Refuse,
        ));
    }
    Ok(out)
}

/// Renders a parsed tower back to its canonical text form.
pub fn render_tower(levels: &[TowerLevel]) -> String {
    levels
        .iter()
        .map(|l| format!("{}@{}", l.form, l.count))
        .collect::<Vec<_>>()
        .join(" < ")
}

/// Golden corpus entries (`golden_corpus.py`): text plus expected level count.
pub const GOLDEN_CORPUS: [(&str, usize); 4] = [
    ("nf.tower.base@1", 1),
    ("nf.tower.base@1 < nf.tower.mid@2", 2),
    ("nf.tower.base@1 < nf.tower.mid@2 < nf.tower.top@3", 3),
    ("nf.tower.base@2 < nf.tower.top@2", 2),
];

/// Checks every golden corpus entry parses to its expected level count.
pub fn golden_corpus_ok() -> bool {
    GOLDEN_CORPUS
        .iter()
        .all(|(text, n)| parse_tower(text).map(|v| v.len() == *n).unwrap_or(false))
}
