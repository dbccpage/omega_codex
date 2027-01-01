//! The clause-restart carrier (slice S2).
//!
//! AuthorityEffect: None. Exact rational arithmetic only; this file has no
//! floating-point token and no float literal.
//!
//! The current carrier ([`crate::quantum::exact_state`]) slices the whole text
//! into at most 16 consecutive word slices, so repeating the text changes the
//! slices and the absolute word positions. The clause-restart carrier does this
//! instead:
//!
//! 1. take the clauses of the text: the operads leaves
//!    (`operads.tree.leaves`, with `start_byte`, `end_byte` and `text`) when
//!    they match the text byte for byte, otherwise its non-blank lines;
//! 2. call `observe_counts(clause, DEFAULT_DIM, FIELD)` on each clause, so word
//!    positions restart at 0 in every clause;
//! 3. give every returned `(v, t)` the weight `t / T`, `T` the sum of `t` over
//!    all clauses;
//! 4. call `ExactState::from_weighted` on the parts.
//!
//! Both functions are called in place; nothing is copied. Two exact properties
//! follow: the state is a mixture over clauses, so it is the same state for k
//! identical copies of the clauses (repetition-invariant) and the same state
//! for any order of the clauses (clause-order-invariant).
//!
//! Also here: the duplicate-clause witness (pairs of clauses whose density
//! operators are equal, Hilbert-Schmidt distance exactly 0), the per-clause
//! overlap table, and `1 / purity` shown as "distinct content".

use crate::quantum::exact::{self, ExactState};
use crate::quantum::{FIELD, RENYI_FRACTION_BITS};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use omega_engines::quantum::prompt_density::{observe_counts, DEFAULT_DIM};
use omega_number_theory::Rational;
use serde_json::{json, Value};

/// Largest clause count for which the per-clause overlap table is written.
pub const TABLE_MAX_CLAUSES: usize = 16;

pub const RESTART_CARRIER: &str = "Clause-restart carrier: the text is cut into clauses (the \
catalogue's clause leaves when they match the text, otherwise its non-blank lines); every clause \
is read on its own, so word positions restart at 0 in each clause; rho is the mixture of all the \
clauses' slices weighted by their share of the words. Repeating the clauses k times gives the \
same rho, and so does reordering them. It is still a representation of the words, not of their \
meaning.";

/// Shown in place of a number when there is nothing to read.
pub const NO_CLAUSES_TEXT: &str = "no clauses";

/// Integer count vectors of one clause (up to 16 slices) with token counts.
pub type Counts = Vec<(Vec<u32>, usize)>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clause {
    pub id: String,
    pub start_byte: usize,
    pub end_byte: usize,
    pub text: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClauseSource {
    OperadsLeaves,
    Lines,
}

impl ClauseSource {
    pub fn name(self) -> &'static str {
        match self {
            ClauseSource::OperadsLeaves => "operads_leaves",
            ClauseSource::Lines => "lines",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Clauses {
    pub source: ClauseSource,
    /// Why mined leaves were not used, when they were offered and refused.
    pub fallback_reason: Option<String>,
    pub items: Vec<Clause>,
}

/// The operads leaves, when every one matches `text` byte for byte, they are
/// in order without overlap, and nothing but whitespace lies between them. `Err` says what failed.
fn leaves_of(text: &str, operads: &Value) -> Result<Vec<Clause>, String> {
    let leaves = operads["tree"]["leaves"]
        .as_array()
        .ok_or_else(|| "operads.tree.leaves is missing".to_owned())?;
    let mut out = Vec::with_capacity(leaves.len());
    let mut cursor = 0usize;
    for (n, leaf) in leaves.iter().enumerate() {
        let id = leaf["id"]
            .as_str()
            .map_or_else(|| format!("c{n}"), str::to_owned);
        let (Some(start), Some(end)) = (
            leaf["start_byte"].as_u64().map(|v| v as usize),
            leaf["end_byte"].as_u64().map(|v| v as usize),
        ) else {
            return Err(format!("leaf {id} has no byte span"));
        };
        let fits = start >= cursor
            && start <= end
            && end <= text.len()
            && text.is_char_boundary(start)
            && text.is_char_boundary(end)
            && leaf["text"].as_str() == Some(&text[start..end]);
        if !fits {
            return Err(format!("leaf {id} does not match the text bytes it claims"));
        }
        if !text[cursor..start].trim().is_empty() {
            return Err(format!("words before leaf {id} belong to no leaf"));
        }
        cursor = end;
        out.push(Clause {
            id,
            start_byte: start,
            end_byte: end,
            text: text[start..end].to_owned(),
        });
    }
    if !text[cursor..].trim().is_empty() {
        return Err("words after the last leaf belong to no leaf".to_owned());
    }
    Ok(out)
}

/// Non-blank lines, with their byte spans.
pub fn lines_of(text: &str) -> Vec<Clause> {
    let mut out = Vec::new();
    let mut start = 0usize;
    for piece in text.split_inclusive('\n') {
        let end = start + piece.len();
        let line = piece.trim_end_matches(['\n', '\r']);
        if !line.trim().is_empty() {
            out.push(Clause {
                id: format!("l{}", out.len()),
                start_byte: start,
                end_byte: start + line.len(),
                text: line.to_owned(),
            });
        }
        start = end;
    }
    out
}

/// The clauses of `text`: mined leaves when offered and valid, else lines.
pub fn clauses_of(text: &str, operads: Option<&Value>) -> Clauses {
    match operads.map(|o| leaves_of(text, o)) {
        Some(Ok(items)) => Clauses {
            source: ClauseSource::OperadsLeaves,
            fallback_reason: None,
            items,
        },
        Some(Err(why)) => Clauses {
            source: ClauseSource::Lines,
            fallback_reason: Some(why),
            items: lines_of(text),
        },
        None => Clauses {
            source: ClauseSource::Lines,
            fallback_reason: None,
            items: lines_of(text),
        },
    }
}

/// Exactly `ExactState::from_weighted` over every `(v, t)` of every clause with
/// weight `t / T`. `None` when there is nothing to weigh (no clause, no token)
/// or `from_weighted` refuses.
pub fn restart_state(counts: &[Counts]) -> Option<ExactState> {
    let total: usize = counts.iter().flatten().map(|(_, t)| *t).sum();
    if total == 0 {
        return None;
    }
    let parts: Vec<(Rational, Vec<u32>)> = counts
        .iter()
        .flatten()
        .map(|(v, t)| {
            (
                Rational::new(BigInt::from(*t), BigInt::from(total)),
                v.clone(),
            )
        })
        .collect();
    ExactState::from_weighted(parts)
}

/// `1 / x` for a positive rational.
pub fn reciprocal(x: &Rational) -> Option<Rational> {
    (!x.is_zero()).then(|| Rational::from_integer(BigInt::one()) / x.clone())
}

/// The restart reading of one text.
#[derive(Debug, Clone)]
pub struct Restart {
    pub clauses: Clauses,
    /// Whitespace tokens over the observed clauses.
    pub tokens: usize,
    pub purity: Option<Rational>,
    pub state: Option<ExactState>,
    /// Unordered pairs of clauses whose density operators are equal.
    pub duplicate_pairs: u64,
    /// The JSON shown to the user and written to the run record.
    pub value: Value,
}

fn pairs_of(n: u64) -> u64 {
    n * n.saturating_sub(1) / 2
}

/// Read `text` on the clause-restart carrier. `operads` is the mined value for
/// this same text, when there is one.
pub fn read(text: &str, operads: Option<&Value>) -> Restart {
    let clauses = clauses_of(text, operads);
    let counts: Vec<Counts> = clauses
        .items
        .iter()
        .map(|c| observe_counts(c.text.as_bytes(), DEFAULT_DIM, FIELD))
        .collect();
    let tokens: usize = counts.iter().flatten().map(|(_, t)| *t).sum();
    let states: Vec<Option<ExactState>> = counts
        .iter()
        .map(|c| ExactState::from_counts(c))
        .collect();
    let state = restart_state(&counts);
    let meta = json!({
        "carrier": RESTART_CARRIER,
        "clause_source": clauses.source.name(),
        "fallback_reason": clauses.fallback_reason,
        "clause_count": clauses.items.len(),
        "clauses_observed": states.iter().filter(|s| s.is_some()).count(),
        "tokens": tokens,
    });
    let Some(purity) = state.as_ref().map(ExactState::purity) else {
        let mut v = meta;
        v["status"] = json!("NO_CLAUSES");
        v["display"] = json!(NO_CLAUSES_TEXT);
        v["reason"] = json!(
            "no clause could be read (the text has no clauses with words, or it is outside the \
             observable limits); no purity, distinct-content or duplicate reading exists, which \
             is not the same as 0"
        );
        return Restart {
            clauses,
            tokens,
            purity: None,
            state: None,
            duplicate_pairs: 0,
            value: v,
        };
    };

    // Duplicate-clause witness: group clauses whose density operators are equal.
    let mut groups: Vec<Vec<usize>> = Vec::new();
    for (i, st) in states.iter().enumerate() {
        let Some(st) = st else { continue };
        let home = groups.iter().position(|g| {
            let j = g[0];
            counts[i] == counts[j]
                || states[j]
                    .as_ref()
                    .and_then(|other| st.hs_distance_sq(other))
                    .is_some_and(|d| d.is_zero())
        });
        match home {
            Some(g) => groups[g].push(i),
            None => groups.push(vec![i]),
        }
    }
    let duplicate_pairs: u64 = groups.iter().map(|g| pairs_of(g.len() as u64)).sum();
    let duplicate_groups: Vec<Value> = groups
        .iter()
        .filter(|g| g.len() > 1)
        .map(|g| {
            json!({
                "size": g.len(),
                "pairs": pairs_of(g.len() as u64),
                "clauses": g.iter().map(|i| clauses.items[*i].id.clone()).collect::<Vec<_>>(),
            })
        })
        .collect();

    // Per-clause overlap table, for few enough clauses.
    let observed: Vec<usize> = (0..states.len()).filter(|i| states[*i].is_some()).collect();
    let table = if observed.len() > TABLE_MAX_CLAUSES {
        json!({
            "status": "WITHHELD",
            "reason": format!(
                "{} clauses are more than the {TABLE_MAX_CLAUSES} a table is written for; the \
                 purity and the duplicate count above are still exact",
                observed.len()
            ),
        })
    } else {
        let mut rows = Vec::new();
        for (a, &i) in observed.iter().enumerate() {
            for &j in &observed[a + 1..] {
                let (Some(x), Some(y)) = (states[i].as_ref(), states[j].as_ref()) else {
                    continue;
                };
                let (Some(overlap), Some(distance)) = (x.overlap(y), x.hs_distance_sq(y)) else {
                    continue;
                };
                rows.push(json!({
                    "a": clauses.items[i].id,
                    "b": clauses.items[j].id,
                    "overlap": exact::value(&overlap),
                    "hs_distance_squared": exact::value(&distance),
                    "equal_operators": distance.is_zero(),
                }));
            }
        }
        json!({
            "status": "OBSERVED",
            "clauses": observed.iter().map(|i| {
                let p = states[*i].as_ref().map(ExactState::purity);
                json!({
                    "id": clauses.items[*i].id,
                    "text": clauses.items[*i].text,
                    "purity": p.as_ref().map(exact::value),
                })
            }).collect::<Vec<_>>(),
            "pairs": rows,
        })
    };

    let distinct = reciprocal(&purity);
    let renyi = exact::log2_enclosure(&purity, RENYI_FRACTION_BITS).map(|(lo, hi)| {
        json!({
            "lower": exact::value(&-hi),
            "upper": exact::value(&-lo),
            "certified": true,
            "fraction_bits": RENYI_FRACTION_BITS,
        })
    });
    let mut v = meta;
    v["status"] = json!("OBSERVED");
    v["purity"] = exact::value(&purity);
    v["distinct_content"] = distinct.as_ref().map_or(Value::Null, exact::value);
    v["distinct_content_note"] = json!(
        "1 / purity: how many mutually distinguishable clause-slices the text carries on this \
         carrier. A count of distinct things said, not a score of how good they are."
    );
    v["renyi2_bits_interval"] = renyi.unwrap_or(Value::Null);
    v["duplicates"] = json!({
        "pairs": duplicate_pairs,
        "groups": duplicate_groups,
        "witness": "unordered pairs of clauses whose density operators are equal (Hilbert-Schmidt distance exactly 0). 0 means none were found, not that no clause repeats an idea in other words.",
    });
    v["table"] = table;
    Restart {
        clauses,
        tokens,
        purity: Some(purity),
        state,
        duplicate_pairs,
        value: v,
    }
}
