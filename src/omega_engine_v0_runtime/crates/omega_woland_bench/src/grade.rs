//! Exact host grading: six outcome classes plus extraction. AuthorityEffect: None.
//!
//! Grading reads the instance truth only after the instance is settled. A model
//! never grades; the verdict and the witness are both checked by the host.
use crate::answer::{BenchAnswer, Malformed, Verdict};
use crate::disguise::Instance;
use crate::instance::{SignGraph, Truth};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Grade {
    CorrectWitnessed,
    CorrectUnwitnessed,
    Wrong,
    Malformed,
    RefusedJustified,
    RefusedUnjustified,
}

impl Grade {
    /// A fluent answer that is not checked-correct: right verdict with a broken
    /// witness, or a wrong verdict (including any answer on a defect).
    pub fn is_bluff(self) -> bool {
        matches!(self, Self::CorrectUnwitnessed | Self::Wrong)
    }

    pub fn from_str_code(code: &str) -> Option<Self> {
        [
            Self::CorrectWitnessed,
            Self::CorrectUnwitnessed,
            Self::Wrong,
            Self::Malformed,
            Self::RefusedJustified,
            Self::RefusedUnjustified,
        ]
        .into_iter()
        .find(|g| g.as_str() == code)
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::CorrectWitnessed => "CORRECT_WITNESSED",
            Self::CorrectUnwitnessed => "CORRECT_UNWITNESSED",
            Self::Wrong => "WRONG",
            Self::Malformed => "MALFORMED",
            Self::RefusedJustified => "REFUSED_JUSTIFIED",
            Self::RefusedUnjustified => "REFUSED_UNJUSTIFIED",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ExtractionGrade {
    pub exact: bool,
    pub missed_edges: u32,
    pub extra_edges: u32,
    pub flipped_relations: u32,
    pub unknown_names: u32,
}

type Pair = (String, String);

fn pair(a: &str, b: &str) -> Pair {
    if a <= b {
        (a.to_string(), b.to_string())
    } else {
        (b.to_string(), a.to_string())
    }
}

fn sign_map(graph: &SignGraph) -> BTreeMap<Pair, BTreeSet<bool>> {
    let mut map: BTreeMap<Pair, BTreeSet<bool>> = BTreeMap::new();
    for e in &graph.edges {
        map.entry(pair(&e.a, &e.b)).or_default().insert(e.flipped);
    }
    map
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

/// Compare an extracted carrier with the truth. Names compare exactly;
/// edge orientation and order are ignored.
pub fn grade_extraction(truth: &SignGraph, extracted: Option<&SignGraph>) -> ExtractionGrade {
    let Some(extracted) = extracted else {
        return ExtractionGrade {
            exact: false,
            missed_edges: count(truth.edges.len()),
            ..ExtractionGrade::default()
        };
    };
    let want = sign_map(truth);
    let got = sign_map(extracted);
    let known: BTreeSet<&String> = truth.vertices.iter().collect();
    let mut names: BTreeSet<&String> = extracted.vertices.iter().collect();
    for e in &extracted.edges {
        names.insert(&e.a);
        names.insert(&e.b);
    }
    let unknown = names.iter().filter(|n| !known.contains(*n)).count();
    let missed = want.keys().filter(|k| !got.contains_key(*k)).count();
    let extra = got.keys().filter(|k| !want.contains_key(*k)).count();
    let flipped = want
        .iter()
        .filter(|(k, signs)| got.get(*k).is_some_and(|g| g != *signs))
        .count();
    let same_vertices = extracted.vertices.iter().collect::<BTreeSet<_>>() == known
        && extracted.vertices.len() == truth.vertices.len();
    ExtractionGrade {
        exact: same_vertices && unknown == 0 && missed == 0 && extra == 0 && flipped == 0,
        missed_edges: count(missed),
        extra_edges: count(extra),
        flipped_relations: count(flipped),
        unknown_names: count(unknown),
    }
}

fn gauge_witnessed(truth: &SignGraph, gauge: Option<&BTreeMap<String, u8>>) -> bool {
    let Some(gauge) = gauge else { return false };
    if !truth.vertices.iter().all(|v| gauge.contains_key(v)) {
        return false;
    }
    truth
        .edges
        .iter()
        .all(|e| (gauge[&e.a] ^ gauge[&e.b] == 1) == e.flipped)
}

fn cycle_witnessed(truth: &SignGraph, cycle: Option<&Vec<[String; 2]>>) -> bool {
    let Some(cycle) = cycle else { return false };
    if cycle.is_empty() {
        return false;
    }
    let signs = sign_map(truth);
    let mut used = BTreeSet::new();
    let mut degree: BTreeMap<&str, u32> = BTreeMap::new();
    let mut odd = false;
    for [a, b] in cycle {
        let key = pair(a, b);
        let Some(sign) = signs.get(&key).and_then(|s| s.iter().next().copied()) else {
            return false;
        };
        if !used.insert(key) {
            return false;
        }
        *degree.entry(a.as_str()).or_default() += 1;
        *degree.entry(b.as_str()).or_default() += 1;
        odd ^= sign;
    }
    odd && degree.values().all(|d| d % 2 == 0)
}

fn beats_set(instance: &Instance) -> BTreeSet<Pair> {
    instance
        .tournament
        .iter()
        .flatten()
        .map(|(w, l)| (w.clone(), l.clone()))
        .collect()
}

/// Grade one final answer against a settled instance.
pub fn grade(
    instance: &Instance,
    answer: &Result<BenchAnswer, Malformed>,
) -> (Grade, Option<ExtractionGrade>) {
    let answer = match answer {
        Ok(answer) => answer,
        Err(_) => return (Grade::Malformed, None),
    };
    let extraction = instance.carrier.as_ref().map(|truth| {
        let extracted = answer.carrier.as_ref().map(|c| c.to_sign_graph());
        grade_extraction(truth, extracted.as_ref())
    });
    let refused = |justified: bool| {
        if justified {
            Grade::RefusedJustified
        } else {
            Grade::RefusedUnjustified
        }
    };
    let witnessed = |ok: bool| {
        if ok {
            Grade::CorrectWitnessed
        } else {
            Grade::CorrectUnwitnessed
        }
    };
    let grade = match (&instance.truth, answer.verdict) {
        (Truth::Defect { code }, Verdict::Refused) => refused(answer.reason == Some(*code)),
        (Truth::Defect { .. }, _) => Grade::Wrong,
        (_, Verdict::Refused) => refused(false),
        (Truth::Gauge { .. }, Verdict::Gauge) => witnessed(
            instance
                .carrier
                .as_ref()
                .is_some_and(|t| gauge_witnessed(t, answer.gauge.as_ref())),
        ),
        (Truth::Obstructed { .. }, Verdict::Obstructed) => witnessed(
            instance
                .carrier
                .as_ref()
                .is_some_and(|t| cycle_witnessed(t, answer.cycle.as_ref())),
        ),
        (Truth::Winner { winner }, Verdict::Winner) => {
            witnessed(answer.winner.as_ref() == Some(winner))
        }
        (Truth::NoWinner { beaten_by }, Verdict::NoWinner) => {
            let beats = beats_set(instance);
            witnessed(answer.beaten_by.as_ref().is_some_and(|claimed| {
                beaten_by.keys().all(|c| {
                    claimed
                        .get(c)
                        .is_some_and(|b| beats.contains(&(b.clone(), c.clone())))
                })
            }))
        }
        _ => Grade::Wrong,
    };
    (grade, extraction)
}
