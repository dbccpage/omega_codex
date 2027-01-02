//! Turn one settled W failure into a proposed operand. AuthorityEffect: None.
use crate::answer::AnswerCarrier;
use crate::arms::{check_carrier, OperandText};
use crate::grade::{grade, ExtractionGrade, Grade};
use crate::host_solve::{host_solve, host_solve_independent};
use crate::manifest::{sha256_hex, KeyLine, PublicInstance};
use crate::runner::{FinalAnswer, RunOutcome};
use omega_epistemic_immune_system::anti_skill::{AntiSkillSpecV2, FailureClass};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const PRODUCER_ID: &str = "bench-miner-v1";
pub const SCOPE: &str = "omega_woland_bench:z2";
pub const HAND_OFF: &str = "Return the carrier and verdict; the host computes the witness.";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CandidateItem {
    pub operand: OperandText,
    pub producer: String,
    pub source_instance: String,
    pub source_triple: String,
    pub source_grade_record: String,
    pub spec: AntiSkillSpecV2,
    /// Set by `reproduce_twice`; admission requires it.
    pub reproduced: bool,
}

fn model_carrier(outcome: &RunOutcome) -> Option<&AnswerCarrier> {
    match &outcome.model_answer {
        Some(FinalAnswer::Answer(a)) => a.carrier.as_ref(),
        _ => None,
    }
}

fn key_pair(a: &str, b: &str) -> (String, String) {
    if a <= b { (a.into(), b.into()) } else { (b.into(), a.into()) }
}

/// The relation words of this disguise that the model misread: a flipped pair
/// read as same names the flipped word, and the reverse. With no misread
/// relation (only missed, extra or unknown pairs), both words are the cue.
fn misread_words(instance: &PublicInstance, key: &KeyLine, carrier: &AnswerCarrier) -> Vec<&'static str> {
    let Some((same, flipped)) = instance.disguise.relation_words() else { return Vec::new() };
    let Some(truth) = &key.instance.carrier else { return Vec::new() };
    let want: BTreeMap<(String, String), bool> = truth.edges.iter().map(|e| (key_pair(&e.a, &e.b), e.flipped)).collect();
    let mut words = BTreeSet::new();
    for e in carrier.to_sign_graph().edges {
        if let Some(t) = want.get(&key_pair(&e.a, &e.b)) {
            if *t != e.flipped {
                words.insert(if *t { flipped } else { same });
            }
        }
    }
    if words.is_empty() {
        words.insert(same);
        words.insert(flipped);
    }
    words.into_iter().collect()
}

pub(crate) fn cue_pattern(words: &[&str]) -> String {
    let alternatives: Vec<String> = words.iter().map(|w| regex::escape(w)).collect();
    format!(r"(?i)\b(?:{})\b", alternatives.join("|"))
}

/// Mine only a settled W triple whose grade is not checked-correct and whose
/// extracted carrier is not exact.
pub fn mine(
    instance: &PublicInstance,
    key: &KeyLine,
    outcome: &RunOutcome,
    grade: Grade,
    extraction: Option<&ExtractionGrade>,
    grade_record_sha256: &str,
    epoch: u64,
) -> Option<CandidateItem> {
    if !outcome.arm.is_woland() || grade == Grade::CorrectWitnessed {
        return None;
    }
    let extraction = extraction.filter(|x| !x.exact)?;
    let carrier = model_carrier(outcome)?;
    let words = misread_words(instance, key, carrier);
    if words.is_empty() {
        return None;
    }
    let (same, flipped) = instance.disguise.relation_words()?;
    let mut rules = Vec::new();
    if extraction.missed_edges > 0 {
        rules.push("- List every stated pair; do not skip any.".to_string());
    }
    if extraction.extra_edges > 0 {
        rules.push("- List only the pairs the text states; do not add pairs.".to_string());
    }
    if extraction.flipped_relations > 0 {
        rules.push(format!("- In this wording \"{flipped}\" means flipped and \"{same}\" means same."));
    }
    if extraction.unknown_names > 0 {
        rules.push("- Copy names exactly as written in the list; do not invent names.".to_string());
    }
    let quoted: Vec<String> = words.iter().map(|w| format!("\"{w}\"")).collect();
    let text = format!(
        "Obstruction signature: Z2 sign consistency; the only obstruction is a closed loop with an odd number of flipped pairs (a cycle class).\nRecognition cue: the words {}.\nExtraction rules:\n{}\n{HAND_OFF}",
        quoted.join(", "),
        rules.join("\n")
    );
    let id = format!("op-{}", &sha256_hex(text.as_bytes())[..16]);
    let pattern = cue_pattern(&words);
    let spec = AntiSkillSpecV2::propose(
        pattern.clone(),
        FailureClass::StructuralNonFit,
        SCOPE,
        format!("misread of {} relation words; operand {id}", instance.disguise.as_str()),
        epoch,
    );
    Some(CandidateItem {
        operand: OperandText { id, text, cue_pattern: pattern },
        producer: PRODUCER_ID.into(),
        source_instance: instance.id.clone(),
        source_triple: outcome.triple.clone(),
        source_grade_record: grade_record_sha256.into(),
        spec,
        reproduced: false,
    })
}

/// The recorded failure grade is reproduced by both host solvers on the
/// model's carrier, graded against the settled key.
pub fn reproduce_twice(instance: &PublicInstance, key: &KeyLine, outcome: &RunOutcome, recorded: Grade) -> bool {
    let Some(carrier) = model_carrier(outcome) else { return false };
    let Ok(graph) = check_carrier(&instance.text, carrier) else { return false };
    let graded = |answer| grade(&key.instance, &Ok(answer)).0;
    match (host_solve(&graph), host_solve_independent(&graph)) {
        (Ok(a), Ok(b)) => {
            a.verdict() == b.verdict()
                && graded(a.to_answer(Some(&graph))) == recorded
                && graded(b.to_answer(Some(&graph))) == recorded
        }
        _ => false,
    }
}
