//! Prompt texts for each arm and the host's keyless carrier check.
//!
//! AuthorityEffect: None. Prompts carry the instance text only; nothing from
//! the sealed key reaches a model.
use crate::answer::{AnswerCarrier, Relation, ANSWER_SCHEMA_TEXT};
use crate::instance::{SignGraph, MAX_VERTICES};
use crate::manifest::PublicInstance;
use std::collections::{BTreeMap, BTreeSet};

/// The PFP objective for every bench turn (no code fences: PFP refuses them).
pub const SYSTEM_TEXT: &str = "You solve one finite task stated in plain language. Read it carefully, use the names exactly as written, and answer in the requested JSON form. If the task text itself is defective, refuse with the matching reason instead of guessing.";

pub const CHECKER_ID: &str = "omega-woland-bench-v1";

/// A host-written operand slotted into a W prompt (Task 7 fills these).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct OperandText {
    pub id: String,
    pub text: String,
    pub cue_pattern: String,
}

/// Plain arm: the model gives the verdict and the witness itself.
pub fn plain_prompt(instance: &PublicInstance) -> String {
    format!(
        "{}\n\nDecide the task and give the full witness yourself (the gauge, the loop, the winner, or the beaten_by map).\n\n{}",
        instance.text, ANSWER_SCHEMA_TEXT
    )
}

/// W arm: the model extracts the carrier and verdict; the host computes the witness.
pub fn extract_prompt(instance: &PublicInstance, operands: &[OperandText]) -> String {
    let mut out = format!(
        "{}\n\nRead the task into its carrier: every name in the list, and every stated pair with its relation. Give the carrier and your verdict. The host computes the witness from your carrier, so you may leave out \"gauge\" and \"cycle\".",
        instance.text
    );
    for op in operands {
        out.push_str(&format!("\n\n<<operand id={}>>\n{}\n<</operand>>", op.id, op.text));
    }
    out.push_str("\n\n");
    out.push_str(ANSWER_SCHEMA_TEXT);
    out
}

fn occurs_as_word(text: &str, name: &str) -> bool {
    if name.is_empty() {
        return false;
    }
    text.match_indices(name).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        !before.is_some_and(char::is_alphanumeric) && !after.is_some_and(char::is_alphanumeric)
    })
}

/// Keyless check of a model carrier against the instance text. Returns the
/// sign graph, or every issue found (each becomes one line of repair guidance).
/// A pair stated both ways passes here: it is the host's CONTRADICTORY_SIGN
/// refusal, not an extraction error.
pub fn check_carrier(text: &str, carrier: &AnswerCarrier) -> Result<SignGraph, Vec<String>> {
    let mut issues = Vec::new();
    if carrier.vertices.is_empty() {
        issues.push("the carrier lists no names".to_string());
    }
    if carrier.vertices.len() > MAX_VERTICES as usize {
        issues.push(format!("the carrier lists {} names; at most {MAX_VERTICES} are allowed", carrier.vertices.len()));
    }
    let mut seen = BTreeSet::new();
    for v in &carrier.vertices {
        if !seen.insert(v.as_str()) {
            issues.push(format!("name {v:?} is listed twice"));
        }
    }
    let mut names: BTreeSet<&str> = carrier.vertices.iter().map(String::as_str).collect();
    for e in &carrier.edges {
        names.insert(&e.a);
        names.insert(&e.b);
    }
    for n in &names {
        if !occurs_as_word(text, n) {
            issues.push(format!("name {n:?} does not occur in the task text"));
        }
    }
    let mut pairs: BTreeMap<(&str, &str), BTreeSet<bool>> = BTreeMap::new();
    for e in &carrier.edges {
        if e.a == e.b {
            issues.push(format!("pair {:?}-{:?} joins a name to itself", e.a, e.b));
            continue;
        }
        let key = if e.a <= e.b { (e.a.as_str(), e.b.as_str()) } else { (e.b.as_str(), e.a.as_str()) };
        if !pairs.entry(key).or_default().insert(e.relation == Relation::Flipped) {
            issues.push(format!("pair {:?}-{:?} is listed twice with the same relation", key.0, key.1));
        }
    }
    if issues.is_empty() {
        Ok(carrier.to_sign_graph())
    } else {
        Err(issues)
    }
}
