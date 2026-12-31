//! What the Symbol Game stage does with a QUIP: ask, recheck or proceed.

use super::ask::{best_question, Question, QuestionScore};
use super::conflict::ClaimGroups;
use super::state::QuipState;
use super::QuipRefusal;

/// None of these accepts an answer. `Proceed` only means that this stage has
/// no question to ask and no broken chain to report.
#[derive(Clone, Debug, PartialEq)]
pub enum QuipRoute {
    Recheck(Vec<Vec<usize>>),
    Ask(QuestionScore),
    Proceed,
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuipReport {
    pub entropy_bits: f64,
    pub frequency_entropy_bits: f64,
    pub diagonal_entropy_bits: f64,
    pub route: QuipRoute,
    pub authority_effect: Option<()>,
}

/// A broken chain comes first: its verdicts disagree with each other, so an
/// entropy built on them would not mean anything.
pub fn assess(state: &QuipState, groups: &ClaimGroups, questions: &[Question]) -> Result<QuipReport, QuipRefusal> {
    if groups.group.len() != state.weights().len() {
        return Err(QuipRefusal::BadPair("groups and readings differ in number"));
    }
    let route = if !groups.broken_chains.is_empty() {
        QuipRoute::Recheck(groups.broken_chains.clone())
    } else {
        best_question(state, questions)?.map_or(QuipRoute::Proceed, QuipRoute::Ask)
    };
    Ok(QuipReport {
        entropy_bits: state.entropy_bits(),
        frequency_entropy_bits: state.frequency_entropy_bits(),
        diagonal_entropy_bits: state.diagonal_entropy_bits(),
        route,
        authority_effect: None,
    })
}
