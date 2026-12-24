//! Round state, canonical order-independent identity, consolidation custody,
//! portfolio/mutagen validation, and 2-round sanctuary.
//!
//! Ported from `experiments/nvidia/omega_engine/{state.py, archive.py, consolidator.py}`.
//! AuthorityEffect is always None.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub const MAX_FIELD_BYTES: usize = 200_000;
pub const MAX_ITEMS: usize = 10_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Mutagen {
    AlienSubstrate,
    SingleRuleCoupling,
    Sparsity,
    ParameterShift,
    SubstrateSwap,
    Negation,
    CompositionSwap,
}

impl Mutagen {
    pub fn as_str(self) -> &'static str {
        match self {
            Mutagen::AlienSubstrate => "alien_substrate",
            Mutagen::SingleRuleCoupling => "single_rule_coupling",
            Mutagen::Sparsity => "sparsity",
            Mutagen::ParameterShift => "parameter_shift",
            Mutagen::SubstrateSwap => "substrate_swap",
            Mutagen::Negation => "negation",
            Mutagen::CompositionSwap => "composition_swap",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, DomainRefusal> {
        match raw.trim() {
            "alien_substrate" => Ok(Mutagen::AlienSubstrate),
            "single_rule_coupling" => Ok(Mutagen::SingleRuleCoupling),
            "sparsity" => Ok(Mutagen::Sparsity),
            "parameter_shift" => Ok(Mutagen::ParameterShift),
            "substrate_swap" => Ok(Mutagen::SubstrateSwap),
            "negation" => Ok(Mutagen::Negation),
            "composition_swap" => Ok(Mutagen::CompositionSwap),
            other => Err(DomainRefusal::UnknownMutagen(other.to_string())),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operon {
    pub id: String,
    pub text: String,
    pub source: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeadEnd {
    pub id: String,
    pub text: String,
    pub reason: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AntibodyRule {
    pub id: String,
    pub definition: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Portfolio {
    pub alien_wildcard: Option<String>,
    pub coupler: Option<String>,
    pub boundary_anchor: Option<String>,
}

impl Portfolio {
    pub fn slots(&self) -> [(&'static str, Option<&str>); 3] {
        [
            ("alien_wildcard", self.alien_wildcard.as_deref()),
            ("coupler", self.coupler.as_deref()),
            ("boundary_anchor", self.boundary_anchor.as_deref()),
        ]
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Budget {
    pub max_calls: u64,
    pub max_cost_units: u64,
    pub spent_calls: u64,
    pub spent_cost_units: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SanctuaryEntry {
    pub idea_id: String,
    pub entered_round: u64,
    pub text: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundState {
    pub round_id: u64,
    pub prompt: String,
    pub operons: Vec<Operon>,
    pub dead_ends: Vec<DeadEnd>,
    pub antibodies: Vec<AntibodyRule>,
    pub portfolio: Portfolio,
    pub budget: Budget,
    pub mutagens: Vec<Mutagen>,
    pub sanctuary: Vec<SanctuaryEntry>,
    pub stage_antibodies: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DomainRefusal {
    EmptyField(&'static str),
    InputTooLarge(&'static str),
    BareAntibodyDefinition(String),
    BareAbReference(String),
    DuplicateId(String),
    PortfolioUnknownOperon(String),
    PortfolioDuplicate(String),
    BudgetExceeded,
    DuplicateMutagen(Mutagen),
    UnknownMutagen(String),
    SanctuaryRound(String),
    RoundNotAdvanced {
        prev: u64,
        next: u64,
    },
    AntibodyCapExceeded {
        stage: String,
        count: usize,
        cap: usize,
    },
    DuplicateDeadEnd(String),
    DuplicateOperon(String),
    AntibodyRedefined(String),
    OperonRedefined(String),
    SanctuaryRedefined(String),
    VerifiedRecordDiscarded(String),
    DeadEndDiscarded(String),
    BudgetNotMonotone,
}

impl DomainRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            DomainRefusal::EmptyField(_) => "EMPTY_FIELD",
            DomainRefusal::InputTooLarge(_) => "INPUT_TOO_LARGE",
            DomainRefusal::BareAntibodyDefinition(_) => "BARE_ANTIBODY_DEFINITION",
            DomainRefusal::BareAbReference(_) => "BARE_AB_REFERENCE",
            DomainRefusal::DuplicateId(_) => "DUPLICATE_ID",
            DomainRefusal::PortfolioUnknownOperon(_) => "PORTFOLIO_UNKNOWN_OPERON",
            DomainRefusal::PortfolioDuplicate(_) => "PORTFOLIO_DUPLICATE",
            DomainRefusal::BudgetExceeded => "BUDGET_EXCEEDED",
            DomainRefusal::DuplicateMutagen(_) => "DUPLICATE_MUTAGEN",
            DomainRefusal::UnknownMutagen(_) => "UNKNOWN_MUTAGEN",
            DomainRefusal::SanctuaryRound(_) => "SANCTUARY_ROUND",
            DomainRefusal::RoundNotAdvanced { .. } => "ROUND_NOT_ADVANCED",
            DomainRefusal::AntibodyCapExceeded { .. } => "ANTIBODY_CAP_EXCEEDED",
            DomainRefusal::DuplicateDeadEnd(_) => "DUPLICATE_DEAD_END",
            DomainRefusal::DuplicateOperon(_) => "DUPLICATE_OPERON",
            DomainRefusal::AntibodyRedefined(_) => "ANTIBODY_REDEFINED",
            DomainRefusal::OperonRedefined(_) => "OPERON_REDEFINED",
            DomainRefusal::SanctuaryRedefined(_) => "SANCTUARY_REDEFINED",
            DomainRefusal::VerifiedRecordDiscarded(_) => "VERIFIED_RECORD_DISCARDED",
            DomainRefusal::DeadEndDiscarded(_) => "DEAD_END_DISCARDED",
            DomainRefusal::BudgetNotMonotone => "BUDGET_NOT_MONOTONE",
        }
    }
}

impl fmt::Display for DomainRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

fn check_str(value: &str, field: &'static str, nonempty: bool) -> Result<(), DomainRefusal> {
    if nonempty && value.trim().is_empty() {
        return Err(DomainRefusal::EmptyField(field));
    }
    if value.len() > MAX_FIELD_BYTES {
        return Err(DomainRefusal::InputTooLarge(field));
    }
    Ok(())
}

fn check_len(len: usize, field: &'static str) -> Result<(), DomainRefusal> {
    if len > MAX_ITEMS {
        return Err(DomainRefusal::InputTooLarge(field));
    }
    Ok(())
}

fn is_word_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Exact zero-dependency equivalent of Python `\bAB\d+\b`.
pub fn find_ab_refs(text: &str) -> Vec<&str> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i + 2 < n {
        if bytes[i] == b'A' && bytes[i + 1] == b'B' && bytes[i + 2].is_ascii_digit() {
            let prev_word = text[..i].chars().next_back().is_some_and(is_word_char);
            let mut j = i + 2;
            while j < n && bytes[j].is_ascii_digit() {
                j += 1;
            }
            let next_word = text[j..].chars().next().is_some_and(is_word_char);
            if !prev_word && !next_word {
                out.push(&text[i..j]);
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

pub fn is_bare_ab_id(text: &str) -> bool {
    let trimmed = text.trim();
    let Some(rest) = trimmed.strip_prefix("AB") else {
        return false;
    };
    !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
}

pub fn normalize_text(text: &str) -> String {
    text.split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .to_lowercase()
}

pub fn validate_portfolio(
    portfolio: &Portfolio,
    operon_ids: &BTreeSet<&str>,
) -> Result<(), DomainRefusal> {
    let mut seen = BTreeSet::new();
    for (slot, value) in portfolio.slots() {
        let Some(op_id) = value else {
            continue;
        };
        check_str(op_id, slot, true)?;
        if !operon_ids.contains(op_id) {
            return Err(DomainRefusal::PortfolioUnknownOperon(format!(
                "{slot} -> {op_id}"
            )));
        }
        if !seen.insert(op_id) {
            return Err(DomainRefusal::PortfolioDuplicate(op_id.to_string()));
        }
    }
    Ok(())
}

pub fn validate_mutagens(mutagens: &[Mutagen]) -> Result<(), DomainRefusal> {
    check_len(mutagens.len(), "mutagens")?;
    let mut seen = BTreeSet::new();
    for &m in mutagens {
        if !seen.insert(m) {
            return Err(DomainRefusal::DuplicateMutagen(m));
        }
    }
    Ok(())
}

pub fn validate_state(state: &RoundState) -> Result<(), DomainRefusal> {
    check_str(&state.prompt, "prompt", false)?;
    check_len(state.antibodies.len(), "antibodies")?;
    check_len(state.operons.len(), "operons")?;
    check_len(state.dead_ends.len(), "dead_ends")?;
    check_len(state.sanctuary.len(), "sanctuary")?;
    check_len(state.stage_antibodies.len(), "stage_antibodies")?;

    let mut all_ids = BTreeSet::new();
    let mut defined_ab = BTreeSet::new();
    for ab in &state.antibodies {
        check_str(&ab.id, "antibody.id", true)?;
        check_str(&ab.definition, "antibody.definition", true)?;
        if is_bare_ab_id(&ab.definition) {
            return Err(DomainRefusal::BareAntibodyDefinition(ab.id.clone()));
        }
        if !defined_ab.insert(ab.id.as_str()) || !all_ids.insert(ab.id.as_str()) {
            return Err(DomainRefusal::DuplicateId(ab.id.clone()));
        }
    }

    let mut operon_ids = BTreeSet::new();
    for op in &state.operons {
        check_str(&op.id, "operon.id", true)?;
        check_str(&op.text, "operon.text", true)?;
        check_str(&op.source, "operon.source", false)?;
        if !operon_ids.insert(op.id.as_str()) || !all_ids.insert(op.id.as_str()) {
            return Err(DomainRefusal::DuplicateId(op.id.clone()));
        }
    }

    for de in &state.dead_ends {
        check_str(&de.id, "dead_end.id", true)?;
        check_str(&de.text, "dead_end.text", true)?;
        check_str(&de.reason, "dead_end.reason", false)?;
        if !all_ids.insert(de.id.as_str()) {
            return Err(DomainRefusal::DuplicateId(de.id.clone()));
        }
    }

    validate_portfolio(&state.portfolio, &operon_ids)?;

    if state.budget.spent_calls > state.budget.max_calls
        || state.budget.spent_cost_units > state.budget.max_cost_units
    {
        return Err(DomainRefusal::BudgetExceeded);
    }

    validate_mutagens(&state.mutagens)?;

    for entry in &state.sanctuary {
        check_str(&entry.idea_id, "sanctuary.idea_id", true)?;
        check_str(&entry.text, "sanctuary.text", false)?;
        if entry.entered_round > state.round_id {
            return Err(DomainRefusal::SanctuaryRound(format!(
                "{} entered {} at round {}",
                entry.idea_id, entry.entered_round, state.round_id
            )));
        }
        if !all_ids.insert(entry.idea_id.as_str()) {
            return Err(DomainRefusal::DuplicateId(entry.idea_id.clone()));
        }
    }

    for (stage, ids) in &state.stage_antibodies {
        check_str(stage, "stage_antibodies.stage", true)?;
        check_len(ids.len(), "stage_antibodies.ids")?;
        let mut seen_stage = BTreeSet::new();
        for id in ids {
            check_str(id, "stage_antibodies.id", true)?;
            if !seen_stage.insert(id.as_str()) {
                return Err(DomainRefusal::DuplicateId(format!("{stage}:{id}")));
            }
            if !defined_ab.contains(id.as_str()) {
                return Err(DomainRefusal::BareAbReference(format!("{stage}:{id}")));
            }
        }
    }

    let mut texts: Vec<&str> = Vec::new();
    texts.push(&state.prompt);
    for op in &state.operons {
        texts.push(&op.text);
        texts.push(&op.source);
    }
    for de in &state.dead_ends {
        texts.push(&de.text);
        texts.push(&de.reason);
    }
    for ab in &state.antibodies {
        texts.push(&ab.definition);
    }
    for entry in &state.sanctuary {
        texts.push(&entry.text);
    }
    for text in texts {
        for reference in find_ab_refs(text) {
            if !defined_ab.contains(reference) {
                return Err(DomainRefusal::BareAbReference(reference.to_string()));
            }
        }
    }

    Ok(())
}

fn push_len_str(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(&(s.len() as u64).to_be_bytes());
    buf.extend_from_slice(s.as_bytes());
}

/// Order-independent canonical SHA-256 identity of a validated `RoundState`.
/// Reordering `operons`, `dead_ends`, `antibodies`, `sanctuary`, `mutagens`,
/// or `stage_antibodies` leaves this identity unchanged (R10).
pub fn state_identity(state: &RoundState) -> Result<String, DomainRefusal> {
    validate_state(state)?;
    let mut buf = Vec::new();
    buf.extend_from_slice(&state.round_id.to_be_bytes());
    push_len_str(&mut buf, &state.prompt);

    let mut operons: Vec<&Operon> = state.operons.iter().collect();
    operons.sort_by(|a, b| a.id.cmp(&b.id));
    buf.extend_from_slice(&(operons.len() as u64).to_be_bytes());
    for op in operons {
        push_len_str(&mut buf, &op.id);
        push_len_str(&mut buf, &op.text);
        push_len_str(&mut buf, &op.source);
    }

    let mut dead_ends: Vec<&DeadEnd> = state.dead_ends.iter().collect();
    dead_ends.sort_by(|a, b| a.id.cmp(&b.id));
    buf.extend_from_slice(&(dead_ends.len() as u64).to_be_bytes());
    for de in dead_ends {
        push_len_str(&mut buf, &de.id);
        push_len_str(&mut buf, &de.text);
        push_len_str(&mut buf, &de.reason);
    }

    let mut antibodies: Vec<&AntibodyRule> = state.antibodies.iter().collect();
    antibodies.sort_by(|a, b| a.id.cmp(&b.id));
    buf.extend_from_slice(&(antibodies.len() as u64).to_be_bytes());
    for ab in antibodies {
        push_len_str(&mut buf, &ab.id);
        push_len_str(&mut buf, &ab.definition);
    }

    for (slot, val) in state.portfolio.slots() {
        push_len_str(&mut buf, slot);
        match val {
            Some(v) => {
                buf.push(1);
                push_len_str(&mut buf, v);
            }
            None => buf.push(0),
        }
    }

    buf.extend_from_slice(&state.budget.max_calls.to_be_bytes());
    buf.extend_from_slice(&state.budget.max_cost_units.to_be_bytes());
    buf.extend_from_slice(&state.budget.spent_calls.to_be_bytes());
    buf.extend_from_slice(&state.budget.spent_cost_units.to_be_bytes());

    let mut mutagens: Vec<Mutagen> = state.mutagens.clone();
    mutagens.sort();
    buf.extend_from_slice(&(mutagens.len() as u64).to_be_bytes());
    for m in mutagens {
        push_len_str(&mut buf, m.as_str());
    }

    let mut sanctuary: Vec<&SanctuaryEntry> = state.sanctuary.iter().collect();
    sanctuary.sort_by(|a, b| a.idea_id.cmp(&b.idea_id));
    buf.extend_from_slice(&(sanctuary.len() as u64).to_be_bytes());
    for entry in sanctuary {
        push_len_str(&mut buf, &entry.idea_id);
        buf.extend_from_slice(&entry.entered_round.to_be_bytes());
        push_len_str(&mut buf, &entry.text);
    }

    buf.extend_from_slice(&(state.stage_antibodies.len() as u64).to_be_bytes());
    for (stage, ids) in &state.stage_antibodies {
        push_len_str(&mut buf, stage);
        let mut sorted: Vec<&str> = ids.iter().map(String::as_str).collect();
        sorted.sort();
        buf.extend_from_slice(&(sorted.len() as u64).to_be_bytes());
        for id in sorted {
            push_len_str(&mut buf, id);
        }
    }

    Ok(crate::sha256_hex(&buf))
}

/// Host custody validation for state transitions (ported from `consolidator.py`).
/// Consolidation may add records; it may never discard or redefine checked records.
pub fn validate_consolidation(
    previous: &RoundState,
    next: &RoundState,
    antibody_cap: usize,
) -> Result<(), DomainRefusal> {
    validate_state(previous)?;
    validate_state(next)?;

    if next.round_id <= previous.round_id {
        return Err(DomainRefusal::RoundNotAdvanced {
            prev: previous.round_id,
            next: next.round_id,
        });
    }

    for (stage, ids) in &next.stage_antibodies {
        if ids.len() > antibody_cap {
            return Err(DomainRefusal::AntibodyCapExceeded {
                stage: stage.clone(),
                count: ids.len(),
                cap: antibody_cap,
            });
        }
    }

    let prev_dead_norm: BTreeMap<String, &str> = previous
        .dead_ends
        .iter()
        .map(|d| (normalize_text(&d.text), d.id.as_str()))
        .collect();
    let mut seen_dead = BTreeSet::new();
    for d in &next.dead_ends {
        let norm = normalize_text(&d.text);
        if !seen_dead.insert(norm.clone()) {
            return Err(DomainRefusal::DuplicateDeadEnd(d.id.clone()));
        }
        if let Some(&prev_id) = prev_dead_norm.get(&norm) {
            if prev_id != d.id {
                return Err(DomainRefusal::DuplicateDeadEnd(format!(
                    "{} duplicates {}",
                    d.id, prev_id
                )));
            }
        }
    }

    let prev_op_norm: BTreeMap<String, &str> = previous
        .operons
        .iter()
        .map(|o| (normalize_text(&o.text), o.id.as_str()))
        .collect();
    let mut seen_op = BTreeSet::new();
    for o in &next.operons {
        let norm = normalize_text(&o.text);
        if !seen_op.insert(norm.clone()) {
            return Err(DomainRefusal::DuplicateOperon(o.id.clone()));
        }
        if let Some(&prev_id) = prev_op_norm.get(&norm) {
            if prev_id != o.id {
                return Err(DomainRefusal::DuplicateOperon(format!(
                    "{} duplicates {}",
                    o.id, prev_id
                )));
            }
        }
    }

    let prev_ab: BTreeMap<&str, &str> = previous
        .antibodies
        .iter()
        .map(|a| (a.id.as_str(), a.definition.as_str()))
        .collect();
    for a in &next.antibodies {
        if let Some(&old_def) = prev_ab.get(a.id.as_str()) {
            if old_def != a.definition {
                return Err(DomainRefusal::AntibodyRedefined(a.id.clone()));
            }
        }
    }

    let prev_op_text: BTreeMap<&str, &str> = previous
        .operons
        .iter()
        .map(|o| (o.id.as_str(), o.text.as_str()))
        .collect();
    for o in &next.operons {
        if let Some(&old_text) = prev_op_text.get(o.id.as_str()) {
            if old_text != o.text {
                return Err(DomainRefusal::OperonRedefined(o.id.clone()));
            }
        }
    }

    let next_op_ids: BTreeSet<&str> = next.operons.iter().map(|o| o.id.as_str()).collect();
    for o in &previous.operons {
        if !next_op_ids.contains(o.id.as_str()) {
            return Err(DomainRefusal::VerifiedRecordDiscarded(o.id.clone()));
        }
    }

    let next_ab_ids: BTreeSet<&str> = next.antibodies.iter().map(|a| a.id.as_str()).collect();
    for a in &previous.antibodies {
        if !next_ab_ids.contains(a.id.as_str()) {
            return Err(DomainRefusal::VerifiedRecordDiscarded(a.id.clone()));
        }
    }

    let next_dead_map: BTreeMap<&str, &str> = next
        .dead_ends
        .iter()
        .map(|d| (d.id.as_str(), d.text.as_str()))
        .collect();
    for d in &previous.dead_ends {
        if next_dead_map.get(d.id.as_str()).copied() != Some(d.text.as_str()) {
            return Err(DomainRefusal::DeadEndDiscarded(d.id.clone()));
        }
    }

    let next_sanc: BTreeMap<&str, u64> = next
        .sanctuary
        .iter()
        .map(|s| (s.idea_id.as_str(), s.entered_round))
        .collect();
    for s in &previous.sanctuary {
        match next_sanc.get(s.idea_id.as_str()) {
            None => return Err(DomainRefusal::VerifiedRecordDiscarded(s.idea_id.clone())),
            Some(&entered) if entered != s.entered_round => {
                return Err(DomainRefusal::SanctuaryRedefined(s.idea_id.clone()));
            }
            Some(_) => {}
        }
    }

    if next.budget.spent_calls < previous.budget.spent_calls
        || next.budget.max_calls < previous.budget.max_calls
        || next.budget.max_cost_units < previous.budget.max_cost_units
        || next.budget.spent_cost_units < previous.budget.spent_cost_units
        || next.budget.max_calls < previous.budget.spent_calls
        || next.budget.max_cost_units < previous.budget.spent_cost_units
    {
        return Err(DomainRefusal::BudgetNotMonotone);
    }

    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SanctuaryStatus {
    Protected,
    Judged,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SanctuaryOutcome {
    ProtectedSurvives,
    JudgedRejected,
    JudgedKept,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SanctuaryVerdict {
    pub idea_id: String,
    pub round: u64,
    pub status: SanctuaryStatus,
    pub failing: bool,
    pub outcome: SanctuaryOutcome,
    pub authority_effect: Option<()>,
}

/// Idea entered at round `r` is protected in `r` and `r + 1`, and judged at `r + 2`.
pub fn sanctuary_status(
    entered_round: u64,
    current_round: u64,
) -> Result<SanctuaryStatus, DomainRefusal> {
    if current_round < entered_round {
        return Err(DomainRefusal::SanctuaryRound(format!(
            "current {current_round} before entry {entered_round}"
        )));
    }
    if current_round - entered_round < 2 {
        Ok(SanctuaryStatus::Protected)
    } else {
        Ok(SanctuaryStatus::Judged)
    }
}

pub fn apply_antibodies(
    ideas: &[SanctuaryEntry],
    failing_ids: &BTreeSet<&str>,
    current_round: u64,
) -> Result<Vec<SanctuaryVerdict>, DomainRefusal> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::with_capacity(ideas.len());
    for idea in ideas {
        check_str(&idea.idea_id, "sanctuary.idea_id", true)?;
        if !seen.insert(idea.idea_id.as_str()) {
            return Err(DomainRefusal::DuplicateId(idea.idea_id.clone()));
        }
        let status = sanctuary_status(idea.entered_round, current_round)?;
        let failing = failing_ids.contains(idea.idea_id.as_str());
        let outcome = match (status, failing) {
            (SanctuaryStatus::Protected, _) => SanctuaryOutcome::ProtectedSurvives,
            (SanctuaryStatus::Judged, true) => SanctuaryOutcome::JudgedRejected,
            (SanctuaryStatus::Judged, false) => SanctuaryOutcome::JudgedKept,
        };
        out.push(SanctuaryVerdict {
            idea_id: idea.idea_id.clone(),
            round: current_round,
            status,
            failing,
            outcome,
            authority_effect: None,
        });
    }
    Ok(out)
}
