//! Mirrors the finite controls from `atlas/ANA-000-ALEPH/code/aleph_finite_models.py`.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

pub fn near(left: u64, right: u64) -> bool {
    left.saturating_sub(right) <= 1 && right.saturating_sub(left) <= 1
}

pub fn separated(left: u64, right: u64) -> bool {
    !near(left, right)
}

pub fn xor_parity(values: &[bool]) -> bool {
    values.iter().fold(false, |acc, &v| acc ^ v)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoryReport {
    pub remaining: Vec<bool>,
    pub parity: bool,
}

pub fn memory_report(values: &[bool], removed_index: usize) -> MemoryReport {
    let mut remaining = Vec::with_capacity(values.len());
    for (i, &v) in values.iter().enumerate() {
        if i != removed_index {
            remaining.push(v);
        }
    }
    MemoryReport {
        remaining,
        parity: xor_parity(values),
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum HistoryEvent {
    Admit { expression: String },
    Withdraw { expression: String },
    Other,
}

pub fn available(history: &[HistoryEvent], expression: &str) -> bool {
    let mut state = false;
    for ev in history {
        match ev {
            HistoryEvent::Admit { expression: e } if e == expression => state = true,
            HistoryEvent::Withdraw { expression: e } if e == expression => state = false,
            _ => {}
        }
    }
    state
}

pub fn available_after_any_withdrawal(history: &[HistoryEvent], expression: &str) -> bool {
    let withdrawn = history
        .iter()
        .any(|ev| matches!(ev, HistoryEvent::Withdraw { expression: e } if e == expression));
    available(history, expression) && !withdrawn
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteModelsVerdict {
    pub near_ab: Option<bool>,
    pub separated_ab: Option<bool>,
    pub mem_report: Option<MemoryReport>,
    pub avail: Option<bool>,
    pub avail_no_readmit: Option<bool>,
}

pub fn check_controls(
    left: Option<u64>,
    right: Option<u64>,
    mem_values: Option<&[bool]>,
    removed_index: Option<usize>,
    history: Option<&[HistoryEvent]>,
    target: Option<&str>,
) -> Result<FiniteModelsVerdict, AlephError> {
    let (near_ab, separated_ab) = match (left, right) {
        (Some(l), Some(r)) => (Some(near(l, r)), Some(separated(l, r))),
        (None, None) => (None, None),
        _ => {
            return Err(AlephError::MalformedInput(
                "both left and right must be provided or omitted".to_string(),
            ))
        }
    };
    let mem_report = match (mem_values, removed_index) {
        (Some(vals), Some(idx)) => Some(memory_report(vals, idx)),
        (None, None) => None,
        _ => {
            return Err(AlephError::MalformedInput(
                "both mem_values and removed_index must be provided or omitted".to_string(),
            ))
        }
    };
    let (avail, avail_no_readmit) = match (history, target) {
        (Some(h), Some(t)) => (Some(available(h, t)), Some(available_after_any_withdrawal(h, t))),
        (None, None) => (None, None),
        _ => {
            return Err(AlephError::MalformedInput(
                "both history and target must be provided or omitted".to_string(),
            ))
        }
    };
    Ok(FiniteModelsVerdict {
        near_ab,
        separated_ab,
        mem_report,
        avail,
        avail_no_readmit,
    })
}

