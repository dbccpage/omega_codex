//! Finite models, Cosmos controls, and triangle/table/partition replay vectors.
//! Reconciled from `atlas/ANA-000-ALEPH/code/aleph_finite_models.py` (historical source, retired 2026-12-27).
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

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

// ---------------------------------------------------------------------------
// Reconciled `aleph_finite_models.py` controls & triangle/partition vectors
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FiniteMark {
    Lo,
    Hi,
}

pub fn mark_difference(left: FiniteMark, right: FiniteMark) -> bool {
    left != right
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoryHistory {
    pub values: Vec<bool>,
    pub removed_index: usize,
}

impl MemoryHistory {
    pub fn report(&self) -> MemoryReport {
        memory_report(&self.values, self.removed_index)
    }
}

pub fn memory_a() -> MemoryHistory {
    MemoryHistory {
        values: vec![false, true, true],
        removed_index: 0,
    }
}

pub fn memory_b() -> MemoryHistory {
    MemoryHistory {
        values: vec![true, false, true],
        removed_index: 1,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WolandGlyph {
    A,
    B,
}

impl WolandGlyph {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::A => "gA",
            Self::B => "gB",
        }
    }
}

pub fn glyph_count(history: &[HistoryEvent]) -> usize {
    usize::from(available(history, WolandGlyph::A.as_str()))
        + usize::from(available(history, WolandGlyph::B.as_str()))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordGlyph {
    A,
    B,
}

pub fn length_view(stage: &[WordGlyph]) -> usize {
    stage.len()
}

pub fn contains_b(stage: &[WordGlyph]) -> bool {
    stage.contains(&WordGlyph::B)
}

pub fn collision<S, R: PartialEq, D: PartialEq>(
    report: impl Fn(&S) -> R,
    demand: impl Fn(&S) -> D,
    left: &S,
    right: &S,
) -> bool {
    report(left) == report(right) && demand(left) != demand(right)
}

pub fn cosmos_checks() -> Vec<(&'static str, bool)> {
    let mem_a = memory_a();
    let mem_b = memory_b();
    let readmitted = vec![
        HistoryEvent::Admit {
            expression: String::new(),
        },
        HistoryEvent::Withdraw {
            expression: String::new(),
        },
        HistoryEvent::Admit {
            expression: String::new(),
        },
    ];
    let shrunk = vec![
        HistoryEvent::Admit {
            expression: WolandGlyph::A.as_str().to_string(),
        },
        HistoryEvent::Withdraw {
            expression: WolandGlyph::A.as_str().to_string(),
        },
    ];

    vec![
        (
            "irreflexive mark difference",
            !mark_difference(FiniteMark::Lo, FiniteMark::Lo),
        ),
        (
            "tolerance is not transitive",
            !separated(10, 11) && !separated(11, 12) && separated(10, 12),
        ),
        (
            "clean-parity memory collision",
            mem_a.report() == mem_b.report(),
        ),
        ("distinct memory originals", mem_a.values != mem_b.values),
        (
            "readmission vs permanent withdrawal",
            available(&readmitted, "") && !available_after_any_withdrawal(&readmitted, ""),
        ),
        ("withdrawal shrinks inventory", glyph_count(&shrunk) == 0),
    ]
}

pub fn finite_checks_pass() -> bool {
    cosmos_checks().into_iter().all(|(_, passed)| passed)
}

pub fn cells(n: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::with_capacity((n + 1) * (n + 2) / 2);
    for b in 0..=n {
        for a in (0..=b).rev() {
            out.push((a, b));
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TableMode {
    All,
    Closed,
    Unit,
    Both,
    Upper,
    Base,
}

fn at_cell(n: usize, table: &[usize], a: usize, b: usize) -> usize {
    table.get(a * (n + 1) + b).copied().unwrap_or(0)
}

fn ek(n: usize, table: &[usize]) -> bool {
    for x in 0..=n {
        for u in 0..=n {
            for v in u..=n {
                let left = at_cell(n, table, u, v);
                let xu = at_cell(n, table, x, u);
                let xv = at_cell(n, table, x, v);
                let right = at_cell(n, table, xu, xv);
                if left > right {
                    return false;
                }
            }
        }
    }
    true
}

fn count_tables_from(
    n: usize,
    mode: TableMode,
    ordered_cells: &[(usize, usize)],
    index: usize,
    table: &mut Vec<usize>,
    memo: &mut HashMap<(usize, Vec<usize>), u64>,
) -> u64 {
    if index == ordered_cells.len() {
        return match mode {
            TableMode::All | TableMode::Unit | TableMode::Base => 1,
            TableMode::Closed | TableMode::Both | TableMode::Upper => u64::from(ek(n, table)),
        };
    }

    if let Some(&cached) = memo.get(&(index, table.clone())) {
        return cached;
    }

    let (a, b) = ordered_cells[index];
    let lower = if a == b {
        1
    } else {
        let down = at_cell(n, table, a + 1, b);
        let left = b.checked_sub(1).map_or(0, |bm1| at_cell(n, table, a, bm1));
        down.max(left)
    };
    let upper = if mode == TableMode::Base {
        b.max(1)
    } else {
        n
    };

    let mut total = 0u64;
    for value in lower..=upper {
        if a == 1 && !matches!(mode, TableMode::All | TableMode::Closed) && value != b {
            continue;
        }
        if a == 0 && mode == TableMode::Upper && value != n {
            continue;
        }
        let pos = a * (n + 1) + b;
        let prev = table[pos];
        table[pos] = value;
        total += count_tables_from(n, mode, ordered_cells, index + 1, table, memo);
        table[pos] = prev;
    }

    memo.insert((index, table.clone()), total);
    total
}

pub fn table_count(n: usize, mode: TableMode) -> Result<u64, AlephError> {
    if n > 8 {
        return Err(AlephError::OutOfRange {
            field: "n".to_string(),
            detail: format!("table_count bounded to n <= 8, got {n}"),
        });
    }
    let ordered_cells = cells(n);
    let mut table = vec![0usize; (n + 1) * (n + 1)];
    let mut memo = HashMap::new();
    Ok(count_tables_from(
        n,
        mode,
        &ordered_cells,
        0,
        &mut table,
        &mut memo,
    ))
}

pub fn partition_count(n: usize) -> Result<u64, AlephError> {
    let edge_count = n.saturating_mul(n.saturating_sub(1)) / 2;
    if edge_count >= 63 {
        return Err(AlephError::OutOfRange {
            field: "n".to_string(),
            detail: format!("partition_count edge_count {edge_count} exceeds 62 bits"),
        });
    }
    let mut good = 0u64;
    for mask in 0..(1u64 << edge_count) {
        let edge = |left: usize, right: usize| -> bool {
            if left == right {
                return false;
            }
            let (high, low) = if left > right {
                (left, right)
            } else {
                (right, left)
            };
            let bit_index = high * (high - 1) / 2 + low;
            (mask & (1u64 << bit_index)) != 0
        };

        let ok = (0..n).all(|left| {
            (0..n).all(|right| {
                edge(left, right)
                    || (0..n).all(|other| edge(left, other) == edge(right, other))
            })
        });
        if ok {
            good += 1;
        }
    }
    Ok(good)
}

pub fn extension_count(n: usize, marked: bool) -> Result<u64, AlephError> {
    let candidates: Vec<(usize, usize)> = cells(n).into_iter().filter(|&(a, _)| a > 0).collect();
    if candidates.len() >= 63 {
        return Err(AlephError::OutOfRange {
            field: "n".to_string(),
            detail: format!(
                "extension_count candidate count {} exceeds 62 bits",
                candidates.len()
            ),
        });
    }
    let mut predecessors = Vec::with_capacity(candidates.len());
    for (index, &cell) in candidates.iter().enumerate() {
        let mut needed = 0u64;
        for (other_index, &other) in candidates.iter().enumerate() {
            if other != cell && cell.0 <= other.0 && other.1 <= cell.1 {
                needed |= 1u64 << other_index;
            }
        }
        predecessors.push((1u64 << index, needed));
    }

    let mut layer: HashMap<u64, u64> = HashMap::new();
    layer.insert(u64::from(marked), 1);
    let remaining = candidates.len().saturating_sub(usize::from(marked));
    for _ in 0..remaining {
        let mut next_layer: HashMap<u64, u64> = HashMap::new();
        for (&mask, &ways) in &layer {
            for &(bit, needed) in &predecessors {
                if (mask & bit) == 0 && (mask & needed) == needed {
                    *next_layer.entry(mask | bit).or_insert(0) += ways;
                }
            }
        }
        layer = next_layer;
    }
    let full_mask = (1u64 << candidates.len()) - 1;
    Ok(layer.get(&full_mask).copied().unwrap_or(0))
}
