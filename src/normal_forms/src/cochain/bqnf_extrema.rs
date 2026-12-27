//! BQNF terminal routing, non-invertible extrema cochain, and quantile-sketch
//! tolerance routing (`NF-10`, `NF-11`).
//!
//! Mirrors `fm/lean/NormalForms/NormalFormsCore.lean` (`OWE-4368`–`OWE-4370`).
//!
//! AuthorityEffect: None.

/// Terminal route matching `NormalForms.BQNFTerminalRoute`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BqnfTerminalRoute {
    Preserve,
    Repair,
    Invalidate,
    Recompute,
    Serialize,
    Refuse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BqnfState {
    pub has_defect: bool,
    pub is_exact_boundary: bool,
    pub coboundary_closed: bool,
}

pub fn bqnf_terminal_routing(s: BqnfState) -> BqnfTerminalRoute {
    if !s.has_defect {
        BqnfTerminalRoute::Preserve
    } else if s.is_exact_boundary {
        BqnfTerminalRoute::Repair
    } else if s.coboundary_closed {
        BqnfTerminalRoute::Invalidate
    } else {
        BqnfTerminalRoute::Refuse
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PriorityQueueCochain {
    pub has_elements: bool,
    pub top_is_extremum: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NonInvertibleDeletionEvent {
    pub deleted_is_extremum: bool,
    pub cochain: Option<PriorityQueueCochain>,
}

pub fn non_invertible_aggregate_repair_routing(
    event: NonInvertibleDeletionEvent,
) -> BqnfTerminalRoute {
    if !event.deleted_is_extremum {
        BqnfTerminalRoute::Repair
    } else {
        match event.cochain {
            Some(pq) if pq.has_elements => BqnfTerminalRoute::Repair,
            Some(_) | None => BqnfTerminalRoute::Recompute,
        }
    }
}

/// Maximum of a slice of `u64` values (`0` on empty slice, matching `maxL`).
pub fn max_list(xs: &[u64]) -> u64 {
    xs.iter().copied().fold(0, u64::max)
}

/// Erases the first occurrence of `v`.
pub fn erase_first(v: u64, xs: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(xs.len());
    let mut removed = false;
    for &x in xs {
        if !removed && x == v {
            removed = true;
        } else {
            out.push(x);
        }
    }
    out
}

pub fn erase_max(xs: &[u64]) -> Vec<u64> {
    erase_first(max_list(xs), xs)
}

pub fn two_deletion_demand(xs: &[u64]) -> u64 {
    max_list(&erase_max(&erase_max(xs)))
}

/// 2-cochain `(max(xs), max(erase_max(xs)))`.
pub fn extremum_2_cochain(xs: &[u64]) -> (u64, u64) {
    (max_list(xs), max_list(&erase_max(xs)))
}

pub fn delete_max_cochain(c: (u64, u64)) -> u64 {
    c.1
}

/// Scaled integer quantile-sketch cochain (zero floating-point).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuantileSketchCochain {
    pub count: u64,
    pub error_bound_scaled: u64,
    pub tolerance_scaled: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuantileDeletionEvent {
    pub sketch: Option<QuantileSketchCochain>,
}

pub fn quantile_sketch_repair_routing(event: QuantileDeletionEvent) -> BqnfTerminalRoute {
    match event.sketch {
        None => BqnfTerminalRoute::Recompute,
        Some(s) => {
            if s.count == 0 {
                BqnfTerminalRoute::Recompute
            } else if s.error_bound_scaled <= s.tolerance_scaled {
                BqnfTerminalRoute::Repair
            } else {
                BqnfTerminalRoute::Recompute
            }
        }
    }
}

