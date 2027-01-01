//! Declared local candidate grammar: two-item (NewForm, NewInst). Independent
//! reimplementation of `../code/candidates.py`'s grammar. Narrower than the
//! sealed enumerator (AE-GRAMMAR-BOUND); enough to exhibit the unary mark and
//! the mu1 arity tie inside `max_arity`.
//!
//! The items, the delta, and its application are the shared kernel's
//! (`omega_wdp::primitives::candidate`); only the narrow enumeration and the
//! two cost measures over it live here.

pub use omega_wdp::primitives::candidate::{Delta, Item};
use omega_wdp::primitives::candidate::delta_events as kernel_delta_events;
use omega_wdp::primitives::event::Event;
use omega_wdp::primitives::mark::{Mark, Pair};
use omega_wdp::primitives::regime::Regime;
use omega_wdp::primitives::replay::replay_from;
use omega_wdp::primitives::separability::separable;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Measure {
    Mu1,
    Mu2,
}

/// Local enumerator bound. The grammar is two-item, so there is no item count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    pub max_arity: usize,
}

impl Default for Bounds {
    fn default() -> Bounds {
        Bounds { max_arity: 2 }
    }
}

/// The two-item delta this grammar produces: a fresh form of `arity`, and the
/// constant instance of that new form (index `base.n_forms()`) on `endpoint`.
pub fn form_inst(base: &Regime, arity: usize, endpoint: Mark) -> Delta {
    vec![
        Item::NewForm(arity),
        Item::NewInst(base.n_forms(), vec![endpoint; arity]),
    ]
}

/// Cost measure 1: the item count.
pub fn mu1(delta: &Delta) -> usize {
    delta.len()
}

/// Cost measure 2: item count paired with the total new-form arity.
pub fn mu2(delta: &Delta) -> (usize, usize) {
    let arity_sum: usize = delta
        .iter()
        .map(|it| match it {
            Item::NewForm(a) => *a,
            _ => 0,
        })
        .sum();
    (delta.len(), arity_sum)
}

/// Lower a delta to events with the kernel's own translation.
pub fn delta_events(base: &Regime, delta: &Delta) -> Vec<Event> {
    kernel_delta_events(base, delta)
}

/// Replay `Impose(req)` (if `req` is present) plus the delta into a computed
/// child. The declared base is never mutated. Not evaluation, not authorization.
pub fn apply_delta(base: &Regime, delta: &Delta, req: Option<Pair>) -> Result<Regime, String> {
    let mut history: Vec<Event> = Vec::new();
    if let Some(p) = req {
        history.push(Event::Impose(p));
    }
    history.extend(delta_events(base, delta));
    replay_from(&history, base).map_err(|e| e.to_string())
}

/// A response is valid if it applies, separates its requirement, and leaves
/// every requirement in the resulting regime separated.
pub fn response_valid(base: &Regime, delta: &Delta, req: Pair) -> bool {
    let r = match apply_delta(base, delta, Some(req)) {
        Ok(r) => r,
        Err(_) => return false,
    };
    if !separable(&r, req.i, req.j) {
        return false;
    }
    r.reqs().iter().all(|p| separable(&r, p.i, p.j))
}

/// All two-item `(NewForm, NewInst)` deltas on one required endpoint: arity in
/// `1..=max_arity`, args a constant tuple on `req.i` or `req.j`.
pub fn enumerate_form_inst(base: &Regime, req: Pair, bounds: Bounds) -> Vec<Delta> {
    let mut out: Vec<Delta> = Vec::new();
    for arity in 1..=bounds.max_arity {
        for d in [req.i, req.j] {
            out.push(form_inst(base, arity, d));
        }
    }
    out
}

/// Valid responses of minimum cost under the chosen measure; every tie retained.
/// `None` means the local grammar offers no valid response.
pub fn min_responses(
    base: &Regime,
    req: Pair,
    measure: Measure,
    bounds: Bounds,
) -> Option<Vec<Delta>> {
    let candidates: Vec<Delta> = enumerate_form_inst(base, req, bounds)
        .into_iter()
        .filter(|d| response_valid(base, d, req))
        .collect();
    match measure {
        Measure::Mu1 => {
            let best = candidates.iter().map(mu1).min()?;
            Some(candidates.into_iter().filter(|d| mu1(d) == best).collect())
        }
        Measure::Mu2 => {
            let best = candidates.iter().map(mu2).min()?;
            Some(candidates.into_iter().filter(|d| mu2(d) == best).collect())
        }
    }
}
