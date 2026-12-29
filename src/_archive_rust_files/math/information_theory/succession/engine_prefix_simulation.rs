//! DER-16201 (`ENGINEPREFIXSIMULATION`).
//!
//! Finite census of `fm/lean/WitnessedDifference/EnginePrefixSimulation.lean`.
//! The Lean file is not changed. `simulation_refl`, `simulation_trans`,
//! `e1_quiet`, and `initial_prefix` stay there. This census does not list
//! every host's event traces, and it does not check `simulation_trans`
//! on every triple.
//!
//! Task: place `minEngineE1` in the declared product and classify its
//! continuation. Comparison class: the 144 declarations already enumerated
//! by `stake_menu_transport`, and that module's four continuation modes.
//! Cost measure: one membership comparison per declaration, and one
//! growth/switch classification per continuation mode. No second engine
//! list is built. Index 144 is not a declaration.
//!
//! Task: decide E1 demand at genesis mode false. Comparison class: both
//! separated bits, both held-pair bits, and both plain genesis roots.
//! Cost measure: one label comparison per separated bit and held-pair bit
//! (four reads), then one start check per root and separated bit (four
//! pairings). The guards do not read the root. Demand fails on each
//! separated bit, and halt is neither growth nor switch, so no step
//! starts. The only prefix on those rows is the empty trace.
//!
//! Task: read reflexivity as the identity on the same 144 declarations.
//! Comparison class: those declarations. Cost measure: one identity
//! comparison per declaration. A triple is not a row, and a host event
//! trace is not a row.

use super::stake_menu_transport::{
    engine_at, Cont, Engine, Label, Rule, CONTS, ENGINE_COUNT, MIN_ENGINE_E1,
};

/// Genesis mode in `Step` and `Trace`: false.
pub const GENESIS_MODE: bool = false;

/// Both plain genesis roots. `h.root` receives one of these bits.
/// The step guards do not read it.
pub const GENESIS_ROOTS: [bool; 2] = [false, true];

/// Both values of `Host.separated` on the pair being read.
pub const SEPARATED_BITS: [bool; 2] = [false, true];

/// Both values of `Host.heldPair` on that pair.
pub const HELD_PAIR_BITS: [bool; 2] = [false, true];

/// The empty run prefix. A nonempty trace is not constructed here.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunPrefix {
    Empty,
}

/// Lean `label` on `StakeMenuRule.E1`: apart when separated, otherwise same.
pub fn e1_label(separated: bool) -> Label {
    if separated {
        Label::Apart
    } else {
        Label::Same
    }
}

/// Lean `demand` for rule E1 at one pair.
///
/// `flip` is the mode. `e1_quiet` is the case `flip = false`.
/// The E1 label is never `Free`.
pub fn e1_demand(separated: bool, held_pair: bool, flip: bool) -> bool {
    if !held_pair {
        return false;
    }
    match e1_label(separated) {
        Label::Free => false,
        Label::Apart => separated == flip,
        Label::Same => separated != flip,
    }
}

/// Lean growth guard: `cont = growth ∨ cont = growthSwitch`.
pub fn growth_cont(cont: Cont) -> bool {
    matches!(cont, Cont::Growth | Cont::GrowthSwitch)
}

/// Lean switch guard: `cont = switch ∨ cont = growthSwitch`.
pub fn switch_cont(cont: Cont) -> bool {
    matches!(cont, Cont::Switch | Cont::GrowthSwitch)
}

/// Whether a response, growth, or switch step of `minEngineE1` can start
/// at `(root, false)` for this separated bit.
///
/// `root` is a row of the comparison and is not an input to demand or
/// continuation. This does not name an event.
pub fn e1_halt_nonempty_starts(root: bool, separated: bool) -> bool {
    let _ = root;
    let engine = MIN_ENGINE_E1;
    let response = engine.rule == Rule::E1 && e1_demand(separated, true, GENESIS_MODE);
    response || growth_cont(engine.cont) || switch_cont(engine.cont)
}

/// When no step starts, the only `Trace` constructor left is `stop`.
pub fn only_prefix(starts: bool) -> Option<RunPrefix> {
    if starts {
        None
    } else {
        Some(RunPrefix::Empty)
    }
}

/// Identity on one declaration. `simulation_refl` sends a trace to itself;
/// this census compares the declaration with that copy and does not replay
/// a trace.
pub fn identity_declaration(engine: Engine) -> Engine {
    Engine {
        rule: engine.rule,
        measure: engine.measure,
        validity: engine.validity,
        cont: engine.cont,
    }
}

/// Counts for one pass over the shared product. `triples_scanned` and
/// `host_traces_listed` stay zero: those classes are not rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixCensus {
    pub declarations_read: u16,
    pub min_engine_hits: u16,
    pub min_engine_index: Option<u16>,
    pub identity_rows: u16,
    pub continuation_rows: u8,
    pub halt_neither: bool,
    pub demand_reads: u8,
    pub demand_failures: u8,
    pub root_bit_pairs: u8,
    pub nonempty_starts: u8,
    pub triples_scanned: u8,
    pub host_traces_listed: u8,
}

/// One pass over the 144 declarations from `stake_menu_transport`.
pub fn prefix_census() -> PrefixCensus {
    let mut declarations_read = 0u16;
    let mut min_engine_hits = 0u16;
    let mut min_engine_index = None;
    let mut identity_rows = 0u16;
    for index in 0..ENGINE_COUNT {
        let Some(engine) = engine_at(index) else {
            continue;
        };
        declarations_read = declarations_read.saturating_add(1);
        if engine == MIN_ENGINE_E1 {
            min_engine_hits = min_engine_hits.saturating_add(1);
            min_engine_index = u16::try_from(index).ok();
        }
        if identity_declaration(engine) == engine {
            identity_rows = identity_rows.saturating_add(1);
        }
    }

    let mut continuation_rows = 0u8;
    let mut halt_neither = false;
    for &cont in &CONTS {
        continuation_rows = continuation_rows.saturating_add(1);
        if cont == Cont::Halt {
            halt_neither = !growth_cont(cont) && !switch_cont(cont);
        }
    }

    let mut demand_reads = 0u8;
    let mut demand_failures = 0u8;
    for &separated in &SEPARATED_BITS {
        for &held in &HELD_PAIR_BITS {
            demand_reads = demand_reads.saturating_add(1);
            if !e1_demand(separated, held, GENESIS_MODE) {
                demand_failures = demand_failures.saturating_add(1);
            }
        }
    }

    let mut root_bit_pairs = 0u8;
    let mut nonempty_starts = 0u8;
    for &root in &GENESIS_ROOTS {
        for &separated in &SEPARATED_BITS {
            root_bit_pairs = root_bit_pairs.saturating_add(1);
            if e1_halt_nonempty_starts(root, separated) {
                nonempty_starts = nonempty_starts.saturating_add(1);
            }
        }
    }

    PrefixCensus {
        declarations_read,
        min_engine_hits,
        min_engine_index,
        identity_rows,
        continuation_rows,
        halt_neither,
        demand_reads,
        demand_failures,
        root_bit_pairs,
        nonempty_starts,
        triples_scanned: 0,
        host_traces_listed: 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn engine_prefix_e1_halt_only_empty_trace() {
        let census = prefix_census();
        assert_eq!(census.declarations_read, 144);
        assert_eq!(ENGINE_COUNT, 144);
        assert_eq!(census.min_engine_hits, 1);
        assert_eq!(census.min_engine_index, Some(0));
        assert_eq!(engine_at(0), Some(MIN_ENGINE_E1));
        assert_eq!(engine_at(ENGINE_COUNT), None);
        assert_eq!(MIN_ENGINE_E1.rule, Rule::E1);
        assert!(!MIN_ENGINE_E1.measure);
        assert!(!MIN_ENGINE_E1.validity);
        assert_eq!(MIN_ENGINE_E1.cont, Cont::Halt);

        assert_eq!(census.continuation_rows, 4);
        assert!(census.halt_neither);
        assert!(!growth_cont(Cont::Halt));
        assert!(!switch_cont(Cont::Halt));
        assert!(growth_cont(Cont::Growth));
        assert!(!switch_cont(Cont::Growth));
        assert!(!growth_cont(Cont::Switch));
        assert!(switch_cont(Cont::Switch));
        assert!(growth_cont(Cont::GrowthSwitch));
        assert!(switch_cont(Cont::GrowthSwitch));

        assert_eq!(e1_label(false), Label::Same);
        assert_eq!(e1_label(true), Label::Apart);
        assert_eq!(census.demand_reads, 4);
        assert_eq!(census.demand_failures, 4);
        for &separated in &SEPARATED_BITS {
            for &held in &HELD_PAIR_BITS {
                assert!(!e1_demand(separated, held, GENESIS_MODE));
            }
        }

        assert_eq!(census.root_bit_pairs, 4);
        assert_eq!(census.nonempty_starts, 0);
        assert_eq!(census.host_traces_listed, 0);
        for &root in &GENESIS_ROOTS {
            for &separated in &SEPARATED_BITS {
                assert!(!e1_halt_nonempty_starts(root, separated));
                assert_eq!(
                    only_prefix(e1_halt_nonempty_starts(root, separated)),
                    Some(RunPrefix::Empty)
                );
            }
        }
    }

    #[test]
    fn engine_prefix_reflexivity_is_identity_on_144() {
        let census = prefix_census();
        assert_eq!(census.identity_rows, 144);
        assert_eq!(census.triples_scanned, 0);
        let mut seen = 0u16;
        for index in 0..ENGINE_COUNT {
            let engine = engine_at(index).expect("index below 144 is a declaration");
            assert_eq!(identity_declaration(engine), engine);
            seen = seen.saturating_add(1);
        }
        assert_eq!(seen, 144);
    }

    /// Mode true is not a row of `e1_quiet`. With the pair held, E1 demand
    /// holds on both separated bits, so the empty-prefix reading stops there.
    #[test]
    fn engine_prefix_mode_true_is_outside_quiet() {
        let mut held_true = 0u8;
        let mut held_false = 0u8;
        for &separated in &SEPARATED_BITS {
            assert!(e1_demand(separated, true, true));
            held_true = held_true.saturating_add(1);
            assert!(!e1_demand(separated, false, true));
            held_false = held_false.saturating_add(1);
        }
        assert_eq!(held_true, 2);
        assert_eq!(held_false, 2);
    }
}
