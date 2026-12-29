//! DER-16040 (`TRACE-AND-GLUING`).
//!
//! Finite census of `fm/lean/WitnessedDifference/TraceAndGluing.lean`.
//! The Lean file is not changed. `unrestricted_gluing_of_choice`,
//! `forget_transport`, `classFamily_local`, `gluing_selects_classes`,
//! and `unrestricted_gluing_implies_em` stay there. This census does not
//! instantiate choice, does not glue an arbitrary family, and does not
//! assert an equivalence between unrestricted gluing and excluded middle.
//!
//! Task: compare the visible traces of the two named lifts. Comparison
//! class: `step4Sheet` and `step4Triv` on the four states of `Bool × Bool`,
//! horizons 0 through 8. Cost measure: one visible read per lift, state,
//! and horizon, 72 reads, together with one two-step read per lift and
//! state. The other base-intertwining lifts are not rows, and a horizon
//! above 8 is not read. The census does not list every lift, and it does
//! not replace `no_trace_classifier` for every horizon.
//!
//! Task: place three overlapping three-slot windows and a separate anchor
//! on six slots. Comparison class: the nine pairs from `Fin 3 × Fin 3` and
//! the anchor slot. Cost measure: one sum per pair, plus the anchor read.
//! The shared cell is `window 0 1 = window 1 0`.
//!
//! Task: decide whether ten labels inject into fewer than ten slots, and
//! exhibit one injective ten-slot board. Comparison class: the slot ids
//! `0..n` for each `n` below ten, the identity board on ten slots with
//! every Boolean labeling, and the one six-slot probe map. Cost measure:
//! one pass over the `n` ids, plus 1024 label writes on the identity.
//! The census does not list maps `Fin 10 → Fin n`. A codomain larger
//! than ten is not scanned. Endogenous terms forcing independent
//! allocation remain open.
//!
//! Task: separate weak excluded middle from excluded middle on the
//! three-element Heyting chain. Comparison class: the carrier `{0, 1, 2}`
//! and the middle element. Cost measure: one negation and one double
//! negation per element, plus the excluded-middle pair at 1.

/// Named lifts. The other base-intertwining lifts are not rows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lift {
    /// Lean `step4Triv`: `(!b, s)`.
    Trivial,
    /// Lean `step4Sheet`: `(!b, if b then !s else s)`.
    Sheet,
}

/// The two lifts `no_trace_classifier` compares. Not every lift.
pub const NAMED_LIFTS: [Lift; 2] = [Lift::Trivial, Lift::Sheet];

/// The four states of `Bool × Bool`, in case order `(false, false)` first.
pub const STATES: [(bool, bool); 4] = [
    (false, false),
    (false, true),
    (true, false),
    (true, true),
];

/// Last horizon read. Horizon 9 and above are not rows.
pub const HORIZON_LAST: u8 = 8;

/// Horizons `0..=HORIZON_LAST`.
pub const HORIZONS: u8 = HORIZON_LAST + 1;

/// Probe index bound. Lean `Fin 3`.
pub const PROBES: u8 = 3;

/// Six physical slots. Lean `Fin 6`.
pub const BOARD_SLOTS: u8 = 6;

/// The slot no window reads. Lean `window p t ≠ 5`.
pub const ANCHOR: u8 = 5;

/// Ten logical labels: nine probe positions and the anchor.
pub const LABEL_COUNT: u8 = 10;

/// Boolean labelings of the ten-slot identity board. `2^10`.
pub const LABELINGS: u16 = 1024;

/// Heyting chain carrier. Lean `Fin 3`.
pub const CHAIN: [u8; 3] = [0, 1, 2];

/// The element at which excluded middle fails.
pub const MIDDLE: u8 = 1;

/// One pass over the named lifts, states, and horizons.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceCensus {
    pub lifts: u8,
    pub states: u8,
    pub horizons: u8,
    pub visible_agreements: u16,
    pub sheet_moves: u8,
    pub trivial_returns: u8,
    pub hidden_splits_at_two: u8,
}

/// Carrier counts below ten, the identity board, and the shared-cell failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloorCensus {
    pub carriers_below_ten: u8,
    pub carriers_short: u8,
    pub identity_injective: bool,
    pub identity_labelings: u16,
    pub probe_injective: bool,
    pub shared_write_fails: bool,
}

/// Lean `step4Triv` or `step4Sheet` on one state.
pub fn step(lift: Lift, state: (bool, bool)) -> (bool, bool) {
    let (visible, hidden) = state;
    match lift {
        Lift::Trivial => (!visible, hidden),
        Lift::Sheet => (!visible, if visible { !hidden } else { hidden }),
    }
}

/// Lean `iterStep`. Horizon `0` returns `state`.
pub fn iter(lift: Lift, horizon: u8, state: (bool, bool)) -> (bool, bool) {
    let mut current = state;
    for _ in 0..horizon {
        current = step(lift, current);
    }
    current
}

/// Lean `trace`: the visible coordinate after `horizon` steps.
pub fn trace(lift: Lift, state: (bool, bool), horizon: u8) -> bool {
    iter(lift, horizon, state).0
}

/// Both named lifts flip the visible bit, so the bit at horizon `n` is the
/// initial bit when `n` is even and its complement when `n` is odd.
pub fn expected_visible(state: (bool, bool), horizon: u8) -> bool {
    if horizon % 2 == 0 {
        state.0
    } else {
        !state.0
    }
}

/// Visible traces of the two named lifts at one state and horizon.
pub fn traces_agree(state: (bool, bool), horizon: u8) -> bool {
    trace(Lift::Sheet, state, horizon) == trace(Lift::Trivial, state, horizon)
}

/// Sheet moves every named state in two steps; the trivial lift returns.
pub fn trace_census() -> TraceCensus {
    let mut visible_agreements = 0u16;
    let mut sheet_moves = 0u8;
    let mut trivial_returns = 0u8;
    let mut hidden_splits_at_two = 0u8;
    for &state in &STATES {
        if iter(Lift::Sheet, 2, state) != state {
            sheet_moves += 1;
        }
        if iter(Lift::Trivial, 2, state) == state {
            trivial_returns += 1;
        }
        if iter(Lift::Sheet, 2, state).1 != iter(Lift::Trivial, 2, state).1 {
            hidden_splits_at_two += 1;
        }
        for horizon in 0..=HORIZON_LAST {
            if traces_agree(state, horizon) {
                visible_agreements += 1;
            }
        }
    }
    TraceCensus {
        lifts: u8::try_from(NAMED_LIFTS.len()).unwrap_or(u8::MAX),
        states: u8::try_from(STATES.len()).unwrap_or(u8::MAX),
        horizons: HORIZONS,
        visible_agreements,
        sheet_moves,
        trivial_returns,
        hidden_splits_at_two,
    }
}

/// Lean `window`. `None` outside `Fin 3 × Fin 3`.
pub fn window(probe: u8, offset: u8) -> Option<u8> {
    if probe >= PROBES || offset >= PROBES {
        return None;
    }
    let slot = probe + offset;
    if slot >= BOARD_SLOTS {
        return None;
    }
    Some(slot)
}

/// The nine probe positions and the anchor, in probe-major order.
/// Index `p * 3 + t` is window `(p, t)`. Index 9 is the anchor.
pub fn probe_and_anchor_slots() -> [u8; 10] {
    let mut slots = [0u8; 10];
    for probe in 0..PROBES {
        for offset in 0..PROBES {
            slots[usize::from(probe * PROBES + offset)] = probe + offset;
        }
    }
    slots[9] = ANCHOR;
    slots
}

/// How many slot ids `0..n` the carrier lists. This is the comparison class
/// for the floor, not a list of maps into that carrier.
pub fn carrier_size(slots: u8) -> u8 {
    let mut count = 0u8;
    let mut id = 0u8;
    while id < slots {
        count += 1;
        id += 1;
    }
    count
}

/// Ten labels need ten distinct ids. A shorter carrier blocks an injection.
/// Codomains of size ten or more are outside this check.
pub fn injection_blocked(slots: u8) -> bool {
    slots < LABEL_COUNT && carrier_size(slots) < LABEL_COUNT
}

/// Identity board on ten slots. The one injective board in the census.
pub fn identity_board() -> [u8; 10] {
    let mut slots = [0u8; 10];
    let mut index = 0u8;
    while index < LABEL_COUNT {
        slots[usize::from(index)] = index;
        index += 1;
    }
    slots
}

/// `true` when `slots` sends the ten labels to distinct ids below `n`.
/// `n` above ten is not a row of this census.
pub fn is_injective(slots: &[u8; 10], n: u8) -> bool {
    if n > LABEL_COUNT {
        return false;
    }
    let mut seen = [false; 10];
    for &slot in slots {
        if slot >= n || seen[usize::from(slot)] {
            return false;
        }
        seen[usize::from(slot)] = true;
    }
    true
}

/// First repeated address when two labels share a slot below `n`.
/// `None` when the ten labels land on distinct in-range slots, or when a
/// label falls outside the carrier.
pub fn collision(slots: &[u8; 10], n: u8) -> Option<(usize, usize)> {
    if n > LABEL_COUNT {
        return None;
    }
    let mut first = [None; 10];
    for (index, &slot) in slots.iter().enumerate() {
        if slot >= n {
            return None;
        }
        if let Some(earlier) = first[usize::from(slot)] {
            return Some((earlier, index));
        }
        first[usize::from(slot)] = Some(index);
    }
    None
}

/// One attempted placement into `n` slots: the ids `0..n`, then slot 0.
/// `None` when `n` is 0 or above ten. For `n` below ten the repeat is slot 0.
pub fn greedy_slots(n: u8) -> Option<[u8; 10]> {
    if n == 0 || n > LABEL_COUNT {
        return None;
    }
    let mut slots = [0u8; 10];
    for index in 0..LABEL_COUNT {
        slots[usize::from(index)] = if index < n { index } else { 0 };
    }
    Some(slots)
}

/// Write one labeling. Two labels that disagree on one slot fail.
pub fn writes_labels(slots: &[u8; 10], n: u8, labels: [bool; 10]) -> bool {
    if n > LABEL_COUNT {
        return false;
    }
    let mut cell = [None; 10];
    for index in 0..10 {
        let slot = slots[index];
        if slot >= n {
            return false;
        }
        match cell[usize::from(slot)] {
            None => cell[usize::from(slot)] = Some(labels[index]),
            Some(value) if value == labels[index] => {}
            Some(_) => return false,
        }
    }
    true
}

/// Labeling that is true only at `index`.
pub fn label_only_at(index: usize) -> [bool; 10] {
    let mut labels = [false; 10];
    if index < 10 {
        labels[index] = true;
    }
    labels
}

/// A shared slot refuses the labeling that is true at only one of the two addresses.
pub fn disagreed_write_fails(slots: &[u8; 10], n: u8) -> bool {
    let Some((_earlier, later)) = collision(slots, n) else {
        return false;
    };
    !writes_labels(slots, n, label_only_at(later))
}

/// Counts the short carriers, checks the identity board, and checks the shared cell.
pub fn floor_census() -> FloorCensus {
    let mut carriers_short = 0u8;
    for n in 0..LABEL_COUNT {
        if injection_blocked(n) {
            carriers_short += 1;
        }
    }
    let identity = identity_board();
    let mut identity_labelings = 0u16;
    for mask in 0..LABELINGS {
        let mut labels = [false; 10];
        for index in 0..10 {
            labels[index] = (mask >> index) & 1 == 1;
        }
        if writes_labels(&identity, LABEL_COUNT, labels) {
            identity_labelings += 1;
        }
    }
    let probe = probe_and_anchor_slots();
    FloorCensus {
        carriers_below_ten: LABEL_COUNT,
        carriers_short,
        identity_injective: is_injective(&identity, LABEL_COUNT),
        identity_labelings,
        probe_injective: is_injective(&probe, BOARD_SLOTS),
        shared_write_fails: disagreed_write_fails(&probe, BOARD_SLOTS),
    }
}

/// Lean `chainNeg`. `None` off the three-element carrier.
pub fn chain_neg(value: u8) -> Option<u8> {
    match value {
        0 => Some(2),
        1 | 2 => Some(0),
        _ => None,
    }
}

fn chain_max(left: u8, right: u8) -> u8 {
    if left > right { left } else { right }
}

/// `max(¬v, ¬¬v) = 2` on the chain. `false` off the carrier.
pub fn wlem_holds(value: u8) -> bool {
    let Some(neg) = chain_neg(value) else {
        return false;
    };
    let Some(neg_neg) = chain_neg(neg) else {
        return false;
    };
    chain_max(neg, neg_neg) == 2
}

/// `max(v, ¬v) = 2` on the chain. Fails at [`MIDDLE`].
pub fn em_holds(value: u8) -> bool {
    let Some(neg) = chain_neg(value) else {
        return false;
    };
    chain_max(value, neg) == 2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_and_gluing_named_lifts_agree_through_horizon_eight() {
        assert_eq!(NAMED_LIFTS.len(), 2);
        assert_eq!(STATES.len(), 4);
        let census = trace_census();
        assert_eq!(census.lifts, 2);
        assert_eq!(census.states, 4);
        assert_eq!(census.horizons, 9);
        assert_eq!(census.visible_agreements, 36);
        assert_eq!(census.sheet_moves, 4);
        assert_eq!(census.trivial_returns, 4);
        assert_eq!(census.hidden_splits_at_two, 4);
        for &state in &STATES {
            assert_eq!(step(Lift::Trivial, state).0, !state.0);
            assert_eq!(step(Lift::Sheet, state).0, !state.0);
            assert_ne!(iter(Lift::Sheet, 2, state), state);
            assert_eq!(iter(Lift::Trivial, 2, state), state);
            assert_ne!(iter(Lift::Sheet, 2, state).1, iter(Lift::Trivial, 2, state).1);
            for horizon in 0..=HORIZON_LAST {
                let visible = expected_visible(state, horizon);
                assert_eq!(trace(Lift::Sheet, state, horizon), visible);
                assert_eq!(trace(Lift::Trivial, state, horizon), visible);
            }
        }
        let start = (false, false);
        assert_eq!(iter(Lift::Sheet, 2, start), (false, true));
        assert_eq!(iter(Lift::Trivial, 2, start), start);
        assert_eq!(trace(Lift::Sheet, start, 0), false);
        assert_eq!(trace(Lift::Sheet, start, 8), false);
    }

    #[test]
    fn trace_and_gluing_six_slot_windows_share_one_cell() {
        for probe in 0..PROBES {
            for left in 0..PROBES {
                for right in 0..PROBES {
                    assert_eq!(window(probe, left) == window(probe, right), left == right);
                }
            }
            for offset in 0..PROBES {
                let slot = window(probe, offset).expect("Fin 3 pair lands in Fin 6");
                assert_ne!(slot, ANCHOR);
                assert!(slot < BOARD_SLOTS);
            }
        }
        for probe in 0..PROBES {
            for other in 0..PROBES {
                assert_eq!(window(probe, 0) == window(other, 0), probe == other);
            }
        }
        assert_eq!(window(0, 1), Some(1));
        assert_eq!(window(1, 0), Some(1));
        assert_eq!(window(0, 0), Some(0));
        assert_eq!(window(2, 2), Some(4));
        assert_eq!(window(3, 0), None);
        let slots = probe_and_anchor_slots();
        assert_eq!(slots, [0, 1, 2, 1, 2, 3, 2, 3, 4, 5]);
        assert_eq!(collision(&slots, BOARD_SLOTS), Some((1, 3)));
        assert!(!is_injective(&slots, BOARD_SLOTS));
        assert!(disagreed_write_fails(&slots, BOARD_SLOTS));
        assert!(!writes_labels(&slots, BOARD_SLOTS, label_only_at(3)));
    }

    #[test]
    fn trace_and_gluing_ten_labels_need_ten_slots() {
        let census = floor_census();
        assert_eq!(census.carriers_below_ten, 10);
        assert_eq!(census.carriers_short, 10);
        assert!(census.identity_injective);
        assert_eq!(census.identity_labelings, LABELINGS);
        assert!(!census.probe_injective);
        assert!(census.shared_write_fails);
        for n in 0..LABEL_COUNT {
            assert_eq!(carrier_size(n), n);
            assert!(injection_blocked(n));
            assert!(n < LABEL_COUNT);
        }
        assert_eq!(greedy_slots(0), None);
        for n in 1..LABEL_COUNT {
            let slots = greedy_slots(n).expect("positive carrier below ten");
            assert!(collision(&slots, n).is_some());
            assert!(disagreed_write_fails(&slots, n));
            assert!(!is_injective(&slots, n));
        }
        let identity = identity_board();
        assert_eq!(identity, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
        assert_eq!(collision(&identity, LABEL_COUNT), None);
        assert!(!disagreed_write_fails(&identity, LABEL_COUNT));
        assert_eq!(carrier_size(LABEL_COUNT), LABEL_COUNT);
        assert!(!injection_blocked(LABEL_COUNT));
        assert!(!is_injective(&identity, LABEL_COUNT + 1));
        assert_eq!(greedy_slots(LABEL_COUNT + 1), None);
    }

    #[test]
    fn trace_and_gluing_chain_separates_wlem_from_em() {
        assert_eq!(chain_neg(0), Some(2));
        assert_eq!(chain_neg(1), Some(0));
        assert_eq!(chain_neg(2), Some(0));
        assert_eq!(chain_neg(3), None);
        for &value in &CHAIN {
            assert!(wlem_holds(value));
        }
        assert!(!em_holds(MIDDLE));
        assert!(!wlem_holds(3));
        assert!(!em_holds(3));
    }
}
