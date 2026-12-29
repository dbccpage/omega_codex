//! DER-16039 (`STAKE-MENU-TRANSPORT`).
//!
//! Finite census of `fm/lean/WitnessedDifference/StakeMenuTransport.lean`.
//! The Lean file is not changed. `unique_spec`, `mem_profile`, `profile_le`,
//! `profile_card_iso`, `observe_iso`, `reading_carried`, and
//! `transport_increasing` stay there. Each quantifies over every context list
//! or every regime isomorphism. This census does not list those.
//!
//! Task: decide whether the two orbit readings of one rule agree with a
//! target label. Comparison class: the nine menu rules, the three stake
//! labels, both orbit bits, and the one empty observation named by
//! `label_maps_separate`. Cost measure: two verdict reads, one per orbit
//! bit. No other observation is scanned. The census does not replace
//! `readsLabel_agrees` on an arbitrary regime, and it does not replace
//! `reading_carried`.
//!
//! Task: decide whether equal observable lists still differ once the verdict
//! function is appended. Comparison class: the pairs `(E3, E4)` and
//! `(E2, E7)`, their observable lists, and the empty observation. Cost
//! measure: one verdict comparison per pair. The census does not separate
//! any other pair of rules.
//!
//! Task: find the least refined capability count on the declared engine
//! product. Comparison class: nine rules, two measures, two validity flags,
//! and four continuation modes, 144 declarations. Cost measure: one refined
//! count per declaration. Index `144` and any declaration outside this
//! product are not scanned. The census does not replace `refined_minimum`
//! by a host-wide engine bound.
//!
//! Task: decide whether `directionalStake` carries one label on the two
//! ordered pairs named in `uniform_not_necessary`. Comparison class: `(0, 1)`
//! and `(1, 0)`. Cost measure: two label reads. The census does not decide
//! uniformity on every pair of naturals, and it does not transport
//! `HasDemand` along a regime isomorphism.

/// Menu rules `E1` through `E9`, in source order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    E1,
    E2,
    E3,
    E4,
    E5,
    E6,
    E7,
    E8,
    E9,
}

/// The nine rules. A tenth rule is not a row.
pub const RULES: [Rule; 9] = [
    Rule::E1,
    Rule::E2,
    Rule::E3,
    Rule::E4,
    Rule::E5,
    Rule::E6,
    Rule::E7,
    Rule::E8,
    Rule::E9,
];

/// Observables declared for the nine rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observable {
    ProfileEquality,
    ProfileEmptiness,
    ProfileSize,
    PairOrbitMembership,
    ClassCount,
    RequirementPattern,
}

/// Stake labels. `directionalStake` uses `Apart` and `Free` on the named pairs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Label {
    Apart,
    Same,
    Free,
}

/// The six fields of Lean `Observation`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Observation {
    pub equal_profiles: bool,
    pub left_size: u8,
    pub right_size: u8,
    pub one_orbit: bool,
    pub classes: u8,
    pub requirement: bool,
}

/// The cell `label_maps_separate` decides: `⟨true, 0, 0, true, 1, false⟩`.
pub const EMPTY_CELL: Observation = Observation {
    equal_profiles: true,
    left_size: 0,
    right_size: 0,
    one_orbit: true,
    classes: 1,
    requirement: false,
};

/// How many verdicts `readsLabel` reads on the empty cell. One per orbit bit.
pub const ORBIT_READS: u8 = 2;

/// Declared engine product `9 * 2 * 2 * 4`.
pub const ENGINE_COUNT: usize = 144;

/// Least refined count in `refined_minimum`.
pub const REFINED_FLOOR: u8 = 7;

/// Continuation modes, in the order of `allEngineConts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cont {
    Halt,
    Growth,
    Switch,
    GrowthSwitch,
}

pub const CONTS: [Cont; 4] = [Cont::Halt, Cont::Growth, Cont::Switch, Cont::GrowthSwitch];

/// One declaration in the product. `measure` is false for `mu1`. `validity` is false for `V1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Engine {
    pub rule: Rule,
    pub measure: bool,
    pub validity: bool,
    pub cont: Cont,
}

/// Lean `minEngineE1`.
pub const MIN_ENGINE_E1: Engine = Engine {
    rule: Rule::E1,
    measure: false,
    validity: false,
    cont: Cont::Halt,
};

/// The two ordered pairs read by the contradiction in `uniform_not_necessary`.
pub const NAMED_PAIRS: [(u8, u8); 2] = [(0, 1), (1, 0)];

/// Outcome of comparing the two orbit verdicts with one label.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrbitRead {
    /// Both orbit bits return the label. Lean `True`.
    Both,
    /// Only the true orbit returns the label. Lean `OneOrbit`.
    OnlyTrue,
    /// Only the false orbit returns the label. Lean `¬ OneOrbit`.
    OnlyFalse,
    /// Neither orbit returns the label. Lean `False`.
    Neither,
}

/// One pass over the 144 declarations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefinedCensus {
    pub declarations_read: u16,
    pub minimum: u8,
    pub attained_at_min_engine_e1: bool,
    pub below_floor: u16,
}

/// Declared observable list. `E6` is the only rule with two observables.
pub fn rule_observables(rule: Rule) -> &'static [Observable] {
    use Observable::*;
    match rule {
        Rule::E1 => &[ProfileEquality],
        Rule::E2 => &[ProfileEmptiness],
        Rule::E3 => &[PairOrbitMembership],
        Rule::E4 => &[PairOrbitMembership],
        Rule::E5 => &[ProfileSize],
        Rule::E6 => &[ProfileSize, PairOrbitMembership],
        Rule::E7 => &[ProfileEmptiness],
        Rule::E8 => &[RequirementPattern],
        Rule::E9 => &[ClassCount],
    }
}

/// Lean `verdict`. Sizes and class counts are the numbers stored on the observation.
pub fn verdict(rule: Rule, observation: Observation) -> Label {
    match rule {
        Rule::E1 => {
            if observation.equal_profiles {
                Label::Same
            } else {
                Label::Apart
            }
        }
        Rule::E2 => {
            if observation.left_size == 0 && observation.right_size == 0 {
                Label::Same
            } else {
                Label::Apart
            }
        }
        Rule::E3 => {
            if observation.one_orbit {
                Label::Same
            } else {
                Label::Apart
            }
        }
        Rule::E4 => {
            if observation.one_orbit {
                Label::Apart
            } else {
                Label::Same
            }
        }
        Rule::E5 => {
            if observation.left_size == observation.right_size {
                Label::Same
            } else {
                Label::Apart
            }
        }
        Rule::E6 => {
            if observation.one_orbit && observation.left_size == observation.right_size {
                Label::Same
            } else {
                Label::Free
            }
        }
        Rule::E7 => {
            if (observation.left_size == 0) != (observation.right_size == 0) {
                Label::Apart
            } else {
                Label::Free
            }
        }
        Rule::E8 => {
            if observation.requirement {
                Label::Apart
            } else {
                Label::Free
            }
        }
        Rule::E9 => {
            if observation.classes == 1 {
                Label::Same
            } else {
                Label::Apart
            }
        }
    }
}

/// Empty cell with the orbit bit set. The other five fields stay as in [`EMPTY_CELL`].
pub fn empty_cell_orbit(one_orbit: bool) -> Observation {
    Observation {
        one_orbit,
        ..EMPTY_CELL
    }
}

/// Lean `readsLabel` on the empty cell. Cost is [`ORBIT_READS`] verdicts.
pub fn reads_label(rule: Rule, label: Label) -> OrbitRead {
    let at_true = verdict(rule, empty_cell_orbit(true)) == label;
    let at_false = verdict(rule, empty_cell_orbit(false)) == label;
    match (at_true, at_false) {
        (true, true) => OrbitRead::Both,
        (true, false) => OrbitRead::OnlyTrue,
        (false, true) => OrbitRead::OnlyFalse,
        (false, false) => OrbitRead::Neither,
    }
}

/// `readsLabel ↔ verdict(observe b) = label` under the supplied orbit bit.
///
/// The Lean hypothesis is `b = true ↔ OneOrbit`. Here `one_orbit` is that bit
/// and `b` is the orbit passed to `observe`. They are not read off a regime.
pub fn reads_agrees(rule: Rule, label: Label, one_orbit: bool, b: bool) -> bool {
    let left = match reads_label(rule, label) {
        OrbitRead::Both => true,
        OrbitRead::OnlyTrue => one_orbit,
        OrbitRead::OnlyFalse => !one_orbit,
        OrbitRead::Neither => false,
    };
    let right = verdict(rule, empty_cell_orbit(b)) == label;
    left == right
}

/// Observable lists agree, and the verdicts differ on the empty cell.
/// Differing at that cell is enough for the appended label maps to differ.
pub fn separated_by_label_map(left: Rule, right: Rule) -> bool {
    rule_observables(left) == rule_observables(right)
        && verdict(left, EMPTY_CELL) != verdict(right, EMPTY_CELL)
}

/// `3 + rule observables + one measure + validity clauses + continuation`.
pub fn engine_cap_count1(engine: Engine) -> u8 {
    let clauses = if engine.validity { 2 } else { 1 };
    let cont = match engine.cont {
        Cont::Halt => 0,
        Cont::Growth | Cont::Switch => 1,
        Cont::GrowthSwitch => 2,
    };
    3 + u8::try_from(rule_observables(engine.rule).len()).unwrap_or(u8::MAX)
        + 1
        + clauses
        + cont
}

/// Lean `refinedCount`: the capability count plus the one label-map entry.
pub fn refined_count(engine: Engine) -> u8 {
    engine_cap_count1(engine).saturating_add(1)
}

/// Declaration `index` in the `allEngines` order. `None` at [`ENGINE_COUNT`] and above.
pub fn engine_at(index: usize) -> Option<Engine> {
    if index >= ENGINE_COUNT {
        return None;
    }
    Some(Engine {
        rule: RULES[index / 16],
        measure: (index / 8) % 2 == 1,
        validity: (index / 4) % 2 == 1,
        cont: CONTS[index % 4],
    })
}

/// One refined count for each of the 144 declarations.
pub fn refined_census() -> RefinedCensus {
    let mut minimum = u8::MAX;
    let mut below_floor = 0u16;
    let mut attained = false;
    let mut declarations_read = 0u16;
    for index in 0..ENGINE_COUNT {
        let Some(engine) = engine_at(index) else {
            continue;
        };
        declarations_read += 1;
        let count = refined_count(engine);
        if count < minimum {
            minimum = count;
        }
        if count < REFINED_FLOOR {
            below_floor += 1;
        }
        if engine == MIN_ENGINE_E1 {
            attained = count == REFINED_FLOOR;
        }
    }
    RefinedCensus {
        declarations_read,
        minimum,
        attained_at_min_engine_e1: attained,
        below_floor,
    }
}

/// Label of `directionalStake` on a named pair. `None` off those two pairs.
pub fn directional_stake(i: u8, j: u8) -> Option<Label> {
    if !NAMED_PAIRS.contains(&(i, j)) {
        return None;
    }
    Some(if i < j { Label::Apart } else { Label::Free })
}

/// Whether one label sits on both named distinct pairs.
pub fn uniform_on_named_pairs() -> bool {
    let Some(low) = directional_stake(0, 1) else {
        return false;
    };
    let Some(high) = directional_stake(1, 0) else {
        return false;
    };
    low == high
}

#[cfg(test)]
mod tests {
    use super::*;

    const LABELS: [Label; 3] = [Label::Apart, Label::Same, Label::Free];

    /// Verdicts on the empty cell at orbit true, then orbit false, in rule order.
    const EMPTY_VERDICTS: [(Label, Label); 9] = [
        (Label::Same, Label::Same),
        (Label::Same, Label::Same),
        (Label::Same, Label::Apart),
        (Label::Apart, Label::Same),
        (Label::Same, Label::Same),
        (Label::Same, Label::Free),
        (Label::Free, Label::Free),
        (Label::Free, Label::Free),
        (Label::Same, Label::Same),
    ];

    #[test]
    fn stake_menu_empty_cell_readings_agree() {
        assert_eq!(RULES.len(), 9);
        assert_eq!(ORBIT_READS, 2);
        for (index, &rule) in RULES.iter().enumerate() {
            let (at_true, at_false) = EMPTY_VERDICTS[index];
            assert_eq!(verdict(rule, empty_cell_orbit(true)), at_true);
            assert_eq!(verdict(rule, empty_cell_orbit(false)), at_false);
            for &label in &LABELS {
                let expected = match (at_true == label, at_false == label) {
                    (true, true) => OrbitRead::Both,
                    (true, false) => OrbitRead::OnlyTrue,
                    (false, true) => OrbitRead::OnlyFalse,
                    (false, false) => OrbitRead::Neither,
                };
                assert_eq!(reads_label(rule, label), expected);
                for &one_orbit in &[false, true] {
                    assert!(reads_agrees(rule, label, one_orbit, one_orbit));
                }
            }
        }
        assert!(
            !reads_agrees(Rule::E4, Label::Apart, true, false),
            "dropping the orbit hypothesis fails on E4"
        );
        assert_eq!(verdict(Rule::E2, EMPTY_CELL), Label::Same);
        assert_eq!(verdict(Rule::E5, EMPTY_CELL), Label::Same);
        assert_eq!(verdict(Rule::E6, EMPTY_CELL), Label::Same);
        assert_eq!(verdict(Rule::E7, EMPTY_CELL), Label::Free);
        assert_eq!(verdict(Rule::E9, EMPTY_CELL), Label::Same);
        assert_eq!(reads_label(Rule::E6, Label::Same), OrbitRead::OnlyTrue);
        assert_eq!(reads_label(Rule::E7, Label::Free), OrbitRead::Both);
        assert_eq!(reads_label(Rule::E7, Label::Apart), OrbitRead::Neither);
    }

    #[test]
    fn stake_menu_label_maps_separate_two_pairs() {
        assert_eq!(
            rule_observables(Rule::E3),
            &[Observable::PairOrbitMembership]
        );
        assert_eq!(
            rule_observables(Rule::E2),
            &[Observable::ProfileEmptiness]
        );
        assert!(separated_by_label_map(Rule::E3, Rule::E4));
        assert!(separated_by_label_map(Rule::E2, Rule::E7));
        assert_eq!(verdict(Rule::E3, EMPTY_CELL), Label::Same);
        assert_eq!(verdict(Rule::E4, EMPTY_CELL), Label::Apart);
        assert_eq!(verdict(Rule::E2, EMPTY_CELL), Label::Same);
        assert_eq!(verdict(Rule::E7, EMPTY_CELL), Label::Free);
        assert!(!separated_by_label_map(Rule::E1, Rule::E5));
    }

    #[test]
    fn stake_menu_refined_count_floor_on_144() {
        let census = refined_census();
        assert_eq!(census.declarations_read, u16::try_from(ENGINE_COUNT).unwrap());
        assert_eq!(census.minimum, REFINED_FLOOR);
        assert!(census.attained_at_min_engine_e1);
        assert_eq!(census.below_floor, 0);
        assert_eq!(engine_at(0), Some(MIN_ENGINE_E1));
        assert_eq!(refined_count(MIN_ENGINE_E1), REFINED_FLOOR);
        assert_eq!(engine_cap_count1(MIN_ENGINE_E1), REFINED_FLOOR - 1);
        assert_eq!(engine_at(ENGINE_COUNT), None);
        let mut seen = 0usize;
        for index in 0..ENGINE_COUNT {
            let engine = engine_at(index).expect("inside the product");
            assert_eq!(refined_count(engine), engine_cap_count1(engine) + 1);
            assert!(refined_count(engine) >= REFINED_FLOOR);
            seen += 1;
        }
        assert_eq!(seen, 144);
        assert_eq!(rule_observables(Rule::E6).len(), 2);
    }

    #[test]
    fn stake_menu_directional_stake_not_uniform_on_named_pairs() {
        assert_eq!(NAMED_PAIRS.len(), 2);
        assert_eq!(directional_stake(0, 1), Some(Label::Apart));
        assert_eq!(directional_stake(1, 0), Some(Label::Free));
        assert!(!uniform_on_named_pairs());
        assert_eq!(directional_stake(0, 0), None);
        assert_eq!(directional_stake(1, 2), None);
    }
}
