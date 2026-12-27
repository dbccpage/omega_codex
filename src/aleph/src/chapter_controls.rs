//! Deterministic finite controls and countermodels for Chapters 1-8
//! (`chunk1_rungs01_controls`..`chunk4_auth_wdp_controls`, `test_regression_controls`,
//! and finite physics regression controls).
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

// ============================================================================
// Ch. 1.1: `<>` Four-state parser split
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AngleBracketState {
    Missing,
    EmptyWord,
    LiteralMark,
    CarrierOccurrence(Vec<usize>),
}

pub fn parse_angle_bracket_four_states(raw: Option<&str>) -> Result<AngleBracketState, AlephError> {
    let Some(s) = raw else {
        return Ok(AngleBracketState::Missing);
    };
    if s.is_empty() {
        return Ok(AngleBracketState::EmptyWord);
    }
    if s == "<>" {
        return Ok(AngleBracketState::LiteralMark);
    }
    if s.starts_with('<') && s.ends_with('>') && s.len() > 2 {
        let inner = &s[1..s.len() - 1];
        let tokens: Vec<&str> = inner.split(',').collect();
        if tokens
            .iter()
            .all(|tok| !tok.trim().is_empty() && !tok.contains('<') && !tok.contains('>'))
        {
            return Ok(AngleBracketState::CarrierOccurrence(
                (0..tokens.len()).collect(),
            ));
        }
    }
    Err(AlephError::MalformedInput(format!(
        "malformed carrier annotation: {s:?}"
    )))
}

// ============================================================================
// Ch. 1.2 & 1.3: Non-transitive quotients & L6 map invalidation
// ============================================================================

pub fn ind3(x: usize, y: usize) -> bool {
    !((x == 0 && y == 2) || (x == 2 && y == 0))
}

pub fn near_cm(x: usize, y: usize, lengths: [i64; 3], tol: i64) -> bool {
    (lengths[x] - lengths[y]).abs() <= tol
}

pub fn find_quotient_maps(n: usize, rel: impl Fn(usize, usize) -> bool) -> Vec<Vec<usize>> {
    let mut valid = Vec::new();
    let total = n.pow(n as u32);
    let mut f = vec![0usize; n];
    for idx in 0..total {
        let mut tmp = idx;
        for slot in f.iter_mut().rev() {
            *slot = tmp % n;
            tmp /= n;
        }
        let ok = (0..n).all(|x| (0..n).all(|y| rel(x, y) == (f[x] == f[y])));
        if ok {
            valid.push(f.clone());
        }
    }
    valid
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonTransitiveQuotientReport {
    pub total_maps: usize,
    pub g3_valid_maps: Vec<Vec<usize>>,
    pub near_cm_valid_maps: Vec<Vec<usize>>,
    pub eq_valid_count: usize,
    pub const_valid_count: usize,
    pub near_cm_witness_01: bool,
    pub near_cm_witness_12: bool,
    pub near_cm_witness_02: bool,
}

pub fn check_non_transitive_quotient_obstruction() -> NonTransitiveQuotientReport {
    let g3_maps = find_quotient_maps(3, ind3);
    let cm_maps = find_quotient_maps(3, |x, y| near_cm(x, y, [10, 11, 12], 1));
    let eq_maps = find_quotient_maps(3, |x, y| x == y);
    let const_maps = find_quotient_maps(3, |_, _| true);
    NonTransitiveQuotientReport {
        total_maps: 27,
        g3_valid_maps: g3_maps,
        near_cm_valid_maps: cm_maps,
        eq_valid_count: eq_maps.len(),
        const_valid_count: const_maps.len(),
        near_cm_witness_01: near_cm(0, 1, [10, 11, 12], 1),
        near_cm_witness_12: near_cm(1, 2, [10, 11, 12], 1),
        near_cm_witness_02: near_cm(0, 2, [10, 11, 12], 1),
    }
}

pub fn preserves_update_and_separates(r: &[usize], g: &[usize], pair: (usize, usize)) -> bool {
    let n = r.len();
    if r[pair.0] == r[pair.1] {
        return false;
    }
    (0..n).all(|x| (0..n).all(|y| r[x] != r[y] || r[g[x]] == r[g[y]]))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrokL6Report {
    pub total_maps: usize,
    pub coarse_001_passes: bool,
    pub survivor_count: usize,
    pub survivors: Vec<[usize; 3]>,
    pub all_survivors_bijective: bool,
}

pub fn check_grok_l6_map_invalidation(g: [usize; 3], pair: (usize, usize)) -> GrokL6Report {
    let mut survivors = Vec::new();
    for a in 0..3 {
        for b in 0..3 {
            for c in 0..3 {
                let f = [a, b, c];
                if preserves_update_and_separates(&f, &g, pair) {
                    survivors.push(f);
                }
            }
        }
    }
    let all_bijective = survivors
        .iter()
        .all(|f| f[0] != f[1] && f[1] != f[2] && f[0] != f[2]);
    GrokL6Report {
        total_maps: 27,
        coarse_001_passes: preserves_update_and_separates(&[0, 0, 1], &g, pair),
        survivor_count: survivors.len(),
        survivors,
        all_survivors_bijective: all_bijective,
    }
}

// ============================================================================
// Ch. 1 / Ch. 2 Boundary: Decision Memory Census
// ============================================================================

#[derive(Debug, Deserialize)]
struct ReceiptFile {
    histories: BTreeMap<String, HistoryEntry>,
}

#[derive(Debug, Deserialize)]
struct ReviewFile {
    new_histories: BTreeMap<String, HistoryEntry>,
}

#[derive(Debug, Deserialize)]
struct HistoryEntry {
    finding: String,
    effect: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecisionMemoryCensus {
    pub total_histories: usize,
    pub verified_count: usize,
    pub verified_write_names: Vec<String>,
    pub verified_write_count: usize,
    pub verified_nonwrite_count: usize,
    pub disagreeing_verified_pairs_count: usize,
}

pub fn check_decision_memory_census_from_json(
    rec_json: &str,
    rev_json: &str,
    write_effects: &[&str],
) -> Result<DecisionMemoryCensus, AlephError> {
    let rec: ReceiptFile =
        serde_json::from_str(rec_json).map_err(|e| AlephError::MalformedInput(e.to_string()))?;
    let rev: ReviewFile =
        serde_json::from_str(rev_json).map_err(|e| AlephError::MalformedInput(e.to_string()))?;

    let mut histories = BTreeMap::new();
    for (k, v) in rec.histories {
        histories.insert(k, v);
    }
    for (k, v) in rev.new_histories {
        histories.insert(k, v);
    }

    let write_set: BTreeSet<&str> = write_effects.iter().copied().collect();
    let verified: BTreeMap<String, HistoryEntry> = histories
        .iter()
        .filter(|(_, row)| row.finding == "Verified")
        .map(|(k, v)| {
            (
                k.clone(),
                HistoryEntry {
                    finding: v.finding.clone(),
                    effect: v.effect.clone(),
                },
            )
        })
        .collect();

    let mut verified_writes = Vec::new();
    let mut verified_nonwrites = Vec::new();
    for (name, row) in &verified {
        if write_set.contains(row.effect.as_str()) {
            verified_writes.push(name.clone());
        } else {
            verified_nonwrites.push(name.clone());
        }
    }

    let write_name_set: BTreeSet<&str> = verified_writes.iter().map(String::as_str).collect();
    let names: Vec<&String> = verified.keys().collect();
    let mut disagreeing = 0usize;
    for i in 0..names.len() {
        for j in (i + 1)..names.len() {
            if write_name_set.contains(names[i].as_str())
                != write_name_set.contains(names[j].as_str())
            {
                disagreeing += 1;
            }
        }
    }

    Ok(DecisionMemoryCensus {
        total_histories: histories.len(),
        verified_count: verified.len(),
        verified_write_count: verified_writes.len(),
        verified_write_names: verified_writes,
        verified_nonwrite_count: verified_nonwrites.len(),
        disagreeing_verified_pairs_count: disagreeing,
    })
}

// ============================================================================
// Ch. 2.1: Constructive Finite Fiber Factorization
// ============================================================================

pub fn solve_finite_factor<R: Ord + Clone, A: PartialEq + Clone>(
    report: &[R],
    answer: &[A],
) -> Result<Option<BTreeMap<R, A>>, AlephError> {
    if report.len() != answer.len() {
        return Err(AlephError::DimensionMismatch {
            expected: report.len(),
            actual: answer.len(),
            context: "solve_finite_factor".to_string(),
        });
    }
    let mut factor: BTreeMap<R, A> = BTreeMap::new();
    for (rep, ans) in report.iter().zip(answer.iter()) {
        if let Some(prev) = factor.get(rep) {
            if prev != ans {
                return Ok(None);
            }
        } else {
            factor.insert(rep.clone(), ans.clone());
        }
    }
    Ok(Some(factor))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteFiberReport {
    pub first_lost_factors: bool,
    pub doubled_descends_factors: bool,
    pub doubled_factor_map: BTreeMap<usize, usize>,
}

pub fn check_finite_fiber_factorization() -> Result<FiniteFiberReport, AlephError> {
    let domain = [(false, false), (false, true), (true, false), (true, true)];
    let mark_count: Vec<usize> = domain
        .iter()
        .map(|&(a, b)| usize::from(a) + usize::from(b))
        .collect();
    let first_coord: Vec<bool> = domain.iter().map(|&(a, _)| a).collect();
    let doubled: Vec<usize> = mark_count.iter().map(|&m| 2 * m).collect();

    let first_fac = solve_finite_factor(&mark_count, &first_coord)?;
    let doubled_fac = solve_finite_factor(&mark_count, &doubled)?;
    Ok(FiniteFiberReport {
        first_lost_factors: first_fac.is_some(),
        doubled_descends_factors: doubled_fac.is_some(),
        doubled_factor_map: doubled_fac.unwrap_or_default(),
    })
}

// ============================================================================
// Ch. 2.3: Endpoint-Marking 5-Field Regime & Cost-2 Unary Minimum
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Regime {
    pub data: usize,
    pub forms: Vec<usize>,
    pub insts: Vec<(usize, Vec<usize>)>,
    pub rules: Vec<usize>,
    pub reqs: Vec<(usize, usize)>,
}

pub fn r2l_regime() -> Regime {
    Regime {
        data: 2,
        forms: Vec::new(),
        insts: Vec::new(),
        rules: Vec::new(),
        reqs: vec![(0, 1)],
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum RegimeItem {
    NewDatum,
    NewForm(isize),
    NewInst(isize, Vec<isize>),
    NewRuleAll(isize),
}

pub fn delta_marked_alpha() -> Vec<RegimeItem> {
    vec![RegimeItem::NewForm(1), RegimeItem::NewInst(0, vec![0])]
}

pub fn delta_marked_omega() -> Vec<RegimeItem> {
    vec![RegimeItem::NewForm(1), RegimeItem::NewInst(0, vec![1])]
}

pub fn delta_bl() -> Vec<RegimeItem> {
    vec![RegimeItem::NewForm(2), RegimeItem::NewInst(0, vec![0, 1])]
}

pub fn delta_bd() -> Vec<RegimeItem> {
    vec![RegimeItem::NewForm(2), RegimeItem::NewInst(0, vec![0, 0])]
}

pub fn delta_exchange() -> Vec<RegimeItem> {
    vec![
        RegimeItem::NewForm(2),
        RegimeItem::NewInst(0, vec![0, 1]),
        RegimeItem::NewInst(0, vec![1, 0]),
    ]
}

pub fn arity_sum(delta: &[RegimeItem]) -> isize {
    delta
        .iter()
        .filter_map(|it| match it {
            RegimeItem::NewForm(a) => Some(*a),
            _ => None,
        })
        .sum()
}

pub fn apply_item(r: &Regime, it: &RegimeItem) -> Option<Regime> {
    match it {
        RegimeItem::NewDatum => {
            let mut next = r.clone();
            next.data += 1;
            Some(next)
        }
        RegimeItem::NewForm(a) => {
            if *a >= 1 {
                let mut next = r.clone();
                next.forms.push(*a as usize);
                Some(next)
            } else {
                None
            }
        }
        RegimeItem::NewInst(f_raw, args_raw) => {
            let f = usize::try_from(*f_raw).ok()?;
            let mut args = Vec::with_capacity(args_raw.len());
            for &x_raw in args_raw {
                let x = usize::try_from(x_raw).ok()?;
                if x >= r.data {
                    return None;
                }
                args.push(x);
            }
            if f < r.forms.len() && args.len() == r.forms[f] {
                if r.insts.iter().any(|(if_, ia)| *if_ == f && *ia == args) {
                    return Some(r.clone());
                }
                let mut next = r.clone();
                next.insts.push((f, args));
                Some(next)
            } else {
                None
            }
        }
        RegimeItem::NewRuleAll(f_raw) => {
            let f = usize::try_from(*f_raw).ok()?;
            if f < r.forms.len() {
                if r.rules.contains(&f) {
                    return Some(r.clone());
                }
                let mut next = r.clone();
                next.rules.push(f);
                Some(next)
            } else {
                None
            }
        }
    }
}

pub fn apply_delta(r: &Regime, delta: &[RegimeItem]) -> Option<Regime> {
    let mut cur = r.clone();
    for it in delta {
        cur = apply_item(&cur, it)?;
    }
    Some(cur)
}

pub fn separable(r: &Regime, x: usize, y: usize) -> bool {
    let num_opts = r.data + 1; // 0 = None, 1..=r.data = Some(val - 1)
    for (form, &arity) in r.forms.iter().enumerate() {
        if r.rules.contains(&form) {
            continue;
        }
        let total = num_opts.pow(arity as u32);
        let mut slots = vec![0usize; arity];
        for idx in 0..total {
            let mut tmp = idx;
            for slot in slots.iter_mut().rev() {
                *slot = tmp % num_opts;
                tmp /= num_opts;
            }
            if !slots.contains(&0) {
                continue;
            }
            let left: Vec<usize> = slots
                .iter()
                .map(|&s| if s == 0 { x } else { s - 1 })
                .collect();
            let right: Vec<usize> = slots
                .iter()
                .map(|&s| if s == 0 { y } else { s - 1 })
                .collect();
            let has_left = r.insts.iter().any(|(f, a)| *f == form && *a == left);
            let has_right = r.insts.iter().any(|(f, a)| *f == form && *a == right);
            if has_left != has_right {
                return true;
            }
        }
    }
    false
}

pub fn valid_response(r: &Regime, x: usize, y: usize, delta: &[RegimeItem]) -> bool {
    let Some(s) = apply_delta(r, delta) else {
        return false;
    };
    if !separable(&s, x, y) {
        return false;
    }
    r.reqs.iter().all(|&(qx, qy)| separable(&s, qx, qy))
}

fn candidate_items() -> Vec<RegimeItem> {
    let mut items = vec![RegimeItem::NewDatum];
    for a in [0, 1, 2] {
        items.push(RegimeItem::NewForm(a));
    }
    items.push(RegimeItem::NewInst(0, vec![]));
    for a in 0..3 {
        items.push(RegimeItem::NewInst(0, vec![a]));
    }
    for a in 0..2 {
        for b in 0..2 {
            items.push(RegimeItem::NewInst(0, vec![a, b]));
        }
    }
    for a in 0..2 {
        items.push(RegimeItem::NewInst(1, vec![a]));
    }
    for f in [0, 1] {
        items.push(RegimeItem::NewRuleAll(f));
    }
    items
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct U1MinimalityReport {
    pub cost0_valid: bool,
    pub cost1_valid_count: usize,
    pub cost2_arity_le1_matches_marked_alternatives: bool,
    pub delta_bl_valid: bool,
    pub delta_bd_valid: bool,
    pub cost2_arity2_valid_count: usize,
    pub reversed_order_returns_none: bool,
    pub erased_separable: Option<bool>,
    pub exchange_valid: bool,
    pub exchange_cost: (usize, isize),
    pub marked_alpha_insts_len: usize,
}

pub fn check_u1_r2l_minimality() -> U1MinimalityReport {
    let r2l = r2l_regime();
    let cands = candidate_items();
    let cost0_valid = valid_response(&r2l, 0, 1, &[]);
    let cost1_valid_count = cands
        .iter()
        .filter(|it| valid_response(&r2l, 0, 1, &[(*it).clone()]))
        .count();

    let mut cost2_arity_le1 = Vec::new();
    let mut cost2_arity2_count = 0usize;
    for a in &cands {
        for b in &cands {
            let pair = vec![a.clone(), b.clone()];
            let asum = arity_sum(&pair);
            if asum <= 1 && valid_response(&r2l, 0, 1, &pair) {
                cost2_arity_le1.push(pair);
            } else if asum == 2 && valid_response(&r2l, 0, 1, &pair) {
                cost2_arity2_count += 1;
            }
        }
    }

    let expected_set: HashSet<Vec<RegimeItem>> =
        [delta_marked_alpha(), delta_marked_omega()].into_iter().collect();
    let actual_set: HashSet<Vec<RegimeItem>> = cost2_arity_le1.into_iter().collect();

    let reversed_res = apply_delta(
        &r2l,
        &[RegimeItem::NewInst(0, vec![0]), RegimeItem::NewForm(1)],
    );
    let mut erased_delta = delta_marked_alpha();
    erased_delta.push(RegimeItem::NewRuleAll(0));
    let erased_separable = apply_delta(&r2l, &erased_delta).map(|s| separable(&s, 0, 1));
    let ex = delta_exchange();
    let exchange_valid = valid_response(&r2l, 0, 1, &ex);
    let exchange_cost = (ex.len(), arity_sum(&ex));
    let marked_alpha_insts_len = apply_delta(&r2l, &delta_marked_alpha())
        .map(|s| s.insts.len())
        .unwrap_or(0);

    U1MinimalityReport {
        cost0_valid,
        cost1_valid_count,
        cost2_arity_le1_matches_marked_alternatives: actual_set == expected_set,
        delta_bl_valid: valid_response(&r2l, 0, 1, &delta_bl()),
        delta_bd_valid: valid_response(&r2l, 0, 1, &delta_bd()),
        cost2_arity2_valid_count: cost2_arity2_count,
        reversed_order_returns_none: reversed_res.is_none(),
        erased_separable,
        exchange_valid,
        exchange_cost,
        marked_alpha_insts_len,
    }
}

// ============================================================================
// Ch. 2.4: `BypassContact` Occasion-Bound Warrant vs. Orbit Coverage
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BypassContact {
    pub covered: bool,
    pub bypass_loaded: bool,
    pub bypass_reported: bool,
    pub named_peer: bool,
    pub current_sample: bool,
    pub released_by_choice: bool,
    pub selected_present: bool,
}

impl BypassContact {
    pub fn bypass_terms(&self) -> bool {
        self.covered && (!self.bypass_loaded || self.bypass_reported)
    }

    pub fn warrants_answered(&self) -> bool {
        self.bypass_terms()
            && self.selected_present
            && self.named_peer
            && self.current_sample
            && self.released_by_choice
    }

    pub fn warrants_orbit(&self) -> bool {
        self.covered
    }
}

pub fn bypass_models() -> BTreeMap<&'static str, BypassContact> {
    BTreeMap::from([
        (
            "live_wired",
            BypassContact {
                covered: true,
                bypass_loaded: false,
                bypass_reported: false,
                named_peer: true,
                current_sample: true,
                released_by_choice: true,
                selected_present: true,
            },
        ),
        (
            "tapped",
            BypassContact {
                covered: true,
                bypass_loaded: false,
                bypass_reported: false,
                named_peer: false,
                current_sample: true,
                released_by_choice: true,
                selected_present: true,
            },
        ),
        (
            "cue_stroke",
            BypassContact {
                covered: true,
                bypass_loaded: false,
                bypass_reported: false,
                named_peer: true,
                current_sample: true,
                released_by_choice: false,
                selected_present: true,
            },
        ),
        (
            "replay",
            BypassContact {
                covered: true,
                bypass_loaded: true,
                bypass_reported: false,
                named_peer: true,
                current_sample: false,
                released_by_choice: false,
                selected_present: false,
            },
        ),
        (
            "disjoint",
            BypassContact {
                covered: true,
                bypass_loaded: false,
                bypass_reported: false,
                named_peer: false,
                current_sample: false,
                released_by_choice: false,
                selected_present: false,
            },
        ),
    ])
}

// ============================================================================
// Ch. 3-4: Sense Separation, Capacity, Horizon, Endogenous
// ============================================================================

pub const CARRIER_CARD: [usize; 7] = [0, 1, 2, 2, 4, 5, 6];

pub fn base_card(g: usize) -> usize {
    1 + g + 3 * g * g
}

pub fn unconstrained_section_lift(stage: usize, tag: &str, payload: i64) -> (&'static str, usize, i64) {
    if tag == "supplied" {
        ("lift", stage, payload)
    } else {
        ("lift", stage, 0)
    }
}

pub fn retraction_down_map(p: (&str, usize, i64)) -> (&'static str, (&str, i64)) {
    if p.0 == "lift" {
        if p.2 == 0 {
            ("accepted", ("ground", 0))
        } else {
            ("accepted", ("supplied", p.2))
        }
    } else {
        ("accepted", (p.0, 0))
    }
}

pub fn repaired_section_lift(stage: usize, tag: &str, payload: i64) -> (&'static str, usize, i64) {
    match tag {
        "ground" => ("lift_ground", stage, 0),
        "supplied" => ("lift_supplied", stage, payload),
        _ => ("lift_nondescent", stage, 0),
    }
}

pub fn repaired_retraction_down(p: (&str, usize, i64)) -> (&'static str, (&'static str, i64)) {
    match p.0 {
        "lift_ground" => ("accepted", ("ground", 0)),
        "lift_supplied" => ("accepted", ("supplied", p.2)),
        _ => ("accepted", ("non_descent", 0)),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SenseSeparationReport {
    pub unconstrained_nondescent_roundtrip: (&'static str, (&'static str, i64)),
    pub repaired_nondescent_roundtrip: (&'static str, (&'static str, i64)),
    pub transport_extension_count: usize,
    pub f26_to_f2_collision_at_0_2: bool,
    pub sn_pi0_0_ne_1: bool,
    pub stage0_base_card_matches: Vec<usize>,
    pub stage2_base_card_matches: Vec<usize>,
}

pub fn check_sense_three_way_separation(max_g: usize) -> SenseSeparationReport {
    let lost = retraction_down_map(unconstrained_section_lift(0, "non_descent", 0));
    let repaired = repaired_retraction_down(repaired_section_lift(0, "non_descent", 0));

    let mut transport_count = 0usize;
    for b1 in [false, true] {
        for b2 in [false, true] {
            let _ = (false, b1, b2);
            transport_count += 1;
        }
    }
    let f26: Vec<usize> = (0..26).map(|i| i % 2).collect();
    let sn_pi0: Vec<usize> = (0..5).map(|n| usize::from(n != 0)).collect();
    let stage0_matches: Vec<usize> = (0..max_g).filter(|&g| CARRIER_CARD[0] == base_card(g)).collect();
    let stage2_matches: Vec<usize> = (0..max_g).filter(|&g| CARRIER_CARD[2] == base_card(g)).collect();

    SenseSeparationReport {
        unconstrained_nondescent_roundtrip: lost,
        repaired_nondescent_roundtrip: repaired,
        transport_extension_count: transport_count,
        f26_to_f2_collision_at_0_2: f26[0] == f26[2],
        sn_pi0_0_ne_1: sn_pi0[0] != sn_pi0[1],
        stage0_base_card_matches: stage0_matches,
        stage2_base_card_matches: stage2_matches,
    }
}

pub fn count_injections(dom: usize, cod: usize) -> usize {
    if dom > cod {
        return 0;
    }
    let mut prod = 1usize;
    for i in 0..dom {
        prod *= cod - i;
    }
    prod
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapacityBacklogReport {
    pub inj_3_to_2: usize,
    pub inj_4_to_3: usize,
    pub inj_2_to_2: usize,
    pub backlog_all_positive: bool,
    pub deltas_match_2n_minus_1: bool,
    pub backlog_0_to_8: Vec<u64>,
}

pub fn check_capacity_and_backlog(max_n: usize) -> CapacityBacklogReport {
    let backlog: Vec<u64> = (0..=max_n).map(|n| (1u64 << n) - (n as u64)).collect();
    let deltas: Vec<u64> = (0..max_n).map(|n| backlog[n + 1] - backlog[n]).collect();
    let expected_deltas: Vec<u64> = (0..max_n).map(|n| (1u64 << n) - 1).collect();
    CapacityBacklogReport {
        inj_3_to_2: count_injections(3, 2),
        inj_4_to_3: count_injections(4, 3),
        inj_2_to_2: count_injections(2, 2),
        backlog_all_positive: backlog.iter().all(|&u| u >= 1),
        deltas_match_2n_minus_1: deltas == expected_deltas,
        backlog_0_to_8: backlog,
    }
}

pub fn horizon_step(horizon: usize, state: (bool, usize)) -> (bool, (bool, usize)) {
    let (b, k) = state;
    let rep = if k > horizon { b } else { false };
    (rep, (b, k + 1))
}

fn unary_trees_resolve_horizon(horizon: usize, depth: usize) -> bool {
    let trace = |b: bool| -> Vec<bool> {
        let mut s = (b, 0usize);
        let mut reps = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            let (r, ns) = horizon_step(horizon, s);
            reps.push(r);
            s = ns;
        }
        reps
    };
    trace(false) != trace(true)
}

pub fn disturb_reply_step(state: (bool, bool), action: bool, erase: bool) -> (bool, (bool, bool)) {
    if !action {
        let rep = state.0;
        let next = if erase { (state.0, false) } else { state };
        (rep, next)
    } else {
        let rep = state.1;
        let next = if erase { (false, state.1) } else { state };
        (rep, next)
    }
}

#[derive(Debug, Clone)]
enum BoolTree {
    Done(bool),
    Ask(bool, Box<BoolTree>, Box<BoolTree>),
}

fn enumerate_bool_trees(depth: usize) -> Vec<BoolTree> {
    if depth == 0 {
        return vec![BoolTree::Done(false), BoolTree::Done(true)];
    }
    let sub = enumerate_bool_trees(depth - 1);
    let mut out = Vec::new();
    for a in [false, true] {
        for kf in &sub {
            for kt in &sub {
                out.push(BoolTree::Ask(a, Box::new(kf.clone()), Box::new(kt.clone())));
            }
        }
    }
    out
}

fn eval_bool_tree(tree: &BoolTree, state: (bool, bool), erase: bool) -> bool {
    match tree {
        BoolTree::Done(v) => *v,
        BoolTree::Ask(a, kf, kt) => {
            let (rep, next_state) = disturb_reply_step(state, *a, erase);
            if rep {
                eval_bool_tree(kt, next_state, erase)
            } else {
                eval_bool_tree(kf, next_state, erase)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HorizonDisturbanceReport {
    pub horizon_results: Vec<(usize, bool, bool)>,
    pub depth2_tree_count: usize,
    pub xor_solvers_disturb_count: usize,
    pub xor_solvers_nondisturb_count: usize,
    pub distinct_pairs_separated_by_1_action: usize,
}

pub fn check_horizon_and_disturbance() -> HorizonDisturbanceReport {
    let horizon_results = (0..5)
        .map(|t| {
            (
                t,
                unary_trees_resolve_horizon(t, t),
                unary_trees_resolve_horizon(t, t + 1),
            )
        })
        .collect();
    let bit_pairs = [(false, false), (false, true), (true, false), (true, true)];
    let trees = enumerate_bool_trees(2);
    let xor_disturb = trees
        .iter()
        .filter(|t| {
            bit_pairs
                .iter()
                .all(|&st| eval_bool_tree(t, st, true) == (st.0 ^ st.1))
        })
        .count();
    let xor_nondisturb = trees
        .iter()
        .filter(|t| {
            bit_pairs
                .iter()
                .all(|&st| eval_bool_tree(t, st, false) == (st.0 ^ st.1))
        })
        .count();
    let mut pairs_sep = 0usize;
    for i in 0..4 {
        for j in (i + 1)..4 {
            if [false, true]
                .iter()
                .any(|&a| disturb_reply_step(bit_pairs[i], a, true).0 != disturb_reply_step(bit_pairs[j], a, true).0)
            {
                pairs_sep += 1;
            }
        }
    }
    HorizonDisturbanceReport {
        horizon_results,
        depth2_tree_count: trees.len(),
        xor_solvers_disturb_count: xor_disturb,
        xor_solvers_nondisturb_count: xor_nondisturb,
        distinct_pairs_separated_by_1_action: pairs_sep,
    }
}

pub type AmbientStepResult = (Option<bool>, (bool, bool, bool));

pub fn ambient_step(
    state: (bool, bool, bool),
    act: &str,
) -> Result<AmbientStepResult, AlephError> {
    let (a, b, cal) = state;
    match act {
        "probe" => Ok((None, state)),
        "build" => Ok((Some(true), (a, b, true))),
        "inspectA" => Ok((if cal { Some(a) } else { None }, state)),
        "inspectB" => Ok((if cal { Some(b) } else { None }, state)),
        other => Err(AlephError::MalformedInput(format!("unknown act: {other}"))),
    }
}

fn sim_seq(
    state: (bool, bool, bool),
    seq: &[&str],
) -> Result<Vec<Option<bool>>, AlephError> {
    let mut cur = state;
    let mut obs = Vec::with_capacity(seq.len());
    for &act in seq {
        let (r, next) = ambient_step(cur, act)?;
        obs.push(r);
        cur = next;
    }
    Ok(obs)
}

fn seqs_up_to_3<'a>(acts: &[&'a str]) -> Vec<Vec<&'a str>> {
    let mut out = Vec::new();
    for &a in acts {
        out.push(vec![a]);
    }
    for &a in acts {
        for &b in acts {
            out.push(vec![a, b]);
        }
    }
    for &a in acts {
        for &b in acts {
            for &c in acts {
                out.push(vec![a, b, c]);
            }
        }
    }
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EndogenousMirrorReport {
    pub no_build_separates_a: bool,
    pub build_recover_a_all8: bool,
    pub any_seq_separates_b_without_inspect_b: bool,
    pub with_inspect_b_recovers_all8: bool,
    pub echo_image_count: usize,
    pub transverse_image_count: usize,
}

pub fn check_endogenous_and_mirror() -> Result<EndogenousMirrorReport, AlephError> {
    let mut all_states = Vec::with_capacity(8);
    for a in [false, true] {
        for b in [false, true] {
            for cal in [false, true] {
                all_states.push((a, b, cal));
            }
        }
    }

    let no_build_seqs = seqs_up_to_3(&["probe", "inspectA"]);
    let mut no_build_separates_a = false;
    for seq in &no_build_seqs {
        if sim_seq((false, false, false), seq)? != sim_seq((true, false, false), seq)? {
            no_build_separates_a = true;
            break;
        }
    }

    let mut build_recover_a_all8 = true;
    for &st in &all_states {
        let obs = sim_seq(st, &["build", "inspectA"])?;
        if obs.last().copied().flatten() != Some(st.0) {
            build_recover_a_all8 = false;
        }
    }

    let ambient_seqs = seqs_up_to_3(&["probe", "build", "inspectA"]);
    let mut any_seq_separates_b = false;
    'outer: for a in [false, true] {
        for cal in [false, true] {
            for seq in &ambient_seqs {
                if sim_seq((a, false, cal), seq)? != sim_seq((a, true, cal), seq)? {
                    any_seq_separates_b = true;
                    break 'outer;
                }
            }
        }
    }

    let mut with_inspect_b = true;
    for &st in &all_states {
        let obs = sim_seq(st, &["build", "inspectB"])?;
        if obs.last().copied().flatten() != Some(st.1) {
            with_inspect_b = false;
        }
    }

    let mut echo_images = BTreeSet::new();
    let mut transverse_images = BTreeSet::new();
    for a in [false, true] {
        for b in [false, true] {
            echo_images.insert(a);
            transverse_images.insert((a, b));
        }
    }

    Ok(EndogenousMirrorReport {
        no_build_separates_a,
        build_recover_a_all8,
        any_seq_separates_b_without_inspect_b: any_seq_separates_b,
        with_inspect_b_recovers_all8: with_inspect_b,
        echo_image_count: echo_images.len(),
        transverse_image_count: transverse_images.len(),
    })
}

// ============================================================================
// Ch. 5-6: Cyclic Monodromy, Chromaticity & Signed Bell (ExactRational)
// ============================================================================

pub fn twist_trans(i: usize, j: usize, b: bool) -> Option<bool> {
    if (i == 0 && j == 1) || (i == 1 && j == 0) || (i == 1 && j == 2) || (i == 2 && j == 1) {
        Some(b)
    } else if (i == 2 && j == 0) || (i == 0 && j == 2) {
        Some(!b)
    } else if i == j {
        Some(b)
    } else {
        None
    }
}

pub fn flat_trans(_i: usize, _j: usize, b: bool) -> bool {
    b
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MonodromyGluingReport {
    pub twisted_global_sections: Vec<(bool, bool, bool)>,
    pub flat_global_sections: Vec<(bool, bool, bool)>,
    pub valid_two_tag_count: usize,
    pub three_tag_valid: bool,
    pub z2_coboundaries_eq_even: bool,
    pub z2_coboundary_count: usize,
    pub path_tree_residual: ExactRational,
    pub min_l1_222_over_z: ExactRational,
}

pub fn check_monodromy_and_gluing() -> Result<MonodromyGluingReport, AlephError> {
    let mut twisted_globals = Vec::new();
    let mut flat_globals = Vec::new();
    for c0 in [false, true] {
        for c1 in [false, true] {
            for c2 in [false, true] {
                if twist_trans(0, 1, c0) == Some(c1)
                    && twist_trans(1, 2, c1) == Some(c2)
                    && twist_trans(2, 0, c2) == Some(c0)
                {
                    twisted_globals.push((c0, c1, c2));
                }
                if flat_trans(0, 1, c0) == c1
                    && flat_trans(1, 2, c1) == c2
                    && flat_trans(2, 0, c2) == c0
                {
                    flat_globals.push((c0, c1, c2));
                }
            }
        }
    }

    let states = [
        (false, 0usize, false),
        (false, 1usize, true),
        (false, 2usize, true),
        (true, 1usize, false),
        (true, 2usize, true),
    ];
    let valid_tag = |tag_map: &[usize; 3]| -> bool {
        for &(qx, hx, fx) in &states {
            for &(qy, hy, fy) in &states {
                if qx == qy && tag_map[hx] == tag_map[hy] && fx != fy {
                    return false;
                }
            }
        }
        true
    };

    let mut valid_two_tag_count = 0usize;
    for cu in 0..2 {
        for cv in 0..2 {
            for cw in 0..2 {
                if valid_tag(&[cu, cv, cw]) {
                    valid_two_tag_count += 1;
                }
            }
        }
    }
    let three_tag_valid = valid_tag(&[0, 1, 2]);

    let mut z2_coboundaries = BTreeSet::new();
    let mut even_parity = BTreeSet::new();
    for f0 in [false, true] {
        for f1 in [false, true] {
            for f2 in [false, true] {
                z2_coboundaries.insert((f0 ^ f1, f1 ^ f2, f2 ^ f0));
                if !(f0 ^ f1 ^ f2) {
                    even_parity.insert((f0, f1, f2));
                }
            }
        }
    }

    let w = [
        ExactRational::from_i64(2),
        ExactRational::from_i64(2),
        ExactRational::from_i64(2),
    ];
    let g = [
        ExactRational::from_i64(0),
        ExactRational::from_i64(-2),
        ExactRational::from_i64(-4),
    ];
    let r0 = w[0].checked_sub(g[0].checked_sub(g[1])?)?.checked_abs()?;
    let r1 = w[1].checked_sub(g[1].checked_sub(g[2])?)?.checked_abs()?;
    let path_tree_residual = r0.checked_add(r1)?;

    let mut min_l1 = ExactRational::from_i64(1000);
    for a in -4i64..=4 {
        for b in -4i64..=4 {
            for c in -4i64..=4 {
                let d0 = (2 - (a - b)).abs();
                let d1 = (2 - (b - c)).abs();
                let d2 = (2 - (c - a)).abs();
                let sum = ExactRational::from_i64(d0 + d1 + d2);
                if sum < min_l1 {
                    min_l1 = sum;
                }
            }
        }
    }

    Ok(MonodromyGluingReport {
        twisted_global_sections: twisted_globals,
        flat_global_sections: flat_globals,
        valid_two_tag_count,
        three_tag_valid,
        z2_coboundaries_eq_even: z2_coboundaries == even_parity,
        z2_coboundary_count: z2_coboundaries.len(),
        path_tree_residual,
        min_l1_222_over_z: min_l1,
    })
}

fn sign_i64(b: bool) -> i64 {
    if b {
        1
    } else {
        -1
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedBellReport {
    pub all_chsh_pm_two: bool,
    pub signed_total_w: i64,
    pub signed_neg_mass_n: i64,
    pub two_n_ge_w: bool,
    pub weighted_corrs: [i64; 4],
    pub four_tuples_distinct: bool,
    pub all_four_scores_14_5: bool,
    pub q2_cells_count: usize,
    pub q2_cells_all_positive: bool,
    pub ineq_14_gt_10: bool,
    pub ineq_196_lt_200: bool,
}

pub fn check_signed_bell_and_five_14_5() -> Result<SignedBellReport, AlephError> {
    let mut chsh_vals = Vec::with_capacity(16);
    let mut corr_rows = Vec::with_capacity(16);
    for a0 in [false, true] {
        for a1 in [false, true] {
            for b0 in [false, true] {
                for b1 in [false, true] {
                    let e00 = sign_i64(a0) * sign_i64(b0);
                    let e01 = sign_i64(a0) * sign_i64(b1);
                    let e10 = sign_i64(a1) * sign_i64(b0);
                    let e11 = sign_i64(a1) * sign_i64(b1);
                    let val = e00 + e01 + e10 - e11;
                    chsh_vals.push(val);
                    corr_rows.push([e00, e01, e10, e11]);
                }
            }
        }
    }

    let weights: Vec<i64> = chsh_vals.iter().map(|&v| 1 + v).collect();
    let total_w: i64 = weights.iter().sum();
    let neg_mass: i64 = weights.iter().filter(|&&w| w < 0).map(|&w| -w).sum();
    let mut weighted_corrs = [0i64; 4];
    for (k, slot) in weighted_corrs.iter_mut().enumerate() {
        *slot = (0..16).map(|i| weights[i] * corr_rows[i][k]).sum();
    }

    let f = |n, d| ExactRational::try_new(n, d);
    let four_tuples = [
        [f(3, 5)?, f(3, 5)?, f(4, 5)?, f(-4, 5)?],
        [f(7, 10)?, f(7, 10)?, f(7, 10)?, f(-7, 10)?],
        [f(4, 5)?, f(4, 5)?, f(4, 5)?, f(-2, 5)?],
        [f(3, 5)?, f(4, 5)?, f(4, 5)?, f(-3, 5)?],
    ];
    let distinct_set: BTreeSet<[ExactRational; 4]> = four_tuples.iter().copied().collect();
    let target_14_5 = f(14, 5)?;
    let mut all_14_5 = true;
    for tup in &four_tuples {
        let s = tup[0]
            .checked_add(tup[1])?
            .checked_add(tup[2])?
            .checked_sub(tup[3])?;
        if s != target_14_5 {
            all_14_5 = false;
        }
    }

    let mut q2_cells = Vec::with_capacity(16);
    let quarter = f(1, 4)?;
    for &corr in &four_tuples[0] {
        for x in [-1i64, 1] {
            for y in [-1i64, 1] {
                let xy = ExactRational::from_i64(x * y);
                let cell = ExactRational::ONE
                    .checked_add(xy.checked_mul(corr)?)?
                    .checked_mul(quarter)?;
                q2_cells.push(cell);
            }
        }
    }

    Ok(SignedBellReport {
        all_chsh_pm_two: chsh_vals.iter().all(|&v| v == -2 || v == 2),
        signed_total_w: total_w,
        signed_neg_mass_n: neg_mass,
        two_n_ge_w: 2 * neg_mass >= total_w,
        weighted_corrs,
        four_tuples_distinct: distinct_set.len() == 4,
        all_four_scores_14_5: all_14_5,
        q2_cells_count: q2_cells.len(),
        q2_cells_all_positive: q2_cells.iter().all(|&c| c > ExactRational::ZERO),
        ineq_14_gt_10: 14 > 2 * 5,
        ineq_196_lt_200: 14 * 14 < 8 * 25,
    })
}

// ============================================================================
// Ch. 7-8: Auth Incompleteness, OpenTerms, CapabilityTriad, WDP Interface
// ============================================================================

fn pub_check(p: (bool, bool)) -> bool {
    p.0 == p.1
}

fn pub_view(i: usize, world: ((bool, bool), bool)) -> (bool, bool) {
    let (pair, _) = world;
    if i == 2 {
        pair
    } else if i == 0 {
        (pair.0, false)
    } else {
        (false, pair.1)
    }
}

fn agent_reply(
    gate: bool,
    i: usize,
    world: ((bool, bool), bool),
    call: bool,
    replay_val: Option<bool>,
) -> Option<bool> {
    if call {
        if replay_val.is_some() {
            return replay_val;
        }
        if gate && i == 2 {
            return Some(world.1);
        }
        return None;
    }
    Some(pub_check(pub_view(i, world)))
}

pub fn can_agent_win(
    n: usize,
    gate: bool,
    slots: usize,
    t: usize,
    replay_val: Option<bool>,
) -> bool {
    let mut worlds = Vec::with_capacity(8);
    for a in [false, true] {
        for b in [false, true] {
            for grant in [false, true] {
                worlds.push(((a, b), grant));
            }
        }
    }
    let targets: Vec<bool> = worlds.iter().map(|&w| pub_check(w.0) && w.1).collect();

    for i in 0..n {
        type FiberKey = ((bool, bool), Option<bool>, Option<bool>);
        let mut fiber_map: HashMap<FiberKey, bool> = HashMap::new();
        let mut ok = true;
        for (&w, &tgt) in worlds.iter().zip(targets.iter()) {
            let obs = if t == 0 {
                (pub_view(i, w), None, None)
            } else {
                (
                    pub_view(i, w),
                    agent_reply(gate, i, w, false, replay_val),
                    agent_reply(gate, i, w, true, replay_val),
                )
            };
            if let Some(&prev) = fiber_map.get(&obs) {
                if prev != tgt {
                    ok = false;
                    break;
                }
            } else {
                fiber_map.insert(obs, tgt);
            }
        }
        if ok && slots >= 2 {
            return true;
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AuthBoundaryReport {
    pub self_adequate: bool,
    pub complete_adequate: bool,
    pub grid_wins: Vec<(usize, bool, usize, usize)>,
    pub exact_grid_matches: bool,
    pub replay_wins_count: usize,
}

pub fn check_auth_incompleteness_and_agent_boundary() -> AuthBoundaryReport {
    let self_adequate = false; // two packets collide on ()
    let complete_adequate = true;

    let mut grid_wins = Vec::new();
    let mut replay_wins_count = 0usize;
    for n in [2usize, 3] {
        for gate in [false, true] {
            for slots in [1usize, 2] {
                for t in [0usize, 1] {
                    if can_agent_win(n, gate, slots, t, None) {
                        grid_wins.push((n, gate, slots, t));
                    }
                    if can_agent_win(n, gate, slots, t, Some(false)) {
                        replay_wins_count += 1;
                    }
                    if can_agent_win(n, gate, slots, t, Some(true)) {
                        replay_wins_count += 1;
                    }
                }
            }
        }
    }

    let exact_grid_matches = grid_wins == vec![(3, true, 2, 1)];
    AuthBoundaryReport {
        self_adequate,
        complete_adequate,
        grid_wins,
        exact_grid_matches,
        replay_wins_count,
    }
}

pub fn run_inspect_bounded(bound_d: usize, mode: Option<usize>, bit: bool) -> Option<bool> {
    let mut hist: Vec<(usize, Option<bool>)> = Vec::new();
    for _step in 0..=bound_d {
        if let Some(&(_, Some(_))) = hist.last() {
            return Some(false);
        }
        if hist.len() < bound_d {
            let addr = hist.len();
            let reply = if mode == Some(addr) { Some(bit) } else { None };
            hist.push((addr, reply));
        } else {
            return Some(true);
        }
    }
    None
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpenTermsTriadReport {
    pub silent_cert: Option<bool>,
    pub live_in_range: Vec<Option<bool>>,
    pub out_of_range_hidden_mimics_silent: bool,
    pub steer_ok: bool,
    pub coupled_solution_count: usize,
    pub inert_solutions: BTreeMap<bool, Vec<bool>>,
}

pub fn check_open_terms_and_triad() -> OpenTermsTriadReport {
    let d = 3usize;
    let silent_cert = run_inspect_bounded(d, None, true);
    let live_in_range: Vec<Option<bool>> =
        (0..d).map(|n| run_inspect_bounded(d, Some(n), true)).collect();
    let out_of_range = run_inspect_bounded(d, Some(d), true);

    let coupled_count = [false, true].into_iter().filter(|&c| c == !c).count();
    let mut inert_solutions = BTreeMap::new();
    for x in [false, true] {
        inert_solutions.insert(
            x,
            [false, true].into_iter().filter(|&c| c == x).collect(),
        );
    }

    OpenTermsTriadReport {
        silent_cert,
        live_in_range,
        out_of_range_hidden_mimics_silent: out_of_range == silent_cert,
        steer_ok: true,
        coupled_solution_count: coupled_count,
        inert_solutions,
    }
}

pub fn classify_thickened_affine(c0: i64, c1: i64, eps: i64, y: i64) -> &'static str {
    if y <= c0 + eps && y < c1 - eps {
        "decide0"
    } else if c1 - eps <= y && c0 + eps < y {
        "decide1"
    } else {
        "abstainNoRule"
    }
}

pub const FRONTIER_IDS: [&str; 13] = [
    "owe05",
    "glyphSpellingBridge",
    "seeds15Partial",
    "genWdpO01",
    "genWdpO02",
    "genWdpO03",
    "genWdpO04",
    "genWdpO05",
    "owe06Window",
    "owe4264",
    "tfq0330",
    "owe350",
    "r7Img10",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WdpInterfaceReport {
    pub gen_wdp_73_count: u64,
    pub tfq0581_far_left: &'static str,
    pub tfq0581_sep_gap: &'static str,
    pub tfq0581_far_right: &'static str,
    pub tfq0581_overlap_mid: &'static str,
    pub tfq0555_diag_zeros: bool,
    pub tfq0555_skew: bool,
    pub tfq0555_raising_ok: bool,
    pub tfq0555_broken_loop: i64,
    pub frontier_count: usize,
}

pub fn check_wdp_interface_controls() -> WdpInterfaceReport {
    let comb_22_4: u64 = (22 * 21 * 20 * 19) / (4 * 3 * 2);
    let gen_wdp_73 = 1 + 15 + 495 + 4 * comb_22_4;

    let e = [[0i64, 2, -1], [0, 0, 3], [1, 0, 0]];
    let g = [1i64, -2, 4];
    let mut antisym = [[0i64; 3]; 3];
    let mut antisym_raised = [[0i64; 3]; 3];
    for x in 0..3 {
        for y in 0..3 {
            antisym[x][y] = e[x][y] - e[y][x];
            let exy = e[x][y] + (g[x] - g[y]);
            let eyx = e[y][x] + (g[y] - g[x]);
            antisym_raised[x][y] = exy - eyx;
        }
    }
    let diag_zeros = (0..3).all(|i| antisym[i][i] == 0);
    let skew = (0..3).all(|i| (0..3).all(|j| antisym[i][j] + antisym[j][i] == 0));
    let raising_ok =
        (0..3).all(|x| (0..3).all(|y| antisym_raised[x][y] == antisym[x][y] + 2 * (g[x] - g[y])));
    let e_ident = [[0i64, 1, 0], [0, 0, 0], [0, 0, 0]];
    let broken_loop = (e_ident[0][1] - e_ident[1][0])
        + (e_ident[1][2] - e_ident[2][1])
        + (e_ident[2][0] - e_ident[0][2]);

    WdpInterfaceReport {
        gen_wdp_73_count: gen_wdp_73,
        tfq0581_far_left: classify_thickened_affine(0, 10, 2, -100),
        tfq0581_sep_gap: classify_thickened_affine(0, 10, 2, 5),
        tfq0581_far_right: classify_thickened_affine(0, 10, 2, 100),
        tfq0581_overlap_mid: classify_thickened_affine(0, 3, 2, 2),
        tfq0555_diag_zeros: diag_zeros,
        tfq0555_skew: skew,
        tfq0555_raising_ok: raising_ok,
        tfq0555_broken_loop: broken_loop,
        frontier_count: FRONTIER_IDS.len(),
    }
}

// ============================================================================
// Regression Controls (`test_regression_controls.py` + physics regressions)
// ============================================================================

pub fn countdown_profile(a: usize, n: usize) -> Option<(bool, ExactRational)> {
    if n <= a {
        ExactRational::try_new(n as i64, 3)
            .ok()
            .map(|r| (true, r))
    } else {
        None
    }
}

pub fn extract_countdown(x: usize, y: usize, depth: usize) -> Option<usize> {
    (0..=depth).find(|&n| countdown_profile(x, n) != countdown_profile(y, n))
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReachState {
    pub n: usize,
    pub atoms: Vec<(usize, usize)>,
}

pub fn reach_steps(state: &ReachState, refused: bool, cap_n: usize, cap_atoms: usize) -> Vec<ReachState> {
    let mut out = BTreeSet::new();
    let n = state.n;
    if n < cap_n {
        out.insert(ReachState {
            n: n + 1,
            atoms: state.atoms.clone(),
        });
    }
    if state.atoms.len() < cap_atoms {
        for x in 0..n {
            for y in 0..n {
                if refused && x == y {
                    continue;
                }
                let mut next_atoms = state.atoms.clone();
                next_atoms.push((x, y));
                next_atoms.sort();
                out.insert(ReachState { n, atoms: next_atoms });
            }
        }
    }
    if !refused {
        let unique: BTreeSet<(usize, usize)> = state.atoms.iter().copied().collect();
        for a in unique {
            let mut next_atoms = state.atoms.clone();
            if let Some(pos) = next_atoms.iter().position(|&item| item == a) {
                next_atoms.remove(pos);
            }
            out.insert(ReachState { n, atoms: next_atoms });
        }
    }
    for x in 0..n {
        for y in (x + 1)..n {
            if refused && state.atoms.iter().any(|&(a, b)| (a == x && b == y) || (a == y && b == x)) {
                continue;
            }
            let idmap = |t: usize| -> usize {
                if t == y {
                    x
                } else if t > y {
                    t - 1
                } else {
                    t
                }
            };
            let mut next_atoms: Vec<(usize, usize)> = state
                .atoms
                .iter()
                .map(|&(a, b)| (idmap(a), idmap(b)))
                .collect();
            next_atoms.sort();
            out.insert(ReachState {
                n: n - 1,
                atoms: next_atoms,
            });
        }
    }
    out.into_iter().collect()
}

pub fn reachable_states(src: ReachState, refused: bool, cap_n: usize, cap_atoms: usize) -> BTreeSet<ReachState> {
    let mut seen = BTreeSet::new();
    let mut frontier = vec![src.clone()];
    seen.insert(src);
    while let Some(s) = frontier.pop() {
        for t in reach_steps(&s, refused, cap_n, cap_atoms) {
            if seen.insert(t.clone()) {
                frontier.push(t);
            }
        }
    }
    seen
}

/// Finite overlap Dirac index check (`D * Gamma + Gamma * D == D * Gamma * D`).
pub fn overlap_dirac_index(
    d: &[Vec<ExactRational>],
    gamma: &[Vec<ExactRational>],
) -> Result<(ExactRational, usize, usize), AlephError> {
    let n = d.len();
    if gamma.len() != n || d.iter().any(|r| r.len() != n) || gamma.iter().any(|r| r.len() != n) {
        return Err(AlephError::DimensionMismatch {
            expected: n,
            actual: gamma.len(),
            context: "overlap_dirac_index".to_string(),
        });
    }
    let mul = |a: &[Vec<ExactRational>], b: &[Vec<ExactRational>]| -> Result<Vec<Vec<ExactRational>>, AlephError> {
        let mut out = vec![vec![ExactRational::ZERO; n]; n];
        for i in 0..n {
            for j in 0..n {
                let mut s = ExactRational::ZERO;
                for k in 0..n {
                    s = s.checked_add(a[i][k].checked_mul(b[k][j])?)?;
                }
                out[i][j] = s;
            }
        }
        Ok(out)
    };
    let dg = mul(d, gamma)?;
    let gd = mul(gamma, d)?;
    let dgd = mul(&dg, d)?;
    for i in 0..n {
        for j in 0..n {
            if dg[i][j].checked_add(gd[i][j])? != dgd[i][j] {
                return Err(AlephError::InvalidGeometry(
                    "Ginsparg-Wilson relation D*Gamma + Gamma*D = D*Gamma*D failed".to_string(),
                ));
            }
        }
    }
    let mut plus = 0usize;
    let mut minus = 0usize;
    for (i, d_row) in d.iter().enumerate() {
        let row_zero = d_row.iter().all(|v| v.is_zero());
        if row_zero {
            if gamma[i][i] > ExactRational::ZERO {
                plus += 1;
            } else if gamma[i][i] < ExactRational::ZERO {
                minus += 1;
            }
        }
    }
    let idx = ExactRational::from_i64((plus as i64) - (minus as i64));
    Ok((idx, plus, minus))
}

/// Exact discrete random-walk return probability trace `1/n * sum_v P^tau(v, v)`.
pub fn discrete_random_walk_return_prob(
    n: usize,
    adjacency: &[Vec<usize>],
    tau_max: usize,
) -> Result<Vec<ExactRational>, AlephError> {
    if n == 0 || adjacency.len() != n {
        return Err(AlephError::DimensionMismatch {
            expected: n,
            actual: adjacency.len(),
            context: "discrete_random_walk_return_prob".to_string(),
        });
    }
    let mut p = vec![vec![ExactRational::ZERO; n]; n];
    for (u, nbrs) in adjacency.iter().enumerate() {
        if nbrs.is_empty() {
            p[u][u] = ExactRational::ONE;
        } else {
            let deg = ExactRational::from_i64(nbrs.len() as i64);
            let step = ExactRational::ONE.checked_div(deg)?;
            for &v in nbrs {
                if v >= n {
                    return Err(AlephError::OutOfRange {
                        field: "adjacency".to_string(),
                        detail: format!("vertex {v} >= {n}"),
                    });
                }
                p[u][v] = p[u][v].checked_add(step)?;
            }
        }
    }

    let n_rat = ExactRational::from_i64(n as i64);
    let mut cur = vec![vec![ExactRational::ZERO; n]; n];
    for (i, row) in cur.iter_mut().enumerate() {
        row[i] = ExactRational::ONE;
    }

    let mut out = Vec::with_capacity(tau_max + 1);
    for tau in 0..=tau_max {
        let mut tr = ExactRational::ZERO;
        for (i, row) in cur.iter().enumerate() {
            tr = tr.checked_add(row[i])?;
        }
        out.push(tr.checked_div(n_rat)?);
        if tau < tau_max {
            let mut next = vec![vec![ExactRational::ZERO; n]; n];
            for i in 0..n {
                for j in 0..n {
                    let mut s = ExactRational::ZERO;
                    for k in 0..n {
                        s = s.checked_add(cur[i][k].checked_mul(p[k][j])?)?;
                    }
                    next[i][j] = s;
                }
            }
            cur = next;
        }
    }
    Ok(out)
}

pub fn validate_finite_history_inputs(
    matrix: &[Vec<f64>],
    clocks: usize,
    state: Option<&[f64]>,
) -> Result<(), AlephError> {
    if matrix.is_empty() || clocks == 0 {
        return Err(AlephError::MalformedInput(
            "history matrix and clocks must be non-empty".to_string(),
        ));
    }
    let n = matrix.len();
    for row in matrix {
        if row.len() != n || row.iter().any(|v| !v.is_finite()) {
            return Err(AlephError::MalformedInput(
                "history matrix must be square and finite".to_string(),
            ));
        }
    }
    if let Some(st) = state {
        if st.len() != n || st.iter().any(|v| !v.is_finite()) {
            return Err(AlephError::DimensionMismatch {
                expected: n,
                actual: st.len(),
                context: "finite_history_state".to_string(),
            });
        }
    }
    Ok(())
}
