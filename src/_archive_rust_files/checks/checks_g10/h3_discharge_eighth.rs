//! One two-term state for the eighth file home.
//!
//! The shipped additivity shape lives in `h3_accounts` (`eighth_cost`, `eighth_lost`,
//! `eighth_r_part`). This file does not call that module. It recomputes the shape on
//! one state, and it checks one rename and one step on list-of-pairs states.
//! The recomputed shape is not costA8 and not the owed reach.
//! `cost_a8` is the length sum on `given` and `both_rels`.
//! The owed two-name statement for every well-formed state of a larger carrier stays outside this file.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct State {
    pub terms: Vec<u8>,
    pub r: Vec<(u8, u8)>,
    pub s: Vec<(u8, u8)>,
    pub a: u8,
    pub b: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counted {
    pub n: u32,
    pub b: u32,
    pub loops: u32,
    pub arb: u32,
    pub other_r: u32,
    pub s_count: u32,
}

pub fn given() -> State {
    State { terms: vec![0, 1], r: vec![(0, 1)], s: vec![], a: 0, b: 1 }
}

pub fn one_term() -> State {
    State { terms: vec![0], r: vec![], s: vec![], a: 0, b: 1 }
}

pub fn both_rels() -> State {
    State { terms: vec![0, 1], r: vec![(0, 1)], s: vec![(1, 0)], a: 0, b: 1 }
}

pub fn size(g: &State) -> usize {
    g.terms.len() + g.r.len() + g.s.len()
}

pub fn r_cost(g: &State) -> usize {
    g.terms.len() + g.r.len()
}

pub fn s_total(g: &State) -> usize {
    g.s.len()
}

/// `r_cost` plus `s_total`: term-list length plus both pair-list lengths.
pub fn cost_a8(g: &State) -> usize {
    let terms = g.terms.clone();
    let r = g.r.clone();
    let s = g.s.clone();
    terms.len() + r.len() + s.len()
}

pub fn add_term(g: &State, t: u8) -> State {
    let mut terms = g.terms.clone();
    terms.push(t);
    State { terms, r: g.r.clone(), s: g.s.clone(), a: g.a, b: g.b }
}

pub fn add_r(g: &State, p: (u8, u8)) -> State {
    let mut r = g.r.clone();
    r.push(p);
    State { terms: g.terms.clone(), r, s: g.s.clone(), a: g.a, b: g.b }
}

pub fn add_s(g: &State, p: (u8, u8)) -> State {
    let mut s = g.s.clone();
    s.push(p);
    State { terms: g.terms.clone(), r: g.r.clone(), s, a: g.a, b: g.b }
}

pub fn remove_r(g: &State) -> State {
    let mut r = g.r.clone();
    r.pop();
    State { terms: g.terms.clone(), r, s: g.s.clone(), a: g.a, b: g.b }
}

fn merge01(t: u8) -> u8 {
    if t == 1 { 0 } else { t }
}

/// Identification on a carrier whose term count is at most 2, and exactly 2 here.
pub fn identify01(g: &State) -> Option<State> {
    if g.terms.len() == 2 {
        Some(State {
            terms: g.terms.iter().copied().filter(|t| *t != 1).collect(),
            r: g.r.iter().copied().map(|(x, y)| (merge01(x), merge01(y))).collect(),
            s: g.s.iter().copied().map(|(x, y)| (merge01(x), merge01(y))).collect(),
            a: merge01(g.a),
            b: merge01(g.b),
        })
    } else {
        None
    }
}

pub fn transpose(t: u8) -> u8 {
    match t {
        0 => 1,
        1 => 0,
        x => x,
    }
}

pub fn rename(g: &State) -> State {
    State {
        terms: g.terms.iter().copied().map(transpose).collect(),
        r: g.r.iter().copied().map(|(x, y)| (transpose(x), transpose(y))).collect(),
        s: g.s.iter().copied().map(|(x, y)| (transpose(x), transpose(y))).collect(),
        a: transpose(g.a),
        b: transpose(g.b),
    }
}

pub fn joint_len(g: &State) -> usize {
    g.r.len() + g.s.len()
}

/// Same branches as `h3_accounts::eighth_lost`. `s_count` is not an input.
pub fn lost_shape(b: u32, loops: u32, arb: u32) -> u32 {
    if b == 0 {
        let cap = if loops == 0 { 0 } else { 1 };
        2 - cap
    } else if arb == 0 {
        1
    } else {
        0
    }
}

pub fn counted_cost(g: Counted) -> u32 {
    g.n + g.loops + g.arb + g.other_r + g.s_count + 2 * lost_shape(g.b, g.loops, g.arb)
}

pub fn counted_r_part(g: Counted) -> Counted {
    Counted { s_count: 0, ..g }
}

pub fn two_term_counted() -> Counted {
    Counted { n: 2, b: 1, loops: 0, arb: 1, other_r: 0, s_count: 1 }
}

pub fn shape_on_two_term() -> bool {
    let g = two_term_counted();
    counted_cost(g) == counted_cost(counted_r_part(g)) + g.s_count
}

pub fn step_moves_size_by_one() -> bool {
    let g = given();
    let added = add_r(&g, (1, 0));
    size(&added) == size(&g) + 1
        && size(&add_s(&g, (1, 1))) == size(&g) + 1
        && size(&remove_r(&g)) + 1 == size(&g)
        && size(&add_term(&one_term(), 1)) == size(&one_term()) + 1
        && identify01(&g).is_some_and(|t| size(&t) + 1 == size(&g) && t.terms.len() <= 2)
}

pub fn rename_keeps_size() -> bool {
    let g = given();
    let h = rename(&g);
    size(&h) == size(&g) && h.terms == vec![1, 0] && h.r == vec![(1, 0)] && h.a == 1 && h.b == 0
}

pub fn compare_split() -> bool {
    let g = both_rels();
    g.r.len() + g.s.len() == joint_len(&g)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_state_shape_step_rename_compare() {
        let g = two_term_counted();
        assert_eq!(g.n, 2);
        assert_eq!(counted_cost(counted_r_part(g)), 3);
        assert_eq!(g.s_count, 1);
        assert_eq!(counted_cost(g), 4);
        assert!(shape_on_two_term());
        assert!(step_moves_size_by_one());
        assert!(rename_keeps_size());
        assert!(compare_split());
        assert_eq!(size(&given()), 3);
        let id = identify01(&given()).expect("two terms");
        assert_eq!(id.terms, vec![0]);
        assert_eq!(id.r, vec![(0, 0)]);
        assert_eq!(size(&id) + 1, size(&given()));
    }
}
