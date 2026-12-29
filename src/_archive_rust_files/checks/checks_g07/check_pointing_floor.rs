//! Finite computation: the least relation on a pair, two independence pairs, quivers with
//! unshared ends, and half-occurrences with a partner map. Port of
//! `scripts/check_pointing_floor.py`.
//!
//! Independent of the Lean module WitnessedDifference.PointingFloor: carriers are rebuilt here
//! as integer ranges and relations as sets of pairs, every relation or map on the stated
//! finite sets is enumerated, and nothing is read from Lean.
//!
//! What is computed (exhaustive over the stated finite sets).
//!  1. Least relation. For every carrier of size 1, 2, 3 and every ordered pair (a, b): the
//!     relation {(a, b)} is contained in every relation that contains (a, b); it has no loop
//!     exactly when a != b; it lacks the pair (b, a) exactly when a != b.
//!  2. No-loops is not recovered. On two points with pointing (0, 1): the relations that
//!     contain (0, 1) and not (1, 0). Expected 4, of which exactly 1 has no loop. The relation
//!     "everything points at 1" is among the 4, has a loop, and differs from the one-pair
//!     relation on the diagonal only.
//!  3. The pointing is not recovered. The path 0 -> 1 -> 2 pointed at (0, 1) and at (1, 2).
//!     Of all 27 maps of the carrier: the number that preserve the relation and carry one
//!     pointing to the other, in each direction (expected 0 and 0); control: the number that
//!     preserve the relation and the pointing (0, 1) itself (expected 1, the identity).
//!  4. Quivers. For every quiver with 1 or 2 occurrences on 1, 2 or 3 vertices: the relation
//!     "some occurrence runs from x to y" has no loop exactly when no occurrence has equal
//!     source and target; it equals the image of the unshared-ends relation under the gluing
//!     of ends; the half relation of the deck swap equals its symmetric closure. For the
//!     unshared-ends quiver itself and every token: the pair (source end, target end) is
//!     related, the relation has no loop, the reverse pair is not related, and related ends
//!     carry different end bits.
//!  5. Half-occurrences. For every map i of a set of 1, 2 or 3 halves into itself: the
//!     relation "x and i x" has no loop exactly when i has no fixed point; when i is an
//!     involution the relation is symmetric. Counts on three halves: involutions without
//!     fixed point (expected 0); maps without fixed point whose relation has a one-way pair
//!     (expected 8). The identity's relation is the diagonal.
//!  6. The half relation does not determine the direction. For every quiver of item 4 the
//!     reversed quiver has the converse relation and the same half relation. Count: quivers
//!     whose relation differs from that of the reverse, expected 84 of 112.
//!
//! Scope: finite enumeration on carriers of size at most 3. It supports the Lean statements on
//! these instances and shows nothing about other carriers. Label FINITE_COMPUTATION.
//!
//! The operations the checks are built from are methods of [`Ops`], so that a test can replace
//! one of them by a wrong one and see the check fail.

use crate::pyjson::{obj, Style, J};
use std::collections::BTreeSet;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const OCCURRENCE_COUNTS: [usize; 2] = [1, 2];

pub type Rel<V> = BTreeSet<(V, V)>;
/// An end of an occurrence: (occurrence, false) is its source end, (occurrence, true) its target end.
pub type End = (usize, bool);

/// The operations of the check. [`Standard`] uses every default.
pub trait Ops {
    fn carrier_sizes(&self) -> Vec<usize> {
        vec![1, 2, 3]
    }
    fn has_loop<V: Ord>(&self, rel: &Rel<V>) -> bool {
        rel.iter().any(|(x, y)| x == y)
    }
    fn edge(&self, a: usize, b: usize) -> Rel<usize> {
        BTreeSet::from([(a, b)])
    }
    fn is_symmetric<V: Ord + Clone>(&self, rel: &Rel<V>) -> bool {
        rel.iter().all(|(x, y)| rel.contains(&(y.clone(), x.clone())))
    }
    /// Relation of a quiver given as source and target lists indexed by occurrence.
    fn q_rel(&self, s: &[usize], t: &[usize]) -> Rel<usize> {
        (0..s.len()).map(|o| (s[o], t[o])).collect()
    }
    fn end_t(&self, o: usize) -> End {
        (o, true)
    }
    fn glue(&self, s: &[usize], t: &[usize], end: End) -> usize {
        if end.1 {
            t[end.0]
        } else {
            s[end.0]
        }
    }
    fn deck(&self, end: End) -> End {
        (end.0, !end.1)
    }
    fn preserves(&self, f: &[usize], rel_from: &Rel<usize>, rel_to: &Rel<usize>) -> bool {
        rel_from.iter().all(|(x, y)| rel_to.contains(&(f[*x], f[*y])))
    }
    fn deck_half_rel(&self, s: &[usize], t: &[usize]) -> Rel<usize> {
        all_ends(s.len()).into_iter().map(|e| (self.glue(s, t, e), self.glue(s, t, self.deck(e)))).collect()
    }
}

/// The operations as the check defines them.
pub struct Standard;
impl Ops for Standard {}

pub fn end_s(o: usize) -> End {
    (o, false)
}

fn all_ends(count: usize) -> Vec<End> {
    (0..count).flat_map(|o| [(o, false), (o, true)]).collect()
}

/// Every relation on 0..n, in the order of `itertools.product((False, True), repeat=n*n)`.
pub fn all_relations(n: usize) -> Vec<Rel<usize>> {
    let pairs: Vec<(usize, usize)> = (0..n).flat_map(|x| (0..n).map(move |y| (x, y))).collect();
    let k = pairs.len();
    (0u32..1 << k).map(|bits| (0..k).filter(|i| bits >> (k - 1 - i) & 1 == 1).map(|i| pairs[i]).collect()).collect()
}

/// Every map from 0..domain to 0..codomain as a list of values, in lexicographic order.
pub fn all_maps(domain: usize, codomain: usize) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new()];
    for _ in 0..domain {
        out = out.into_iter().flat_map(|m| (0..codomain).map(move |v| [m.clone(), vec![v]].concat())).collect();
    }
    out
}

fn own_ends_rel(ops: &impl Ops, count: usize) -> Rel<End> {
    (0..count).map(|o| (end_s(o), ops.end_t(o))).collect()
}

/// (cases, least, irreflexive iff distinct, one-way iff distinct)
pub fn check_least_relation(ops: &impl Ops) -> (usize, bool, bool, bool) {
    let (mut ok_least, mut ok_irrefl, mut ok_oneway, mut cases) = (true, true, true, 0);
    for n in ops.carrier_sizes() {
        let relations = all_relations(n);
        for a in 0..n {
            for b in 0..n {
                cases += 1;
                let e = ops.edge(a, b);
                if relations.iter().any(|rel| rel.contains(&(a, b)) && !e.is_subset(rel)) {
                    ok_least = false;
                }
                if !ops.has_loop(&e) != (a != b) {
                    ok_irrefl = false;
                }
                if !e.contains(&(b, a)) != (a != b) {
                    ok_oneway = false;
                }
            }
        }
    }
    (cases, ok_least, ok_irrefl, ok_oneway)
}

/// (candidates, without loop, loop relation is a candidate with a loop, it agrees with the
/// edge off the diagonal, the only loop-free candidate is the edge)
pub fn check_no_loops_not_recovered(ops: &impl Ops) -> (usize, usize, bool, bool, bool) {
    let (a, b) = (0, 1);
    let candidates: Vec<Rel<usize>> = all_relations(2).into_iter().filter(|rel| rel.contains(&(a, b)) && !rel.contains(&(b, a))).collect();
    let without_loop: Vec<&Rel<usize>> = candidates.iter().filter(|rel| !ops.has_loop(*rel)).collect();
    let loop_rel: Rel<usize> = (0..2).map(|x| (x, 1)).collect();
    let e = ops.edge(a, b);
    let off_diagonal_agree = (0..2).all(|x| (0..2).all(|y| x == y || loop_rel.contains(&(x, y)) == e.contains(&(x, y))));
    (
        candidates.len(),
        without_loop.len(),
        candidates.contains(&loop_rel) && ops.has_loop(&loop_rel),
        off_diagonal_agree,
        without_loop == vec![&e],
    )
}

/// (maps first -> second, maps second -> first, the maps first -> first, the path has no loop)
pub fn check_pointing_not_recovered(ops: &impl Ops) -> (usize, usize, Vec<Vec<usize>>, bool) {
    let path: Rel<usize> = BTreeSet::from([(0, 1), (1, 2)]);
    let (first, second) = ((0, 1), (1, 2));
    let homs = |src: (usize, usize), dst: (usize, usize)| -> Vec<Vec<usize>> {
        all_maps(3, 3).into_iter().filter(|f| f[src.0] == dst.0 && f[src.1] == dst.1 && ops.preserves(f, &path, &path)).collect()
    };
    (homs(first, second).len(), homs(second, first).len(), homs(first, first), !ops.has_loop(&path))
}

fn quivers(ops: &impl Ops) -> Vec<(usize, Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for count in OCCURRENCE_COUNTS {
        for n in ops.carrier_sizes() {
            for s in all_maps(count, n) {
                for t in all_maps(count, n) {
                    out.push((count, s.clone(), t));
                }
            }
        }
    }
    out
}

/// (quivers, tokens, irreflexive iff no loop occurrence, glued image, half = symmetric
/// closure, the unshared-ends reading)
pub fn check_quivers(ops: &impl Ops) -> (usize, usize, bool, bool, bool, bool) {
    let (mut n_quivers, mut ok_irrefl, mut ok_glued, mut ok_half) = (0, true, true, true);
    for (count, s, t) in quivers(ops) {
        n_quivers += 1;
        let rel = ops.q_rel(&s, &t);
        if !ops.has_loop(&rel) != (0..count).all(|o| s[o] != t[o]) {
            ok_irrefl = false;
        }
        let glued: Rel<usize> = own_ends_rel(ops, count).into_iter().map(|(u, v)| (ops.glue(&s, &t, u), ops.glue(&s, &t, v))).collect();
        if glued != rel {
            ok_glued = false;
        }
        let half: Rel<usize> = all_ends(count).into_iter().map(|e| (ops.glue(&s, &t, e), ops.glue(&s, &t, ops.deck(e)))).collect();
        let closure: Rel<usize> = rel.iter().flat_map(|(x, y)| [(*x, *y), (*y, *x)]).collect();
        if half != closure {
            ok_half = false;
        }
    }
    let (mut ok_own, mut tokens) = (true, 0);
    for count in OCCURRENCE_COUNTS {
        let rel = own_ends_rel(ops, count);
        for o in 0..count {
            tokens += 1;
            if !(rel.contains(&(end_s(o), ops.end_t(o))) && !ops.has_loop(&rel) && !rel.contains(&(ops.end_t(o), end_s(o)))) {
                ok_own = false;
            }
        }
        if !rel.iter().all(|(x, y)| x.1 != y.1) {
            ok_own = false;
        }
    }
    (n_quivers, tokens, ok_irrefl, ok_glued, ok_half, ok_own)
}

/// (quivers whose relation differs from the reverse's, reverse has the converse relation,
/// reverse has the same half relation, the one-occurrence fixture)
pub fn check_direction_not_recovered(ops: &impl Ops) -> (usize, bool, bool, bool) {
    let (mut ok_converse, mut ok_same_half, mut differing) = (true, true, 0);
    for (_, s, t) in quivers(ops) {
        let (rel, rev) = (ops.q_rel(&s, &t), ops.q_rel(&t, &s));
        if rev != rel.iter().map(|(x, y)| (*y, *x)).collect::<Rel<usize>>() {
            ok_converse = false;
        }
        if ops.deck_half_rel(&s, &t) != ops.deck_half_rel(&t, &s) {
            ok_same_half = false;
        }
        if rel != rev {
            differing += 1;
        }
    }
    let (fs, ft) = ([0usize], [1usize]);
    let fixture = ops.q_rel(&fs, &ft) != ops.q_rel(&ft, &fs)
        && ops.q_rel(&fs, &ft).contains(&(0, 1))
        && !ops.q_rel(&ft, &fs).contains(&(0, 1))
        && ops.deck_half_rel(&fs, &ft) == ops.deck_half_rel(&ft, &fs);
    (differing, ok_converse, ok_same_half, fixture)
}

/// (maps, free involutions on three, free maps on three, of which with a one-way pair,
/// irreflexive iff fixed-point free, involution gives symmetric, identity gives the diagonal)
pub fn check_halves(ops: &impl Ops) -> (usize, usize, usize, usize, bool, bool, bool) {
    let (mut ok_irrefl, mut ok_symm, mut ok_identity) = (true, true, true);
    let (mut maps, mut free_inv3, mut free3, mut free3_one_way) = (0, 0, 0, 0);
    for n in ops.carrier_sizes() {
        for i in all_maps(n, n) {
            maps += 1;
            let rel: Rel<usize> = (0..n).map(|h| (h, i[h])).collect();
            let free = (0..n).all(|h| i[h] != h);
            let involution = (0..n).all(|h| i[i[h]] == h);
            if !ops.has_loop(&rel) != free {
                ok_irrefl = false;
            }
            if involution && !ops.is_symmetric(&rel) {
                ok_symm = false;
            }
            if n == 3 && free {
                free3 += 1;
                if involution {
                    free_inv3 += 1;
                }
                if !ops.is_symmetric(&rel) {
                    free3_one_way += 1;
                }
            }
        }
        // the relation of the identity partner map, built the same way, is the diagonal
        let identity: Vec<usize> = (0..n).collect();
        let id_rel: Rel<usize> = (0..n).map(|h| (h, identity[h])).collect();
        if id_rel != (0..n).map(|h| (h, h)).collect::<Rel<usize>>() {
            ok_identity = false;
        }
    }
    (maps, free_inv3, free3, free3_one_way, ok_irrefl, ok_symm, ok_identity)
}

pub const EXPECTED: [(&str, usize); 13] = [
    ("quivers_differing_from_reverse", 84),
    ("pointed_pairs", 14),
    ("one_way_pointed_relations_on_two", 4),
    ("of_which_without_loop", 1),
    ("morphisms_first_to_second_pointing", 0),
    ("morphisms_second_to_first_pointing", 0),
    ("morphisms_first_pointing_to_itself", 1),
    ("quivers", 112),
    ("tokens", 3),
    ("partner_maps", 32),
    ("free_involutions_on_three", 0),
    ("free_maps_on_three", 8),
    ("free_maps_on_three_with_one_way_pair", 8),
];

#[derive(Clone, Debug)]
pub struct Report {
    pub ok: bool,
    pub counts: Vec<(&'static str, usize)>,
    pub checks: Vec<(&'static str, bool)>,
    pub mismatches: Vec<J>,
}

impl Report {
    pub fn count(&self, name: &str) -> usize {
        self.counts.iter().find(|(k, _)| *k == name).map(|(_, v)| *v).unwrap_or_else(|| panic!("no count {name}"))
    }

    pub fn to_json(&self) -> J {
        let mut items = vec![("ok".to_string(), J::from(self.ok)), ("label".to_string(), J::from(LABEL)), ("mismatches".to_string(), J::Arr(self.mismatches.clone()))];
        items.extend(self.counts.iter().map(|(k, v)| (k.to_string(), J::from(*v))));
        items.extend(self.checks.iter().map(|(k, v)| (k.to_string(), J::from(*v))));
        J::Obj(items)
    }
}

pub fn run_checks() -> Report {
    run_checks_with(&Standard)
}

pub fn run_checks_with(ops: &impl Ops) -> Report {
    let (pairs, least, edge_irrefl, edge_oneway) = check_least_relation(ops);
    let (k5_candidates, k5_without_loop, k5_loop_in, k5_off_diag, k5_only_edge) = check_no_loops_not_recovered(ops);
    let (homs_12, homs_21, homs_self, path_irrefl) = check_pointing_not_recovered(ops);
    let (n_quivers, tokens, q_irrefl, q_glued, q_half, q_own) = check_quivers(ops);
    let (maps, free_inv3, free3, free3_one_way, h_irrefl, h_symm, h_identity) = check_halves(ops);
    let (differing, d_converse, d_same_half, d_fixture) = check_direction_not_recovered(ops);
    let counts = vec![
        ("quivers_differing_from_reverse", differing),
        ("pointed_pairs", pairs),
        ("one_way_pointed_relations_on_two", k5_candidates),
        ("of_which_without_loop", k5_without_loop),
        ("morphisms_first_to_second_pointing", homs_12),
        ("morphisms_second_to_first_pointing", homs_21),
        ("morphisms_first_pointing_to_itself", homs_self.len()),
        ("quivers", n_quivers),
        ("tokens", tokens),
        ("partner_maps", maps),
        ("free_involutions_on_three", free_inv3),
        ("free_maps_on_three", free3),
        ("free_maps_on_three_with_one_way_pair", free3_one_way),
    ];
    let checks = vec![
        ("reverse_quiver_has_converse_relation", d_converse),
        ("reverse_quiver_has_same_half_relation", d_same_half),
        ("forward_and_reverse_fixture_differ_with_equal_halves", d_fixture),
        ("edge_is_least", least),
        ("edge_irreflexive_iff_distinct", edge_irrefl),
        ("edge_one_way_iff_distinct", edge_oneway),
        ("loop_relation_is_one_way_with_loop", k5_loop_in),
        ("loop_relation_differs_on_diagonal_only", k5_off_diag),
        ("only_loop_free_candidate_is_the_edge", k5_only_edge),
        ("self_morphism_is_identity", homs_self == vec![vec![0, 1, 2]]),
        ("path_irreflexive", path_irrefl),
        ("quiver_irreflexive_iff_no_loop_occurrence", q_irrefl),
        ("quiver_is_glued_image", q_glued),
        ("deck_half_relation_is_symmetric_closure", q_half),
        ("own_ends_reading_a_and_one_way", q_own),
        ("half_irreflexive_iff_fixed_point_free", h_irrefl),
        ("involution_gives_symmetric", h_symm),
        ("identity_relation_is_reflexive", h_identity),
    ];
    let mut mismatches = Vec::new();
    let mut sorted_counts = counts.clone();
    sorted_counts.sort();
    for (k, v) in sorted_counts {
        let expected = EXPECTED.iter().find(|(e, _)| *e == k).map(|(_, n)| *n).expect("every count has an expectation");
        if expected != v {
            mismatches.push(obj(vec![("count", J::from(k)), ("expected", J::from(expected)), ("got", J::from(v))]));
        }
    }
    let mut sorted_checks = checks.clone();
    sorted_checks.sort();
    for (k, v) in sorted_checks {
        if !v {
            mismatches.push(obj(vec![("check", J::from(k)), ("got", J::from(v))]));
        }
    }
    Report { ok: mismatches.is_empty(), counts, checks, mismatches }
}

/// The two lines the check prints: the result object (sorted keys) and PASS or FAIL.
pub fn render(res: &Report) -> String {
    format!("{}\n{}\n", res.to_json().dumps(Style::SORTED), if res.ok { "PASS" } else { "FAIL" })
}

pub fn main() -> i32 {
    let res = run_checks();
    print!("{}", render(&res));
    i32::from(!res.ok)
}
