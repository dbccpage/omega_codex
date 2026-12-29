//! DER-12100. Replays `WitnessedDifference.FormerClosure` on explicit finite carriers.
//!
//! Each former of the grammar `Formed` is built here by listing elements: pairs, function
//! graphs over a listed domain, filtered subtypes, quotient classes of the equivalence
//! closure of a relation, dependent pairs, dependent function graphs, well-founded trees
//! (least fixed point by depth) and images of onto maps. Distinct elements are counted by
//! structural equality, with quotient classes kept as sorted member lists.
//!
//! Checked: every term of the grammar up to depth 2 (with every listed parameter choice)
//! over a supplied sort of size 0 or 1 has at most one element; over a supplied sort of size 2
//! the atom already has two; the four boundary carriers (sum, Bool, Option, Prop read as a
//! two-element carrier) have two; dropping a side condition (Σ index, Π fibres, W shapes)
//! gives two; with the conditions kept the same shapes give one.
//! Run: cargo test --offline -p checks_g09 --test test_former_closure
//! Finite enumeration is a receipt for these instances, not a proof for all carriers.

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Val {
    Atom(u8),
    Unit,
    Proof,
    Pair(Box<Val>, Box<Val>),
    /// graph of a (dependent) function over a listed domain: values in domain order
    Fun(Vec<Val>),
    /// a quotient class: its sorted members
    Class(Vec<Val>),
    /// a well-founded tree: shape and children in arity order
    Tree(Box<Val>, Vec<Val>),
    Tag(usize, Box<Val>),
}

type Carrier = Vec<Val>;

fn dedup(c: Carrier) -> Carrier {
    let s: BTreeSet<Val> = c.into_iter().collect();
    s.into_iter().collect()
}

fn atom(n: u8) -> Carrier {
    (0..n).map(Val::Atom).collect()
}

fn unit() -> Carrier {
    vec![Val::Unit]
}

fn empty() -> Carrier {
    vec![]
}

/// `PLift P`: one proof when `P` holds, none otherwise.
fn proof(holds: bool) -> Carrier {
    if holds { vec![Val::Proof] } else { vec![] }
}

fn prod(a: &Carrier, b: &Carrier) -> Carrier {
    let mut out = Vec::new();
    for x in a {
        for y in b {
            out.push(Val::Pair(Box::new(x.clone()), Box::new(y.clone())));
        }
    }
    dedup(out)
}

/// Dependent functions over `dom`, fibre `fib[i]` at `dom[i]`.
fn pi(fib: &[Carrier]) -> Carrier {
    let mut acc: Vec<Vec<Val>> = vec![vec![]];
    for f in fib {
        let mut next = Vec::new();
        for g in &acc {
            for v in f {
                let mut h = g.clone();
                h.push(v.clone());
                next.push(h);
            }
        }
        acc = next;
    }
    dedup(acc.into_iter().map(Val::Fun).collect())
}

fn arrow(dom_size: usize, b: &Carrier) -> Carrier {
    pi(&vec![b.clone(); dom_size])
}

/// Subtype by the predicate whose truth table over `a` is the bit mask `mask`.
fn subtype(a: &Carrier, mask: u32) -> Carrier {
    a.iter().enumerate().filter(|(i, _)| mask >> i & 1 == 1).map(|(_, v)| v.clone()).collect()
}

/// `Quot r` for the relation given by the bit mask over pairs `(i, j)`: classes of the
/// equivalence closure (union-find).
fn quot(a: &Carrier, mask: u64) -> Carrier {
    let n = a.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut Vec<usize>, x: usize) -> usize {
        let mut r = x;
        while p[r] != r {
            r = p[r];
        }
        p[x] = r;
        r
    }
    for i in 0..n {
        for j in 0..n {
            if mask >> (i * n + j) & 1 == 1 {
                let (ri, rj) = (find(&mut parent, i), find(&mut parent, j));
                parent[ri] = rj;
            }
        }
    }
    let mut classes: Vec<Vec<Val>> = Vec::new();
    let mut roots: Vec<usize> = Vec::new();
    for i in 0..n {
        let r = find(&mut parent, i);
        match roots.iter().position(|&x| x == r) {
            Some(k) => classes[k].push(a[i].clone()),
            None => {
                roots.push(r);
                classes.push(vec![a[i].clone()]);
            }
        }
    }
    dedup(classes.into_iter().map(|mut c| { c.sort(); Val::Class(c) }).collect())
}

fn sigma(index: &Carrier, fib: &[Carrier]) -> Carrier {
    let mut out = Vec::new();
    for (i, x) in index.iter().enumerate() {
        for y in &fib[i] {
            out.push(Val::Pair(Box::new(x.clone()), Box::new(y.clone())));
        }
    }
    dedup(out)
}

/// `W A B` with arity sizes `arity[i]` at shape `shapes[i]`: trees of depth at most `depth`.
/// The least fixed point is reached once a further level adds nothing.
fn wtype(shapes: &Carrier, arity: &[usize], depth: usize) -> Carrier {
    let mut level: Carrier = vec![];
    for _ in 0..depth {
        let mut next = Vec::new();
        for (i, s) in shapes.iter().enumerate() {
            for g in arrow(arity[i], &level) {
                if let Val::Fun(kids) = g {
                    next.push(Val::Tree(Box::new(s.clone()), kids));
                }
            }
        }
        let next = dedup(next);
        if next == level {
            return level;
        }
        level = next;
    }
    level
}

/// Image of an onto map from `a` given by the index table `f` (target size = max + 1).
fn onto(a: &Carrier, f: &[usize]) -> Carrier {
    assert_eq!(a.len(), f.len());
    dedup(f.iter().map(|&k| Val::Tag(k, Box::new(Val::Unit))).collect())
}

/// All formed carriers of depth at most `d` over a supplied sort of size `x`.
fn formed(x: u8, d: usize) -> Vec<Carrier> {
    let mut out = vec![atom(x), unit(), empty(), proof(true), proof(false)];
    if d == 0 {
        return out;
    }
    let below = formed(x, d - 1);
    for a in &below {
        for b in &below {
            out.push(prod(a, b));
            let fibs = vec![b.clone(); a.len()];
            out.push(sigma(a, &fibs));
        }
        for dom in 0..=3 {
            out.push(arrow(dom, a));
        }
        for mask in 0..(1u32 << a.len()) {
            out.push(subtype(a, mask));
        }
        for mask in 0..(1u64 << (a.len() * a.len())) {
            out.push(quot(a, mask));
        }
        if !a.is_empty() {
            out.push(onto(a, &vec![0; a.len()]));
        }
        for ar in 0..=2 {
            out.push(wtype(a, &vec![ar; a.len()], 6));
        }
    }
    // Π with an arbitrary domain of size up to 2 and fibres chosen from the level below.
    for f0 in &below {
        out.push(pi(&[f0.clone()]));
        for f1 in &below {
            out.push(pi(&[f0.clone(), f1.clone()]));
        }
    }
    out
}

#[test]
fn formed_carriers_have_at_most_one_point() {
    for x in 0..=1u8 {
        let all = formed(x, 2);
        assert!(all.len() > 1000, "enumeration too small: {}", all.len());
        for c in &all {
            assert!(c.len() <= 1, "two points over a sort of size {x}: {c:?}");
        }
    }
}

#[test]
fn the_hypothesis_on_the_supplied_sort_is_needed() {
    let all = formed(2, 1);
    assert_eq!(atom(2).len(), 2);
    assert!(all.iter().any(|c| c.len() >= 4), "products over a two-point sort grow");
}

#[test]
fn the_boundaries_have_two_points() {
    let sum: Carrier = dedup(vec![Val::Tag(0, Box::new(Val::Unit)), Val::Tag(1, Box::new(Val::Unit))]);
    let bool_: Carrier = atom(2);
    let option: Carrier = dedup(vec![Val::Tag(0, Box::new(Val::Unit)), Val::Tag(1, Box::new(Val::Unit))]);
    // Prop read as a carrier: the propositions False and True, kept apart by their proofs.
    let props: Carrier = dedup(vec![Val::Fun(proof(false)), Val::Fun(proof(true))]);
    for c in [sum, bool_, option, props] {
        assert_eq!(c.len(), 2);
    }
}

#[test]
fn dropping_a_side_condition_gives_two_points() {
    let two = atom(2);
    // Σ over a two-point index with one-point fibres
    assert_eq!(sigma(&two, &[unit(), unit()]).len(), 2);
    // Π over a one-point domain with a two-point fibre
    assert_eq!(pi(&[two.clone()]).len(), 2);
    // W with two shapes and empty arities
    assert_eq!(wtype(&two, &[0, 0], 6).len(), 2);
    // with the conditions kept: one point each
    assert_eq!(sigma(&unit(), &[unit()]).len(), 1);
    assert_eq!(pi(&[unit()]).len(), 1);
    assert_eq!(wtype(&unit(), &[0], 6).len(), 1);
}

#[test]
fn w_types_reach_their_least_fixed_point() {
    // one shape with arity 1: no well-founded tree
    assert_eq!(wtype(&unit(), &[1], 6).len(), 0);
    // two shapes, arities 0 and 1: unary numerals, one new tree per level
    assert_eq!(wtype(&atom(2), &[0, 1], 5).len(), 5);
    // the composite instance of `composite_atMostOne` at sizes 1 and 0
    for x in 0..=1u8 {
        let base = quot(&arrow(x as usize, &atom(x)), 0);
        let sub = subtype(&atom(x), 1);
        let fibre = prod(&proof(true), &wtype(&sub, &vec![2; sub.len()], 6));
        let c = sigma(&base, &vec![fibre; base.len()]);
        assert!(c.len() <= 1);
    }
}

#[test]
fn quotients_and_subtypes_count_classes() {
    let three = atom(3);
    assert_eq!(quot(&three, 0).len(), 3);
    // relate 0 with 1 (bit 0*3+1): two classes
    assert_eq!(quot(&three, 1 << 1).len(), 2);
    assert_eq!(subtype(&three, 0b101).len(), 2);
    assert_eq!(onto(&three, &[0, 1, 1]).len(), 2);
    assert_eq!(arrow(2, &three).len(), 9);
}

#[test]
fn onto_image_labels_do_not_wrap_at_u8_boundary() {
    // Distinct targets must not become equal when a target index exceeds 255.
    let source = atom(2);
    let image = onto(&source, &[0, 256]);
    assert_eq!(image.len(), 2);
    assert_ne!(image[0], image[1]);
}
