//! Exhaust safe products covering a small list of disjoint clique pairs.

use super::{Basis, Pair};
use std::collections::{BTreeSet, HashSet};

type Mask = u128;
type Product = (Mask, Mask);

fn indices(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

fn hits((left, right): Product, (a, b): Product) -> bool {
    (a & left != 0 && b & right != 0) || (b & left != 0 && a & right != 0)
}

fn feasible(
    product: Product,
    constraints: &[Product],
    compatible: &[Mask],
    visited: &mut HashSet<Product>,
) -> bool {
    if !visited.insert(product) {
        return false;
    }
    let options = constraints
        .iter()
        .copied()
        .filter(|&pair| !hits(product, pair))
        .map(|(a, b)| {
            let mut options = Vec::new();
            for (a, b) in [(a, b), (b, a)] {
                for x in indices(a) {
                    for y in indices(b & !compatible[x]) {
                        if compatible[x] & product.1 == 0 && compatible[y] & product.0 == 0 {
                            options.push((product.0 | (1 << x), product.1 | (1 << y)));
                        }
                    }
                }
            }
            options
        })
        .min_by_key(Vec::len);
    match options {
        None => true,
        Some(options) => options
            .into_iter()
            .any(|next| feasible(next, constraints, compatible, visited)),
    }
}

fn mask(labels: &[usize]) -> Mask {
    labels.iter().fold(0, |bits, &index| bits | (1 << index))
}

pub(super) fn check(
    size: usize,
    bases: &BTreeSet<Basis>,
    sides: &[Vec<usize>; 4],
    unbiased: &BTreeSet<Pair>,
    core: &[(Basis, Basis)],
) -> [usize; 5] {
    let mut compatible = vec![0; size];
    for &(a, b) in unbiased {
        compatible[a] |= 1 << b;
        compatible[b] |= 1 << a;
    }
    let [l1, r1, l2, r2] = sides.each_ref().map(|side| mask(side));
    let menu = [(l1, r1), (l2, r2)];
    let constraints: Vec<_> = core.iter().map(|(a, b)| {
        assert!(bases.contains(a) && bases.contains(b));
        let (a, b) = (mask(a), mask(b));
        assert_eq!(a & b, 0, "constraint must survive the shared-label test");
        (a, b)
    }).collect();

    let cliques: Vec<_> = bases.iter().map(|b| mask(b)).collect();
    let mut routed = [0, 0];
    let mut disjoint = 0;
    for (i, &a) in cliques.iter().enumerate() {
        for &b in &cliques[i..] {
            let choice = usize::from(!(hits(menu[0], (a, a)) || hits(menu[0], (b, b))));
            assert!(hits(menu[choice], (a, b)), "one-bit selector missed a pair");
            routed[choice] += 1;
            disjoint += usize::from(a & b == 0);
        }
    }

    let mut visited = HashSet::new();
    assert!(!feasible((0, 0), &constraints, &compatible, &mut visited));
    for i in 0..constraints.len() {
        let mut smaller = constraints.clone();
        smaller.remove(i);
        assert!(feasible((0, 0), &smaller, &compatible, &mut HashSet::new()));
    }
    [routed[0], routed[1], disjoint, constraints.len(), visited.len()]
}
