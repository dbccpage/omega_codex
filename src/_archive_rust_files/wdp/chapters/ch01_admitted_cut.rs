//! Chapter 1: the admitted cut. Pointed relations (R, a, b) on a finite carrier, the
//! predicates R(a, b), a != b, R irreflexive, enumeration on Fin(n) for n <= 3, and the
//! closed-form census.
//!
//! Port of `ch01_admitted_cut.py` (reconstructed from the Python).
//!
//! Correction: the Python census gave `related_irreflexive = 2^(n(n-1)) * n(n-1)`. The
//! number of pointed relations with R irreflexive and R(a, b) is
//! `n(n-1) * 2^(n(n-1)-1)`: each of the n(n-1) off-diagonal pairs lies in half of the
//! 2^(n(n-1)) irreflexive relations. The Python value is twice that (8 against 4 at
//! n = 2); the port uses the corrected count and the tests check it by enumeration.
//! AuthorityEffect: None.

use std::collections::BTreeSet;

use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, Outcome, Value};

/// A binary relation on a carrier with a designated pair (a, b).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointedRelation {
    pub carrier: Vec<i64>,
    pub relation: BTreeSet<(i64, i64)>,
    pub a: i64,
    pub b: i64,
}

/// The three predicates of a pointed relation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PointedPredicates {
    pub is_related: bool,
    pub is_distinct: bool,
    pub is_irreflexive: bool,
}

/// Census counts over pointed relations on Fin(n).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointedCensus {
    pub n: u32,
    pub total: BigInt,
    pub related: BigInt,
    pub related_irreflexive: BigInt,
    pub distinct: BigInt,
    pub irreflexive_related_distinct: BigInt,
    pub irreflexive_related_equal: BigInt,
}

pub fn check_pointed_relation_predicates(rel: &PointedRelation) -> PointedPredicates {
    PointedPredicates {
        is_related: rel.relation.contains(&(rel.a, rel.b)),
        is_distinct: rel.a != rel.b,
        is_irreflexive: rel.carrier.iter().all(|x| !rel.relation.contains(&(*x, *x))),
    }
}

/// All 2^(n^2) * n^2 pointed relations on Fin(n), for n in 1..=3.
pub fn enumerate_pointed_relations(n: i64) -> Outcome<Vec<PointedRelation>> {
    if !(1..=3).contains(&n) {
        return Err(invalid(format!(
            "Enumeration supported only for n in [1, 3], got {n}"
        )));
    }
    let carrier: Vec<i64> = (0..n).collect();
    let pairs: Vec<(i64, i64)> = carrier
        .iter()
        .flat_map(|&x| carrier.iter().map(move |&y| (x, y)))
        .collect();
    let mut out = Vec::new();
    for mask in 0u32..(1u32 << pairs.len()) {
        let rel: BTreeSet<(i64, i64)> = pairs
            .iter()
            .enumerate()
            .filter(|(i, _)| mask & (1 << i) != 0)
            .map(|(_, p)| *p)
            .collect();
        for &a in &carrier {
            for &b in &carrier {
                out.push(PointedRelation {
                    carrier: carrier.clone(),
                    relation: rel.clone(),
                    a,
                    b,
                });
            }
        }
    }
    Ok(out)
}

fn pow2(e: u64) -> BigInt {
    BigInt::one() << e
}

/// Closed-form census on Fin(n) (with the corrected `related_irreflexive`).
pub fn closed_form_pointed_census(n: u32) -> PointedCensus {
    let nn = (n as u64) * (n as u64);
    let off = nn - n as u64;
    let related_irreflexive = if n >= 2 {
        BigInt::from(off) * pow2(off - 1)
    } else {
        BigInt::zero()
    };
    PointedCensus {
        n,
        total: pow2(nn) * BigInt::from(nn),
        related: if nn == 0 {
            BigInt::zero()
        } else {
            pow2(nn - 1) * BigInt::from(nn)
        },
        irreflexive_related_distinct: related_irreflexive.clone(),
        related_irreflexive,
        distinct: pow2(nn) * BigInt::from(off),
        irreflexive_related_equal: BigInt::zero(),
    }
}

/// Runs the two countermodels, the irreflexive-implies-distinct example, and the
/// census for n = 1, 2.
pub fn evaluate_ch01() -> Outcome<ChapterReport> {
    let cm1 = PointedRelation {
        carrier: vec![0],
        relation: [(0, 0)].into_iter().collect(),
        a: 0,
        b: 0,
    };
    let p1 = check_pointed_relation_predicates(&cm1);
    if !(p1.is_related && !p1.is_distinct && !p1.is_irreflexive) {
        return Err(mismatch("Countermodel 1 failed"));
    }
    let cm2 = PointedRelation {
        carrier: vec![0, 1],
        relation: BTreeSet::new(),
        a: 0,
        b: 1,
    };
    let p2 = check_pointed_relation_predicates(&cm2);
    if !(!p2.is_related && p2.is_distinct && p2.is_irreflexive) {
        return Err(mismatch("Countermodel 2 failed"));
    }
    let t = PointedRelation {
        carrier: vec![0, 1],
        relation: [(0, 1)].into_iter().collect(),
        a: 0,
        b: 1,
    };
    let p3 = check_pointed_relation_predicates(&t);
    if !(p3.is_related && p3.is_irreflexive && p3.is_distinct) {
        return Err(mismatch("Positive irreflexive implication failed"));
    }
    let c1 = closed_form_pointed_census(1);
    let c2 = closed_form_pointed_census(2);
    Ok(report([
        ("chapter", Value::from(1i64)),
        ("countermodel_loop_related_not_distinct", Value::from(true)),
        ("countermodel_empty_distinct_not_related", Value::from(true)),
        ("irreflexive_related_example_is_distinct", Value::from(true)),
        ("census_n1_total", Value::from(c1.total)),
        ("census_n2_total", Value::from(c2.total)),
    ]))
}
