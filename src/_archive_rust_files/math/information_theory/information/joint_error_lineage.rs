//! Statistical error independence vs shared upstream failure and custody-log lineage (`DER-13004`, `OWE-11001`).
//!
//! Mirrors `fm/lean/Reasoning/JointErrorLineage.lean`:
//! - exact `2 x 2` joint error distribution `(p00, p01, p10, p11)` over `BigRational`;
//! - statistical error independence `P(E_A = 1, E_B = 1) == P(E_A = 1) P(E_B = 1)` iff `p00 p11 == p01 p10`;
//! - shared-upstream failure source `s` with local rates `a, b` has exact positive covariance
//!   `s (1 - s) (1 - a) (1 - b) > 0` for `0 < s < 1, a < 1, b < 1`, collapsing effective pair witness
//!   count from `2` to `1`;
//! - append-only `CustodyEvent` log reconstructs actual lineage and rejects source-dropping relays.
//! Exact `BigRational` arithmetic and string/integer tags; zero floating point.

use super::observation_identity::{witness_count, Report};
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed};

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointErrorTable {
    pub p00: BigRational,
    pub p01: BigRational,
    pub p10: BigRational,
    pub p11: BigRational,
}

impl JointErrorTable {
    pub fn is_valid(&self) -> bool {
        !self.p00.is_negative()
            && !self.p01.is_negative()
            && !self.p10.is_negative()
            && !self.p11.is_negative()
            && (&self.p00 + &self.p01 + &self.p10 + &self.p11) == BigRational::one()
    }

    pub fn err_a(&self) -> BigRational {
        &self.p10 + &self.p11
    }

    pub fn err_b(&self) -> BigRational {
        &self.p01 + &self.p11
    }

    pub fn err_ab(&self) -> BigRational {
        self.p11.clone()
    }

    pub fn covariance(&self) -> BigRational {
        self.err_ab() - self.err_a() * self.err_b()
    }

    pub fn is_stat_independent(&self) -> bool {
        &self.p00 * &self.p11 == &self.p01 * &self.p10
    }
}

pub fn product_dist(qa: &BigRational, qb: &BigRational) -> JointErrorTable {
    let one = BigRational::one();
    let ca = &one - qa;
    let cb = &one - qb;
    JointErrorTable {
        p00: &ca * &cb,
        p01: &ca * qb,
        p10: qa * &cb,
        p11: qa * qb,
    }
}

pub fn shared_upstream_dist(s: &BigRational, a: &BigRational, b: &BigRational) -> JointErrorTable {
    let one = BigRational::one();
    let cs = &one - s;
    let ca = &one - a;
    let cb = &one - b;
    JointErrorTable {
        p00: &cs * &ca * &cb,
        p01: &cs * &ca * b,
        p10: &cs * a * &cb,
        p11: s + &cs * a * b,
    }
}

/// Pairwise witness count gated by statistical error independence (`OWE-11001`).
pub fn effective_pair_witness_count(
    subject: &str,
    predicate: &str,
    reports: &[Report],
    joint: &JointErrorTable,
) -> usize {
    let raw = witness_count(subject, predicate, reports);
    if raw == 2 {
        if joint.is_valid() && joint.is_stat_independent() {
            2
        } else {
            1
        }
    } else {
        raw
    }
}

/// Append-only custody log event (newest event first, matching `JointErrorLineage.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CustodyEvent {
    Emit {
        tag: String,
        origin_actor: String,
    },
    Forward {
        new_tag: String,
        parent_tag: String,
        relay_actor: String,
    },
}

/// Reconstructs actual lineage `[relays..., origin]` of `query_tag` from `log`.
pub fn actual_lineage(log: &[CustodyEvent], query_tag: &str) -> Option<Vec<String>> {
    let (head, rest) = log.split_first()?;
    match head {
        CustodyEvent::Emit { tag, origin_actor } => {
            if tag == query_tag {
                Some(vec![origin_actor.clone()])
            } else {
                actual_lineage(rest, query_tag)
            }
        }
        CustodyEvent::Forward {
            new_tag,
            parent_tag,
            relay_actor,
        } => {
            if new_tag == query_tag {
                let mut lin = actual_lineage(rest, parent_tag)?;
                lin.insert(0, relay_actor.clone());
                Some(lin)
            } else {
                actual_lineage(rest, query_tag)
            }
        }
    }
}

pub fn lineage_matches_log(log: &[CustodyEvent], report: &Report) -> bool {
    actual_lineage(log, &report.tag).as_ref() == Some(&report.lineage)
}

pub fn custody_verified_witness_count(
    log: &[CustodyEvent],
    subject: &str,
    predicate: &str,
    reports: &[Report],
) -> usize {
    let verified: Vec<Report> = reports
        .iter()
        .filter(|r| lineage_matches_log(log, r))
        .cloned()
        .collect();
    witness_count(subject, predicate, &verified)
}
