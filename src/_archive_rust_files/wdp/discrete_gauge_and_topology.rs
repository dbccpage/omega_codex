//! Thickened affine three-way verdict, chain-plaquette syndrome decoding, star
//! syndrome parity, edge-sign gauge transport, and the LGGR quotient verdict.
//!
//! Port of `code/python/src/wdp/discrete_gauge_and_topology.py` (reconstructed from
//! the Python).
//!
//! Dropped: `rp2_torsion_witness` returned literal values (rational repair cost 1/2,
//! integral floor 1, a triangulation name) without building the RP^2 triangulation or
//! solving anything. Python's `edge_sign_gauge_transport` also returned the unchanged
//! complex; this port returns only the transported cochain.
//! AuthorityEffect: None.

use num_traits::Zero;

use super::cochains::FiniteComplex;
use super::core_types::{invalid, Outcome, Rat};

/// Three-way verdict under measurement tolerance.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ThickenedVerdict {
    Decide0,
    Decide1,
    AbstainNoRule,
}

/// DECIDE_0 if y <= c0 + eps and y < c1 - eps; DECIDE_1 if y >= c1 - eps and
/// y > c0 + eps; otherwise abstain. Requires c0 < c1 and eps >= 0.
pub fn classify_thickened_affine(c0: &Rat, c1: &Rat, eps: &Rat, y: &Rat) -> Outcome<ThickenedVerdict> {
    if c0 >= c1 {
        return Err(invalid(format!(
            "c0 ({c0}) must be strictly less than c1 ({c1})"
        )));
    }
    if eps < &Rat::zero() {
        return Err(invalid(format!("eps ({eps}) must be non-negative")));
    }
    let lo = c0 + eps;
    let hi = c1 - eps;
    if y <= &lo && y < &hi {
        return Ok(ThickenedVerdict::Decide0);
    }
    if y >= &hi && y > &lo {
        return Ok(ThickenedVerdict::Decide1);
    }
    Ok(ThickenedVerdict::AbstainNoRule)
}

/// On a chain of plaquettes where bond i joins plaquettes i and i+1: if exactly two
/// adjacent syndromes are odd, returns that bond; otherwise returns no bond.
pub fn meron_plaquette_syndrome_recovery(syndromes: &[i64]) -> Vec<usize> {
    let flipped: Vec<usize> = syndromes
        .iter()
        .enumerate()
        .filter(|(_, v)| v.rem_euclid(2) == 1)
        .map(|(i, _)| i)
        .collect();
    if flipped.len() == 2 && flipped[1] - flipped[0] == 1 {
        return vec![flipped[0]];
    }
    Vec::new()
}

/// Sum of star syndromes mod 2 (the caller's closed-surface parity check).
pub fn toric_star_syndrome_sum(syndromes: &[i64]) -> i64 {
    let total: i128 = syndromes.iter().map(|&v| v as i128).sum();
    total.rem_euclid(2) as i64
}

/// D_sigma delta: multiplies each edge value by its sign in {+1, -1}.
pub fn edge_sign_gauge_transport(c: &FiniteComplex, delta: &[Rat], sigma: &[i64]) -> Outcome<Vec<Rat>> {
    if delta.len() != c.edges.len() || sigma.len() != c.edges.len() {
        return Err(invalid("Lengths of delta and sigma must match edge count"));
    }
    if let Some(s) = sigma.iter().find(|s| **s != 1 && **s != -1) {
        return Err(invalid(format!("Sign entry must be +1 or -1: {s}")));
    }
    Ok(delta
        .iter()
        .zip(sigma)
        .map(|(d, s)| if *s == 1 { d.clone() } else { -d.clone() })
        .collect())
}

/// Accepts iff Phi1 = 0 and Gamma2 = 0.
pub fn lggr_quotient_verdict(phi1: &Rat, gamma2: &Rat) -> bool {
    phi1.is_zero() && gamma2.is_zero()
}
