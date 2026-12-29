//! Annihilator and double annihilator of a subset of the cyclic group Z/n.
//!
//! Port of `code/python/src/wdp/genesis_bridges/character_quotient.py`
//! (omega_codex 7871113). No legacy code reused.
//!
//! Replaced, not ported: the Python `subgroup_le_double_annihilator(subgroup,
//! ambient)` only tested `set(subgroup) <= set(ambient)`. It computed no
//! characters and no annihilator. This module computes them for Z/n, whose
//! characters are `x -> exp(2 pi i k x / n)` for `k in 0..n`, by exact integer
//! arithmetic: `Ann(S) = {k : k s = 0 mod n for all s in S}` and
//! `Ann(Ann(S)) = {x : k x = 0 mod n for all k in Ann(S)}`. Both sets are found
//! by enumerating `0..n`, so the cost is `O(n |S|)` and `O(n |Ann(S)|)`.

use std::collections::BTreeSet;

use super::core::{refuse, Outcome, RefusalCode};

fn check(n: u64, s: &[u64]) -> Outcome<()> {
    if n == 0 {
        return refuse(RefusalCode::InvalidInput, "Modulus n must be positive");
    }
    if let Some(bad) = s.iter().find(|&&x| x >= n) {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Element {bad} is not a residue mod {n}"),
        );
    }
    Ok(())
}

fn kills(n: u64, a: u64, b: u64) -> bool {
    (u128::from(a) * u128::from(b)) % u128::from(n) == 0
}

/// `Ann(S)` in Z/n, as character indices `k`.
pub fn annihilator_mod(n: u64, s: &[u64]) -> Outcome<BTreeSet<u64>> {
    check(n, s)?;
    Ok((0..n).filter(|&k| s.iter().all(|&x| kills(n, k, x))).collect())
}

/// `Ann(Ann(S))` in Z/n.
pub fn double_annihilator_mod(n: u64, s: &[u64]) -> Outcome<BTreeSet<u64>> {
    let ann: Vec<u64> = annihilator_mod(n, s)?.into_iter().collect();
    Ok((0..n).filter(|&x| ann.iter().all(|&k| kills(n, k, x))).collect())
}

/// Accepts iff every element of `S` lies in `Ann(Ann(S))`, refusing otherwise
/// with `CertificateMismatch`. `S` need not be a subgroup.
pub fn subgroup_le_double_annihilator(n: u64, s: &[u64]) -> Outcome<bool> {
    let dd = double_annihilator_mod(n, s)?;
    if let Some(x) = s.iter().find(|x| !dd.contains(x)) {
        return refuse(
            RefusalCode::CertificateMismatch,
            format!("{x} is not in the double annihilator"),
        );
    }
    Ok(true)
}
