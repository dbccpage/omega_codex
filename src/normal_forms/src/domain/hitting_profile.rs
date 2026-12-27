//! Finite hitting-profile normal form and maximal saturated representative (`NF-15`).
//!
//! Executable finite mirror of `fm/lean/Aleph/NormalForm.lean` (`A04`–`A07`).
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;

/// Hitting profile `Φ_F(A) = { idx : E_idx ∈ F ∧ A ∩ E_idx ≠ ∅ }`.
pub fn profile(family: &[BTreeSet<usize>], set_a: &BTreeSet<usize>) -> BTreeSet<usize> {
    family
        .iter()
        .enumerate()
        .filter(|(_, e)| !set_a.is_disjoint(e))
        .map(|(idx, _)| idx)
        .collect()
}

/// Restricted-context observational equivalence `equivL F A B`.
pub fn equiv_l(
    family: &[BTreeSet<usize>],
    set_a: &BTreeSet<usize>,
    set_b: &BTreeSet<usize>,
) -> bool {
    profile(family, set_a) == profile(family, set_b)
}

/// Maximal saturated representative `Sat_F(A) = { x ∈ 0..universe_size : σ_F(x) ⊆ Φ_F(A) }`.
pub fn sat_l(
    universe_size: usize,
    family: &[BTreeSet<usize>],
    set_a: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    let prof = profile(family, set_a);
    (0..universe_size)
        .filter(|x| {
            family
                .iter()
                .enumerate()
                .filter(|(_, e)| e.contains(x))
                .all(|(idx, _)| prof.contains(&idx))
        })
        .collect()
}

