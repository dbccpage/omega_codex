//! DER-16202 (`ERASINGREACH`).
//!
//! Finite census of `lean4/Computation/ErasingReach.lean`.
//! The Lean file is not changed. `pairs_append`, `trace_budget`,
//! `short_certificate`, and `reachable_has_short_witness` stay there.
//! This census does not range over every word or every alphabet.
//!
//! Task: for the single rule that deletes one zero, give each reached
//! target a checked certificate. Comparison class: words of length 0
//! through 4 with letters in {0,1}. Cost measure: one mask of the zero
//! positions per source (121 masks), then, per distinct target, one
//! `check`, one comparison of deletion count plus target length with the
//! source length, and one bit-length comparison against
//! (encoded instance length + 2)^2. The bits are the witness suffix of
//! the existing DER-12902 encoder (`enc_input` after `enc_instance`),
//! which is `encCert`. No second encoding is built. A word longer than
//! 4 is not a row. A letter outside {0,1} is not a row.

use super::certificate_verifier::{enc_input, enc_instance, has_short_witness, verify};
use super::own_language::{check, reach_with_certificates, Move, Rules};

/// Longest source in the comparison class.
pub const MAX_LEN: usize = 4;

/// Letters of the comparison class.
pub const LETTERS: [u32; 2] = [0, 1];

/// Lean `rules`: one rule, left side `(0)`, right side empty.
pub fn zero_deletion_rules() -> Rules {
    vec![(vec![0], vec![])]
}

/// Every word of length 0 through `MAX_LEN` on `LETTERS`, short words first.
pub fn census_sources() -> Vec<Vec<u32>> {
    let mut words = vec![Vec::new()];
    let mut start = 0usize;
    for _ in 1..=MAX_LEN {
        let end = words.len();
        for i in start..end {
            for &letter in &LETTERS {
                let mut next = words[i].clone();
                next.push(letter);
                words.push(next);
            }
        }
        start = end;
    }
    words
}

/// `(encoded instance length + 2)^2`, or `None` if the square does not fit.
pub fn quadratic_bit_bound(instance_bits: usize) -> Option<u128> {
    let n = u128::try_from(instance_bits).ok()?;
    let widened = n.checked_add(2)?;
    widened.checked_mul(widened)
}

/// Counts for one pass over the comparison class.
///
/// `words_longer_than_max` and `letters_outside` stay zero: those classes
/// are not rows. `pairs_append` is not re-checked by concatenating traces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ErasingCensus {
    pub sources: u16,
    pub masks: u16,
    pub pairs: u16,
    pub checks_passed: u16,
    pub length_rows: u16,
    pub pairs_budget_rows: u16,
    pub quadratic_rows: u16,
    pub verifier_rows: u16,
    pub short_witness_rows: u16,
    pub search_agreements: u16,
    pub max_len_seen: u8,
    pub words_longer_than_max: u8,
    pub letters_outside: u8,
}

fn zero_indices(word: &[u32]) -> Vec<usize> {
    word.iter()
        .enumerate()
        .filter(|(_, &letter)| letter == 0)
        .map(|(index, _)| index)
        .collect()
}

/// Delete the marked zeros from left to right. Each offset is the index in
/// the word still being read, which is the original index minus how many
/// zeros were already deleted to its left.
fn deletion_certificate(source: &[u32], drop: &[bool]) -> Option<(Vec<u32>, Vec<Move>)> {
    let mut target = Vec::new();
    let mut cert = Vec::new();
    let mut deleted = 0u32;
    for (index, &letter) in source.iter().enumerate() {
        if drop.get(index).copied().unwrap_or(false) {
            let at = u32::try_from(index).ok()?;
            let offset = at.checked_sub(deleted)?;
            cert.push((0, offset));
            deleted = deleted.checked_add(1)?;
        } else {
            target.push(letter);
        }
    }
    Some((target, cert))
}

fn bump(count: &mut u16) {
    *count = count.saturating_add(1);
}

/// One pass. Targets are the distinct words obtained by deleting zeros.
pub fn erasing_census() -> ErasingCensus {
    let rules = zero_deletion_rules();
    let mut census = ErasingCensus {
        sources: 0,
        masks: 0,
        pairs: 0,
        checks_passed: 0,
        length_rows: 0,
        pairs_budget_rows: 0,
        quadratic_rows: 0,
        verifier_rows: 0,
        short_witness_rows: 0,
        search_agreements: 0,
        max_len_seen: 0,
        words_longer_than_max: 0,
        letters_outside: 0,
    };

    for source in census_sources() {
        if source.len() > MAX_LEN {
            census.words_longer_than_max = census.words_longer_than_max.saturating_add(1);
            continue;
        }
        if source.iter().any(|&letter| !LETTERS.contains(&letter)) {
            census.letters_outside = census.letters_outside.saturating_add(1);
            continue;
        }
        bump(&mut census.sources);
        census.max_len_seen = census.max_len_seen.max(u8::try_from(source.len()).unwrap_or(u8::MAX));

        let zeros = zero_indices(&source);
        let mask_count = 1usize << zeros.len();
        census.masks = census.masks.saturating_add(u16::try_from(mask_count).unwrap_or(u16::MAX));

        let mut reached = std::collections::BTreeMap::<Vec<u32>, Vec<Move>>::new();
        for mask in 0..mask_count {
            let mut drop = vec![false; source.len()];
            for (bit, &index) in zeros.iter().enumerate() {
                if mask & (1usize << bit) != 0 {
                    drop[index] = true;
                }
            }
            let Some((target, cert)) = deletion_certificate(&source, &drop) else {
                continue;
            };
            reached.entry(target).or_insert(cert);
        }

        let searched = reach_with_certificates(&rules, &source, source.len());
        if searched.len() == reached.len() && reached.keys().all(|target| searched.contains_key(target))
        {
            bump(&mut census.search_agreements);
        }

        for (target, cert) in &reached {
            bump(&mut census.pairs);
            if check(&rules, &source, target, cert) {
                bump(&mut census.checks_passed);
            }
            if cert
                .len()
                .checked_add(target.len())
                .is_some_and(|sum| sum == source.len())
            {
                bump(&mut census.length_rows);
            }

            let instance = enc_instance(&rules, &source, target);
            let full = enc_input(&rules, &source, target, cert);
            if !full.starts_with(&instance) {
                continue;
            }
            let witness = &full[instance.len()..];
            // `encCert` is `encNat` of the move count, then `encPairs`.
            // `(encNat n).length = n + 1` in that same encoder.
            let Some(prefix) = cert.len().checked_add(1) else {
                continue;
            };
            if let Some(pairs_bits) = witness.len().checked_sub(prefix) {
                let Some(room) = source.len().checked_add(2) else {
                    continue;
                };
                if let Some(budget) = cert.len().checked_mul(room) {
                    if pairs_bits <= budget {
                        bump(&mut census.pairs_budget_rows);
                    }
                }
            }
            if quadratic_bit_bound(instance.len()).is_some_and(|bound| (witness.len() as u128) <= bound)
            {
                bump(&mut census.quadratic_rows);
            }
            if verify(&full).0 {
                bump(&mut census.verifier_rows);
            }
            if has_short_witness(&instance, witness) {
                bump(&mut census.short_witness_rows);
            }
        }
    }

    census
}

/// Targets of one word when each run of zeros may shrink independently.
pub fn gap_target_count(source: &[u32]) -> usize {
    let mut product = 1usize;
    let mut run = 0usize;
    for &letter in source {
        if letter == 0 {
            run = run.saturating_add(1);
        } else {
            product = product.saturating_mul(run.saturating_add(1));
            run = 0;
        }
    }
    product.saturating_mul(run.saturating_add(1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::own_language::apply_move;

    #[test]
    fn erasing_reach_census_length_0_through_4() {
        let census = erasing_census();
        let sources = census_sources();
        assert_eq!(sources.len(), 31);
        assert_eq!(census.sources, 31);
        assert_eq!(census.masks, 121);
        assert_eq!(census.max_len_seen, 4);
        assert_eq!(census.words_longer_than_max, 0);
        assert_eq!(census.letters_outside, 0);
        assert!(sources.iter().all(|word| word.len() <= 4));
        assert!(sources.iter().all(|word| word.iter().all(|letter| *letter <= 1)));

        let gaps: usize = sources.iter().map(|word| gap_target_count(word)).sum();
        assert_eq!(gaps, 88);
        assert_eq!(census.pairs, 88);
        assert_eq!(census.checks_passed, census.pairs);
        assert_eq!(census.length_rows, census.pairs);
        assert_eq!(census.pairs_budget_rows, census.pairs);
        assert_eq!(census.quadratic_rows, census.pairs);
        assert_eq!(census.verifier_rows, census.pairs);
        assert_eq!(census.short_witness_rows, census.pairs);
        assert_eq!(census.search_agreements, census.sources);

        let rules = zero_deletion_rules();
        let empty: Vec<u32> = Vec::new();
        assert!(check(&rules, &empty, &empty, &[]));
        let instance = enc_instance(&rules, &empty, &empty);
        let full = enc_input(&rules, &empty, &empty, &[]);
        assert!(full.starts_with(&instance));
        let bits = full.len() - instance.len();
        let bound = quadratic_bit_bound(instance.len()).expect("empty instance square fits");
        assert!(bits as u128 <= bound);
        assert_eq!(0 + empty.len(), empty.len());
    }

    /// Length 5 and a letter other than 0 or 1 are not rows. Deleting a one
    /// is not a step of this rule.
    #[test]
    fn erasing_reach_length_5_and_other_letters_are_not_rows() {
        let sources = census_sources();
        assert!(sources.iter().all(|word| word.len() != 5));
        assert!(sources.iter().all(|word| word.iter().all(|&letter| letter != 2)));
        let rules = zero_deletion_rules();
        assert_eq!(apply_move(&rules, &[1], (0, 0)), None);
        assert_eq!(apply_move(&rules, &[2], (0, 0)), None);
        assert_eq!(apply_move(&rules, &[0], (0, 0)), Some(Vec::new()));
    }
}
