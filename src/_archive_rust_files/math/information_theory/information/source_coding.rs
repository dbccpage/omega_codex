//! DER-501 and DER-502. Kraft's inequality and the single-shot source coding bound over
//! integer counts.
//!
//! Mirrors the Lean module `Computation.SourceCoding`
//! (`lean4/Computation/SourceCoding.lean`): `kraft`, `kraft_converse`, `kraft_iff`,
//! `prefix_decode_unique`, `amgm`, `gibbs`, `shannon_bound`, `source_coding_bound`,
//! `shLen_spec`, `shannon_lengths_kraft`, `shannon_lengths_cost`, `shannon_code_exists`
//! and the decided fixtures.
//!
//! Legacy source: none ported. Read for reuse and found to carry no Kraft sum, prefix
//! code or coding bound:
//! `anomalon@cdbd787a9f011d6e3391db12a04d3c9e5436e8a5`
//! `omega_engine/crates_rs/omega_finite_probability/src/log_form.rs` (entropy of a
//! rational distribution as a rational combination of logarithms of primes, with
//! interval enclosures for the real value) and
//! `theory_of_finite_quantum_mechanics@e45ed2e133920aa3790af8c5e072ee9829898490`
//! `code/rust/src/finite_probability/entropy_exact.rs` (rational series bounds for a
//! spectrum's entropy). Both keep the logarithm and enclose it; this file clears the
//! logarithm instead, so nothing of theirs is reused.
//!
//! The statement, with a source of positive counts `n_1..n_k`, total `n`, and code
//! lengths `l_1..l_k`:
//!
//! * floor: if the lengths satisfy Kraft then `n^n <= 2^(sum n_i l_i) * prod n_i^n_i`;
//! * attainment: Shannon lengths (least `l` with `n <= n_i * 2^l`) satisfy Kraft and
//!   `2^(sum n_i l_i) * prod n_i^n_i < 2^n * n^n`.
//!
//! Task: lossless prefix coding of the declared source. Comparison class: every
//! prefix-free binary code, equivalently every length vector that satisfies Kraft.
//! Cost measure: total length `sum n_i l_i` in bits. Excluded: the codebook, the
//! counts, and the cost of running an encoder or decoder.
//!
//! What the checks are: exact integer arithmetic on enumerated small sources. They are
//! finite checks, not proofs; the general statements are the Lean theorems. No limit
//! theorem, no block coding and no real-valued entropy is computed here.
//!
//! Arithmetic: the crate has no big-integer dependency on this branch, so the powers
//! are held in a small exact unsigned integer defined below (`Big`). No floats.

use std::cmp::Ordering;

/// Exact unsigned integer, little-endian base `2^32` limbs, no leading zero limb.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Big(Vec<u32>);

impl Big {
    /// The integer `v`.
    pub fn from_u64(v: u64) -> Self {
        let mut limbs = vec![v as u32, (v >> 32) as u32];
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Big(limbs)
    }

    /// Exact product.
    pub fn mul(&self, other: &Big) -> Big {
        if self.0.is_empty() || other.0.is_empty() {
            return Big(Vec::new());
        }
        let mut out = vec![0u32; self.0.len() + other.0.len()];
        for (i, &a) in self.0.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in other.0.iter().enumerate() {
                let cur = out[i + j] as u64 + (a as u64) * (b as u64) + carry;
                out[i + j] = cur as u32;
                carry = cur >> 32;
            }
            out[i + other.0.len()] = carry as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Big(out)
    }

    /// Exact power `base^exp`, with `0^0 = 1` as in Lean.
    pub fn pow(base: u64, exp: u64) -> Big {
        let b = Big::from_u64(base);
        let mut acc = Big::from_u64(1);
        for _ in 0..exp {
            acc = acc.mul(&b);
        }
        acc
    }
}

impl Ord for Big {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0
            .len()
            .cmp(&other.0.len())
            .then_with(|| self.0.iter().rev().cmp(other.0.iter().rev()))
    }
}

impl PartialOrd for Big {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Largest level at which Kraft sums are held in a `u128`.
pub const MAX_LEVEL: u32 = 120;

/// True when no codeword is a prefix of a codeword at another position. Two equal
/// codewords at different positions count as a violation. Lean: `PrefixFree`.
pub fn is_prefix_free(code: &[Vec<bool>]) -> bool {
    for i in 0..code.len() {
        for j in 0..code.len() {
            if i != j && code[j].starts_with(&code[i]) {
                return false;
            }
        }
    }
    true
}

/// Kraft sum `sum 2^(level - l)` of the lengths. `None` if a length exceeds `level`,
/// if `level > MAX_LEVEL`, or if the sum leaves `u128` (it then exceeds `2^level`).
/// Lean: `kraftL`.
pub fn kraft_sum(level: u32, lengths: &[u32]) -> Option<u128> {
    if level > MAX_LEVEL {
        return None;
    }
    let mut sum = 0u128;
    for &l in lengths {
        if l > level {
            return None;
        }
        sum = sum.checked_add(1u128 << (level - l))?;
    }
    Some(sum)
}

/// Kraft's condition at the largest length: `sum 2^(L - l_i) <= 2^L`. `None` if a
/// length exceeds `MAX_LEVEL`. Lean: the hypothesis of `shannon_bound` and both sides
/// of `kraft_iff`.
pub fn kraft_holds(lengths: &[u32]) -> Option<bool> {
    let level = lengths.iter().copied().max().unwrap_or(0);
    if level > MAX_LEVEL {
        return None;
    }
    Some(match kraft_sum(level, lengths) {
        Some(sum) => sum <= 1u128 << level,
        None => false,
    })
}

/// Shannon length of a letter of count `m` in a source of total `n`: the least `l` with
/// `n <= m * 2^l`. `None` if `m == 0`. Lean: `shLen`, `shLen_spec`.
pub fn shannon_length(n: u64, m: u64) -> Option<u32> {
    if m == 0 {
        return None;
    }
    let mut l = 0u32;
    while (n as u128) > (m as u128) << l {
        l += 1;
    }
    Some(l)
}

/// Shannon lengths of a list of counts against their own total. `None` if the list is
/// empty or holds a zero count. Lean: `shannonSrc`.
pub fn shannon_lengths(counts: &[u64]) -> Option<Vec<u32>> {
    if counts.is_empty() {
        return None;
    }
    let n = counts.iter().try_fold(0u64, |a, &c| a.checked_add(c))?;
    counts.iter().map(|&m| shannon_length(n, m)).collect()
}

/// Canonical prefix code of a length vector: sort positions by length (stable), hand
/// out consecutive blocks at the largest length, and write each block's start as a
/// big-endian word. The codeword at position `i` has length `lengths[i]`. `None` if the
/// lengths fail Kraft or exceed `MAX_LEVEL`. Lean: `kraftCode`, `kraft_converse`.
pub fn canonical_code(lengths: &[u32]) -> Option<Vec<Vec<bool>>> {
    if kraft_holds(lengths)? == false {
        return None;
    }
    let level = lengths.iter().copied().max().unwrap_or(0);
    let mut order: Vec<usize> = (0..lengths.len()).collect();
    order.sort_by_key(|&i| lengths[i]);
    let mut code = vec![Vec::new(); lengths.len()];
    let mut next = 0u128;
    for i in order {
        let l = lengths[i];
        let value = next >> (level - l);
        code[i] = (0..l).rev().map(|bit| (value >> bit) & 1 == 1).collect();
        next += 1u128 << (level - l);
    }
    Some(code)
}

/// Total length `sum n_i l_i` in bits. `None` if the two lists differ in length or the
/// sum leaves `u64`. Lean: `cost`.
pub fn total_cost(counts: &[u64], lengths: &[u32]) -> Option<u64> {
    if counts.len() != lengths.len() {
        return None;
    }
    counts
        .iter()
        .zip(lengths)
        .try_fold(0u64, |a, (&n, &l)| a.checked_add(n.checked_mul(l as u64)?))
}

/// The two sides of the integer Shannon bound: `(n^n, 2^cost * prod n_i^n_i)`.
/// `None` on a length mismatch or `u64` overflow of the total or the cost.
pub fn bound_sides(counts: &[u64], lengths: &[u32]) -> Option<(Big, Big)> {
    let n = counts.iter().try_fold(0u64, |a, &c| a.checked_add(c))?;
    let cost = total_cost(counts, lengths)?;
    let mut right = Big::pow(2, cost);
    for &m in counts {
        right = right.mul(&Big::pow(m, m));
    }
    Some((Big::pow(n, n), right))
}

/// Floor: `n^n <= 2^cost * prod n_i^n_i`. Lean: the conclusion of `shannon_bound`.
pub fn floor_holds(counts: &[u64], lengths: &[u32]) -> Option<bool> {
    let (left, right) = bound_sides(counts, lengths)?;
    Some(left <= right)
}

/// Within one bit per symbol: `2^cost * prod n_i^n_i < 2^n * n^n`. Lean: the conclusion
/// of `shannon_lengths_cost`.
pub fn within_one_bit(counts: &[u64], lengths: &[u32]) -> Option<bool> {
    let n = counts.iter().try_fold(0u64, |a, &c| a.checked_add(c))?;
    let (left, right) = bound_sides(counts, lengths)?;
    Some(right < Big::pow(2, n).mul(&left))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// All vectors of length `k` with entries in `lo..=hi`.
    fn vectors(k: usize, lo: u64, hi: u64) -> Vec<Vec<u64>> {
        let mut out = vec![Vec::new()];
        for _ in 0..k {
            let mut next = Vec::new();
            for v in &out {
                for x in lo..=hi {
                    let mut w = v.clone();
                    w.push(x);
                    next.push(w);
                }
            }
            out = next;
        }
        out
    }

    fn as_lengths(v: &[u64]) -> Vec<u32> {
        v.iter().map(|&x| x as u32).collect()
    }

    /// All binary words of length `0..=max_len`.
    fn words(max_len: usize) -> Vec<Vec<bool>> {
        let mut out = vec![Vec::new()];
        let mut layer = vec![Vec::new()];
        for _ in 0..max_len {
            let mut next = Vec::new();
            for w in &layer {
                for b in [false, true] {
                    let mut x: Vec<bool> = w.clone();
                    x.push(b);
                    next.push(x);
                }
            }
            out.extend(next.iter().cloned());
            layer = next;
        }
        out
    }

    #[test]
    fn big_arithmetic_matches_u128() {
        for a in 0u64..=12 {
            for e in 0u64..=30 {
                let exact = (a as u128).pow(e as u32);
                let mut limbs = vec![
                    exact as u32,
                    (exact >> 32) as u32,
                    (exact >> 64) as u32,
                    (exact >> 96) as u32,
                ];
                while limbs.last() == Some(&0) {
                    limbs.pop();
                }
                assert_eq!(Big::pow(a, e), Big(limbs), "{a}^{e}");
            }
        }
        assert_eq!(Big::pow(0, 0), Big::from_u64(1));
        assert!(Big::pow(2, 200) > Big::pow(3, 100));
        assert!(Big::pow(2, 100) < Big::pow(3, 100));
        assert_eq!(Big::pow(2, 70).mul(&Big::pow(2, 70)), Big::pow(2, 140));
    }

    #[test]
    fn fixture_code_prefix_free() {
        let code = vec![vec![false], vec![true, false], vec![true, true]];
        assert!(is_prefix_free(&code));
        assert_eq!(kraft_sum(2, &[1, 2, 2]), Some(4));
        assert_eq!(kraft_holds(&[1, 2, 2]), Some(true));
    }

    #[test]
    fn fixture_dyadic_equality() {
        let (left, right) = bound_sides(&[2, 1, 1], &[1, 2, 2]).unwrap();
        assert_eq!(left, Big::from_u64(256));
        assert_eq!(right, Big::from_u64(256));
        assert_eq!(shannon_lengths(&[2, 1, 1]), Some(vec![1, 2, 2]));
        assert_eq!(
            canonical_code(&[1, 2, 2]),
            Some(vec![vec![false], vec![true, false], vec![true, true]])
        );
    }

    #[test]
    fn fixture_three_one() {
        assert_eq!(shannon_lengths(&[3, 1]), Some(vec![1, 2]));
        assert_eq!(total_cost(&[3, 1], &[1, 2]), Some(5));
        let (left, right) = bound_sides(&[3, 1], &[1, 2]).unwrap();
        assert_eq!(left, Big::from_u64(256));
        assert_eq!(right, Big::from_u64(864));
        assert_eq!(within_one_bit(&[3, 1], &[1, 2]), Some(true));
        assert_eq!(total_cost(&[3, 1], &[1, 1]), Some(4));
        assert_eq!(floor_holds(&[3, 1], &[1, 1]), Some(true));
    }

    #[test]
    fn fixture_kraft_needed() {
        assert_eq!(kraft_sum(2, &[1, 1, 2]), Some(5));
        assert_eq!(kraft_holds(&[1, 1, 2]), Some(false));
        assert!(!is_prefix_free(&[vec![false], vec![true], vec![true, false]]));
        assert_eq!(floor_holds(&[2, 1, 1], &[1, 1, 2]), Some(false));
        assert_eq!(canonical_code(&[1, 1, 2]), None);
    }

    #[test]
    fn fixture_uniform_eight() {
        let counts = [1u64; 8];
        assert_eq!(shannon_lengths(&counts), Some(vec![3; 8]));
        let (left, right) = bound_sides(&counts, &[3; 8]).unwrap();
        assert_eq!(left, right);
        assert_eq!(left, Big::pow(2, 24));
    }

    #[test]
    fn refusals() {
        assert_eq!(shannon_length(4, 0), None);
        assert_eq!(shannon_lengths(&[]), None);
        assert_eq!(shannon_lengths(&[2, 0]), None);
        assert_eq!(total_cost(&[1, 2], &[1]), None);
        assert_eq!(kraft_holds(&[MAX_LEVEL + 1]), None);
        assert_eq!(kraft_sum(3, &[4]), None);
    }

    /// Kraft on every list of up to 3 codewords of length at most 3: prefix-free
    /// implies the Kraft condition on the lengths. 15 words, 15 + 225 + 3375 lists.
    #[test]
    fn kraft_on_all_small_codes() {
        let ws = words(3);
        assert_eq!(ws.len(), 15);
        let mut prefix_free = 0usize;
        for k in 1..=3usize {
            let mut idx = vec![0usize; k];
            loop {
                let code: Vec<Vec<bool>> = idx.iter().map(|&i| ws[i].clone()).collect();
                if is_prefix_free(&code) {
                    prefix_free += 1;
                    let lengths: Vec<u32> = code.iter().map(|w| w.len() as u32).collect();
                    assert_eq!(kraft_holds(&lengths), Some(true), "{code:?}");
                }
                let mut pos = 0;
                while pos < k {
                    idx[pos] += 1;
                    if idx[pos] < ws.len() {
                        break;
                    }
                    idx[pos] = 0;
                    pos += 1;
                }
                if pos == k {
                    break;
                }
            }
        }
        assert!(prefix_free > 0);
    }

    /// Converse on every length vector with up to 5 entries in `0..=4`: the canonical
    /// code exists exactly when Kraft holds, is prefix-free and has the given lengths.
    #[test]
    fn canonical_code_on_all_small_length_vectors() {
        let mut built = 0usize;
        let mut refused = 0usize;
        for k in 0..=5usize {
            for v in vectors(k, 0, 4) {
                let lengths = as_lengths(&v);
                match canonical_code(&lengths) {
                    Some(code) => {
                        built += 1;
                        assert_eq!(kraft_holds(&lengths), Some(true));
                        assert!(is_prefix_free(&code), "{lengths:?}");
                        let got: Vec<u32> = code.iter().map(|w| w.len() as u32).collect();
                        assert_eq!(got, lengths);
                    }
                    None => {
                        refused += 1;
                        assert_eq!(kraft_holds(&lengths), Some(false));
                    }
                }
            }
        }
        assert!(built > 0 && refused > 0);
    }

    /// Floor on every source of up to 4 letters with counts in `1..=4` and every length
    /// vector in `1..=4` that satisfies Kraft. Also counts how often the conclusion
    /// fails when Kraft fails, so the hypothesis is seen to matter.
    #[test]
    fn floor_on_all_small_sources() {
        let mut checked = 0usize;
        let mut fails_without_kraft = 0usize;
        for k in 1..=4usize {
            let length_vectors: Vec<Vec<u32>> =
                vectors(k, 1, 4).iter().map(|v| as_lengths(v)).collect();
            for counts in vectors(k, 1, 4) {
                for lengths in &length_vectors {
                    let floor = floor_holds(&counts, lengths).unwrap();
                    if kraft_holds(lengths) == Some(true) {
                        checked += 1;
                        assert!(floor, "{counts:?} {lengths:?}");
                    } else if !floor {
                        fails_without_kraft += 1;
                    }
                }
            }
        }
        assert!(checked > 0);
        assert!(fails_without_kraft > 0);
    }

    /// Attainment on every source of up to 5 letters with counts in `1..=6`: Shannon
    /// lengths are least, satisfy Kraft, give a prefix-free canonical code, meet the
    /// floor and stay strictly inside the one-bit window.
    #[test]
    fn shannon_lengths_on_all_small_sources() {
        for k in 1..=5usize {
            for counts in vectors(k, 1, 6) {
                let n: u64 = counts.iter().sum();
                let lengths = shannon_lengths(&counts).unwrap();
                for (&m, &l) in counts.iter().zip(&lengths) {
                    assert!((n as u128) <= (m as u128) << l);
                    assert!(l == 0 || (n as u128) > (m as u128) << (l - 1));
                }
                assert_eq!(kraft_holds(&lengths), Some(true), "{counts:?}");
                let code = canonical_code(&lengths).unwrap();
                assert!(is_prefix_free(&code));
                assert_eq!(floor_holds(&counts, &lengths), Some(true));
                assert_eq!(within_one_bit(&counts, &lengths), Some(true), "{counts:?}");
            }
        }
    }

    /// Equality in the floor on dyadic sources: counts `2^(L - l_i)` with lengths `l_i`
    /// whose Kraft sum is exactly `2^L`.
    #[test]
    fn equality_on_dyadic_sources() {
        let mut seen = 0usize;
        for k in 1..=5usize {
            for v in vectors(k, 0, 4) {
                let lengths = as_lengths(&v);
                let level = lengths.iter().copied().max().unwrap();
                if kraft_sum(level, &lengths) != Some(1u128 << level) {
                    continue;
                }
                let counts: Vec<u64> = lengths.iter().map(|&l| 1u64 << (level - l)).collect();
                let (left, right) = bound_sides(&counts, &lengths).unwrap();
                assert_eq!(left, right, "{lengths:?}");
                seen += 1;
            }
        }
        assert!(seen > 0);
    }
}
