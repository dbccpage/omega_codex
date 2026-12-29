//! DER-184. Binary coding of marks: injective word codes and the exact fixed width N <= 2^w.
//!
//! Lean module mirrored: `Computation.BinaryCoding` (`lean4/Computation/BinaryCoding.lean`):
//! `toBits`, `ofBits`, `toBits_length`, `ofBits_toBits`, `ofBits_lt`, `toBits_ofBits`,
//! `toBits_injective`, `code_exists_of_le`, `le_of_code`, `code_exists_iff`,
//! `exact_width_pow`, `encWord`, `encWord_append`, `encWord_length`, `decWord_encWord`,
//! `encWord_injective`, `width_zero_collapses`.
//!
//! Legacy source: new, no legacy Rust source. The Lean module is a core-only reconstruction
//! of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d `fm/lean/Studies/GenesisComputation.lean`
//! (COMP-C8 `codeWidth`). The legacy Rust
//! `theory_of_finite_quantum_mechanics/code/rust/src/wdp/genesis_computation.rs`
//! (e45ed2e133920aa3790af8c5e072ee9829898490) was inspected and holds packet admission
//! for Boolean and machine packets, not a width kernel; nothing is ported from it.
//!
//! Minimum (task, comparison class, cost measure). Task: give `N` marks pairwise distinct
//! code words. Comparison class: fixed-width binary codes (every word has the same length
//! `w`). Cost measure: the width `w` in bits. A code exists iff `N <= 2^w`.
//!
//! A mechanised mirror on finite instances, not a proof for every `N` and `w`.

/// Lean `toBits k n`: the `k` low bits of `n`, least significant first.
pub fn to_bits(k: usize, n: u64) -> Vec<bool> {
    (0..k).map(|i| if i < 64 { (n >> i) & 1 == 1 } else { false }).collect()
}

/// Lean `ofBits`: value of a little-endian bit list (lists of length <= 64).
pub fn of_bits(l: &[bool]) -> u64 {
    l.iter().rev().fold(0u64, |acc, &b| 2 * acc + u64::from(b))
}

/// Least `w` with `n <= 2^w`: the exact fixed width for `n` marks.
pub fn exact_width(n: u64) -> u32 {
    let mut w = 0u32;
    while w < 64 && (1u64 << w) < n {
        w += 1;
    }
    w
}

/// Is `c` restricted to `0..n` a fixed-width-`w` injective code (the body of Lean
/// `code_exists_iff`).
pub fn is_code(n: usize, w: usize, c: &dyn Fn(usize) -> Vec<bool>) -> bool {
    let words: Vec<Vec<bool>> = (0..n).map(c).collect();
    words.iter().all(|x| x.len() == w)
        && (0..n).all(|i| (0..i).all(|j| words[i] != words[j]))
}

/// Exhaustive search of every assignment of width-`w` words to `0..n` for an injective
/// one. Finite decision of the left side of `code_exists_iff` (small `n`, `w` only).
pub fn code_exists_brute(n: usize, w: usize) -> bool {
    let words = 1u64 << w;
    let total = words.checked_pow(n as u32).expect("search space too large");
    (0..total).any(|code| {
        let mut c = code;
        let mut seen = vec![false; words as usize];
        for _ in 0..n {
            let d = (c % words) as usize;
            c /= words;
            if seen[d] {
                return false;
            }
            seen[d] = true;
        }
        true
    })
}

/// Lean `encWord w idx`: concatenate the width-`w` codes of the letters.
pub fn enc_word(w: usize, word: &[u64]) -> Vec<bool> {
    word.iter().flat_map(|&a| to_bits(w, a)).collect()
}

/// Lean `decWord w dec` with `dec` the identity on indices below `alphabet`.
/// Returns `None` on a block whose value is not a letter. As in the Lean `decFuel`, a
/// final short block is read as it stands.
pub fn dec_word(w: usize, alphabet: u64, l: &[bool]) -> Option<Vec<u64>> {
    if l.is_empty() {
        return Some(Vec::new());
    }
    if w == 0 {
        return None;
    }
    let mut out = Vec::new();
    for block in l.chunks(w) {
        let v = of_bits(block);
        if v >= alphabet {
            return None;
        }
        out.push(v);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bits_round_trip() {
        // toBits_length, ofBits_toBits (= n mod 2^k), ofBits_lt, toBits_ofBits.
        for k in 0..=6usize {
            for n in 0..200u64 {
                let b = to_bits(k, n);
                assert_eq!(b.len(), k);
                assert_eq!(of_bits(&b), n % (1 << k));
                assert!(of_bits(&b) < (1 << k));
                assert_eq!(to_bits(b.len(), of_bits(&b)), b);
            }
        }
        assert_eq!(to_bits(3, 6), vec![false, true, true]);
    }

    #[test]
    fn to_bits_injective_below_pow() {
        for k in 0..=5usize {
            let lim = 1u64 << k;
            for n in 0..lim {
                for m in 0..n {
                    assert_ne!(to_bits(k, n), to_bits(k, m));
                }
            }
        }
    }

    #[test]
    fn code_exists_iff() {
        // code_exists_iff on N <= 6, w <= 2: an injective width-w code exists iff N <= 2^w.
        // The attaining code is toBits (code_exists_of_le).
        for w in 0..=2usize {
            for n in 0..=6usize {
                let fits = n as u64 <= (1u64 << w);
                assert_eq!(code_exists_brute(n, w), fits, "N={n} w={w}");
                assert_eq!(is_code(n, w, &|i| to_bits(w, i as u64)), fits);
            }
        }
    }

    #[test]
    fn exact_width_pow() {
        // exact_width_pow: 2^k marks have a width-k code and, for k >= 1, no width-(k-1) code.
        for k in 0..=3usize {
            let n = 1usize << k;
            assert!(is_code(n, k, &|i| to_bits(k, i as u64)));
            if k >= 1 {
                assert!(!code_exists_brute(n, k - 1));
            }
        }
        for n in 1..=1000u64 {
            let w = exact_width(n);
            assert!(n <= 1 << w);
            assert!(w == 0 || n > 1 << (w - 1));
        }
        assert_eq!((exact_width(1), exact_width(2), exact_width(5), exact_width(8)), (0, 1, 3, 3));
    }

    #[test]
    fn words_round_trip() {
        // encWord_length, encWord_append, decWord_encWord, encWord_injective at w = 2,
        // alphabet of 3 letters, all words of length <= 4.
        let (w, alphabet) = (2usize, 3u64);
        let mut words: Vec<Vec<u64>> = vec![vec![]];
        let mut frontier = words.clone();
        for _ in 0..4 {
            let mut next = Vec::new();
            for u in &frontier {
                for a in 0..alphabet {
                    let mut v = u.clone();
                    v.push(a);
                    next.push(v);
                }
            }
            words.extend(next.iter().cloned());
            frontier = next;
        }
        assert_eq!(words.len(), 1 + 3 + 9 + 27 + 81);
        let mut seen = std::collections::BTreeSet::new();
        for u in &words {
            let e = enc_word(w, u);
            assert_eq!(e.len(), w * u.len());
            assert_eq!(dec_word(w, alphabet, &e), Some(u.clone()));
            assert!(seen.insert(e));
        }
        let (u, v) = (vec![0u64, 2], vec![1u64]);
        let uv: Vec<u64> = u.iter().chain(v.iter()).copied().collect();
        let mut cat = enc_word(w, &u);
        cat.extend(enc_word(w, &v));
        assert_eq!(enc_word(w, &uv), cat);
    }

    #[test]
    fn width_zero_collapses() {
        // width_zero_collapses: at w = 0 the words [a] and [] have the same (empty) code.
        assert_eq!(enc_word(0, &[0]), enc_word(0, &[]));
    }
}
