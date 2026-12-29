//! DER-12800. Finite horizon: a reversible step whose report loses its fibre.
//!
//! Lean module mirrored: `BlackHoles.ReportFibre` (`fm/lean/Math/BlackHoles/ReportFibre.lean`):
//! `ReadsBack` (here [`read_back`]), `readsBack_injective`, `reversible_injective`,
//! `readBack_after_step_iff` (here [`after_step`] with [`read_back`]),
//! `mass_keeping_not_injective` (here [`keeps_mass_on_box`], [`injective_on_box`]),
//! `hadamard_no_integer_inverse` (here [`integer_inverse`]), and the `tangle` fixture.
//!
//! Legacy source: new, no legacy source (Milestone 8 of
//! `dag/derivations/08_spine/milestones/top_ten_milestones.md`, sub-derivations 8.1 and 8.5).
//!
//! Carriers are `0..n`; a map is a `Vec<usize>` of images. Everything is exact integer
//! arithmetic; there are no floats. Finite only, no claim about astrophysical black holes.

/// Images of `x -> r(u(x))`: the report taken after the step `u`.
pub fn after_step(r: &[usize], u: &[usize]) -> Vec<usize> {
    u.iter().map(|&y| r[y]).collect()
}

/// Two-sided inverse of `u` on `0..u.len()`, or `None` when `u` is not a bijection.
pub fn inverse(u: &[usize]) -> Option<Vec<usize>> {
    let n = u.len();
    let mut inv = vec![usize::MAX; n];
    for (x, &y) in u.iter().enumerate() {
        if y >= n || inv[y] != usize::MAX {
            return None;
        }
        inv[y] = x;
    }
    Some(inv)
}

/// A read-back `g : 0..m -> 0..n` with `g(r(x)) = x` for all `x`, or `None` when some report
/// value has two states. Values with no state are sent to `0`.
pub fn read_back(r: &[usize], m: usize) -> Option<Vec<usize>> {
    let mut g = vec![usize::MAX; m];
    for (x, &b) in r.iter().enumerate() {
        if b >= m || g[b] != usize::MAX {
            return None;
        }
        g[b] = x;
    }
    Some(g.into_iter().map(|x| if x == usize::MAX { 0 } else { x }).collect())
}

/// `true` when `g` recovers every state from its report.
pub fn reads_back(r: &[usize], g: &[usize]) -> bool {
    r.iter().enumerate().all(|(x, &b)| g.get(b) == Some(&x))
}

/// Number of states over each report value `0..m`.
pub fn fibre_sizes(r: &[usize], m: usize) -> Vec<usize> {
    let mut c = vec![0; m];
    for &b in r {
        c[b] += 1;
    }
    c
}

/// Square count matrix `mat[i][j]` (row `i`, column `j`) applied to a count vector.
pub fn apply_counts(mat: &[Vec<u64>], v: &[u64]) -> Vec<u64> {
    mat.iter().map(|row| row.iter().zip(v).map(|(a, b)| a * b).sum()).collect()
}

/// Every count vector with entries at most `bound` on `n` places.
pub fn count_box(n: usize, bound: u64) -> Vec<Vec<u64>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for v in &out {
            for a in 0..=bound {
                let mut w = v.clone();
                w.push(a);
                next.push(w);
            }
        }
        out = next;
    }
    out
}

/// Total mass kept on every count vector of the box.
pub fn keeps_mass_on_box(mat: &[Vec<u64>], bound: u64) -> bool {
    count_box(mat.len(), bound)
        .iter()
        .all(|v| apply_counts(mat, v).iter().sum::<u64>() == v.iter().sum::<u64>())
}

/// No two count vectors of the box share an image.
pub fn injective_on_box(mat: &[Vec<u64>], bound: u64) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    count_box(mat.len(), bound).iter().all(|v| seen.insert(apply_counts(mat, v)))
}

/// Integer inverse of a 2 x 2 integer matrix, or `None` when its determinant is not `1` or
/// `-1` (then no integer matrix undoes it).
pub fn integer_inverse(k: [[i64; 2]; 2]) -> Option<[[i64; 2]; 2]> {
    let det = k[0][0] * k[1][1] - k[0][1] * k[1][0];
    if det != 1 && det != -1 {
        return None;
    }
    Some([[det * k[1][1], -det * k[0][1]], [-det * k[1][0], det * k[0][0]]])
}

/// 2 x 2 integer product.
pub fn mul2(a: [[i64; 2]; 2], b: [[i64; 2]; 2]) -> [[i64; 2]; 2] {
    let mut c = [[0; 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            c[i][j] = a[i][0] * b[0][j] + a[i][1] * b[1][j];
        }
    }
    c
}

/// The fixture step on `(inside, outside)` coded as `2 * inside + outside`:
/// `(i, o) -> (i, o xor i)`.
pub fn tangle() -> Vec<usize> {
    (0..4).map(|s| {
        let (i, o) = (s >> 1, s & 1);
        2 * i + (o ^ i)
    }).collect()
}

/// The outside report: the outside bit.
pub fn outside() -> Vec<usize> {
    (0..4).map(|s| s & 1).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tangle_is_its_own_inverse_and_hides_the_inside_bit() {
        let t = tangle();
        assert_eq!(inverse(&t), Some(t.clone()));
        let rep = after_step(&outside(), &t);
        assert_eq!(read_back(&rep, 2), None);
        assert_eq!(fibre_sizes(&rep, 2), vec![2, 2]);
        let full: Vec<usize> = t.clone();
        let g = read_back(&full, 4).expect("the whole state reads back");
        assert!(reads_back(&full, &g));
    }

    #[test]
    fn merge_matrix_keeps_mass_and_merges() {
        let m = vec![vec![1, 1], vec![0, 0]];
        assert!(keeps_mass_on_box(&m, 4));
        assert!(!injective_on_box(&m, 1));
        assert_eq!(apply_counts(&m, &[1, 0]), apply_counts(&m, &[0, 1]));
    }

    #[test]
    fn hadamard_twice_is_doubling_without_integer_inverse() {
        let h = [[1, 1], [1, -1]];
        assert_eq!(mul2(h, h), [[2, 0], [0, 2]]);
        assert_eq!(integer_inverse(h), None);
    }
}
