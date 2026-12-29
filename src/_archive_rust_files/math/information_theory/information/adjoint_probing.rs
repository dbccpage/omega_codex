//! DER-213. Exact adjoint probing on integer matrices: the Gram kernel equals the
//! observation kernel, the centred probe identity, and recovery on the sign cube.
//!
//! Lean module mirrored: `WitnessedDifference.AdjointProbing`
//! (`fm/lean/Math/WitnessedDifference/AdjointProbing.lean`): `dot`, `mulVec`, `adjVec`,
//! `applyGram`, `gram`, `gram_symm`, `adjoint_pairing`, `gram_apply`,
//! `dot_applyGram_self`, `gram_kernel_iff`, `sqNorm`, `shiftPlus`, `shiftMinus`,
//! `centeredProbe`, `centered_cleared`, `basis_probe_recovers`, `signCube`,
//! `signCube_length`, `signSum_prod`, `probeQueries`, `recover`, `recover_exact`,
//! `fixture_gram_value`, `fixture_probe_value`, `fixture_recovers`,
//! `zero_step_probe_fails`, `fixture_queries_repeat`, `zero_oracle_recovers_zero`,
//! `mod_two_gram_kernel_fails`, `diagonal_subsample_fails`.
//!
//! Legacy source: new, no legacy Rust source ported. The Lean module reconstructs LGGR at
//! 0b026fac77076df047bcc77f2dfd6533d9e91f11 (Lean and prose).
//!
//! No lower bound is stated (the Lean module says so): the `2 * 2^c` sign-cube queries
//! recover every coordinate of `Q^T Q x`, with no claim that fewer cannot.
//!
//! A mechanised mirror on small integer matrices, not a proof.

/// An integer matrix as rows.
pub type Mat = Vec<Vec<i64>>;

pub fn dot(x: &[i64], y: &[i64]) -> i64 {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}

/// Lean `mulVec Q x`.
pub fn mul_vec(q: &Mat, x: &[i64]) -> Vec<i64> {
    q.iter().map(|row| dot(row, x)).collect()
}

/// Lean `adjVec Q y` (`cols` is the column count, needed when `Q` has no rows).
pub fn adj_vec(q: &Mat, y: &[i64], cols: usize) -> Vec<i64> {
    (0..cols).map(|j| q.iter().zip(y).map(|(row, yk)| row[j] * yk).sum()).collect()
}

/// Lean `applyGram Q x = Q^T (Q x)`.
pub fn apply_gram(q: &Mat, x: &[i64]) -> Vec<i64> {
    adj_vec(q, &mul_vec(q, x), x.len())
}

/// Lean `gram Q`.
pub fn gram(q: &Mat, cols: usize) -> Mat {
    (0..cols).map(|i| (0..cols).map(|j| q.iter().map(|row| row[i] * row[j]).sum()).collect()).collect()
}

/// Lean `sqNorm Q x = |Q x|^2`.
pub fn sq_norm(q: &Mat, x: &[i64]) -> i64 {
    let y = mul_vec(q, x);
    dot(&y, &y)
}

/// Lean `shiftPlus` (`sign = 1`) and `shiftMinus` (`sign = -1`).
pub fn shift(x: &[i64], t: i64, d: &[i64], sign: i64) -> Vec<i64> {
    x.iter().zip(d).map(|(a, b)| a + sign * t * b).collect()
}

/// Lean integer division: Euclidean, with division by zero giving zero.
pub fn lean_div(a: i64, b: i64) -> i64 {
    if b == 0 { 0 } else { a.div_euclid(b) }
}

/// Lean `centeredProbe N x d t = (N (x + t d) - N (x - t d)) / (4 t)`.
pub fn centered_probe(n: &dyn Fn(&[i64]) -> i64, x: &[i64], d: &[i64], t: i64) -> i64 {
    lean_div(n(&shift(x, t, d, 1)) - n(&shift(x, t, d, -1)), 4 * t)
}

/// Lean `signCube c`: the `2^c` sign vectors, in the Lean order (`+1` before `-1`).
pub fn sign_cube(c: usize) -> Vec<Vec<i64>> {
    (0..1usize << c)
        .map(|v| (0..c).map(|i| if (v >> (c - 1 - i)) & 1 == 0 { 1 } else { -1 }).collect())
        .collect()
}

/// Lean `probeQueries x t`: the points at which `recover` reads the oracle.
pub fn probe_queries(x: &[i64], t: i64) -> Vec<Vec<i64>> {
    let cube = sign_cube(x.len());
    cube.iter().map(|s| shift(x, t, s, 1)).chain(cube.iter().map(|s| shift(x, t, s, -1))).collect()
}

/// Lean `recover N x t i`: the sign-cube average of centred probes times `s_i`.
pub fn recover(n: &dyn Fn(&[i64]) -> i64, x: &[i64], t: i64, i: usize) -> i64 {
    let c = x.len();
    let total: i64 = sign_cube(c).iter().map(|s| centered_probe(n, x, s, t) * s[i]).sum();
    lean_div(total, 1i64 << c)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn mats_2x2(r: i64) -> Vec<Mat> {
        let w = 2 * r + 1;
        (0..w.pow(4)).map(|code| {
            let e = |k: u32| code / w.pow(k) % w - r;
            vec![vec![e(0), e(1)], vec![e(2), e(3)]]
        })
        .collect()
    }

    fn vecs2(r: i64) -> Vec<Vec<i64>> {
        (-r..=r).flat_map(|a| (-r..=r).map(move |b| vec![a, b])).collect()
    }

    #[test]
    fn gram_identities() {
        // gram_symm, gram_apply, adjoint_pairing, dot_applyGram_self, gram_kernel_iff on
        // all 2x2 matrices with entries in -1..=1 and vectors in -2..=2.
        for q in mats_2x2(1) {
            let g = gram(&q, 2);
            assert_eq!(g[0][1], g[1][0]);
            for x in vecs2(2) {
                let gx = apply_gram(&q, &x);
                assert_eq!(gx, mul_vec(&g, &x));
                assert_eq!(dot(&x, &gx), sq_norm(&q, &x));
                assert_eq!(gx.iter().all(|v| *v == 0), mul_vec(&q, &x).iter().all(|v| *v == 0));
                for y in vecs2(1) {
                    assert_eq!(dot(&mul_vec(&q, &x), &y), dot(&x, &adj_vec(&q, &y, 2)));
                }
            }
        }
    }

    #[test]
    fn centred_probe_and_recovery() {
        // centered_cleared, basis_probe_recovers, recover_exact for t in {-2, -1, 1, 2, 3}.
        for q in mats_2x2(1) {
            let n = |v: &[i64]| sq_norm(&q, v);
            for x in vecs2(2) {
                let gx = apply_gram(&q, &x);
                for t in [-2i64, -1, 1, 2, 3] {
                    for d in vecs2(1) {
                        assert_eq!(n(&shift(&x, t, &d, 1)) - n(&shift(&x, t, &d, -1)), 4 * (t * dot(&d, &gx)));
                    }
                    for i in 0..2 {
                        let basis: Vec<i64> = (0..2).map(|j| i64::from(j == i)).collect();
                        assert_eq!(centered_probe(&n, &x, &basis, t), gx[i]);
                        assert_eq!(recover(&n, &x, t, i), gx[i]);
                    }
                }
            }
        }
    }

    #[test]
    fn sign_cube_laws() {
        // signCube_length, signCube_entries, signSum_prod.
        for c in 0..=4usize {
            let cube = sign_cube(c);
            assert_eq!(cube.len(), 1 << c);
            assert!(cube.iter().all(|s| s.iter().all(|v| *v == 1 || *v == -1)));
            for j in 0..c {
                for i in 0..c {
                    let sum: i64 = cube.iter().map(|s| s[j] * s[i]).sum();
                    assert_eq!(sum, if j == i { 1 << c } else { 0 });
                }
            }
        }
    }

    #[test]
    fn fixtures() {
        // fixture_gram_value, fixture_probe_value, fixture_recovers,
        // zero_oracle_recovers_zero, fixture_queries_repeat.
        let qf: Mat = vec![vec![1, 2], vec![0, 1]];
        let xf = [1i64, -1];
        assert_eq!(apply_gram(&qf, &xf), vec![-1, -3]);
        let n = |v: &[i64]| sq_norm(&qf, v);
        assert_eq!(centered_probe(&n, &xf, &[1, 1], 1), -4);
        assert_eq!(recover(&n, &xf, 1, 1), -3);
        assert_eq!(recover(&|_| 0, &xf, 1, 1), 0);
        let qs: Vec<i64> = probe_queries(&[0], 1).iter().map(|v| v[0]).collect();
        assert_eq!(qs, vec![1, -1, -1, 1]);
    }

    #[test]
    fn negative_fixtures() {
        // zero_step_probe_fails: with t = 0 the probe and recover return 0 although the
        // Gram value is 1.
        let one: Mat = vec![vec![1]];
        let n = |v: &[i64]| sq_norm(&one, v);
        assert_eq!(centered_probe(&n, &[1], &[1], 0), 0);
        assert_eq!(recover(&n, &[1], 0, 0), 0);
        assert_eq!(apply_gram(&one, &[1]), vec![1]);
        // mod_two_gram_kernel_fails: Q = [[1], [1]], x = [1].
        let q: Mat = vec![vec![1], vec![1]];
        assert!(apply_gram(&q, &[1]).iter().all(|v| v % 2 == 0));
        assert!(!mul_vec(&q, &[1]).iter().all(|v| v % 2 == 0));
        // diagonal_subsample_fails: averaging over the two diagonal signs only gives 2, not 1.
        let id: Mat = vec![vec![1, 0], vec![0, 1]];
        let ni = |v: &[i64]| sq_norm(&id, v);
        let x = [1i64, 1];
        let part = centered_probe(&ni, &x, &[1, 1], 1) * 1 + centered_probe(&ni, &x, &[-1, -1], 1) * (-1);
        assert_eq!(lean_div(part, 2), 2);
        assert_eq!(apply_gram(&id, &x)[0], 1);
    }
}
