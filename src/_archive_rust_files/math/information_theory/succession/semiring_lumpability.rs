//! TFQ-0594 (PGW-WDP-FINITE-WEIGHTED-HISTORIES).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/Math/WitnessedDifference/SemiringCoarseGraining.lean` (`powers_intertwine`,
//! `length_one_necessary`, `all_lengths_iff_length_one`): in a monoid, `a^n h = h b^n` for
//! every `n` exactly when `a h = h b`.
//!
//! Legacy source: adapted from anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_linear_algebra/src/semiring_lumpability.rs` (`membership`,
//! `lumpable_quotient`, and the fixtures `signed_weights_transport_every_checked_power` and
//! `aggregate_equality_is_not_block_preservation`). Adaptation: the legacy code is generic
//! over a `Semiring` trait and a `BasicMatrix` type that this crate does not have; here the
//! scalars are `i128` with checked arithmetic and matrices are `Vec<Vec<i128>>`. The legacy
//! boundary-record scaffolding is not carried.
//!
//! Difference between the Lean claim and this kernel: the Lean statement is about one monoid
//! `M`. The matrix reading uses rectangular products (`M` is `n × n`, the membership matrix
//! `H` is `n × blocks`, the quotient `B` is `blocks × blocks`), which is the same algebra but
//! not literally an instance of the single-carrier Lean theorem; the tests also check the
//! single-carrier statement on all 2 × 2 matrices over {0, 1}. A mirror, not a proof.

/// A dense integer matrix, row major.
pub type Matrix = Vec<Vec<i128>>;

/// Matrix product with overflow and shape refusal.
pub fn product(a: &Matrix, b: &Matrix) -> Result<Matrix, &'static str> {
    let cols_a = a.first().map_or(0, Vec::len);
    if a.iter().any(|r| r.len() != cols_a) || (cols_a != b.len() && !a.is_empty()) {
        return Err("shape mismatch refused");
    }
    let cols_b = b.first().map_or(0, Vec::len);
    let mut out = vec![vec![0i128; cols_b]; a.len()];
    for (i, row) in a.iter().enumerate() {
        for (k, &x) in row.iter().enumerate() {
            for j in 0..cols_b {
                let term = x.checked_mul(b[k][j]).ok_or("overflow refused")?;
                out[i][j] = out[i][j].checked_add(term).ok_or("overflow refused")?;
            }
        }
    }
    Ok(out)
}

/// The membership matrix of a partition of `0..vertices` into non-empty blocks.
pub fn membership(vertices: usize, blocks: &[Vec<usize>]) -> Result<Matrix, &'static str> {
    let mut owner = vec![None; vertices];
    for (i, block) in blocks.iter().enumerate() {
        if block.is_empty() {
            return Err("empty partition block");
        }
        for &v in block {
            if v >= vertices || owner[v].is_some() {
                return Err("invalid or repeated partition vertex");
            }
            owner[v] = Some(i);
        }
    }
    if owner.iter().any(Option::is_none) {
        return Err("partition does not cover carrier");
    }
    Ok((0..vertices)
        .map(|v| (0..blocks.len()).map(|i| i128::from(owner[v] == Some(i))).collect())
        .collect())
}

/// The quotient `B` with `M H = H B`, if outgoing block sums do not depend on the
/// representative; `Ok(None)` is a checked failure of exactly that criterion.
pub fn lumpable_quotient(m: &Matrix, blocks: &[Vec<usize>]) -> Result<Option<Matrix>, &'static str> {
    if m.iter().any(|r| r.len() != m.len()) {
        return Err("transition matrix must be square");
    }
    let h = membership(m.len(), blocks)?;
    let sums = if m.is_empty() { Vec::new() } else { product(m, &h)? };
    let quotient: Matrix = blocks.iter().map(|b| sums[b[0]].clone()).collect();
    for (i, block) in blocks.iter().enumerate() {
        for &v in block {
            if sums[v] != quotient[i] {
                return Ok(None);
            }
        }
    }
    Ok(Some(quotient))
}

/// `power mul one a n` for square matrices.
pub fn power(a: &Matrix, n: usize) -> Result<Matrix, &'static str> {
    let k = a.len();
    let mut p: Matrix = (0..k).map(|i| (0..k).map(|j| i128::from(i == j)).collect()).collect();
    for _ in 0..n {
        p = product(a, &p)?;
    }
    Ok(p)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn m3(v: [i128; 9]) -> Matrix {
        v.chunks(3).map(<[i128]>::to_vec).collect()
    }

    #[test]
    fn signed_weights_transport_every_checked_power() {
        let m = m3([2, -1, 3, 0, 1, 3, 4, -2, 1]);
        let blocks = vec![vec![0, 1], vec![2]];
        let b = lumpable_quotient(&m, &blocks).unwrap().unwrap();
        assert_eq!(b, vec![vec![1, 3], vec![2, 1]]);
        let h = membership(3, &blocks).unwrap();
        // length one: M H = H B
        assert_eq!(product(&m, &h).unwrap(), product(&h, &b).unwrap());
        // powers_intertwine: M^n H = H B^n for n = 0..8
        for n in 0..=8 {
            assert_eq!(
                product(&power(&m, n).unwrap(), &h).unwrap(),
                product(&h, &power(&b, n).unwrap()).unwrap()
            );
        }
    }

    #[test]
    fn aggregate_equality_is_not_block_preservation() {
        // All rows total 2, but target-block sums distinguish sources 0 and 1.
        let m = m3([2, 0, 0, 0, 0, 2, 0, 0, 2]);
        assert_eq!(lumpable_quotient(&m, &[vec![0, 1], vec![2]]).unwrap(), None);
        assert_eq!(lumpable_quotient(&m, &[vec![0, 1, 2]]).unwrap(), Some(vec![vec![2]]));
    }

    #[test]
    fn rejects_malformed_partitions_and_accepts_empty_carrier() {
        let m: Matrix = vec![vec![1]];
        for blocks in [vec![], vec![vec![]], vec![vec![0], vec![0]], vec![vec![1]]] {
            assert!(lumpable_quotient(&m, &blocks).is_err());
        }
        assert_eq!(lumpable_quotient(&Vec::new(), &[]).unwrap(), Some(Vec::new()));
    }

    #[test]
    fn all_lengths_iff_length_one_on_boolean_two_by_two_matrices() {
        // The single-carrier Lean statement, on the monoid of 2 x 2 integer matrices,
        // for every triple (a, h, b) with entries in {0, 1}: 16^3 triples.
        let ms: Vec<Matrix> = (0..16i128)
            .map(|k| vec![vec![k & 1, k >> 1 & 1], vec![k >> 2 & 1, k >> 3 & 1]])
            .collect();
        let mut intertwined = 0;
        for a in &ms {
            for h in &ms {
                for b in &ms {
                    let step = product(a, h).unwrap() == product(h, b).unwrap();
                    let all = (0..=5).all(|n| {
                        product(&power(a, n).unwrap(), h).unwrap()
                            == product(h, &power(b, n).unwrap()).unwrap()
                    });
                    // powers_intertwine (step -> all checked lengths) and
                    // length_one_necessary (all lengths -> step, via n = 1).
                    assert_eq!(step, all);
                    intertwined += usize::from(step);
                }
            }
        }
        assert!(intertwined > 16 && intertwined < 4096);
    }
}
