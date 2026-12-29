//! Milestone 9, slice 2 (DER-12901): a signed sum read through a sign-reversing involution,
//! replaying `lean4/Computation/SignCancellation.lean`.
//!
//! `cancelled_sum` checks the three hypotheses of `involution_cancel` on a finite carrier
//! `0..n` (involution, closed, weight reversed off fixed points) and, when they hold, returns
//! the sum of the weight over fixed points; otherwise `None`. Integers only, no floats.
//! The involution is supplied; finding one is not addressed. New code.

const OUT_OF_RANGE: &str = "sign_cancellation: exact value out of the i64 range (no verdict)";

/// Signed sum of `f` over `0..f.len()`.
pub fn signed_sum(f: &[i64]) -> i64 {
    f.iter()
        .try_fold(0i64, |acc, &v| acc.checked_add(v))
        .expect(OUT_OF_RANGE)
}

/// The fixed-point sum, if `iota` is a sign-reversing involution of `0..n` for `f`
/// and the fixed-point sum fits in `i64`.
pub fn cancelled_sum(iota: &[usize], f: &[i64]) -> Option<i64> {
    let n = f.len();
    if iota.len() != n {
        return None;
    }
    for x in 0..n {
        let y = *iota.get(x)?;
        if y >= n || iota[y] != x {
            return None;
        }
        if y != x && (f[y] as i128) != -(f[x] as i128) {
            return None;
        }
    }
    (0..n)
        .filter(|&x| iota[x] == x)
        .try_fold(0i64, |acc, x| acc.checked_add(f[x]))
}

/// Bool triples indexed by `4 x0 + 2 x1 + x2`; the weight `(-1)^(x0 x1 x2)`.
pub fn cubic_sign_table() -> Vec<i64> {
    (0..8).map(|i| if i == 7 { -1 } else { 1 }).collect()
}

/// Flip `x2` when `x0 x1` holds.
pub fn flip_when_table() -> Vec<usize> {
    (0..8).map(|i| if i >= 6 { i ^ 1 } else { i }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lean_fixtures() {
        let f = cubic_sign_table();
        assert_eq!(signed_sum(&f), 6);
        assert_eq!(cancelled_sum(&flip_when_table(), &f), Some(6));
        let flip0: Vec<usize> = (0..8).map(|i| i ^ 4).collect();
        assert_eq!(cancelled_sum(&flip0, &f), None);
    }

    #[test]
    fn every_involution_on_six_points() {
        // Every involution of 0..6 and every weight in {-1, 1}^6: whenever the hypotheses
        // hold, the fixed sum is the signed sum.
        fn involutions(n: usize) -> Vec<Vec<usize>> {
            fn go(p: &mut Vec<Option<usize>>, out: &mut Vec<Vec<usize>>) {
                match p.iter().position(|x| x.is_none()) {
                    None => out.push(p.iter().map(|x| x.unwrap()).collect()),
                    Some(i) => {
                        p[i] = Some(i);
                        go(p, out);
                        for j in i + 1..p.len() {
                            if p[j].is_none() {
                                p[i] = Some(j);
                                p[j] = Some(i);
                                go(p, out);
                                p[j] = None;
                            }
                        }
                        p[i] = None;
                    }
                }
            }
            let mut out = vec![];
            go(&mut vec![None; n], &mut out);
            out
        }
        let invs = involutions(6);
        assert_eq!(invs.len(), 76);
        let mut held = 0;
        for iota in &invs {
            for mask in 0..64u32 {
                let f: Vec<i64> = (0..6).map(|b| if mask >> b & 1 == 1 { -1 } else { 1 }).collect();
                if let Some(c) = cancelled_sum(iota, &f) {
                    held += 1;
                    assert_eq!(c, signed_sum(&f));
                }
            }
        }
        assert!(held > 76);
    }

    #[test]
    fn i64_min_cannot_forge_sign_reversal_and_fixed_sum_overflow_refused() {
        // f[0] = f[1] = i64::MIN has nonzero sum -2^64 and is not sign-reversing under swap.
        assert_eq!(cancelled_sum(&[1, 0], &[i64::MIN, i64::MIN]), None);
        assert_eq!(cancelled_sum(&[1, 0], &[i64::MIN, i64::MAX]), None);
        assert_eq!(cancelled_sum(&[1, 0], &[i64::MAX, -i64::MAX]), Some(0));
        // Fixed-point sum overflow refuses instead of wrapping.
        assert_eq!(cancelled_sum(&[0, 1], &[i64::MAX, 1]), None);
        assert_eq!(cancelled_sum(&[0], &[i64::MIN]), Some(i64::MIN));
    }

    #[test]
    #[should_panic(expected = "sign_cancellation: exact value out of the i64 range")]
    fn signed_sum_overflow_stops_without_wrapping() {
        let _ = signed_sum(&[i64::MAX, 1]);
    }
}
