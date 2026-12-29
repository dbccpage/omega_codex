//! DER-347. The sum over one middle configuration for the quadratic cost.
//!
//! Lean module mirrored on finite instances: `WitnessedDifference.QuadraticPathSum`
//! (`fm/lean/Math/WitnessedDifference/QuadraticPathSum.lean`): `iph`, `sum_shift_int`,
//! `quadratic_middle_sum_general`, `quadratic_middle_sum`, `two_units_middle_sum`,
//! `four_units_no_shift`, `four_units_middle_sum`, `three_units_factor`,
//! `three_units_middle_sum`.
//!
//! The carrier here is the integer group ring of the cyclic group of order `n`: a vector of
//! `n` integer coefficients, with cyclic convolution as product and the basis vector `e_1` as
//! `z`, so `z^n = 1`. It satisfies the laws of the Lean carrier and is not a domain; the Lean
//! statement holds for every such carrier. The four-unit fixture also reduces to the Gaussian
//! integers by `z -> i`. Checked `i128` arithmetic; invalid inputs and overflow return `None`.
//! A mirror on finite instances, not a proof; nothing about a limit or a physical system.

/// An element of the group ring `Z[C_n]`: coefficient `k` multiplies `z^k`.
pub type Elem = Vec<i128>;

/// `z` to the integer `k`, read modulo `n` (Lean `iph`). `None` when `n = 0`.
pub fn iph(n: usize, k: i128) -> Option<Elem> {
    if n == 0 {
        return None;
    }
    let r = k.rem_euclid(i128::try_from(n).ok()?);
    let mut e = vec![0i128; n];
    e[usize::try_from(r).ok()?] = 1;
    Some(e)
}

/// The sum of two elements of the same length.
pub fn add(p: &Elem, q: &Elem) -> Option<Elem> {
    if p.len() != q.len() {
        return None;
    }
    p.iter().zip(q).map(|(a, b)| a.checked_add(*b)).collect()
}

/// The product (cyclic convolution) of two elements of the same nonzero length.
pub fn mul(p: &Elem, q: &Elem) -> Option<Elem> {
    let n = p.len();
    if n == 0 || q.len() != n {
        return None;
    }
    let mut out = vec![0i128; n];
    for (i, a) in p.iter().enumerate() {
        for (j, b) in q.iter().enumerate() {
            let k = (i + j) % n;
            out[k] = out[k].checked_add(a.checked_mul(*b)?)?;
        }
    }
    Some(out)
}

/// The quadratic exponent `a ((x - x0)^2 + (x2 - x)^2)`.
pub fn exponent(a: i128, x: i128, x0: i128, x2: i128) -> Option<i128> {
    let p = x.checked_sub(x0)?;
    let q = x2.checked_sub(x)?;
    a.checked_mul(p.checked_mul(p)?.checked_add(q.checked_mul(q)?)?)
}

/// The left side of the law: the sum over `x` in `0..n` of the phase of the exponent.
pub fn middle_sum(n: usize, a: i128, x0: i128, x2: i128) -> Option<Elem> {
    let mut total = vec![0i128; n];
    for x in 0..n {
        let term = iph(n, exponent(a, i128::try_from(x).ok()?, x0, x2)?)?;
        total = add(&total, &term)?;
    }
    if n == 0 {
        None
    } else {
        Some(total)
    }
}

/// The factor that does not depend on the ends: the sum over `y` of the phase of `2 a y^2`.
pub fn end_free_factor(n: usize, a: i128) -> Option<Elem> {
    middle_sum(n, a, 0, 0)
}

/// The hypothesis of the general law: `n` divides `2 a (2 v - 1)`.
pub fn shift_ok(n: usize, a: i128, v: i128) -> Option<bool> {
    if n == 0 {
        return None;
    }
    let w = v.checked_mul(2)?.checked_sub(1)?;
    let c = a.checked_mul(2)?.checked_mul(w)?;
    Some(c.rem_euclid(i128::try_from(n).ok()?) == 0)
}

/// The right side of the general law for a given `v`.
pub fn law_right(n: usize, a: i128, x0: i128, x2: i128, v: i128) -> Option<Elem> {
    let d = x2.checked_sub(x0)?;
    let c = v.checked_mul(v)?.checked_mul(2)?.checked_sub(v.checked_mul(2)?)?.checked_add(1)?;
    let front = iph(n, a.checked_mul(c.checked_mul(d.checked_mul(d)?)?)?)?;
    mul(&front, &end_free_factor(n, a)?)
}

/// The image of an element of `Z[C_4]` in the Gaussian integers under `z -> i`.
pub fn to_gauss(e: &Elem) -> Option<(i128, i128)> {
    if e.len() != 4 {
        return None;
    }
    Some((e[0].checked_sub(e[2])?, e[1].checked_sub(e[3])?))
}

/// The image of an element of `Z[C_3]` in the Eisenstein integers under `z -> w`,
/// with `w^2 = -1 - w`, as the pair `(p, q)` for `p + q w`.
pub fn to_eisenstein(e: &Elem) -> Option<(i128, i128)> {
    if e.len() != 3 {
        return None;
    }
    Some((e[0].checked_sub(e[2])?, e[1].checked_sub(e[2])?))
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `quadratic_middle_sum_general`: for `n` in 1..=12, every `a` in `-n..=n`, every `v`
    /// in `-n..=n` that meets the hypothesis, and all ends in `-1..=n`, both sides agree.
    #[test]
    fn general_law_holds_wherever_the_hypothesis_holds() {
        let mut cases = 0u64;
        for n in 1..=12usize {
            let m = n as i128;
            for a in -m..=m {
                for v in -m..=m {
                    if !shift_ok(n, a, v).unwrap() {
                        continue;
                    }
                    for x0 in -1..=m {
                        for x2 in -1..=m {
                            assert_eq!(
                                middle_sum(n, a, x0, x2).unwrap(),
                                law_right(n, a, x0, x2, v).unwrap(),
                                "n={n} a={a} v={v} x0={x0} x2={x2}"
                            );
                            cases += 1;
                        }
                    }
                }
            }
        }
        assert!(cases > 100_000);
    }

    /// The hypothesis has a solution `v` exactly when `n / gcd(n, 2a)` is odd, for `n` in
    /// 1..=24 and `a` in `-n..=n`. Witnessed for these values; not a Lean statement.
    #[test]
    fn hypothesis_is_solvable_exactly_when_the_reduced_modulus_is_odd() {
        for n in 1..=24usize {
            let m = n as i128;
            for a in -m..=m {
                let solvable = (0..m).any(|v| shift_ok(n, a, v).unwrap());
                let reduced = m / gcd(m, 2 * a);
                assert_eq!(solvable, reduced % 2 == 1, "n={n} a={a}");
            }
        }
    }

    /// `quadratic_middle_sum`: odd `n = 2h + 1`, front factor the phase of `a (h + 1) d^2`.
    #[test]
    fn odd_law_with_the_inverse_of_two() {
        for h in 0..=5usize {
            let n = 2 * h + 1;
            let m = n as i128;
            for a in -m..=m {
                for x0 in 0..m {
                    for x2 in 0..m {
                        let d = x2 - x0;
                        let front = iph(n, a * (h as i128 + 1) * d * d).unwrap();
                        let right = mul(&front, &end_free_factor(n, a).unwrap()).unwrap();
                        assert_eq!(middle_sum(n, a, x0, x2).unwrap(), right);
                    }
                }
            }
        }
    }

    /// `two_units_middle_sum`, and the same form at 6 and 10 units for odd `a` prime to the
    /// odd part (there `v` is the inverse of 2 modulo `n / 2`).
    #[test]
    fn two_six_and_ten_units() {
        for a in -3..=3i128 {
            for x0 in 0..2 {
                for x2 in 0..2 {
                    let d = x2 - x0;
                    let right = mul(&iph(2, a * d * d).unwrap(), &end_free_factor(2, a).unwrap())
                        .expect("bounded two-unit product must evaluate");
                    assert_eq!(middle_sum(2, a, x0, x2).expect("bounded two-unit sum must evaluate"), right);
                }
            }
        }
        for (n, v) in [(6usize, 2i128), (10, 3)] {
            assert!(shift_ok(n, 1, v).unwrap());
            for x0 in 0..n as i128 {
                for x2 in 0..n as i128 {
                    assert_eq!(
                        middle_sum(n, 1, x0, x2).expect("bounded middle sum must evaluate"),
                        law_right(n, 1, x0, x2, v).expect("bounded law right side must evaluate")
                    );
                }
            }
        }
    }

    /// `four_units_no_shift` and `four_units_middle_sum`: no `v` for `n = 4`, `a = 1`; in the
    /// Gaussian integers the middle sum is 0 for an even difference of ends and `4i` for odd.
    #[test]
    fn four_units_fail() {
        assert!((-50..=50).all(|v| !shift_ok(4, 1, v).unwrap()));
        for x0 in 0..4i128 {
            for x2 in 0..4i128 {
                let g = to_gauss(&middle_sum(4, 1, x0, x2).unwrap()).unwrap();
                let want = if (x2 - x0) % 2 == 0 { (0, 0) } else { (0, 4) };
                assert_eq!(g, want);
            }
        }
    }

    /// `three_units_factor` and `three_units_middle_sum` in the Eisenstein integers: the
    /// factor is `-1 - 2w` with norm 3, and the middle sum has norm 3 for all ends.
    #[test]
    fn three_units_factor_is_not_zero() {
        let f = to_eisenstein(&end_free_factor(3, 1).unwrap()).unwrap();
        assert_eq!(f, (-1, -2));
        for x0 in 0..3i128 {
            for x2 in 0..3i128 {
                let (p, q) = to_eisenstein(&middle_sum(3, 1, x0, x2).unwrap()).unwrap();
                assert_eq!(p * p - p * q + q * q, 3);
            }
        }
    }

    /// Invalid inputs and overflow return `None`.
    #[test]
    fn invalid_inputs_are_refused() {
        assert_eq!(iph(0, 1), None);
        assert_eq!(middle_sum(0, 1, 0, 0), None);
        assert_eq!(mul(&vec![1, 0], &vec![1, 0, 0]), None);
        assert_eq!(add(&vec![1], &vec![1, 0]), None);
        assert_eq!(exponent(i128::MAX, 2, 0, 0), None);
        assert_eq!(shift_ok(0, 1, 1), None);
        assert_eq!(to_gauss(&vec![1, 0, 0]), None);
    }
}
