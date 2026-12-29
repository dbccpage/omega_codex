//! Milestone 9 slice 2 (DER-12901): an independent check of
//! `lean4/Computation/SignCancellation.lean`. FINITE_COMPUTATION at the stated bounds.
//!
//! This file does not use the kernel module `code/rust/src/spine/sign_cancellation.rs`. It
//! repeats the Lean cubic fixture on Bool triples, then runs the cancellation on the cubic
//! `x0 x1 x2` over Bool vectors of length 3 to 12 (flip `x2` when `x0 x1`; the signed sum
//! `2^n - 2^(n-2)` equals the count of fixed points), and over every involution of up to 7
//! points with every weight in {-1, 0, 1}^n checks: when the involution reverses the weight
//! off its fixed points, the signed sum is the fixed sum; and that dropping the reversing
//! hypothesis breaks it on some case at every size n >= 2.

fn reversing(iota: &[usize], f: &[i64]) -> bool {
    (0..f.len()).all(|x| iota[iota[x]] == x && (iota[x] == x || (f[iota[x]] as i128) == -(f[x] as i128)))
}

fn fixed_sum(iota: &[usize], f: &[i64]) -> Option<i64> {
    (0..f.len())
        .filter(|&x| iota[x] == x)
        .try_fold(0i64, |acc, x| acc.checked_add(f[x]))
}

fn involutions(n: usize) -> Vec<Vec<usize>> {
    let mut out = vec![];
    let mut stack: Vec<Vec<Option<usize>>> = vec![vec![None; n]];
    while let Some(p) = stack.pop() {
        match p.iter().position(|x| x.is_none()) {
            None => out.push(p.iter().map(|x| x.unwrap()).collect()),
            Some(i) => {
                let mut q = p.clone();
                q[i] = Some(i);
                stack.push(q);
                for j in i + 1..n {
                    if p[j].is_none() {
                        let mut q = p.clone();
                        q[i] = Some(j);
                        q[j] = Some(i);
                        stack.push(q);
                    }
                }
            }
        }
    }
    out
}

#[test]
fn cubic_fixture_and_growing_cube() {
    for n in 3..=12usize {
        let size = 1usize << n;
        // bit 0 = x0, bit 1 = x1, bit 2 = x2
        let f: Vec<i64> = (0..size).map(|v| if v & 7 == 7 { -1 } else { 1 }).collect();
        let iota: Vec<usize> = (0..size).map(|v| if v & 3 == 3 { v ^ 4 } else { v }).collect();
        assert!(reversing(&iota, &f));
        let s: i64 = f.iter().sum();
        assert_eq!(s, (size - size / 4) as i64);
        assert_eq!(Some(s), fixed_sum(&iota, &f));
        assert_eq!(
            fixed_sum(&iota, &f),
            Some(iota.iter().enumerate().filter(|(v, i)| *v == **i).count() as i64)
        );
        if n == 3 {
            assert_eq!(s, 6);
        }
    }
}

#[test]
fn every_involution_and_weight_up_to_seven_points() {
    let counts = [1usize, 1, 2, 4, 10, 26, 76, 232];
    for n in 0..=7usize {
        let invs = involutions(n);
        assert_eq!(invs.len(), counts[n]);
        let mut broken = false;
        for iota in &invs {
            for code in 0..3usize.pow(n as u32) {
                let f: Vec<i64> = (0..n).map(|k| (code / 3usize.pow(k as u32) % 3) as i64 - 1).collect();
                let s: i64 = f.iter().sum();
                if reversing(iota, &f) {
                    assert_eq!(Some(s), fixed_sum(iota, &f), "n {n} iota {iota:?} f {f:?}");
                } else if Some(s) != fixed_sum(iota, &f) {
                    broken = true;
                }
            }
        }
        assert_eq!(broken, n >= 2, "n {n}");
    }
}

#[test]
fn independent_reversing_and_fixed_sum_refuse_i64_min_and_overflow() {
    assert!(!reversing(&[1, 0], &[i64::MIN, i64::MIN]));
    assert!(!reversing(&[1, 0], &[i64::MIN, i64::MAX]));
    assert!(reversing(&[1, 0], &[i64::MAX, -i64::MAX]));
    assert_eq!(fixed_sum(&[1, 0], &[i64::MAX, -i64::MAX]), Some(0));
    assert_eq!(fixed_sum(&[0, 1], &[i64::MAX, i64::MAX]), None);
    assert_eq!(fixed_sum(&[], &[]), Some(0));
}
