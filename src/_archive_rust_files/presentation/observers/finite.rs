//! Shared finite helpers (new): partitions as label vectors, fibre constancy,
//! factorisation through a map, and bounded enumeration of finite maps.

use std::collections::BTreeMap;

pub type Res<T> = Result<T, &'static str>;

/// Relabel by first occurrence, so two label vectors describe the same
/// partition exactly when their canonical forms are equal.
pub fn canonical<T: Ord + Clone>(labels: &[T]) -> Vec<usize> {
    let mut ids: BTreeMap<T, usize> = BTreeMap::new();
    labels
        .iter()
        .map(|label| {
            let fresh = ids.len();
            *ids.entry(label.clone()).or_insert(fresh)
        })
        .collect()
}

/// `forall x y, q x = q y -> f x = f y` on a common finite carrier.
/// This is `FiberConstant q f`, equivalently `KernelLe q f`.
pub fn fiber_constant<A: Eq, B: Eq>(q: &[A], f: &[B]) -> Res<bool> {
    if q.len() != f.len() {
        return Err("carrier length mismatch refused");
    }
    Ok((0..q.len()).all(|x| (0..x).all(|y| q[x] != q[y] || f[x] == f[y])))
}

pub fn same_kernel<A: Eq, B: Eq>(a: &[A], b: &[B]) -> Res<bool> {
    Ok(fiber_constant(a, b)? && fiber_constant(b, a)?)
}

/// The unique `g` on the image of `q` with `g (q x) = f x`; refused when `f`
/// is not constant on a fibre of `q`.
pub fn factor_through<A: Ord + Clone, B: Eq + Clone>(q: &[A], f: &[B]) -> Res<BTreeMap<A, B>> {
    if q.len() != f.len() {
        return Err("carrier length mismatch refused");
    }
    let mut g: BTreeMap<A, B> = BTreeMap::new();
    for (key, value) in q.iter().zip(f) {
        match g.get(key) {
            Some(old) if old != value => return Err("not constant on a fibre: no factorisation"),
            Some(_) => {}
            None => {
                g.insert(key.clone(), value.clone());
            }
        }
    }
    Ok(g)
}

pub fn check_table(table: &[usize], bound: usize) -> Res<()> {
    if table.iter().any(|&v| v >= bound) {
        return Err("table entry outside its carrier refused");
    }
    Ok(())
}

/// All maps `0..n -> 0..m` in odometer order. Refused above 2^20 maps.
pub fn all_maps(n: usize, m: usize) -> Res<Vec<Vec<usize>>> {
    let mut count: usize = 1;
    for _ in 0..n {
        count = count.checked_mul(m).ok_or("map count overflow refused")?;
        if count > 1 << 20 {
            return Err("map enumeration above 2^20 refused");
        }
    }
    let mut out = Vec::with_capacity(count);
    let mut current = vec![0usize; n];
    for _ in 0..count {
        out.push(current.clone());
        for digit in current.iter_mut() {
            *digit += 1;
            if *digit < m {
                break;
            }
            *digit = 0;
        }
    }
    Ok(out)
}

/// Merge the classes of `x` and `y` in a label vector.
pub fn merge(labels: &mut [usize], x: usize, y: usize) {
    let (from, to) = (labels[y], labels[x]);
    if from != to {
        for label in labels.iter_mut() {
            if *label == from {
                *label = to;
            }
        }
    }
}

/// Rank of an integer matrix by integer row elimination, checked in `i128`.
/// Each eliminated row is divided by the gcd of its entries, which is exact.
pub fn rank(matrix: &[Vec<i128>]) -> Res<usize> {
    let cols = matrix.first().map_or(0, |row| row.len());
    if matrix.iter().any(|row| row.len() != cols) {
        return Err("ragged matrix refused");
    }
    let mut a: Vec<Vec<i128>> = matrix.to_vec();
    let mut rank = 0usize;
    for col in 0..cols {
        let Some(pivot) = (rank..a.len()).find(|&r| a[r][col] != 0) else { continue };
        a.swap(rank, pivot);
        let p = a[rank][col];
        for r in rank + 1..a.len() {
            let lead = a[r][col];
            if lead == 0 {
                continue;
            }
            let mut g: i128 = 0;
            for c in 0..cols {
                let left = p.checked_mul(a[r][c]).ok_or("rank overflow refused")?;
                let right = lead.checked_mul(a[rank][c]).ok_or("rank overflow refused")?;
                let value = left.checked_sub(right).ok_or("rank overflow refused")?;
                if value == i128::MIN {
                    return Err("rank overflow refused");
                }
                a[r][c] = value;
                if value != 0 {
                    g = if g == 0 { value.abs() } else { crate::gcd_i128(g, value) };
                }
            }
            if g > 1 {
                for c in 0..cols {
                    a[r][c] /= g;
                }
            }
        }
        rank += 1;
    }
    Ok(rank)
}
