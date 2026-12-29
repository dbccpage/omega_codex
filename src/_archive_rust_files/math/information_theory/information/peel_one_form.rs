//! DER-11000. Peel one form: find a rank-`k` linear map that makes a cubic Boolean polynomial
//! quadratic on every fibre, or report that none exists.
//!
//! Lean module mirrored: `Computation.PeelOneForm`
//! (`lean4/Computation/PeelOneForm.lean`): `Null` (here [`Form3::is_null_on`]), `Peel` (here
//! the search tree walked by [`Form3::solve`]), `peel_sound`, `peel_complete`,
//! `row_through_kernel_point` (the row tried at each step), `peel_iff_valid`.
//!
//! Legacy source: new, no legacy source (project Library note `cubic_fibres/SOLUTION.md`,
//! 2026-11-17).
//!
//! Setting. Over F2, `p` of degree at most 3 on `n <= 64` variables has the third-difference
//! form `T(u, v, w) = sum over cubic monomials of the permanent of the 3 x 3 minor`. A linear
//! map `L` of rank `k` makes `p` quadratic on every fibre `L x = t` exactly when `T` vanishes
//! on `ker L` in all three slots. `solve(k)` returns a basis of such a kernel of codimension
//! `k`, or `None` when no map of rank at most `k` exists.
//!
//! Method. If `K` is such a kernel and `v` is a point of `K` whose contraction `T(v, ., .)` is
//! not zero, some row of that contraction vanishes on `K`
//! (Lean `row_through_kernel_point`). The contraction has rank at most `2 k`, so its row space
//! holds at most `2^(2 k) - 1` candidate forms. Cut by a candidate, repeat with `k - 1`. A
//! point of `K` outside the radical lies in the span of any `k + 1` vectors independent
//! modulo the radical.
//!
//! Cost (task, comparison class, cost measure). Task: decide whether a codimension-`k` null
//! subspace exists and output one. Comparison class: this search. Cost measure: branches,
//! each `O(n^3)` word operations. Bound: at most the product over `j = 1..k` of
//! `(2^(j+1) - 1) (2^(2 j) - 1)` branches. No lower bound is claimed, and nothing is claimed
//! for `k` growing with `n`.
//!
//! What Lean carries and what it does not: soundness and completeness of peeling by rows are
//! Lean theorems. The candidate count (the pigeonhole point and the rank bound) is argued by
//! hand and recorded as OWE-9000; the tests compare this search with exhaustive search on
//! small instances, which checks the count's consequence, not the count.

/// Largest number of variables: vectors and forms are `u64` bit masks.
pub const MAX_VARS: usize = 64;

/// A symmetric trilinear Bool form on `F2^m`, stored as `t[i * m + j]` = the mask over `k` of
/// `T(e_i, e_j, e_k)`, together with the vectors of the original space that the current
/// coordinates stand for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Form3 {
    m: usize,
    t: Vec<u64>,
    basis: Vec<u64>,
}

/// Reduced row basis of a list of masks (pivot = highest set bit, one pivot per row).
pub fn row_basis(rows: &[u64]) -> Vec<u64> {
    let mut piv: Vec<u64> = Vec::new();
    for &r in rows {
        let mut v = r;
        for &p in &piv {
            if v ^ p < v {
                v ^= p;
            }
        }
        if v != 0 {
            piv.push(v);
            piv.sort_unstable_by(|a, b| b.cmp(a));
        }
    }
    piv
}

/// Rank over F2 of a list of masks.
pub fn rank(rows: &[u64]) -> usize {
    row_basis(rows).len()
}

/// A basis of `{ y in F2^m : par(l & y) = 0 for every l in forms }`.
pub fn annihilator(forms: &[u64], m: usize) -> Vec<u64> {
    // Gauss-Jordan on the forms, then one kernel vector per free column.
    let mut rows: Vec<u64> = Vec::new();
    let mut pivots: Vec<usize> = Vec::new();
    for &f in forms {
        let mut v = f;
        for (r, &p) in rows.iter().zip(&pivots) {
            if (v >> p) & 1 == 1 {
                v ^= r;
            }
        }
        if v != 0 {
            let p = 63 - v.leading_zeros() as usize;
            for r in rows.iter_mut() {
                if (*r >> p) & 1 == 1 {
                    *r ^= v;
                }
            }
            rows.push(v);
            pivots.push(p);
        }
    }
    let mut out = Vec::new();
    for c in 0..m {
        if pivots.contains(&c) {
            continue;
        }
        let mut y = 1u64 << c;
        for (r, &p) in rows.iter().zip(&pivots) {
            if (r >> c) & 1 == 1 {
                y |= 1u64 << p;
            }
        }
        out.push(y);
    }
    out
}

/// Remove bit `p` from a mask, shifting the higher bits down.
fn drop_bit(x: u64, p: usize) -> u64 {
    let low = x & ((1u64 << p) - 1);
    let high = if p == 63 { 0 } else { (x >> (p + 1)) << p };
    low | high
}

/// Number of branches the search may take for `k` forms:
/// the product over `j = 1..k` of `(2^(j+1) - 1) (2^(2 j) - 1)`. `None` on overflow.
pub fn branch_bound(k: u32) -> Option<u128> {
    let mut acc: u128 = 1;
    for j in 1..=k {
        let a = 1u128.checked_shl(j + 1)?.checked_sub(1)?;
        let b = 1u128.checked_shl(2 * j)?.checked_sub(1)?;
        acc = acc.checked_mul(a)?.checked_mul(b)?;
    }
    Some(acc)
}

impl Form3 {
    /// The third-difference form of the cubic monomials `x_i x_j x_k` (indices below `n`,
    /// pairwise distinct; a monomial listed twice cancels). `None` on an invalid input.
    pub fn from_cubic_monomials(n: usize, monomials: &[(usize, usize, usize)]) -> Option<Form3> {
        if n > MAX_VARS {
            return None;
        }
        let mut t = vec![0u64; n * n];
        for &(i, j, k) in monomials {
            if i >= n || j >= n || k >= n || i == j || j == k || i == k {
                return None;
            }
            for &(a, b, c) in &[(i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)] {
                t[a * n + b] ^= 1u64 << c;
            }
        }
        let basis = (0..n).map(|i| 1u64 << i).collect();
        Some(Form3 { m: n, t, basis })
    }

    /// Dimension of the current space.
    pub fn dim(&self) -> usize {
        self.m
    }

    /// `T(u, v, w)` for masks in the current coordinates.
    pub fn eval(&self, u: u64, v: u64, w: u64) -> bool {
        let mut acc = 0u64;
        for i in 0..self.m {
            if (u >> i) & 1 == 1 {
                for j in 0..self.m {
                    if (v >> j) & 1 == 1 {
                        acc ^= self.t[i * self.m + j];
                    }
                }
            }
        }
        (acc & w).count_ones() & 1 == 1
    }

    /// `T` is the zero form.
    pub fn is_zero(&self) -> bool {
        self.t.iter().all(|&x| x == 0)
    }

    /// Lean `Null`: `T` vanishes on the span of `vectors` (current coordinates). By
    /// trilinearity it is enough to test triples of the given vectors.
    pub fn is_null_on(&self, vectors: &[u64]) -> bool {
        for (a, &u) in vectors.iter().enumerate() {
            for (b, &v) in vectors.iter().enumerate().skip(a) {
                for &w in vectors.iter().skip(b) {
                    if self.eval(u, v, w) {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// The contraction `T(v, ., .)` as `m` row masks.
    pub fn contraction(&self, v: u64) -> Vec<u64> {
        let mut rows = vec![0u64; self.m];
        for i in 0..self.m {
            if (v >> i) & 1 == 1 {
                for (j, row) in rows.iter_mut().enumerate() {
                    *row ^= self.t[i * self.m + j];
                }
            }
        }
        rows
    }

    /// A basis of the radical `{ v : T(v, ., .) = 0 }`.
    pub fn radical(&self) -> Vec<u64> {
        // Left null space of the m x (m * m) matrix whose row i is t[i * m ..][.. m].
        let m = self.m;
        let mut piv: Vec<(Vec<u64>, u64)> = Vec::new();
        let mut null = Vec::new();
        for i in 0..m {
            let mut row: Vec<u64> = self.t[i * m..(i + 1) * m].to_vec();
            let mut combo = 1u64 << i;
            loop {
                let lead = row.iter().position(|&x| x != 0);
                let Some(word) = lead else {
                    null.push(combo);
                    break;
                };
                let bit = 63 - row[word].leading_zeros() as usize;
                let hit = piv.iter().find(|(r, _)| {
                    r.iter().position(|&x| x != 0) == Some(word)
                        && 63 - r[word].leading_zeros() as usize == bit
                });
                match hit {
                    Some((r, c)) => {
                        for (x, y) in row.iter_mut().zip(r) {
                            *x ^= *y;
                        }
                        combo ^= *c;
                    }
                    None => {
                        piv.push((row, combo));
                        break;
                    }
                }
            }
        }
        null
    }

    /// `T` restricted to `ker l` (`l` a nonzero form in the current coordinates), in the basis
    /// `y_i = e_i + l_i e_p` for `i != p`, `p` the lowest set bit of `l`. `None` if `l` is zero
    /// or has a bit at or above the dimension.
    pub fn restrict_to_kernel(&self, l: u64) -> Option<Form3> {
        let m = self.m;
        if l == 0 || (m < 64 && l >> m != 0) {
            return None;
        }
        let p = l.trailing_zeros() as usize;
        let tp: Vec<u64> = self.t[p * m..(p + 1) * m].to_vec();
        let mut t = Vec::with_capacity((m - 1) * (m - 1));
        let mut basis = Vec::with_capacity(m - 1);
        for a in 0..m {
            if a == p {
                continue;
            }
            let la = (l >> a) & 1 == 1;
            for b in 0..m {
                if b == p {
                    continue;
                }
                let lb = (l >> b) & 1 == 1;
                // T(y_a, y_b, y_c) = t_abc + l_a t_pbc + l_b t_apc + l_c t_abp
                let mut row = self.t[a * m + b];
                if la {
                    row ^= tp[b];
                }
                if lb {
                    row ^= tp[a];
                }
                if (tp[a] >> b) & 1 == 1 {
                    row ^= l;
                }
                t.push(drop_bit(row, p));
            }
            basis.push(if la { self.basis[a] ^ self.basis[p] } else { self.basis[a] });
        }
        Some(Form3 { m: m - 1, t, basis })
    }

    /// The vectors of the original space spanned by the current coordinates.
    pub fn ambient_basis(&self) -> &[u64] {
        &self.basis
    }

    fn lift(&self, y: u64) -> u64 {
        let mut out = 0u64;
        for i in 0..self.m {
            if (y >> i) & 1 == 1 {
                out ^= self.basis[i];
            }
        }
        out
    }

    /// A basis (in the original coordinates) of a subspace of codimension `min(k, dim)` in the
    /// current space on which `T` vanishes, or `None` when no such subspace exists. Complete:
    /// `None` is a statement of non-existence, given the count recorded as OWE-9000.
    /// `branches` counts the candidate forms tried.
    pub fn solve(&self, k: usize, branches: &mut u64) -> Option<Vec<u64>> {
        let m = self.m;
        if k >= m {
            return Some(Vec::new()); // the zero subspace
        }
        if self.is_zero() {
            return Some(self.basis[..m - k].to_vec());
        }
        if k == 0 {
            return None;
        }
        let rad = self.radical();
        if m - rad.len() <= k {
            // T lives on at most k forms: any subspace of the radical of codimension k works.
            return Some(rad[..m - k].iter().map(|&y| self.lift(y)).collect());
        }
        // k + 1 coordinate vectors independent modulo the radical.
        let mut span = row_basis(&rad);
        let mut w: Vec<u64> = Vec::new();
        for i in 0..m {
            let mut cand = span.clone();
            cand.push(1u64 << i);
            let reduced = row_basis(&cand);
            if reduced.len() > span.len() {
                span = reduced;
                w.push(1u64 << i);
                if w.len() == k + 1 {
                    break;
                }
            }
        }
        let mut tried: std::collections::BTreeSet<u64> = std::collections::BTreeSet::new();
        for mask in 1u64..(1u64 << w.len()) {
            let v = (0..w.len()).filter(|i| (mask >> i) & 1 == 1).fold(0u64, |acc, i| acc ^ w[i]);
            let rows = row_basis(&self.contraction(v));
            if rows.is_empty() || rows.len() > 2 * k {
                continue; // v lies in no null subspace of codimension k
            }
            for sel in 1u64..(1u64 << rows.len()) {
                let l = (0..rows.len())
                    .filter(|i| (sel >> i) & 1 == 1)
                    .fold(0u64, |acc, i| acc ^ rows[i]);
                if !tried.insert(l) {
                    continue;
                }
                *branches += 1;
                let sub = self.restrict_to_kernel(l)?;
                if let Some(found) = sub.solve(k - 1, branches) {
                    return Some(found);
                }
            }
        }
        None
    }

    /// Sampling shortcut for generic instances. A sampled `v` whose contraction has rank
    /// exactly `2 k` is, when it lies in a null subspace `K` of codimension `k`, one whose row
    /// space contains every form vanishing on `K`; intersect such row spaces down to dimension
    /// `k` and test. Returns a basis only after the exact test [`Form3::is_null_on`]; `None`
    /// says nothing about existence. `seed` drives a splitmix64 stream.
    pub fn sample_generic(&self, k: usize, samples: usize, seed: u64) -> Option<Vec<u64>> {
        let m = self.m;
        if k == 0 || 2 * k > m {
            return None;
        }
        let mut state = seed;
        let mut next = || {
            state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mask = if m == 64 { u64::MAX } else { (1u64 << m) - 1 };
        let mut forms: Option<Vec<u64>> = None;
        for _ in 0..samples {
            let v = next() & mask;
            let rows = row_basis(&self.contraction(v));
            if rows.len() != 2 * k {
                continue;
            }
            forms = Some(match forms {
                None => rows,
                Some(cur) => {
                    // intersection of two row spaces = annihilator of the sum of annihilators
                    let mut ann = annihilator(&cur, m);
                    ann.extend(annihilator(&rows, m));
                    row_basis(&annihilator(&ann, m))
                }
            });
            if let Some(cur) = &forms {
                if cur.len() < k {
                    forms = None; // a sampled v outside K spoiled the intersection: start again
                } else if cur.len() == k {
                    let kernel = annihilator(cur, m);
                    if self.is_null_on(&kernel) {
                        return Some(kernel.iter().map(|&y| self.lift(y)).collect());
                    }
                    forms = None;
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_invalid_monomials() {
        assert!(Form3::from_cubic_monomials(65, &[]).is_none());
        assert!(Form3::from_cubic_monomials(3, &[(0, 1, 3)]).is_none());
        assert!(Form3::from_cubic_monomials(3, &[(0, 1, 1)]).is_none());
        assert!(Form3::from_cubic_monomials(3, &[(0, 1, 2)]).is_some());
    }

    #[test]
    fn one_monomial_needs_exactly_one_form() {
        let t = Form3::from_cubic_monomials(3, &[(0, 1, 2)]).unwrap();
        let mut b = 0;
        assert!(t.solve(0, &mut b).is_none());
        let k = t.solve(1, &mut b).unwrap();
        assert_eq!(k.len(), 2);
        assert!(t.is_null_on(&k));
    }

    #[test]
    fn branch_bound_values() {
        assert_eq!(branch_bound(0), Some(1));
        assert_eq!(branch_bound(1), Some(9));
        assert_eq!(branch_bound(2), Some(945));
        assert_eq!(branch_bound(3), Some(893_025));
        assert_eq!(branch_bound(4), Some(7_059_362_625));
    }
}
