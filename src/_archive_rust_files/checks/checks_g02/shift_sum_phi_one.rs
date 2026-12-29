//! Finite mirror of DER-11300 (`WitnessedDifference.ShiftSumPhiOne`): the least shift sum of an
//! integer table over the `n²` ordered pairs and the unit-weight `Phi_1` objective on the
//! complete graph `K_n`.
//!
//! Integers only, checked arithmetic; an overflow returns `None`.

/// `Σ_{x,y<n} |e(x, y) + g x − g y|`, loops included.
pub fn shift_sum(e: &[Vec<i64>], g: &[i64]) -> Option<u64> {
    let n = e.len();
    let mut s: u64 = 0;
    for x in 0..n {
        for y in 0..n {
            let d = g.get(x)?.checked_sub(*g.get(y)?)?;
            let t = e[x].get(y)?.checked_add(d)?;
            s = s.checked_add(t.checked_abs()? as u64)?;
        }
    }
    Some(s)
}

/// `Σ_{x<y<n} |h(x, y) − (t y − t x)|`: links `x → y` of `K_n`, coboundary `t y − t x`.
pub fn phi1_complete(h: &[Vec<i64>], t: &[i64]) -> Option<u64> {
    let n = h.len();
    let mut s: u64 = 0;
    for y in 0..n {
        for x in 0..y {
            let d = t.get(y)?.checked_sub(*t.get(x)?)?;
            let v = h[x].get(y)?.checked_sub(d)?;
            s = s.checked_add(v.checked_abs()? as u64)?;
        }
    }
    Some(s)
}

/// Loop part `Σ_x |e(x, x)|` plus two-way part `Σ_{x<y} |e(x, y) + e(y, x)|`.
pub fn unmoved_part(e: &[Vec<i64>]) -> Option<u64> {
    let n = e.len();
    let mut s: u64 = 0;
    for x in 0..n {
        s = s.checked_add(e[x].get(x)?.checked_abs()? as u64)?;
        for y in (x + 1)..n {
            let v = e[x].get(y)?.checked_add(*e.get(y)?.get(x)?)?;
            s = s.checked_add(v.checked_abs()? as u64)?;
        }
    }
    Some(s)
}

/// Every potential with entries in `-r..=r` and first entry 0, in lexicographic order.
pub fn potentials(n: usize, r: i64) -> Vec<Vec<i64>> {
    let mut out = vec![vec![0i64]];
    for _ in 1..n {
        let mut next = Vec::new();
        for p in &out {
            for v in -r..=r {
                let mut q = p.clone();
                q.push(v);
                next.push(q);
            }
        }
        out = next;
    }
    if n == 0 {
        return vec![Vec::new()];
    }
    out
}

/// A deterministic integer table from a seed (linear congruential, entries in `-3..=3`).
pub fn table(n: usize, seed: u64, antisymmetric: bool) -> Vec<Vec<i64>> {
    let mut s = seed;
    let mut next = || {
        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((s >> 33) % 7) as i64 - 3
    };
    let mut e = vec![vec![0i64; n]; n];
    for x in 0..n {
        for y in 0..n {
            if antisymmetric {
                if x < y {
                    e[x][y] = next();
                    e[y][x] = -e[x][y];
                }
            } else {
                e[x][y] = next();
            }
        }
    }
    e
}
