//! Exhaustive link census on `k` incidences.
//!
//! Poles are `0 .. 2k`. Every subset of the unordered pairs is one presentation.
//! A presentation is faithful when the two poles of an incidence stay in different
//! classes. It is two-point when it is faithful and has exactly two classes.
//! The count is the whole finite set of those presentations. It is not a minimum.

fn find(parent: &[usize], mut x: usize) -> usize {
    while parent[x] != x {
        x = parent[x];
    }
    x
}

/// `(total, faithful, two-point)` for `k` incidences.
pub fn link_census(k: usize) -> (u64, u64, u64) {
    let p = 2 * k;
    let mut edges = Vec::new();
    for a in 0..p {
        for b in (a + 1)..p {
            edges.push((a, b));
        }
    }
    let mut total = 0u64;
    let mut faithful = 0u64;
    let mut two_point = 0u64;
    let subsets = 1u64 << edges.len();
    for sub in 0..subsets {
        let mut parent: Vec<usize> = (0..p).collect();
        for (i, &(a, b)) in edges.iter().enumerate() {
            if (sub >> i) & 1 == 1 {
                let ra = find(&parent, a);
                let rb = find(&parent, b);
                if ra != rb {
                    parent[ra] = rb;
                }
            }
        }
        let ok = (0..k).all(|j| find(&parent, 2 * j) != find(&parent, 2 * j + 1));
        let classes = (0..p).filter(|&x| parent[x] == x).count();
        total += 1;
        if ok {
            faithful += 1;
            if classes == 2 {
                two_point += 1;
            }
        }
    }
    (total, faithful, two_point)
}
