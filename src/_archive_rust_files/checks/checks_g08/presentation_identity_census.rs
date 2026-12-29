//! Finite census for rung 6 of the Codex spine: identity of presentations (DER-700, DER-701).
//!
//! Rust port of the PR's independent standard-library census (formerly
//! `scripts/check_presentation_identity.py` on the reviewed head `bee1b97`; not carried here).
//! It does not use the kernel module `code/rust/src/spine/identity.rs`; both must report the
//! same counts.
//!
//! A finite presentation has carrier `0..n`, readouts `0..m`, a table `delta[t][k]` and a zero
//! set `Z` of readouts whose induced relation `t ~ k iff delta[t][k] in Z` is an equivalence.
//! An isomorphism `P -> Q` is a pair of permutations `(car, res)` with
//! `res[P.delta[t][k]] = Q.delta[car[t]][car[k]]` and `w in P.Z iff res[w] in Q.Z`.
//!
//! Checked at every `(n, m)` in [`BOUNDS`], for every lawful presentation `P`:
//! 1. the automorphisms of `P` contain the identity and are closed under composition and inverse;
//! 2. with Lean's equality, every automorphism comes from an equality exactly when `P` has one
//!    automorphism (Lean: `univalent_at_iff_rigid`); the rigid presentations are counted;
//! 3. the canonical form (least image over all `(car, res)`) is isomorphic to `P` and constant
//!    on the class of `P`, so "isomorphic" is decided by comparing canonical forms at these bounds.
//!
//! Fixtures: xor on Bool has exactly two automorphisms (Lean: `negIso`, `refl`); a one-point
//! presentation with two readouts off the image of `delta` has an automorphism swapping them
//! (Lean: `offImageSwap`).
//!
//! Negative cases, each must be refused: "every lawful presentation is rigid"; "no lawful
//! presentation is rigid"; "the constant table and xor on Bool are isomorphic"; "the table with
//! 0 ~ 1 and not 1 ~ 0 is lawful"; "the census counts differ from the reviewed counts".
//!
//! Bound: the `(n, m)` in `BOUNDS`. A pass shows only the counts printed, at these bounds.

use std::collections::BTreeSet;

pub const BOUNDS: [(usize, usize); 8] = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)];

/// Reviewed counts, `(n, m) -> (presentations, rigid, classes, largest automorphism group)`.
pub const EXPECTED: [((usize, usize), (usize, usize, usize, usize)); 8] = [
    ((1, 1), (1, 1, 1, 1)),
    ((1, 2), (4, 4, 2, 1)),
    ((1, 3), (12, 6, 3, 2)),
    ((2, 1), (1, 0, 1, 2)),
    ((2, 2), (20, 8, 8, 2)),
    ((2, 3), (156, 72, 21, 4)),
    ((3, 1), (1, 0, 1, 6)),
    ((3, 2), (522, 420, 55, 6)),
];

/// A presentation: the table and the zero set, as plain values.
pub type Pres = (Vec<usize>, BTreeSet<usize>);

pub fn lawful(n: usize, delta: &[usize], zero: &BTreeSet<usize>) -> bool {
    let z = |t: usize, k: usize| zero.contains(&delta[t * n + k]);
    (0..n).all(|t| z(t, t))
        && (0..n).all(|t| (0..n).all(|k| !z(t, k) || z(k, t)))
        && (0..n).all(|t| (0..n).all(|k| (0..n).all(|w| !(z(t, k) && z(k, w)) || z(t, w))))
}

pub fn image(n: usize, p: &Pres, car: &[usize], res: &[usize]) -> Pres {
    let mut out = vec![0; n * n];
    for t in 0..n {
        for k in 0..n {
            out[car[t] * n + car[k]] = res[p.0[t * n + k]];
        }
    }
    (out, p.1.iter().map(|&w| res[w]).collect())
}

/// Permutations of `0..k` by Heap's algorithm (a different generator from the kernel's).
pub fn permutations(k: usize) -> Vec<Vec<usize>> {
    let mut a: Vec<usize> = (0..k).collect();
    let mut out = vec![a.clone()];
    let mut c = vec![0usize; k];
    let mut i = 0;
    while i < k {
        if c[i] < i {
            if i % 2 == 0 { a.swap(0, i) } else { a.swap(c[i], i) }
            out.push(a.clone());
            c[i] += 1;
            i = 0;
        } else {
            c[i] = 0;
            i += 1;
        }
    }
    out
}

pub fn presentations(n: usize, m: usize) -> Vec<Pres> {
    let cells = n * n;
    let mut out = Vec::new();
    let total = m.pow(cells as u32);
    for code in 0..total {
        let mut c = code;
        let delta: Vec<usize> = (0..cells).map(|_| { let v = c % m; c /= m; v }).collect();
        for mask in 0u32..(1 << m) {
            let zero: BTreeSet<usize> = (0..m).filter(|&w| mask >> w & 1 == 1).collect();
            if lawful(n, &delta, &zero) {
                out.push((delta.clone(), zero));
            }
        }
    }
    out
}

pub fn automorphisms(n: usize, m: usize, p: &Pres) -> Vec<(Vec<usize>, Vec<usize>)> {
    let mut out = Vec::new();
    for car in permutations(n) {
        for res in permutations(m) {
            if image(n, p, &car, &res) == *p {
                out.push((car.clone(), res));
            }
        }
    }
    out
}

fn key(p: &Pres) -> (Vec<usize>, Vec<usize>) {
    (p.0.clone(), p.1.iter().copied().collect())
}

pub fn canonical(n: usize, m: usize, p: &Pres) -> Pres {
    let mut best: Option<Pres> = None;
    for car in permutations(n) {
        for res in permutations(m) {
            let q = image(n, p, &car, &res);
            if best.as_ref().map_or(true, |b| key(&q) < key(b)) {
                best = Some(q);
            }
        }
    }
    best.expect("identity pair")
}

pub fn isomorphic(n: usize, m: usize, p: &Pres, q: &Pres) -> bool {
    canonical(n, m, p) == canonical(n, m, q)
}

fn inverse(f: &[usize]) -> Vec<usize> {
    let mut out = vec![0; f.len()];
    for (i, &j) in f.iter().enumerate() {
        out[j] = i;
    }
    out
}

/// `(presentations, rigid, classes, largest automorphism group)` at `(n, m)`.
pub fn census(n: usize, m: usize) -> Result<(usize, usize, usize, usize), String> {
    let mut rigid = 0;
    let mut max_aut = 0;
    let mut classes = BTreeSet::new();
    let all = presentations(n, m);
    let cars = permutations(n);
    let ress = permutations(m);
    for p in &all {
        let aut = automorphisms(n, m, p);
        let set: BTreeSet<_> = aut.iter().cloned().collect();
        if !set.contains(&((0..n).collect(), (0..m).collect())) {
            return Err(format!("identity missing at {p:?}"));
        }
        for (c1, r1) in &aut {
            if !set.contains(&(inverse(c1), inverse(r1))) {
                return Err(format!("not closed under inverse at {p:?}"));
            }
            for (c2, r2) in &aut {
                let comp = (c1.iter().map(|&i| c2[i]).collect(), r1.iter().map(|&i| r2[i]).collect());
                if !set.contains(&comp) {
                    return Err(format!("not closed under composition at {p:?}"));
                }
            }
        }
        if aut.len() == 1 {
            rigid += 1;
        }
        max_aut = max_aut.max(aut.len());
        let canon = canonical(n, m, p);
        let mut reaches_canon = false;
        for car in &cars {
            for res in &ress {
                let q = image(n, p, car, res);
                if !lawful(n, &q.0, &q.1) {
                    return Err(format!("image not lawful at {p:?}"));
                }
                if canonical(n, m, &q) != canon {
                    return Err(format!("canonical form not constant on the class of {p:?}"));
                }
                reaches_canon |= q == canon;
            }
        }
        if !reaches_canon {
            return Err(format!("canonical form not isomorphic to {p:?}"));
        }
        classes.insert(key(&canon));
    }
    Ok((all.len(), rigid, classes.len(), max_aut))
}

pub fn xor_pres() -> Pres {
    (vec![0, 1, 1, 0], [0].into_iter().collect())
}

pub fn flat_pres() -> Pres {
    (vec![0, 0, 0, 0], [0].into_iter().collect())
}

/// Run every check; `Ok` with one report line per bound, or the first failure.
pub fn run(expected: &[((usize, usize), (usize, usize, usize, usize))]) -> Result<Vec<String>, String> {
    let mut lines = Vec::new();
    let mut all_rigid = true;
    let mut none_rigid = true;
    for &((n, m), want) in expected {
        let got = census(n, m)?;
        if got != want {
            return Err(format!("counts at ({n}, {m}): {got:?} != reviewed {want:?}"));
        }
        all_rigid &= got.1 == got.0;
        none_rigid &= got.1 == 0;
        lines.push(format!(
            "n={n} m={m} presentations={} rigid={} classes={} max_aut={}",
            got.0, got.1, got.2, got.3
        ));
    }
    let xa = automorphisms(2, 2, &xor_pres());
    if xa.len() != 2 || !xa.contains(&(vec![1, 0], vec![0, 1])) {
        return Err("xor fixture".into());
    }
    let off: Pres = (vec![0], [0, 1].into_iter().collect());
    if !automorphisms(1, 4, &off).contains(&(vec![0], vec![0, 1, 3, 2])) {
        return Err("off-image fixture".into());
    }
    let negatives = [
        ("every lawful presentation is rigid", all_rigid),
        ("no lawful presentation is rigid", none_rigid),
        ("the constant table and xor on Bool are isomorphic", isomorphic(2, 2, &flat_pres(), &xor_pres())),
        ("the table with 0 ~ 1 and not 1 ~ 0 is lawful", lawful(2, &[0, 0, 1, 0], &[0].into_iter().collect())),
    ];
    for (claim, holds) in negatives {
        if holds {
            return Err(format!("negative case not refused: {claim}"));
        }
        lines.push(format!("refused: {claim}"));
    }
    Ok(lines)
}
