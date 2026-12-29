//! Exact mirror of the cheap-phases modules `lean4/CheapPhases/*.lean` (attack plan M1 to M5),
//! with the stabilizer-weight check extended past what the Lean enumerates. These are known
//! results (the Clifford group, `Sp(2n, F2)`, Gottesman–Knill weights, the `T` boundary, the
//! odd-`N` Wigner positivity fixtures) recovered from the ledger's booked phases; the check
//! replays them on exact integer data and adds no claim of its own.
//!
//! - M1: the half swap `V` and quarter turn `P` generate 24 classes up to phase (96 raw);
//!   replacing either by the full step it squares to leaves 8.
//! - M2: 6 symplectic 2x2 and 720 symplectic 4x4 matrices over F2; the five booked two-register
//!   images generate all 720, and 36 without the controlled sign.
//! - M3: stabilizer states reached from the zero state by `V`, `P` and `CZ`: 6, 60, 1080, 36720
//!   for one to four registers; every state has uniform weights on an affine support. (The Lean
//!   proves one and two registers.)
//! - M4: `T X T^H` is not proportional to a Pauli; the lower-left entry of `(√2 H T)^k` is
//!   nonzero for `k ≤ 40` (the Lean proves every `k`) and its `t`-adic part stays odd.
//! - M5: 12 qutrit stabilizer states with tables uniform on 3 of 9 points; `(0, 1, -1)` and
//!   `diag(1, 1, -1) |+⟩` have negative entries.

use std::collections::HashSet;

type GI = (i64, i64);

fn gadd(a: GI, b: GI) -> GI {
    (a.0 + b.0, a.1 + b.1)
}
fn gmul(a: GI, b: GI) -> GI {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn gconj(a: GI) -> GI {
    (a.0, -a.1)
}
fn gnorm(a: GI) -> i64 {
    a.0 * a.0 + a.1 * a.1
}
fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

/// Ray normal form over `Q(i)`: multiply by the conjugate of the first nonzero entry, then
/// divide by the gcd of all integer coordinates. Proportional vectors get the same form.
fn ray(v: &[GI]) -> Vec<GI> {
    let f = *v.iter().find(|z| **z != (0, 0)).expect("nonzero vector");
    let w: Vec<GI> = v.iter().map(|z| gmul(*z, gconj(f))).collect();
    let g = w.iter().fold(0, |g, z| gcd(gcd(g, z.0), z.1));
    w.iter().map(|z| (z.0 / g, z.1 / g)).collect()
}

/// One-register gates at scale 2: `2V = (1+i) I + (1-i) X` and `2P = diag(2, 2i)`; the
/// half turn `2Z` and the swap `2X` for the drop-one controls.
const V2: [[GI; 2]; 2] = [[(1, 1), (1, -1)], [(1, -1), (1, 1)]];
const P2: [[GI; 2]; 2] = [[(2, 0), (0, 0)], [(0, 0), (0, 2)]];
const Z2: [[GI; 2]; 2] = [[(2, 0), (0, 0)], [(0, 0), (-2, 0)]];
const X2: [[GI; 2]; 2] = [[(0, 0), (2, 0)], [(2, 0), (0, 0)]];

fn mul2(a: &[[GI; 2]; 2], b: &[[GI; 2]; 2]) -> [[GI; 2]; 2] {
    let mut c = [[(0, 0); 2]; 2];
    for i in 0..2 {
        for j in 0..2 {
            let s = gadd(gmul(a[i][0], b[0][j]), gmul(a[i][1], b[1][j]));
            assert!(s.0 % 2 == 0 && s.1 % 2 == 0, "halving is exact");
            c[i][j] = (s.0 / 2, s.1 / 2);
        }
    }
    c
}

/// Classes up to the units, via the ray normal form of the four entries.
fn one_register_classes(gens: &[[[GI; 2]; 2]], quotient: bool) -> usize {
    let unit = [[(2, 0), (0, 0)], [(0, 0), (2, 0)]];
    let key = |m: &[[GI; 2]; 2]| -> Vec<GI> {
        let flat = vec![m[0][0], m[0][1], m[1][0], m[1][1]];
        if quotient {
            ray(&flat)
        } else {
            flat
        }
    };
    let mut seen = HashSet::new();
    let mut front = vec![unit];
    seen.insert(key(&unit));
    while let Some(m) = front.pop() {
        for g in gens {
            let n = mul2(&m, g);
            if seen.insert(key(&n)) {
                front.push(n);
            }
        }
    }
    seen.len()
}

#[test]
fn m1_clifford_classes() {
    assert_eq!(one_register_classes(&[V2, P2], true), 24);
    assert_eq!(one_register_classes(&[V2, P2], false), 96);
    assert_eq!(one_register_classes(&[V2, Z2], true), 8);
    assert_eq!(one_register_classes(&[X2, P2], true), 8);
    assert_eq!(one_register_classes(&[V2], true), 4);
}

/// F2^{2n} vectors as bit fields: bits `0..n` the x part, `n..2n` the z part.
fn omega(u: u32, v: u32, n: u32) -> u32 {
    let m = (1 << n) - 1;
    (((u & m) & (v >> n)) ^ ((u >> n) & (v & m))).count_ones() % 2
}

fn symplectic_count(n: u32) -> usize {
    let d = 2 * n;
    let cols = 1u32 << d;
    let mut count = 0;
    let total: u64 = 1u64 << (d * d);
    for code in 0..total {
        let col = |k: u32| ((code >> (d * k)) as u32) & (cols - 1);
        let ok = (0..d).all(|i| (0..d).all(|j| omega(col(i), col(j), n) == omega(1 << i, 1 << j, n)));
        if ok {
            count += 1;
        }
    }
    count
}

fn compose(m: &[u32; 4], g: &[u32; 4]) -> [u32; 4] {
    let apply = |u: u32| (0..4).filter(|k| (u >> k) & 1 == 1).fold(0, |s, k| s ^ m[k]);
    [apply(g[0]), apply(g[1]), apply(g[2]), apply(g[3])]
}

fn generated(gens: &[[u32; 4]]) -> usize {
    let unit = [1, 2, 4, 8];
    let mut seen = HashSet::from([unit]);
    let mut front = vec![unit];
    while let Some(m) = front.pop() {
        for g in gens {
            let n = compose(&m, g);
            if seen.insert(n) {
                front.push(n);
            }
        }
    }
    seen.len()
}

#[test]
fn m2_symplectic_counts() {
    assert_eq!(symplectic_count(1), 6);
    assert_eq!(symplectic_count(2), 720);
    // columns: images of x1, x2, z1, z2 (bit 0 x1, bit 1 x2, bit 2 z1, bit 3 z2)
    let v1 = [1, 2, 5, 8];
    let p1 = [5, 2, 4, 8];
    let v2 = [1, 2, 4, 10];
    let p2 = [1, 10, 4, 8];
    let cz = [9, 6, 4, 8];
    assert_eq!(generated(&[v1, p1, v2, p2, cz]), 720);
    assert_eq!(generated(&[v1, p1, v2, p2]), 36);
}

/// Apply a one-register gate (scale 2, unnormalised) to register `r` of an `n`-register vector.
fn apply1(v: &[GI], g: &[[GI; 2]; 2], r: usize) -> Vec<GI> {
    let mut w = v.to_vec();
    for (x, slot) in w.iter_mut().enumerate() {
        let b = (x >> r) & 1;
        let x0 = x & !(1 << r);
        let x1 = x | (1 << r);
        *slot = gadd(gmul(g[b][0], v[x0]), gmul(g[b][1], v[x1]));
    }
    w
}

fn apply_cz(v: &[GI], r: usize, s: usize) -> Vec<GI> {
    v.iter()
        .enumerate()
        .map(|(x, z)| if (x >> r) & 1 == 1 && (x >> s) & 1 == 1 { (-z.0, -z.1) } else { *z })
        .collect()
}

fn stabilizer_states(n: usize) -> HashSet<Vec<GI>> {
    let dim = 1 << n;
    let mut e0 = vec![(0, 0); dim];
    e0[0] = (1, 0);
    let mut seen = HashSet::from([ray(&e0)]);
    let mut front = vec![e0];
    while let Some(v) = front.pop() {
        let mut next = Vec::new();
        for r in 0..n {
            next.push(apply1(&v, &V2, r));
            next.push(apply1(&v, &P2, r));
            for s in (r + 1)..n {
                next.push(apply_cz(&v, r, s));
            }
        }
        for w in next {
            let k = ray(&w);
            if seen.insert(k.clone()) {
                front.push(k);
            }
        }
    }
    seen
}

/// Uniform nonzero weights on a support that is an affine subspace of F2^n.
fn weights_are_dyadic_on_affine_support(v: &[GI]) -> bool {
    let supp: Vec<usize> = (0..v.len()).filter(|&x| v[x] != (0, 0)).collect();
    let w0 = gnorm(v[supp[0]]);
    let uniform = supp.iter().all(|&x| gnorm(v[x]) == w0);
    let power = supp.len().is_power_of_two();
    let set: HashSet<usize> = supp.iter().copied().collect();
    let affine = supp
        .iter()
        .all(|&a| supp.iter().all(|&b| supp.iter().all(|&c| set.contains(&(a ^ b ^ c)))));
    uniform && power && affine
}

#[test]
fn m3_stabilizer_weights() {
    for (n, expected) in [(1, 6), (2, 60), (3, 1080), (4, 36720)] {
        let states = stabilizer_states(n);
        assert_eq!(states.len(), expected, "n = {n}");
        assert!(states.iter().all(|v| weights_are_dyadic_on_affine_support(v)), "n = {n}");
    }
}

#[test]
fn m3_negative_control_non_affine_support() {
    // (1, 1, 1, 0): support of size 3 is neither a power of two nor affine.
    assert!(!weights_are_dyadic_on_affine_support(&[(1, 0), (1, 0), (1, 0), (0, 0)]));
    // (2, 1+i, 0, 0)-like unequal weights.
    assert!(!weights_are_dyadic_on_affine_support(&[(2, 0), (1, 1), (0, 0), (0, 0)]));
    // Support {0, 1, 2, 4}: uniform weights and a power-of-two size, but 0 ^ 1 ^ 2 = 3 is
    // missing, so only the affine clause rejects it.
    let v = [(1, 0), (1, 0), (1, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)];
    assert!(!weights_are_dyadic_on_affine_support(&v));
}

/// `Z[ζ8]` as four integers on `1, z, z^2, z^3`, `z^4 = -1`.
type Z8 = [i64; 4];
fn zmul(x: Z8, y: Z8) -> Z8 {
    [
        x[0] * y[0] - x[1] * y[3] - x[2] * y[2] - x[3] * y[1],
        x[0] * y[1] + x[1] * y[0] - x[2] * y[3] - x[3] * y[2],
        x[0] * y[2] + x[1] * y[1] + x[2] * y[0] - x[3] * y[3],
        x[0] * y[3] + x[1] * y[2] + x[2] * y[1] + x[3] * y[0],
    ]
}
fn zadd(x: Z8, y: Z8) -> Z8 {
    [x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3]]
}

#[test]
fn m4_eighth_turn_boundary() {
    // T X T^H = [[0, -z^3], [z, 0]]: off-diagonal ratio -z^2 = -i, so not ±X or ±Y (ratio ±1).
    let b: Z8 = [0, 0, 0, -1];
    let c: Z8 = [0, 1, 0, 0];
    assert_ne!(b, c);
    assert_ne!(b, [-c[0], -c[1], -c[2], -c[3]]);
    // Lower-left entries of (√2 H T)^k: (c, d) -> (c + d, z c - z d), from M = [[1, z], [1, -z]].
    let (mut cc, mut dd): (Z8, Z8) = ([1, 0, 0, 0], [0, -1, 0, 0]);
        for k in 1..=40 {
        assert_ne!(cc, [0, 0, 0, 0], "k = {k}");
        // divide out t^(k-1) exactly, the quotient is odd under z -> 1
        let mut q = cc;
        for _ in 1..k {
            // t^{-1} = (1 + z + z^2 + z^3) / 2, since (1 - z)(1 + z + z^2 + z^3) = 1 - z^4 = 2
            let s: Z8 = [1, 1, 1, 1];
            let p = zmul(q, s);
            assert!(p.iter().all(|x| x % 2 == 0), "divisible by t at k = {k}");
            q = [p[0] / 2, p[1] / 2, p[2] / 2, p[3] / 2];
        }
        assert_eq!((q[0] + q[1] + q[2] + q[3]).rem_euclid(2), 1, "odd quotient at k = {k}");
        let nc = zadd(cc, dd);
        let nd = zadd(zmul([0, 1, 0, 0], cc), zmul([0, -1, 0, 0], dd));
        cc = nc;
        dd = nd;
    }
    // Clifford contrast: (√2 H P)^3 is scalar.
    let mp = [[[1, 0, 0, 0], [0, 0, 1, 0]], [[1, 0, 0, 0], [0, 0, -1, 0]]];
    let mm = |a: [[Z8; 2]; 2], b: [[Z8; 2]; 2]| -> [[Z8; 2]; 2] {
        let mut c = [[[0; 4]; 2]; 2];
        for i in 0..2 {
            for j in 0..2 {
                c[i][j] = zadd(zmul(a[i][0], b[0][j]), zmul(a[i][1], b[1][j]));
            }
        }
        c
    };
    let m3 = mm(mm(mp, mp), mp);
    assert_eq!(m3[0][1], [0; 4]);
    assert_eq!(m3[1][0], [0; 4]);
    assert_eq!(m3[0][0], m3[1][1]);
}

/// Eisenstein integers `p + q ω`, `ω^2 = -1 - ω`.
type E = (i64, i64);
fn emul(x: E, y: E) -> E {
    (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0 - x.1 * y.1)
}
fn eadd(x: E, y: E) -> E {
    (x.0 + y.0, x.1 + y.1)
}
fn econj(x: E) -> E {
    (x.0 - x.1, -x.1)
}
fn epow(k: usize) -> E {
    (0..k % 3).fold((1, 0), |a, _| emul(a, (0, 1)))
}

fn eprop(u: &[E; 3], v: &[E; 3]) -> bool {
    (0..3).all(|k| (0..3).all(|l| emul(u[k], v[l]) == emul(u[l], v[k])))
}

fn fourier(v: &[E; 3]) -> [E; 3] {
    let mut w = [(0, 0); 3];
    for (j, slot) in w.iter_mut().enumerate() {
        *slot = (0..3).fold((0, 0), |s, k| eadd(s, emul(epow(j * k), v[k])));
    }
    w
}

fn phase_s(v: &[E; 3]) -> [E; 3] {
    [v[0], v[1], emul((0, 1), v[2])]
}

/// Numerators `⟨ψ, A(a, b) ψ⟩`, `A(a, b)|j⟩ = ω^{b (j - a)} |2a - j⟩`; real, so the `ω` part is 0.
fn wigner(v: &[E; 3]) -> Vec<i64> {
    let mut t = Vec::new();
    for a in 0..3 {
        for b in 0..3 {
            let s = (0..3).fold((0, 0), |s, j| {
                eadd(s, emul(econj(v[(2 * a + 9 - j) % 3]), emul(epow((b * (j + 3 - a)) % 3), v[j])))
            });
            assert_eq!(s.1, 0, "Wigner numerator is real");
            t.push(s.0);
        }
    }
    t
}

fn enorm(v: &[E; 3]) -> i64 {
    let n = v.iter().fold((0, 0), |s, z| eadd(s, emul(econj(*z), *z)));
    assert_eq!(n.1, 0);
    n.0
}

#[test]
fn m5_qutrit_tables() {
    let mut states: Vec<[E; 3]> = vec![[(1, 0), (0, 0), (0, 0)]];
    let mut i = 0;
    while i < states.len() {
        for w in [fourier(&states[i]), phase_s(&states[i])] {
            if !states.iter().any(|u| eprop(u, &w)) {
                states.push(w);
            }
        }
        i += 1;
    }
    assert_eq!(states.len(), 12);
    for v in &states {
        let t = wigner(v);
        let n = enorm(v);
        assert!(t.iter().all(|&x| x == 0 || x == n), "uniform nonnegative table");
        assert_eq!(t.iter().filter(|&&x| x != 0).count(), 3);
        assert_eq!(t.iter().sum::<i64>(), 3 * n);
    }
    // negative controls past the cheap set
    let strange = [(0, 0), (1, 0), (-1, 0)];
    assert_eq!(wigner(&strange)[0], -2);
    let signed_plus = [(1, 0), (1, 0), (-1, 0)];
    let t = wigner(&signed_plus);
    assert_eq!(t.iter().filter(|&&x| x < 0).map(|x| -x).sum::<i64>(), 2);
    assert_eq!(enorm(&signed_plus), 3);
}
