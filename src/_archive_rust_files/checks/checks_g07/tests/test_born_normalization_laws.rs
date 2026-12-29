//! Exact mirror of `fm/lean/Math/WitnessedDifference/BornNormalizationLaws.lean` (QM-020 Theorems 1, 2a,
//! 7 and the 2026-10-20 supplement), checked exhaustively on small instances with negative controls.

use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(BigInt::from(numerator), BigInt::from(denominator))
}

fn qi(n: i64) -> Q {
    q(n, 1)
}

// ---------- Theorem 1: direct normalization ----------

/// `w_i / sum w`, or `None` when the total is zero.
fn normalize(w: &[Q]) -> Option<Vec<Q>> {
    let total: Q = w.iter().sum();
    if total.is_zero() {
        return None;
    }
    Some(w.iter().map(|x| x / &total).collect())
}

fn all_weight_vectors(len: usize, lo: i64, hi: i64) -> Vec<Vec<Q>> {
    let mut out = vec![vec![]];
    for _ in 0..len {
        out = out
            .into_iter()
            .flat_map(|v| {
                (lo..=hi).map(move |x| {
                    let mut v2 = v.clone();
                    v2.push(qi(x));
                    v2
                })
            })
            .collect();
    }
    out
}

#[test]
fn theorem1_normalization_laws_hold_exhaustively() {
    let scales = [q(-2, 1), q(-1, 2), q(1, 3), q(3, 1), q(7, 5)];
    let mut checked = 0;
    for len in 1..=3 {
        for w in all_weight_vectors(len, 0, 3) {
            let Some(n) = normalize(&w) else {
                assert!(w.iter().all(Zero::is_zero));
                continue;
            };
            // unit sum
            assert_eq!(n.iter().sum::<Q>(), Q::one());
            // idempotence
            assert_eq!(normalize(&n).unwrap(), n);
            // scaling invariance
            for a in &scales {
                let scaled: Vec<Q> = w.iter().map(|x| a * x).collect();
                assert_eq!(normalize(&scaled).unwrap(), n);
            }
            for i in 0..len {
                // support and positive support
                assert_eq!(n[i].is_zero(), w[i].is_zero());
                assert_eq!(n[i].is_positive(), w[i].is_positive());
                // unit interval
                assert!(!n[i].is_negative() && n[i] <= Q::one());
                for j in 0..len {
                    assert_eq!(n[i] <= n[j], w[i] <= w[j]);
                    assert_eq!(n[i] < n[j], w[i] < w[j]);
                    assert_eq!(n[i] == n[j], w[i] == w[j]);
                }
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 4 - 1 + 16 - 1 + 64 - 1);
}

#[test]
fn theorem1_negative_controls() {
    // zero total is refused
    assert!(normalize(&[qi(0), qi(0)]).is_none());
    assert!(normalize(&[qi(2), qi(-2)]).is_none());
    // scaling by zero destroys the total
    let w = [qi(1), qi(2)];
    assert!(normalize(&w.iter().map(|x| Q::zero() * x).collect::<Vec<_>>()).is_none());
    // without nonnegativity the unit-interval law fails
    let n = normalize(&[qi(2), qi(-1)]).unwrap();
    assert_eq!(n[0], qi(2));
    // with a negative total the order law reverses
    let n = normalize(&[qi(-1), qi(-3)]).unwrap();
    assert!(qi(-1) > qi(-3) && n[0] < n[1]);
}

// ---------- Theorem 2a: the finite l1 defect ----------

fn coord_defect(x: i64, y: i64) -> Option<i64> {
    x.checked_abs()?
        .checked_add(y.checked_abs()?)?
        .checked_sub(x.checked_add(y)?.checked_abs()?)
}

fn opposite_signs(x: i64, y: i64) -> bool {
    (x < 0 && y > 0) || (x > 0 && y < 0)
}

fn l1_defect(list: &[(i64, i64)]) -> Option<i64> {
    let mut sx = 0i64;
    let mut sy = 0i64;
    let mut ss = 0i64;
    for &(x, y) in list {
        sx = sx.checked_add(x.checked_abs()?)?;
        sy = sy.checked_add(y.checked_abs()?)?;
        ss = ss.checked_add(x.checked_add(y)?.checked_abs()?)?;
    }
    sx.checked_add(sy)?.checked_sub(ss)
}

fn power_sum(list: &[(i64, i64)], f: impl Fn(i64, i64) -> i64, n: u32) -> Option<i64> {
    list.iter().try_fold(0i64, |acc, &(x, y)| {
        acc.checked_add(f(x, y).checked_abs()?.checked_pow(n)?)
    })
}

fn all_pair_lists(len: usize, lo: i64, hi: i64) -> Vec<Vec<(i64, i64)>> {
    let mut out = vec![vec![]];
    for _ in 0..len {
        out = out
            .into_iter()
            .flat_map(|v| {
                (lo..=hi).flat_map(move |x| {
                    let v = v.clone();
                    (lo..=hi).map(move |y| {
                        let mut v2 = v.clone();
                        v2.push((x, y));
                        v2
                    })
                })
            })
            .collect();
    }
    out
}

#[test]
fn theorem2a_defect_is_local_and_detects_sign_cancellation() {
    for x in -4..=4 {
        for y in -4..=4 {
            let d = coord_defect(x, y).unwrap();
            assert!(d >= 0);
            assert_eq!(d == 0, !opposite_signs(x, y));
            assert_eq!(d == 0, x * y >= 0);
            assert_eq!(d > 0, opposite_signs(x, y));
        }
    }
    let mut lists = 0;
    for len in 0..=3 {
        for list in all_pair_lists(len, -2, 2) {
            let d = l1_defect(&list).unwrap();
            let local: i64 = list.iter().map(|&(x, y)| coord_defect(x, y).unwrap()).sum();
            assert_eq!(d, local);
            assert!(d >= 0);
            assert_eq!(d == 0, list.iter().all(|&(x, y)| !opposite_signs(x, y)));
            assert_eq!(d > 0, list.iter().any(|&(x, y)| opposite_signs(x, y)));
            lists += 1;
        }
    }
    assert_eq!(lists, 1 + 25 + 625 + 15625);
}

#[test]
fn theorem2a_power_identity_and_strict_step() {
    let mut disjoint_lists = 0;
    for len in 0..=3 {
        for list in all_pair_lists(len, -2, 2) {
            let disjoint = list.iter().all(|&(x, y)| x == 0 || y == 0);
            for n in 1..=4u32 {
                let joint = power_sum(&list, |x, y| x + y, n).unwrap();
                let split = power_sum(&list, |x, _| x, n).unwrap()
                    + power_sum(&list, |_, y| y, n).unwrap();
                if disjoint {
                    assert_eq!(joint, split);
                }
            }
            if disjoint {
                disjoint_lists += 1;
                // negative control: the identity needs n > 0
                if !list.is_empty() {
                    let joint = power_sum(&list, |x, y| x + y, 0).unwrap();
                    let split = power_sum(&list, |x, _| x, 0).unwrap()
                        + power_sum(&list, |_, y| y, 0).unwrap();
                    assert_ne!(joint, split);
                }
            }
        }
    }
    assert!(disjoint_lists > 0);
    // negative control: overlapping support breaks the identity at n = 2
    let overlap = [(1, 1)];
    assert_ne!(
        power_sum(&overlap, |x, y| x + y, 2),
        Some(power_sum(&overlap, |x, _| x, 2).unwrap() + power_sum(&overlap, |_, y| y, 2).unwrap())
    );
    // a^p + b^p < (a+b)^p for p >= 2, equality at p = 1
    for a in 1..=8i64 {
        for b in 1..=8i64 {
            assert_eq!(a + b, (a + b).checked_pow(1).unwrap());
            for p in 2..=6u32 {
                let lhs = a.checked_pow(p).unwrap() + b.checked_pow(p).unwrap();
                assert!(lhs < (a + b).checked_pow(p).unwrap());
            }
        }
    }
    // witness roots: x = (3, 4) in one block, y = (5, 12) in another, p = 2: a = 5, b = 13
    let list = [(3, 0), (4, 0), (0, 5), (0, 12)];
    assert_eq!(power_sum(&list, |x, _| x, 2), Some(25));
    assert_eq!(power_sum(&list, |_, y| y, 2), Some(169));
    let joint = power_sum(&list, |x, y| x + y, 2).unwrap();
    assert_eq!(joint, 194);
    assert!(joint < (5i64 + 13).pow(2));
}

// ---------- Theorem 7: Hadamard mixing of a two-sector lift ----------

struct Mixing {
    imbalance: Q,
    flip_distance: Q,
    branch: Q,
    branch_flip: Q,
}

fn normalize_pair(a: &Q, b: &Q) -> Option<(Q, Q)> {
    let t = a + b;
    if t.is_zero() {
        return None;
    }
    Some((a / &t, b / &t))
}

fn dist2(p: &(Q, Q), r: &(Q, Q)) -> Q {
    let d0 = &p.0 - &r.0;
    let d1 = &p.1 - &r.1;
    &d0 * &d0 + &d1 * &d1
}

fn mixing(x: &Q, y: &Q) -> Option<Mixing> {
    let mix = |x: &Q, y: &Q| normalize_pair(&((x + y) * (x + y)), &((x - y) * (x - y)));
    let local = |x: &Q, y: &Q| normalize_pair(&(x * x), &(y * y));
    let ny = -y;
    let m = mix(x, y)?;
    let mf = mix(x, &ny)?;
    let l = local(x, y)?;
    let lf = local(x, &ny)?;
    Some(Mixing {
        imbalance: &m.0 - &m.1,
        flip_distance: dist2(&m, &mf),
        branch: dist2(&m, &l),
        branch_flip: dist2(&mf, &lf),
    })
}

#[test]
fn theorem7_parametric_formulas_hold_exactly() {
    let mut values: Vec<Q> = (-6..=6).map(qi).collect();
    values.extend([q(1, 2), q(-3, 4), q(5, 3), q(-7, 2)]);
    let mut checked = 0;
    for x in &values {
        for y in &values {
            if (x * y).is_zero() {
                continue;
            }
            let s = x * x + y * y;
            let m = mixing(x, y).expect("nonzero pair has nonzero totals");
            assert_eq!(m.imbalance, qi(2) * x * y / &s);
            assert_eq!(m.flip_distance, qi(8) * x * x * y * y / (&s * &s));
            assert!(m.flip_distance.is_positive());
            let k = x * x - y * y - qi(2) * x * y;
            assert_eq!(m.branch, &k * &k / (qi(2) * &s * &s));
            assert_eq!(&m.branch + &m.branch_flip, Q::one());
            // sign flip negates the imbalance
            assert_eq!(mixing(x, &-y).unwrap().imbalance, -m.imbalance.clone());
            checked += 1;
        }
    }
    assert_eq!(checked, 16 * 16);
}

#[test]
fn theorem7_negative_controls() {
    // the zero pair is refused
    assert!(mixing(&qi(0), &qi(0)).is_none());
    // with x y = 0 the flip obstruction vanishes
    for v in 1..=5 {
        assert!(mixing(&qi(v), &qi(0)).unwrap().flip_distance.is_zero());
        assert!(mixing(&qi(0), &qi(v)).unwrap().flip_distance.is_zero());
    }
    // a mutated constant is wrong on the unit witness: imbalance is 1, not 2
    let m = mixing(&qi(1), &qi(1)).unwrap();
    assert_eq!(m.imbalance, qi(1));
    assert_eq!(m.flip_distance, qi(2));
    assert_ne!(m.flip_distance, qi(1));
}

// ---------- Supplement: Herm_2 over Gaussian rationals ----------

type G = (Q, Q);

fn gmul(a: &G, b: &G) -> G {
    (&a.0 * &b.0 - &a.1 * &b.1, &a.0 * &b.1 + &a.1 * &b.0)
}

fn gadd(a: &G, b: &G) -> G {
    (&a.0 + &b.0, &a.1 + &b.1)
}

fn gconj(a: &G) -> G {
    (a.0.clone(), -a.1.clone())
}

/// `(d1, d2, br, bi)` is `[[d1, br - i bi], [br + i bi, d2]]`.
type Herm = [Q; 4];

fn matrix(h: &Herm) -> [[G; 2]; 2] {
    [
        [(h[0].clone(), Q::zero()), (h[2].clone(), -h[3].clone())],
        [(h[2].clone(), h[3].clone()), (h[1].clone(), Q::zero())],
    ]
}

fn trace_product(w: &Herm, h: &Herm) -> G {
    let (a, b) = (matrix(w), matrix(h));
    let mut t = (Q::zero(), Q::zero());
    for i in 0..2 {
        for k in 0..2 {
            t = gadd(&t, &gmul(&a[i][k], &b[k][i]));
        }
    }
    t
}

fn frob(w: &Herm, h: &Herm) -> Q {
    &w[0] * &h[0] + &w[1] * &h[1] + qi(2) * (&w[2] * &h[2] + &w[3] * &h[3])
}

fn rank_one(psi: &[G; 2]) -> Herm {
    let off = gmul(&psi[1], &gconj(&psi[0]));
    [
        gmul(&psi[0], &gconj(&psi[0])).0,
        gmul(&psi[1], &gconj(&psi[1])).0,
        off.0,
        off.1,
    ]
}

fn inner(psi: &[G; 2], phi: &[G; 2]) -> G {
    gadd(&gmul(&gconj(&psi[0]), &phi[0]), &gmul(&gconj(&psi[1]), &phi[1]))
}

fn herm_grid() -> Vec<Herm> {
    let vals = [q(-1, 1), q(0, 1), q(1, 2), q(2, 1)];
    let mut out = vec![];
    for a in &vals {
        for b in &vals {
            for c in &vals {
                for d in &vals {
                    out.push([a.clone(), b.clone(), c.clone(), d.clone()]);
                }
            }
        }
    }
    out
}

/// The weight `W_f = (f E11, f E22, f(X)/2, f(Y)/2)` read off from four evaluations.
fn representing_weight(f: &dyn Fn(&Herm) -> Q) -> Herm {
    let e = |i: usize| {
        let mut h: Herm = [Q::zero(), Q::zero(), Q::zero(), Q::zero()];
        h[i] = Q::one();
        h
    };
    [f(&e(0)), f(&e(1)), f(&e(2)) / qi(2), f(&e(3)) / qi(2)]
}

#[test]
fn supplement_frobenius_is_the_trace_and_represents_linear_functionals() {
    let grid = herm_grid();
    for w in grid.iter().step_by(7) {
        for h in &grid {
            let t = trace_product(w, h);
            assert_eq!(t.0, frob(w, h));
            assert!(t.1.is_zero());
        }
    }
    let coefficients = [
        [q(1, 1), q(0, 1), q(0, 1), q(0, 1)],
        [q(3, 2), q(-2, 1), q(5, 1), q(-1, 3)],
        [q(0, 1), q(0, 1), q(0, 1), q(7, 4)],
    ];
    for c in &coefficients {
        let f = |h: &Herm| h.iter().zip(c).map(|(x, y)| x * y).sum::<Q>();
        let wf = representing_weight(&f);
        for h in &grid {
            assert_eq!(f(h), frob(&wf, h));
        }
        // uniqueness: changing any coordinate of the weight changes a basis pairing
        for i in 0..4 {
            let mut w2 = wf.clone();
            w2[i] += Q::one();
            assert_ne!(representing_weight(&|h: &Herm| frob(&w2, h)), wf);
        }
    }
    // negative control: a non-additive functional is not a trace form
    let quad = |h: &Herm| &h[0] * &h[0];
    let wq = representing_weight(&quad);
    assert!(grid.iter().any(|h| quad(h) != frob(&wq, h)));
}

#[test]
fn supplement_rank_one_pairing_is_the_squared_inner_product() {
    let entries: Vec<G> = (-1..=1)
        .flat_map(|a| (-1..=1).map(move |b| (qi(a), qi(b))))
        .collect();
    let kets: Vec<[G; 2]> = entries
        .iter()
        .flat_map(|a| entries.iter().map(move |b| [a.clone(), b.clone()]))
        .collect();
    assert_eq!(kets.len(), 81);
    let mut quartic_differs = false;
    for psi in &kets {
        let w = rank_one(psi);
        assert!((&w[0] * &w[1] - (&w[2] * &w[2] + &w[3] * &w[3])).is_zero());
        for phi in &kets {
            let ip = inner(psi, phi);
            let mod_sq = &ip.0 * &ip.0 + &ip.1 * &ip.1;
            assert_eq!(frob(&w, &rank_one(phi)), mod_sq);
            if &mod_sq * &mod_sq != mod_sq {
                quartic_differs = true;
            }
        }
        // basis kets: tr(W |k><k|) = |<k|psi>|^2
        let e0 = [(qi(1), qi(0)), (qi(0), qi(0))];
        let e1 = [(qi(0), qi(0)), (qi(1), qi(0))];
        for e in [&e0, &e1] {
            let ip = inner(e, psi);
            assert_eq!(frob(&w, &rank_one(e)), &ip.0 * &ip.0 + &ip.1 * &ip.1);
        }
    }
    // negative control: the fourth-power rival is not the trace pairing
    assert!(quartic_differs);
    // negative control: dropping the factor 2 on the coherences breaks the identity
    let psi = [(qi(1), qi(0)), (qi(1), qi(0))];
    let w = rank_one(&psi);
    let half = &w[0] * &w[0] + &w[1] * &w[1] + &w[2] * &w[2] + &w[3] * &w[3];
    let ip = inner(&psi, &psi);
    assert_ne!(half, &ip.0 * &ip.0 + &ip.1 * &ip.1);
}
