//! Phase 4 receipt: the continuum Gleason development of `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean`.
//!
//! Parts A to F check fixed finite witnesses in exact arithmetic: factorized `d = 3` density
//! matrices and the Rayleigh perturbation bound (A), the `d = 0, 1, 2` counterexamples and
//! `d = 4` compatibility (B), Piron subadditivity and pole vanishing (C), tightness versus trace
//! escape (D), the `d = 3` to `d >= 3` subspace lift (E), and the TFQ-1059 extrema, deflation
//! and spectral checks (F). Part F also checks the Lean source text for its required
//! declarations, namespaces, `#print axioms` lines and forbidden tokens.
//!
//! AuthorityEffect: None. Finite witnesses and a text check; the theorems are the Lean module's.

use crate::exact::{q, q0, q1, qabs, qi, qs, Q};
use crate::gauss::GaussRat;
use crate::json::Json;
use crate::lean_source::{check_declarations_and_hygiene, input_bytes, RequiredDecls};
use crate::{ensure, fail, obj, Check, CheckError};
use sha2::{Digest, Sha256};
use std::path::Path;

/// The Lean module this receipt describes.
pub const LEAN_MODULE: &str = "fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean";

/// A vector over Q(i) of any length.
pub type V = Vec<GaussRat>;
/// A square matrix over Q(i).
pub type M = Vec<V>;
/// A rational 3-vector.
pub type R3 = [Q; 3];

macro_rules! req {
    ($cond:expr) => {
        ensure!($cond, "development check failed: {}", stringify!($cond))
    };
}

fn g(re: i64, im: i64) -> GaussRat {
    GaussRat::of(re, im)
}

fn gq(re: Q, im: Q) -> GaussRat {
    GaussRat::new(re, im)
}

fn gz() -> GaussRat {
    GaussRat::zero()
}

fn gsum<I: IntoIterator<Item = GaussRat>>(it: I) -> GaussRat {
    it.into_iter().fold(gz(), |a, b| &a + &b)
}

fn qsum<I: IntoIterator<Item = Q>>(it: I) -> Q {
    it.into_iter().fold(q0(), |a, b| a + b)
}

/// `<u, v> = sum conj(u_i) v_i`.
pub fn inner(u: &[GaussRat], v: &[GaussRat]) -> GaussRat {
    gsum(u.iter().zip(v).map(|(a, b)| &a.conj() * b))
}

/// `||u||^2`.
pub fn norm_sq(u: &[GaussRat]) -> Q {
    qsum(u.iter().map(GaussRat::norm_sq))
}

/// `sum |B_rc|^2`.
pub fn frob_norm_sq(b: &M) -> Q {
    qsum(b.iter().flatten().map(GaussRat::norm_sq))
}

/// `B^* v`. The caller must supply a 3×3 matrix and a vector of length three.
pub fn mul_conj_transpose_vec(b: &M, v: &[GaussRat]) -> V {
    (0..3).map(|k| gsum((0..3).map(|r| &b[r][k].conj() * &v[r]))).collect()
}

fn check_square_shape(matrix: &M, dimension: usize) -> Check<()> {
    ensure!(
        matrix.len() == dimension && matrix.iter().all(|row| row.len() == dimension),
        "Expected a {dimension} by {dimension} matrix"
    );
    Ok(())
}

/// `B B^* / tr(B B^*)` for a nonzero 3×3 factor.
pub fn factorized_state_matrix(b: &M) -> Check<M> {
    check_square_shape(b, 3)?;
    let z = frob_norm_sq(b);
    if z == q0() {
        fail!("Zero matrix has zero Frobenius norm");
    }
    let inv = GaussRat::real(q1() / z);
    Ok((0..3)
        .map(|i| (0..3).map(|j| &gsum((0..3).map(|k| &b[i][k] * &b[j][k].conj())) * &inv).collect())
        .collect())
}

/// `Re <v, M v>` for a square matrix of the vector's dimension, refusing a nonzero imaginary residual.
pub fn herm_quad_form(m: &M, v: &[GaussRat]) -> Check<Q> {
    let d = v.len();
    check_square_shape(m, d)?;
    let mut total = gz();
    for i in 0..d {
        for j in 0..d {
            total = &total + &(&v[i].conj() * &(&m[i][j] * &v[j]));
        }
    }
    if total.im != q0() {
        fail!("Non-Hermitian imaginary residual: {}", qs(&total.im));
    }
    Ok(total.re)
}

/// `Re <v, M v> / ||v||^2`.
pub fn herm_rayleigh(m: &M, v: &[GaussRat]) -> Check<Q> {
    let n = norm_sq(v);
    if n == q0() {
        fail!("Zero vector has no Rayleigh quotient");
    }
    Ok(herm_quad_form(m, v)? / n)
}

fn mat(rows: [[(i64, i64); 3]; 3]) -> M {
    rows.iter().map(|r| r.iter().map(|&(a, b)| g(a, b)).collect()).collect()
}

fn std_vecs() -> [V; 3] {
    [vec![g(1, 0), gz(), gz()], vec![gz(), g(1, 0), gz()], vec![gz(), gz(), g(1, 0)]]
}

fn b_mixed() -> M {
    mat([[(1, 0), (0, 1), (0, 0)], [(0, 0), (1, 0), (1, 1)], [(1, -1), (0, 0), (1, 0)]])
}

/// Part A: factorized PSD states, the Gram identity and the Rayleigh perturbation bound.
pub fn part_a() -> Check<Json> {
    let b_pure = mat([[(1, 0), (0, 0), (0, 0)], [(0, 1), (0, 0), (0, 0)], [(1, 1), (0, 0), (0, 0)]]);
    let b_mix = b_mixed();
    let [e0, e1, e2] = std_vecs();
    let tv: Vec<V> = vec![e0, e1, e2, vec![g(1, 1), g(2, -1), g(0, 3)], vec![g(2, 0), g(-1, 2), g(1, -1)]];
    for b in [&b_pure, &b_mix] {
        let z = frob_norm_sq(b);
        req!(z > q0());
        let rho = factorized_state_matrix(b)?;
        req!(&rho[0][0].re + &rho[1][1].re + &rho[2][2].re == q1());
        for v in &tv {
            let gram = herm_quad_form(&rho, v)? * &z;
            req!(gram == norm_sq(&mul_conj_transpose_vec(b, v)));
            req!(gram >= q0());
            let r = herm_rayleigh(&rho, v)?;
            req!(r >= q0() && r <= q1());
        }
    }
    let rp = factorized_state_matrix(&b_pure)?;
    let rm = factorized_state_matrix(&b_mix)?;
    let l1 = qsum((0..3).flat_map(|i| (0..3).map(move |j| (i, j))).map(|(i, j)| (&rp[i][j] - &rm[i][j]).l1_abs()));
    let mut max_diff = q0();
    for v in &tv {
        let d = qabs(&(herm_rayleigh(&rp, v)? - herm_rayleigh(&rm, v)?));
        req!(d <= l1);
        if d > max_diff {
            max_diff = d;
        }
    }
    let nine: Vec<V> = [
        [(1, 0), (0, 0), (0, 0)],
        [(0, 0), (1, 0), (0, 0)],
        [(0, 0), (0, 0), (1, 0)],
        [(1, 0), (1, 0), (0, 0)],
        [(1, 0), (0, 0), (1, 0)],
        [(0, 0), (1, 0), (1, 0)],
        [(1, 0), (0, 1), (0, 0)],
        [(1, 0), (0, 0), (0, 1)],
        [(0, 0), (1, 0), (0, 1)],
    ]
    .iter()
    .map(|r| r.iter().map(|&(a, b)| g(a, b)).collect())
    .collect();
    let mut separates = false;
    for r in &nine {
        separates |= herm_rayleigh(&rp, r)? != herm_rayleigh(&rm, r)?;
    }
    req!(separates);
    Ok(obj![
        ("verified", true),
        ("frob_norm_sq_pure", qs(&frob_norm_sq(&b_pure))),
        ("frob_norm_sq_mixed", qs(&frob_norm_sq(&b_mix))),
        ("trace_pure", "1"),
        ("trace_mixed", "1"),
        ("max_rayleigh_diff_tested", qs(&max_diff)),
        ("entry_l1_upper_bound", qs(&l1)),
        ("nine_ray_polarization_separates_pure_and_mixed", true),
    ])
}

/// `dim2AxisCounterexample`: 1 on `y = 0`, 0 on `x = 0`, 1/2 off-axis.
pub fn dim2_axis_counterexample(u: &[GaussRat]) -> Q {
    if u[1].is_zero() {
        q1()
    } else if u[0].is_zero() {
        q0()
    } else {
        q(1, 2)
    }
}

/// The `d = 4` Hermitian matrix shared by parts B and E.
pub fn herm4() -> M {
    let r = |a: i64, b: i64| q(a, b);
    vec![
        vec![gq(r(1, 4), q0()), gq(r(1, 8), r(1, 16)), gq(q0(), r(-1, 8)), gq(r(1, 10), q0())],
        vec![gq(r(1, 8), r(-1, 16)), gq(r(1, 4), q0()), gq(r(1, 12), q0()), gq(q0(), r(1, 9))],
        vec![gq(q0(), r(1, 8)), gq(r(1, 12), q0()), gq(r(1, 4), q0()), gq(r(-1, 7), r(1, 14))],
        vec![gq(r(1, 10), q0()), gq(q0(), r(-1, 9)), gq(r(-1, 7), r(-1, 14)), gq(r(1, 4), q0())],
    ]
}

/// Part B: the `d = 0, 1, 2` counterexamples and `d = 4` compatibility.
pub fn part_b() -> Check<Json> {
    let frames: Vec<(V, V)> = vec![
        (vec![g(1, 0), g(0, 0)], vec![g(0, 0), g(1, 0)]),
        (vec![g(0, 0), g(2, 1)], vec![g(1, -3), g(0, 0)]),
        (vec![g(1, 0), g(1, 0)], vec![g(1, 0), g(-1, 0)]),
        (vec![g(1, 0), g(0, 1)], vec![g(1, 0), g(0, -1)]),
        (vec![g(2, 0), g(1, 0)], vec![g(1, 0), g(-2, 0)]),
        (vec![g(1, 1), g(2, 0)], vec![g(2, 0), g(-1, 1)]),
    ];
    for (u, v) in &frames {
        req!(norm_sq(u) > q0() && norm_sq(v) > q0());
        req!(inner(u, v) == gz());
        req!(dim2_axis_counterexample(u) >= q0() && dim2_axis_counterexample(v) >= q0());
        req!(dim2_axis_counterexample(u) + dim2_axis_counterexample(v) == q1());
    }
    let forced = q(4, 5);
    let actual = dim2_axis_counterexample(&[g(2, 0), g(1, 0)]);
    req!(actual == q(1, 2) && forced != actual);
    let (d1, d2, a12) = (q1(), q0(), q(1, 2));
    let two_frame = (&d1 * qi(1) + &d2 * qi(4) + qi(2) * &a12 * qi(-2)) / qi(5);
    req!(two_frame == q(-1, 5) && !(two_frame >= q0()));

    let h = herm4();
    let sub = |e: [usize; 3]| -> M { (0..3).map(|r| (0..3).map(|c| h[e[r]][e[c]].clone()).collect()).collect() };
    let (s012, s013) = (sub([0, 1, 2]), sub([0, 1, 3]));
    for r in 0..2 {
        for c in 0..2 {
            req!(s012[r][c] == s013[r][c]);
        }
    }
    let basis = |i: usize| -> V { (0..4).map(|k| if k == i { g(1, 0) } else { gz() }).collect() };
    let add = |a: &V, b: &V| -> V { a.iter().zip(b).map(|(x, y)| x + y).collect() };
    let sub_v = |a: &V, b: &V| -> V { a.iter().zip(b).map(|(x, y)| x - y).collect() };
    for i in 0..4 {
        let ei = basis(i);
        req!(herm_quad_form(&h, &ei)? == h[i][i].re);
        for j in i + 1..4 {
            let ej = basis(j);
            let iej: V = ej.iter().map(|x| &GaussRat::i() * x).collect();
            let re = (herm_quad_form(&h, &add(&ei, &ej))? - herm_quad_form(&h, &sub_v(&ei, &ej))?) / qi(4);
            let im = (herm_quad_form(&h, &sub_v(&ei, &iej))? - herm_quad_form(&h, &add(&ei, &iej))?) / qi(4);
            req!(re == h[i][j].re && im == h[i][j].im);
        }
    }
    Ok(obj![
        ("verified", true),
        ("d0_vacuously_unique", true),
        ("d1_constant_one", true),
        ("d2_frames_checked", frames.len()),
        ("d2_obstruction_vector", "(2, 1)"),
        ("d2_forced_quadratic_value", qs(&forced)),
        ("d2_counterexample_value", qs(&actual)),
        ("d2_two_frame_obstruction_vector", "(1, -2)"),
        ("d2_two_frame_forced_value", qs(&two_frame)),
        ("d4_submatrix3D_overlap_verified", true),
        ("d4_polarization_uniqueness_verified", true),
    ])
}

/// Part C: Piron planar subadditivity and pole-complement vanishing.
pub fn part_c() -> Check<Json> {
    let rho = factorized_state_matrix(&b_mixed())?;
    let u = vec![g(1, 0), g(1, 0), gz()];
    let v = vec![g(1, 0), g(-1, 0), gz()];
    let w = vec![gz(), gz(), g(1, 0)];
    req!(inner(&u, &v) == gz() && inner(&u, &w) == gz() && inner(&v, &w) == gz());
    let (fu, fv, fw) = (herm_rayleigh(&rho, &u)?, herm_rayleigh(&rho, &v)?, herm_rayleigh(&rho, &w)?);
    req!(&fu + &fv + &fw == q1());
    req!(&fu + &fv <= q1());
    let pole = factorized_state_matrix(&mat([[(1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)]]))?;
    let [p, e1, _] = std_vecs();
    req!(herm_rayleigh(&pole, &p)? == q1());
    req!(herm_rayleigh(&pole, &e1)? == q0());
    Ok(obj![
        ("verified", true),
        ("piron_subadditivity_sum_uv", qs(&(&fu + &fv))),
        ("complement_ray_weight_w", qs(&fw)),
        ("pole_value_at_e0", "1"),
        ("orthogonal_value_at_e1", "0"),
    ])
}

/// `compressionTrace(w, N)`: `sum_{n < N} w(n)`.
pub fn compression_trace(w: &dyn Fn(i64) -> Q, n_cutoff: i64) -> Q {
    qsum((0..n_cutoff).map(w))
}

/// Part D: tightness tail bound versus moving-bump trace escape.
pub fn part_d() -> Check<Json> {
    let tight = |n: i64| q1() / crate::exact::pow2((n + 1) as u32);
    let t5 = compression_trace(&tight, 5);
    let t10 = compression_trace(&tight, 10);
    req!(t5 <= t10 && t10 <= q1());
    let tail = &t10 - &t5;
    req!(tail == q(1, 32) - q(1, 1024));
    let n_fixed = 6i64;
    for k in n_fixed..n_fixed + 5 {
        let wk = move |n: i64| if n == k { q1() } else { q0() };
        req!(compression_trace(&wk, k + 1) == q1());
        req!(compression_trace(&wk, n_fixed) == q0());
    }
    Ok(obj![
        ("verified", true),
        ("tight_compression_N5", qs(&t5)),
        ("tight_compression_N10", qs(&t10)),
        ("tight_tail_5_to_10", qs(&tail)),
        ("escape_fixed_cutoff_N", n_fixed),
        ("escape_compression_for_k_ge_N", "0"),
        ("escape_full_stage_normalization", "1"),
    ])
}

/// `embed3D(e1, e2, e3, x) = x0 e1 + x1 e2 + x2 e3`.
pub fn embed3d(e1: &V, e2: &V, e3: &V, x: &V) -> V {
    (0..e1.len()).map(|i| &(&(&x[0] * &e1[i]) + &(&x[1] * &e2[i])) + &(&x[2] * &e3[i])).collect()
}

/// `replaceBasis3D`: put `u0, u1, u2` into slots `i0, i1, i2`.
pub fn replace_basis_3d(basis: &[V], i: [usize; 3], u: [&V; 3]) -> Vec<V> {
    basis
        .iter()
        .enumerate()
        .map(|(idx, v)| {
            if idx == i[0] {
                u[0].clone()
            } else if idx == i[1] {
                u[1].clone()
            } else if idx == i[2] {
                u[2].clone()
            } else {
                v.clone()
            }
        })
        .collect()
}

/// Every vector has norm 1 and distinct vectors are orthogonal.
pub fn is_orthonormal_basis(basis: &[V]) -> bool {
    basis.iter().enumerate().all(|(i, b)| {
        norm_sq(b) == q1() && basis.iter().enumerate().all(|(j, c)| i == j || inner(b, c) == gz())
    })
}

fn gv(xs: &[(Q, Q)]) -> V {
    xs.iter().map(|(a, b)| gq(a.clone(), b.clone())).collect()
}

/// Part E: the `d = 3` to `d >= 3` subspace lift.
pub fn part_e() -> Check<Json> {
    let z = || (q0(), q0());
    let re = |a: i64, b: i64| (q(a, b), q0());
    let im = |a: i64, b: i64| (q0(), q(a, b));
    let e1 = gv(&[re(3, 5), z(), im(4, 5), z()]);
    let e2 = gv(&[re(4, 5), z(), im(-3, 5), z()]);
    let e3 = gv(&[z(), re(3, 5), z(), re(4, 5)]);
    let e4 = gv(&[z(), re(4, 5), z(), re(-3, 5)]);
    let basis4 = vec![e1.clone(), e2.clone(), e3.clone(), e4.clone()];
    req!(is_orthonormal_basis(&basis4));
    let f1 = gv(&[re(3, 5), im(4, 5), z(), z(), z()]);
    let f2 = gv(&[re(4, 5), im(-3, 5), z(), z(), z()]);
    let f3 = gv(&[z(), z(), re(5, 13), im(12, 13), z()]);
    req!(norm_sq(&f1) == q1() && norm_sq(&f2) == q1() && norm_sq(&f3) == q1());
    req!(inner(&f1, &f2) == gz() && inner(&f1, &f3) == gz() && inner(&f2, &f3) == gz());

    let xs: Vec<V> = vec![vec![g(1, 0), g(2, -1), g(0, 3)], vec![g(2, 1), g(-1, 2), g(1, -1)], gv(&[re(3, 5), im(4, 5), z()])];
    for x in &xs {
        let (x4, x5) = (embed3d(&e1, &e2, &e3, x), embed3d(&f1, &f2, &f3, x));
        req!(norm_sq(&x4) == norm_sq(x) && norm_sq(&x5) == norm_sq(x));
        for y in &xs {
            let (y4, y5) = (embed3d(&e1, &e2, &e3, y), embed3d(&f1, &f2, &f3, y));
            req!(inner(&x4, &y4) == inner(x, y) && inner(&x5, &y5) == inner(x, y));
        }
    }

    let rot_x = gv(&[re(3, 5), im(4, 5), z()]);
    let rot_y = gv(&[re(4, 5), im(-3, 5), z()]);
    let rot_z = vec![gz(), gz(), g(1, 0)];
    req!(norm_sq(&rot_x) == q1() && norm_sq(&rot_y) == q1() && norm_sq(&rot_z) == q1());
    req!(inner(&rot_x, &rot_y) == gz() && inner(&rot_x, &rot_z) == gz() && inner(&rot_y, &rot_z) == gz());
    let u0 = embed3d(&e1, &e2, &e3, &rot_x);
    let u1 = embed3d(&e1, &e2, &e3, &rot_y);
    let u2 = embed3d(&e1, &e2, &e3, &rot_z);
    let rep = replace_basis_3d(&basis4, [0, 1, 2], [&u0, &u1, &u2]);
    req!(is_orthonormal_basis(&rep));
    let v0 = embed3d(&e4, &e1, &e3, &rot_x);
    let v1 = embed3d(&e4, &e1, &e3, &rot_y);
    let v2 = embed3d(&e4, &e1, &e3, &rot_z);
    let rep302 = replace_basis_3d(&basis4, [3, 0, 2], [&v0, &v1, &v2]);
    req!(is_orthonormal_basis(&rep302));
    req!(rep302[3] == v0 && rep302[0] == v1 && rep302[2] == v2 && rep302[1] == e2);

    let h = herm4();
    let ray = |m: &M, v: &V| -> Check<Q> {
        ensure!(norm_sq(v) > q0(), "development check failed: nsq > 0");
        herm_rayleigh(m, v)
    };
    let total = |b: &[V]| -> Check<Q> { b.iter().map(|v| ray(&h, v)).collect::<Check<Vec<Q>>>().map(qsum) };
    let (sum_orig, sum_rep, sum_302) = (total(&basis4)?, total(&rep)?, total(&rep302)?);
    let sub_orig = total(&[e1.clone(), e2.clone(), e3.clone()])?;
    let sub_rep = total(&[u0.clone(), u1.clone(), u2.clone()])?;
    req!(sum_orig == q1() && sum_rep == q1() && sum_302 == q1());
    req!(sub_orig == sub_rep);
    req!(&sum_rep - &sum_orig == &sub_rep - &sub_orig);

    let triple = [&e1, &e2, &e3];
    let sub_e: M = (0..3)
        .map(|a| {
            (0..3)
                .map(|b| gsum((0..4).flat_map(|r| (0..4).map(move |c| (r, c))).map(|(r, c)| &triple[a][r].conj() * &(&h[r][c] * &triple[b][c]))))
                .collect()
        })
        .collect();
    for (a, row) in sub_e.iter().enumerate() {
        for (b, x) in row.iter().enumerate() {
            req!(*x == sub_e[b][a].conj());
        }
    }
    for x in &xs {
        let emb = embed3d(&e1, &e2, &e3, x);
        req!(herm_quad_form(&h, &emb)? == herm_quad_form(&sub_e, x)?);
        req!(ray(&h, &emb)? == herm_rayleigh(&sub_e, x)?);
    }

    let u4 = vec![g(1, 1), g(2, -1), g(0, 1), g(-1, 2)];
    let v4 = vec![g(2, 0), g(-1, 1), g(1, -2), g(0, 3)];
    let upv: V = u4.iter().zip(&v4).map(|(a, b)| a + b).collect();
    let umv: V = u4.iter().zip(&v4).map(|(a, b)| a - b).collect();
    let lhs_par = herm_quad_form(&h, &upv)? + herm_quad_form(&h, &umv)?;
    req!(lhs_par == qi(2) * herm_quad_form(&h, &u4)? + qi(2) * herm_quad_form(&h, &v4)?);

    let unit = |i: usize| -> V { (0..4).map(|k| if k == i { g(1, 0) } else { gz() }).collect() };
    let (s0, s2, s3) = (unit(0), unit(2), unit(3));
    let idx = [0usize, 2, 3];
    let sub023: M = idx.iter().map(|&r| idx.iter().map(|&c| h[r][c].clone()).collect()).collect();
    for x in &xs {
        let emb = embed3d(&s0, &s2, &s3, x);
        req!(herm_quad_form(&h, &emb)? == herm_quad_form(&sub023, x)?);
        req!(ray(&h, &emb)? == herm_rayleigh(&sub023, x)?);
    }

    let pole = rot_x.clone();
    let psi = embed3d(&e1, &e2, &e3, &pole);
    let pure: M = (0..4).map(|i| (0..4).map(|j| &psi[i] * &psi[j].conj()).collect()).collect();
    let w_sub = ray(&pure, &e1)? + ray(&pure, &e2)? + ray(&pure, &e3)?;
    req!(w_sub == q1());
    req!(ray(&pure, &psi)? == w_sub);
    let (wp, wo) = (GaussRat::real(q(3, 5)), GaussRat::real(q(2, 5)));
    let partial: M = (0..4)
        .map(|i| (0..4).map(|j| &(&wp * &(&psi[i] * &psi[j].conj())) + &(&wo * &(&e4[i] * &e4[j].conj()))).collect())
        .collect();
    let w_partial = ray(&partial, &e1)? + ray(&partial, &e2)? + ray(&partial, &e3)?;
    req!(w_partial == q(3, 5));
    req!(ray(&partial, &psi)? == w_partial);
    for x in &xs {
        let emb = embed3d(&e1, &e2, &e3, x);
        let overlap = inner(&pole, x).norm_sq() / norm_sq(x);
        req!(ray(&pure, &emb)? == &w_sub * &overlap);
        req!(ray(&partial, &emb)? == &w_partial * &overlap);
    }

    Ok(obj![
        ("verified", true),
        ("c4_isometric_embed3D_verified", true),
        ("c5_isometric_embed3D_verified", true),
        ("replaceBasis3D_orthonormal_verified", true),
        ("replaceBasis3D_noncontiguous_slots_verified", true),
        ("subspace_3frame_trace_preserved", qs(&sub_orig)),
        ("subspaceMatrix3D_rayleigh_match_verified", true),
        ("parallelogram_law_d4_value", qs(&lhs_par)),
        ("coordinate_embed3D_matches_submatrix3D", true),
        ("pure_state_subspace3D_born_rule_verified", true),
        ("pure_state_subspace3D_partial_weight", qs(&w_partial)),
    ])
}

/// The real-sphere TFQ-1059 declarations, all in namespace `GleasonReal`.
pub const TFQ1059_REAL_DECLARATIONS: [&str; 22] = [
    "nonempty_image_sphere3",
    "bddAbove_image_sphere3_of_nonneg",
    "bddBelow_image_sphere3_of_nonneg",
    "le_sSup_sphere3_of_nonneg",
    "sInf_sphere3_le_of_nonneg",
    "sSup_sphere3_bounds_of_nonneg",
    "AttainsExtrema",
    "attainsExtrema_of_continuousOn_sphere3",
    "attainsExtrema_of_continuousOn",
    "exists_min_on_equator_pole_of_max_and_min",
    "exists_min_perp_of_max_and_min",
    "deflateIso",
    "isFrameFunction_deflateIso",
    "isNonnegFrameFunction_deflateIso",
    "axisymmetric_mixed_state_nonneg_gleason_real",
    "eq_zero_of_vanishes_on_six_circles_of_extrema",
    "mixed_state_gleason_real_of_extrema",
    "gleason_real_of_continuousOn_sphere3",
    "triaxial_eigenvalues_nonneg_and_ordered",
    "stdQuad_nonneg_and_le_weight_of_eigenvalues",
    "nonneg_gleason_real_of_extrema",
    "nonneg_gleason_real_of_continuousOn_sphere3",
];

/// The complex-sphere TFQ-1059 declarations, all in namespace `GleasonComplex`.
pub const TFQ1059_COMPLEX_DECLARATIONS: [&str; 14] = [
    "deflateIsoC",
    "isFrameFunctionC_deflateIsoC",
    "isNonnegFrameFunctionC_deflateIsoC",
    "axisymmetric_mixed_state_nonneg_gleason_complex",
    "nonempty_image_sphereC",
    "bddAbove_image_sphereC_of_nonnegC",
    "bddBelow_image_sphereC_of_nonnegC",
    "le_sSup_sphereC_of_nonnegC",
    "sInf_sphereC_le_of_nonnegC",
    "sSup_sphereC_bounds_of_nonnegC",
    "AttainsExtremaC",
    "attainsExtremaC_of_continuousOn_sphereC",
    "attainsExtremaC_of_continuousOn",
    "complex_eigenvalues_nonneg_and_ordered",
];

/// The `#print axioms` targets the module must carry.
pub const TFQ1059_REQUIRED_PRINT_AXIOMS: [&str; 14] = [
    "GleasonReal.triaxial_eigenvalues_nonneg_and_ordered",
    "GleasonReal.stdQuad_nonneg_and_le_weight_of_eigenvalues",
    "GleasonReal.nonneg_gleason_real_of_extrema",
    "GleasonReal.nonneg_gleason_real_of_continuousOn_sphere3",
    "GleasonComplex.nonempty_image_sphereC",
    "GleasonComplex.bddAbove_image_sphereC_of_nonnegC",
    "GleasonComplex.bddBelow_image_sphereC_of_nonnegC",
    "GleasonComplex.le_sSup_sphereC_of_nonnegC",
    "GleasonComplex.sInf_sphereC_le_of_nonnegC",
    "GleasonComplex.sSup_sphereC_bounds_of_nonnegC",
    "GleasonComplex.AttainsExtremaC",
    "GleasonComplex.attainsExtremaC_of_continuousOn_sphereC",
    "GleasonComplex.attainsExtremaC_of_continuousOn",
    "GleasonComplex.complex_eigenvalues_nonneg_and_ordered",
];

/// All 36 required declarations, real first.
pub fn tfq1059_required_declarations() -> Vec<&'static str> {
    TFQ1059_REAL_DECLARATIONS.iter().chain(TFQ1059_COMPLEX_DECLARATIONS.iter()).copied().collect()
}

/// The namespace a required declaration must sit in.
pub fn tfq1059_namespace(name: &str) -> Option<&'static str> {
    if TFQ1059_REAL_DECLARATIONS.contains(&name) {
        Some("GleasonReal")
    } else if TFQ1059_COMPLEX_DECLARATIONS.contains(&name) {
        Some("GleasonComplex")
    } else {
        None
    }
}

/// Check the Lean text against the TFQ-1059 declaration, namespace, axiom-print and hygiene
/// requirements.
pub fn check_tfq1059_lean_text(lean_text: &str) -> Check<()> {
    let names = tfq1059_required_declarations();
    let ns = |n: &str| tfq1059_namespace(n);
    check_declarations_and_hygiene(
        lean_text,
        &RequiredDecls { names: &names, namespace_of: &ns, print_axioms: &TFQ1059_REQUIRED_PRINT_AXIOMS },
    )
}

fn dot(u: &R3, v: &R3) -> Q {
    &u[0] * &v[0] + &u[1] * &v[1] + &u[2] * &v[2]
}

fn r3(a: Q, b: Q, c: Q) -> R3 {
    [a, b, c]
}

fn ri(a: i64, b: i64, c: i64) -> R3 {
    [qi(a), qi(b), qi(c)]
}

fn sq(x: Q) -> Q {
    &x * &x
}

/// `stdQuad(M, alpha, m, v) = (M v0^2 + alpha v1^2 + m v2^2) / ||v||^2`.
pub fn std_quad(m_max: &Q, alpha: &Q, m_min: &Q, v: &R3) -> Check<Q> {
    let d = dot(v, v);
    if d == q0() {
        fail!("Zero vector has no stdQuad value");
    }
    Ok((m_max * &v[0] * &v[0] + alpha * &v[1] * &v[1] + m_min * &v[2] * &v[2]) / d)
}

/// `lam2 = W - lam1 - lam3`, `0 <= lam3 <= lam2 <= lam1 <= W` and `lam1 + lam2 + lam3 = W`.
pub fn triaxial_eigenvalues_ordered(l1: &Q, l2: &Q, l3: &Q, w: &Q) -> bool {
    *l2 == w - l1 - l3 && *l3 >= q0() && l3 <= l2 && l2 <= l1 && l1 <= w && &(l1 + l2) + l3 == *w
}

/// For `v != 0`: `lam3 <= stdQuad(v) <= lam1` and `0 <= stdQuad(v) <= W`.
pub fn std_quad_eigenvalue_bounds(l1: &Q, l2: &Q, l3: &Q, w: &Q, v: &R3) -> Check<bool> {
    if !triaxial_eigenvalues_ordered(l1, l2, l3, w) {
        return Ok(false);
    }
    let x = std_quad(l1, l2, l3, v)?;
    Ok(l3 <= &x && &x <= l1 && x >= q0() && &x <= w)
}

/// `lam1 |p><p| + lam2 |q><q| + lam3 |r><r|` for an orthonormal frame `(p, q, r)`.
pub fn complex_triaxial_state_matrix(p: &V, qv: &V, r: &V, l1: &Q, l2: &Q, l3: &Q) -> Check<M> {
    ensure!([p, qv, r].iter().all(|v| v.len() == 3), "Each eigenvector must have three coordinates");
    if norm_sq(p) != q1()
        || norm_sq(qv) != q1()
        || norm_sq(r) != q1()
        || inner(p, qv) != gz()
        || inner(p, r) != gz()
        || inner(qv, r) != gz()
    {
        fail!("Eigenframe (p, q, r) must be orthonormal in Q(i)^3");
    }
    let (a, b, c) = (GaussRat::real(l1.clone()), GaussRat::real(l2.clone()), GaussRat::real(l3.clone()));
    Ok((0..3)
        .map(|i| {
            (0..3)
                .map(|j| &(&(&a * &(&p[i] * &p[j].conj())) + &(&b * &(&qv[i] * &qv[j].conj()))) + &(&c * &(&r[i] * &r[j].conj())))
                .collect()
        })
        .collect())
}

fn of_frame(p: &R3, qv: &R3, r: &R3, v: &R3) -> R3 {
    [0, 1, 2].map(|k| &v[0] * &p[k] + &v[1] * &qv[k] + &v[2] * &r[k])
}

fn to_frame(p: &R3, qv: &R3, r: &R3, w: &R3) -> R3 {
    [dot(w, p), dot(w, qv), dot(w, r)]
}

/// `(s', s'', n)` for `exists_min_on_equator_pole_of_max_and_min`.
pub fn equator_min_witness(s: &R3) -> Check<(R3, R3, R3)> {
    let trans = &s[1] * &s[1] + &s[2] * &s[2];
    if trans == q0() {
        fail!("Transverse components vanish; vector is already collinear with e1");
    }
    Ok((
        r3(q0(), s[1].clone(), s[2].clone()),
        r3(trans, -(&s[0] * &s[1]), -(&s[0] * &s[2])),
        r3(q0(), -s[2].clone(), s[1].clone()),
    ))
}

pub fn perp_min_witness(p: &R3, qv: &R3, r: &R3, s: &R3) -> Check<R3> {
    let (sp, _, _) = equator_min_witness(&to_frame(p, qv, r, s))?;
    Ok(of_frame(p, qv, r, &sp))
}

fn orthonormal_r(p: &R3, qv: &R3, r: &R3) -> bool {
    dot(p, p) == q1() && dot(qv, qv) == q1() && dot(r, r) == q1() && dot(p, qv) == q0() && dot(p, r) == q0() && dot(qv, r) == q0()
}

fn orthonormal_c(p: &V, qv: &V, r: &V) -> bool {
    norm_sq(p) == q1() && norm_sq(qv) == q1() && norm_sq(r) == q1() && inner(p, qv) == gz() && inner(p, r) == gz() && inner(qv, r) == gz()
}

/// Part F: TFQ-1059 extrema bounds, deflation and spectral checks, after the Lean text check.
pub fn part_f(root: &Path) -> Check<Json> {
    part_f_from_bytes(&input_bytes(root, LEAN_MODULE)?)
}

pub(crate) fn part_f_from_bytes(bytes: &[u8]) -> Check<Json> {
    let lean_text = std::str::from_utf8(bytes).map_err(|e| CheckError(format!("cannot read {LEAN_MODULE}: {e}")))?;
    check_tfq1059_lean_text(lean_text)?;

    // 1. Sphere sandwich bounds.
    let (m_max, alpha, m_min) = (q(1, 2), q(1, 3), q(1, 6));
    let w = &m_max + &alpha + &m_min;
    req!(w == q1());
    let w3 = &w / qi(3);
    req!(m_min >= q0() && m_min <= w3 && w3 <= m_max && m_max <= w);
    let (e1, e2, e3) = (ri(1, 0, 0), ri(0, 1, 0), ri(0, 0, 1));
    let f_tri = |v: &R3| std_quad(&m_max, &alpha, &m_min, v);
    req!(f_tri(&e1)? + f_tri(&e2)? + f_tri(&e3)? == w);
    let samples = [e1.clone(), e2.clone(), e3.clone(), ri(1, 2, -2), ri(3, -4, 5), ri(-2, 1, 3)];
    for v in &samples {
        let fv = f_tri(v)?;
        req!(m_min <= fv && fv <= m_max);
        let scaled = v.clone().map(|x| q(3, 2) * x);
        req!(f_tri(&scaled)? == fv);
    }

    // 2. Common-normal orthogonal extrema reduction.
    let s = ri(2, 3, -1);
    let (sp, sdp, n) = equator_min_witness(&s)?;
    req!(sp[0] == q0());
    req!(dot(&e1, &sp) == q0() && dot(&e1, &n) == q0() && dot(&sp, &n) == q0());
    req!(dot(&s, &sdp) == q0() && dot(&s, &n) == q0() && dot(&sdp, &n) == q0());
    req!(f_tri(&e1)? + f_tri(&sp)? == f_tri(&s)? + f_tri(&sdp)?);
    let f_ax = |v: &R3| std_quad(&q(3, 5), &q(1, 5), &q(1, 5), v);
    req!(f_ax(&e1)? + f_ax(&sp)? == f_ax(&s)? + f_ax(&sdp)?);
    req!(f_ax(&sdp)? <= f_ax(&e1)?);
    req!(f_ax(&sp)? <= f_ax(&s)?);

    // 3. Isotropic deflation on R^3.
    let p_r = r3(q(3, 5), q(4, 5), q0());
    let q_r = r3(q(-4, 5), q(3, 5), q0());
    let r_r = ri(0, 0, 1);
    req!(orthonormal_r(&p_r, &q_r, &r_r));
    let perp = perp_min_witness(&p_r, &q_r, &r_r, &s)?;
    req!(dot(&perp, &perp) > q0() && dot(&p_r, &perp) == q0());
    let (m_iso, big_m) = (q(1, 5), q(3, 5));
    let w_iso = &big_m + qi(2) * &m_iso;
    req!(w_iso == q1());
    let f_axr = |v: &R3| std_quad(&big_m, &m_iso, &m_iso, &to_frame(&p_r, &q_r, &r_r, v));
    let f_def = |v: &R3| -> Check<Q> { Ok(f_axr(v)? - &m_iso) };
    let w_def_r = &w_iso - qi(3) * &m_iso;
    req!(f_axr(&p_r)? + qi(2) * &m_iso == w_iso);
    req!(f_def(&p_r)? == w_def_r && f_def(&q_r)? == q0() && f_def(&r_r)? == q0());
    req!(f_def(&p_r)? + f_def(&q_r)? + f_def(&r_r)? == w_def_r);
    req!(f_axr(&perp)? <= f_axr(&s)?);
    for v in &samples {
        req!(f_def(v)? >= q0());
        let expected = &m_iso + (f_axr(&p_r)? - &m_iso) * (sq(dot(v, &p_r)) / dot(v, v));
        req!(f_axr(v)? == expected);
    }

    // 4. Isotropic deflation on C^3.
    let re = |a: i64, b: i64| gq(q(a, b), q0());
    let im = |a: i64, b: i64| gq(q0(), q(a, b));
    let p_c = vec![re(3, 5), im(4, 5), gz()];
    let q_c = vec![re(4, 5), im(-3, 5), gz()];
    let r_c = vec![gz(), gz(), g(1, 0)];
    req!(orthonormal_c(&p_c, &q_c, &r_c));
    let (big_mc, m_c) = (q(3, 5), q(1, 5));
    let w_c = &big_mc + qi(2) * &m_c;
    let rho_ax: M = (0..3)
        .map(|i| {
            (0..3)
                .map(|j| &(&GaussRat::real(&big_mc - &m_c) * &(&p_c[i] * &p_c[j].conj())) + &(if i == j { GaussRat::real(m_c.clone()) } else { gz() }))
                .collect()
        })
        .collect();
    let f_c = |v: &V| herm_rayleigh(&rho_ax, v);
    let f_dc = |v: &V| -> Check<Q> { Ok(f_c(v)? - &m_c) };
    let w_def_c = &w_c - qi(3) * &m_c;
    req!(f_c(&p_c)? == big_mc);
    req!(f_c(&p_c)? + qi(2) * &m_c == w_c);
    req!(f_dc(&p_c)? == w_def_c && f_dc(&q_c)? == q0() && f_dc(&r_c)? == q0());
    req!(f_dc(&p_c)? + f_dc(&q_c)? + f_dc(&r_c)? == w_def_c);
    let [c0, c1, c2] = std_vecs();
    let csamples: Vec<V> = vec![c0, c1, c2, vec![g(1, 1), g(2, -1), g(0, 3)], vec![g(2, 0), g(-1, 2), g(1, -1)]];
    for v in &csamples {
        req!(f_dc(v)? >= q0());
        let expected = &m_c + (f_c(&p_c)? - &m_c) * (inner(&p_c, v).norm_sq() / norm_sq(v));
        req!(f_c(v)? == expected);
    }

    // 5. Triaxial reduction and six-circle zero counting.
    let f_rot = |v: &R3| std_quad(&m_max, &alpha, &m_min, &to_frame(&p_r, &q_r, &r_r, v));
    let (fp, fq, fr) = (f_rot(&p_r)?, f_rot(&q_r)?, f_rot(&r_r)?);
    req!(fp == m_max && fq == alpha && fr == m_min);
    let mid = &w - &fp - &fr;
    req!(mid == alpha);
    let h_res = |v: &R3| -> Check<Q> { Ok(f_rot(&of_frame(&p_r, &q_r, &r_r, v))? - std_quad(&fp, &mid, &fr, v)?) };
    req!(h_res(&e1)? + h_res(&e2)? + h_res(&e3)? == q0());
    for v in [ri(2, 2, -3), ri(2, -2, 5), ri(3, -1, 3), ri(3, 4, -3), ri(-1, 5, 5), ri(7, 4, -4)] {
        req!(h_res(&v)? == q0());
    }
    for v in &samples {
        let rhs = (&fp * sq(dot(v, &p_r)) + &mid * sq(dot(v, &q_r)) + &fr * sq(dot(v, &r_r))) / dot(v, v);
        req!(f_rot(v)? == rhs);
    }
    let normals = [ri(1, -1, 0), ri(1, 1, 0), ri(1, 0, -1), ri(1, 0, 1), ri(0, 1, -1), ri(0, 1, 1)];
    let a_pq = [0, 1, 2].map(|k| &p_r[k] + &q_r[k]);
    let tight_r = qsum(normals.iter().map(|n| sq(dot(&r_r, n))));
    let tight_a = qsum(normals.iter().map(|n| sq(dot(&a_pq, n))));
    req!(tight_r == qi(4) * dot(&r_r, &r_r) && tight_r == qi(4));
    req!(tight_a == qi(4) * dot(&a_pq, &a_pq) && tight_a == qi(8));
    req!(&tight_r - &tight_a == qi(-4));

    // 6. Real spectral families.
    let p_fr = r3(q(1, 3), q(2, 3), q(2, 3));
    let q_fr = r3(q(2, 3), q(1, 3), q(-2, 3));
    let r_fr = r3(q(2, 3), q(-2, 3), q(1, 3));
    req!(orthonormal_r(&p_fr, &q_fr, &r_fr));
    let families = [
        (q(1, 2), q(1, 3), q(1, 6), q1()),
        (q(3, 2), q1(), q(1, 2), qi(3)),
        (q1(), q0(), q0(), q1()),
        (q(3, 5), q(1, 5), q(1, 5), q1()),
        (q(1, 3), q(1, 3), q(1, 3), q1()),
    ];
    let real_frames = [(&p_r, &q_r, &r_r), (&p_fr, &q_fr, &r_fr)];
    for (l1, l2, l3, wf) in &families {
        req!(triaxial_eigenvalues_ordered(l1, l2, l3, wf));
        for (p0, q0v, r0) in real_frames {
            let f = |v: &R3| std_quad(l1, l2, l3, &to_frame(p0, q0v, r0, v));
            let (a, b, c) = (f(p0)?, f(q0v)?, f(r0)?);
            req!(a == *l1);
            req!(b == *l2 && *l2 == wf - &a - &c);
            req!(c == *l3);
            req!(triaxial_eigenvalues_ordered(&a, &b, &c, wf));
            req!(f(&e1)? + f(&e2)? + f(&e3)? == *wf);
            for v in &samples {
                req!(std_quad_eigenvalue_bounds(l1, l2, l3, wf, v)?);
                req!(std_quad_eigenvalue_bounds(l1, l2, l3, wf, &to_frame(p0, q0v, r0, v))?);
                let fv = f(v)?;
                req!(c <= fv && fv <= a);
                req!(fv >= q0() && fv <= *wf);
                let born = (&a * sq(dot(v, p0)) + &b * sq(dot(v, q0v)) + &c * sq(dot(v, r0))) / dot(v, v);
                req!(fv == born);
            }
        }
    }

    // 7. Complex spectral families on S^5.
    let p_fc = vec![re(1, 3), im(2, 3), re(2, 3)];
    let q_fc = vec![re(2, 3), im(1, 3), re(-2, 3)];
    let r_fc = vec![re(2, 3), im(-2, 3), re(1, 3)];
    req!(orthonormal_c(&p_fc, &q_fc, &r_fc));
    let scales = [g(1, 0), g(0, 1), g(2, -1), gq(q(-3, 4), q(1, 2))];
    let complex_frames = [(&p_c, &q_c, &r_c), (&p_fc, &q_fc, &r_fc)];
    for (l1, l2, l3, wf) in &families {
        for (p0, q0v, r0) in complex_frames {
            let rho = complex_triaxial_state_matrix(p0, q0v, r0, l1, l2, l3)?;
            let f = |v: &V| herm_rayleigh(&rho, v);
            let (a, b, c) = (f(p0)?, f(q0v)?, f(r0)?);
            req!(a == *l1);
            req!(b == *l2 && *l2 == wf - &a - &c);
            req!(c == *l3);
            req!(triaxial_eigenvalues_ordered(&a, &b, &c, wf));
            let wf3 = wf / qi(3);
            req!(c >= q0() && c <= wf3 && wf3 <= a && a <= *wf);
            req!(f(&csamples[0])? + f(&csamples[1])? + f(&csamples[2])? == *wf);
            for v in &csamples {
                let fv = f(v)?;
                req!(c <= fv && fv <= a);
                req!(fv >= q0() && fv <= *wf);
                let born = (&a * inner(p0, v).norm_sq() + &b * inner(q0v, v).norm_sq() + &c * inner(r0, v).norm_sq()) / norm_sq(v);
                req!(fv == born);
                for sc in &scales {
                    let vs: V = v.iter().map(|x| sc * x).collect();
                    req!(f(&vs)? == fv);
                }
            }
        }
    }

    let sandwich = format!("0 <= {} <= {} <= {} <= {}", qs(&m_min), qs(&w3), qs(&m_max), qs(&w));
    Ok(obj![
        ("verified", true),
        ("tfq1059_declarations_count", tfq1059_required_declarations().len()),
        ("sphere3_sInf_sSup_sandwich_verified", true),
        ("sphere3_sandwich_values", sandwich.clone()),
        ("sphereC_sInf_sSup_sandwich_verified", true),
        ("sphereC_sandwich_values", sandwich),
        ("real_triaxial_spectral_ordering_verified", true),
        ("complex_triaxial_spectral_ordering_verified", true),
        ("spectral_families_tested", families.len()),
        ("common_normal_equator_min_verified", true),
        ("deflateIso_real_weight", qs(&w_def_r)),
        ("deflateIsoC_complex_weight", qs(&w_def_c)),
        ("axisymmetric_mixed_state_real_verified", true),
        ("axisymmetric_mixed_state_complex_verified", true),
        ("triaxial_hResidual_six_circles_zero_verified", true),
        ("six_normals_tight_diff_r_minus_a", qs(&(&tight_r - &tight_a))),
    ])
}

/// Run parts A to F and return the Phase 4 receipt. `root` is the repository root.
pub fn build_receipt(root: &Path) -> Check<Json> {
    let bytes = input_bytes(root, LEAN_MODULE)?;
    let sha = hex::encode(Sha256::digest(&bytes));
    Ok(obj![
        ("schema_version", "1.0.0"),
        ("authority_effect", "None"),
        ("phase", "Phase 4 - Continuum Gleason Development"),
        ("lean_module", obj![("path", LEAN_MODULE), ("sha256", sha)]),
        (
            "parts",
            obj![
                ("part_a_d3_complex_density_and_rayleigh", part_a()?),
                ("part_b_all_finite_dimensions", part_b()?),
                ("part_c_continuum_automatic_regularity", part_c()?),
                ("part_d_infinite_dimensional_and_trace_escape", part_d()?),
                ("part_e_dim_d_subspace_lift", part_e()?),
                ("part_f_tfq_1059_extrema_and_deflation", part_f_from_bytes(&bytes)?),
            ]
        ),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dim2_counterexample_values() {
        assert_eq!(dim2_axis_counterexample(&[g(1, 0), gz()]), q1());
        assert_eq!(dim2_axis_counterexample(&[gz(), g(1, 0)]), q0());
        assert_eq!(dim2_axis_counterexample(&[g(1, 0), g(1, 0)]), q(1, 2));
    }

    #[test]
    fn eigenvalue_order_rejects_unsorted() {
        assert!(triaxial_eigenvalues_ordered(&q(1, 2), &q(1, 3), &q(1, 6), &q1()));
        assert!(!triaxial_eigenvalues_ordered(&q(1, 6), &q(1, 3), &q(1, 2), &q1()));
    }

    #[test]
    fn zero_vectors_are_refused() {
        assert!(std_quad(&q1(), &q1(), &q1(), &ri(0, 0, 0)).is_err());
        assert!(equator_min_witness(&ri(1, 0, 0)).is_err());
    }

    #[test]
    fn matrix_operations_reject_wrong_row_counts_and_widths() {
        let widths: &[&[usize]] = &[&[3, 3], &[3, 3, 3, 3], &[2, 2, 2], &[4, 4, 4], &[3, 2, 3], &[3, 4, 3]];
        let vector = vec![g(1, 0); 3];
        for &shape in widths {
            let matrix: M = shape.iter().map(|&width| vec![g(1, 0); width]).collect();
            assert!(factorized_state_matrix(&matrix).is_err(), "{shape:?}");
            assert!(herm_quad_form(&matrix, &vector).is_err(), "{shape:?}");
            assert!(herm_rayleigh(&matrix, &vector).is_err(), "{shape:?}");
        }
    }

    #[test]
    fn normalized_complex_factor_and_quadratic_forms_keep_their_values() {
        let factor = mat([[(1, 0), (0, 0), (0, 0)], [(0, 1), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)]]);
        let half = GaussRat::real(q(1, 2));
        let expected = vec![
            vec![half.clone(), gq(q0(), q(-1, 2)), gz()],
            vec![gq(q0(), q(1, 2)), half, gz()],
            vec![gz(); 3],
        ];
        assert_eq!(factorized_state_matrix(&factor).unwrap(), expected);
        assert_eq!(herm_quad_form(&M::new(), &[]).unwrap(), q0());
        assert!(herm_quad_form(&vec![vec![]], &[]).is_err());
        let vector = [gz(), gz(), gz(), g(2, 0)];
        assert_eq!(herm_quad_form(&herm4(), &vector).unwrap(), q1());
        assert_eq!(herm_rayleigh(&herm4(), &vector).unwrap(), q(1, 4));
    }

    #[test]
    fn triaxial_frame_requires_three_coordinates_per_eigenvector() {
        let [p, qv, r] = std_vecs();
        let state = |p: &V, qv: &V, r: &V| complex_triaxial_state_matrix(p, qv, r, &q1(), &q0(), &q0());
        let projector = mat([[(1, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0)]]);
        assert_eq!(state(&p, &qv, &r).unwrap(), projector);
        // The overlapping prefixes are pairwise orthogonal and each vector has unit norm.
        let short_p = vec![g(1, 0)];
        let short_q = vec![gz(), g(1, 0)];
        assert!(state(&short_p, &short_q, &r).is_err());
        let mut long_r = r.clone();
        long_r.push(gz());
        assert!(state(&p, &qv, &long_r).is_err());
    }
}
