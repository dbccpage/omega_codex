//! Trotter cochain response matrices and characteristic polynomials.
//!
//! Builds the exact rational response matrix G^{(2)}_{4,M} of the L=4 staggered Trotter
//! cochain on the CAR Fock space of dimension 2^4 = 16, and computes from it, exactly:
//! its kernel dimension, its inertia (numbers of positive, negative and zero eigenvalues,
//! by symmetric elimination), the staggered Rayleigh quotient, and the coefficients of its
//! characteristic polynomial (Faddeev-LeVerrier).
//!
//! What is *not* computed: roots of the characteristic polynomial. [`cataloged_spectrum`]
//! is a recorded table for r = 1/10; the tests check each recorded value against the
//! computed matrix (kernel dimension of G - value * I).
//!
//! Differences from the former Python calculator, which this replaces:
//! * its `eigenvalues` entry was the recorded table (and, for any other r, the pair
//!   {0, Rayleigh quotient}, which is not a spectrum); here the table is named as a table
//!   and is empty where nothing is recorded;
//! * its `negative_count` was read from that table, with a default of 1; here it is the
//!   computed inertia of G.
//!
//! Scope: a finite model. No continuum statement follows from these numbers.
//! AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;
pub type Mat = Vec<Vec<Q>>;

/// The rational n/d (d nonzero).
pub fn q(n: i64, d: i64) -> Q {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

/// The rational n/1.
pub fn qi(n: i64) -> Q {
    BigRational::from_integer(BigInt::from(n))
}

/// Parse an exact rational from text: `a`, `a/b`, or a decimal with optional exponent.
pub fn exact_rational(text: &str) -> Result<Q, String> {
    let fail = || format!("Cannot parse exact rational from string {text:?}");
    let t = text.trim();
    let (neg, body) = match t.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, t.strip_prefix('+').unwrap_or(t)),
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let value = if let Some((n, d)) = body.split_once('/') {
        if !digits(n) || !digits(d) {
            return Err(fail());
        }
        let den: BigInt = d.parse().map_err(|_| fail())?;
        if den.is_zero() {
            return Err(fail());
        }
        BigRational::new(n.parse().map_err(|_| fail())?, den)
    } else {
        let (mantissa, exponent) = match body.find(['e', 'E']) {
            Some(i) => (&body[..i], Some(&body[i + 1..])),
            None => (body, None),
        };
        let (int_part, frac_part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        if (int_part.is_empty() && frac_part.is_empty())
            || !(int_part.is_empty() || digits(int_part))
            || !(frac_part.is_empty() || digits(frac_part))
        {
            return Err(fail());
        }
        let all: BigInt = format!("{int_part}{frac_part}").parse().map_err(|_| fail())?;
        let ten = BigInt::from(10);
        let mut value = BigRational::new(all, num_traits::pow(ten.clone(), frac_part.len()));
        if let Some(e) = exponent {
            let (eneg, edigits) = match e.strip_prefix('-') {
                Some(rest) => (true, rest),
                None => (false, e.strip_prefix('+').unwrap_or(e)),
            };
            if !digits(edigits) {
                return Err(fail());
            }
            let k: usize = edigits.parse().map_err(|_| fail())?;
            let scale = BigRational::from_integer(num_traits::pow(ten, k));
            value = if eneg { value / scale } else { value * scale };
        }
        value
    };
    Ok(if neg { -value } else { value })
}

pub fn mat_zeros(rows: usize, cols: usize) -> Mat {
    vec![vec![Q::zero(); cols]; rows]
}

pub fn mat_eye(n: usize) -> Mat {
    let mut m = mat_zeros(n, n);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Q::one();
    }
    m
}

pub fn mat_add(a: &Mat, b: &Mat) -> Mat {
    a.iter().zip(b).map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x + y).collect()).collect()
}

pub fn mat_sub(a: &Mat, b: &Mat) -> Mat {
    a.iter().zip(b).map(|(ra, rb)| ra.iter().zip(rb).map(|(x, y)| x - y).collect()).collect()
}

pub fn mat_scale(a: &Mat, s: &Q) -> Mat {
    a.iter().map(|row| row.iter().map(|x| s * x).collect()).collect()
}

/// Matrix product; zero entries are skipped.
pub fn mat_mul(a: &Mat, b: &Mat) -> Mat {
    let cols = b[0].len();
    let mut res = mat_zeros(a.len(), cols);
    for (i, row_a) in a.iter().enumerate() {
        for (k, aik) in row_a.iter().enumerate() {
            if aik.is_zero() {
                continue;
            }
            for (j, bkj) in b[k].iter().enumerate() {
                if !bkj.is_zero() {
                    res[i][j] += aik * bkj;
                }
            }
        }
    }
    res
}

pub fn mat_trace(a: &Mat) -> Q {
    (0..a.len()).fold(Q::zero(), |acc, i| acc + &a[i][i])
}

pub fn mat_transpose(a: &Mat) -> Mat {
    let (r, c) = (a.len(), a[0].len());
    (0..c).map(|i| (0..r).map(|j| a[j][i].clone()).collect()).collect()
}

/// trace(a * b) without forming the product.
fn trace_of_product(a: &Mat, b: &Mat) -> Q {
    let mut acc = Q::zero();
    for (p, row) in a.iter().enumerate() {
        for (k, apk) in row.iter().enumerate() {
            if !apk.is_zero() && !b[k][p].is_zero() {
                acc += apk * &b[k][p];
            }
        }
    }
    acc
}

/// Exact rank by Gaussian elimination.
pub fn matrix_rank(a: &Mat) -> usize {
    if a.is_empty() || a[0].is_empty() {
        return 0;
    }
    let mut mat = a.clone();
    let (rows, cols) = (mat.len(), mat[0].len());
    let mut rank = 0;
    for c in 0..cols {
        let Some(pivot) = (rank..rows).find(|&r| !mat[r][c].is_zero()) else { continue };
        mat.swap(rank, pivot);
        let pivot_row = mat[rank].clone();
        for row in mat.iter_mut().skip(rank + 1) {
            if row[c].is_zero() {
                continue;
            }
            let factor = &row[c] / &pivot_row[c];
            row[c] = Q::zero();
            for j in c + 1..cols {
                let delta = &factor * &pivot_row[j];
                row[j] -= delta;
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}

/// Exact kernel dimension.
pub fn matrix_nullity(a: &Mat) -> usize {
    a[0].len() - matrix_rank(a)
}

/// Kernel dimension of `a - lam * I`: the geometric multiplicity of `lam`.
pub fn matrix_nullity_shift(a: &Mat, lam: &Q) -> usize {
    let mut shifted = a.clone();
    for (i, row) in shifted.iter_mut().enumerate() {
        row[i] -= lam;
    }
    matrix_nullity(&shifted)
}

/// Inertia (positive, negative, zero) of a symmetric rational matrix, by exact symmetric
/// elimination (Sylvester's law of inertia). Errors when the matrix is not symmetric.
pub fn symmetric_inertia(a: &Mat) -> Result<(usize, usize, usize), String> {
    let n = a.len();
    for i in 0..n {
        if a[i].len() != n {
            return Err("matrix is not square".into());
        }
        for j in 0..i {
            if a[i][j] != a[j][i] {
                return Err("matrix is not symmetric".into());
            }
        }
    }
    let mut m = a.clone();
    let mut live: Vec<usize> = (0..n).collect();
    let (mut pos, mut neg) = (0, 0);
    while !live.is_empty() {
        let mut pivot = live.iter().copied().find(|&i| !m[i][i].is_zero());
        if pivot.is_none() {
            // Every live diagonal entry is zero: a nonzero off-diagonal entry m[i][j] gives,
            // after adding row and column j to row and column i, the diagonal entry 2*m[i][j].
            let pair = live.iter().copied().find_map(|i| {
                live.iter().copied().find(|&j| j != i && !m[i][j].is_zero()).map(|j| (i, j))
            });
            let Some((i, j)) = pair else { break };
            for &c in &live {
                let add = m[j][c].clone();
                m[i][c] += add;
            }
            for &r in &live {
                let add = m[r][j].clone();
                m[r][i] += add;
            }
            pivot = Some(i);
        }
        let p = pivot.expect("pivot chosen");
        let d = m[p][p].clone();
        if d.is_positive() {
            pos += 1;
        } else {
            neg += 1;
        }
        live.retain(|&i| i != p);
        for &r in &live {
            if m[r][p].is_zero() {
                continue;
            }
            let factor = &m[r][p] / &d;
            for &c in &live {
                let delta = &factor * &m[p][c];
                m[r][c] -= delta;
            }
        }
    }
    Ok((pos, neg, live.len()))
}

/// Fermionic CAR operators on L=4 sites (Fock dimension 16).
pub struct CarOperators {
    pub dim: usize,
    /// Annihilation operators.
    pub c: Vec<Mat>,
    /// Creation operators.
    pub c_dag: Vec<Mat>,
    /// Densities n_x = c_dag_x c_x.
    pub n: Vec<Mat>,
    /// Staggered sources a_x = (-1)^x (n_x - 1/2).
    pub a: Vec<Mat>,
    /// Bond operators P_x = (n_x + n_y - 2 n_x n_y + hop_xy) / 2 with y = x + 1 mod 4.
    pub p: Vec<Mat>,
}

pub fn get_fock_car_operators() -> CarOperators {
    let dim = 16usize;
    let mut c = vec![mat_zeros(dim, dim); 4];
    let mut c_dag = vec![mat_zeros(dim, dim); 4];
    let mut n = Vec::with_capacity(4);
    for x in 0..4 {
        for s in 0..dim {
            let occupied = (s >> x) & 1 == 1;
            let mut sign = 1i64;
            for y in 0..x {
                if (s >> y) & 1 == 1 {
                    sign = -sign;
                }
            }
            if occupied {
                c[x][s & !(1 << x)][s] = qi(sign);
            } else {
                c_dag[x][s | (1 << x)][s] = qi(sign);
            }
        }
        n.push(mat_mul(&c_dag[x], &c[x]));
    }
    let half = q(1, 2);
    let mut a = Vec::with_capacity(4);
    for (x, nx) in n.iter().enumerate() {
        let sign = if x % 2 == 0 { qi(1) } else { qi(-1) };
        let mut ax = mat_zeros(dim, dim);
        for i in 0..dim {
            for j in 0..dim {
                let diag_sub = if i == j { half.clone() } else { Q::zero() };
                ax[i][j] = &sign * (&nx[i][j] - diag_sub);
            }
        }
        a.push(ax);
    }
    let mut p = Vec::with_capacity(4);
    for x in 0..4 {
        let y = (x + 1) % 4;
        let hop = mat_add(&mat_mul(&c_dag[x], &c[y]), &mat_mul(&c_dag[y], &c[x]));
        let dens = mat_add(&n[x], &n[y]);
        let prod = mat_mul(&n[x], &n[y]);
        let mut px = mat_zeros(dim, dim);
        for i in 0..dim {
            for j in 0..dim {
                px[i][j] = &half * (&dens[i][j] - qi(2) * &prod[i][j] + &hop[i][j]);
            }
        }
        p.push(px);
    }
    CarOperators { dim, c, c_dag, n, a, p }
}

/// lambda_stag(r, M=1) = -r^4 / [4 (r + 2) (r^2 + 4r + 8)].
pub fn closed_form_lambda_stag_m1(r: &Q) -> Result<Q, String> {
    let quad = r * r + qi(4) * r + qi(8);
    if *r == qi(-2) || quad.is_zero() {
        return Err("singular rational expression".into());
    }
    let den = qi(4) * (r + qi(2)) * quad;
    Ok(-(r * r * r * r) / den)
}

/// lambda_stag(r, M=2) =
/// -r^4 (r^3 + 8r^2 + 32r + 32) / [4 (r^6 + 16r^5 + 128r^4 + 512r^3 + 1280r^2 + 2048r + 2048)].
pub fn closed_form_lambda_stag_m2(r: &Q) -> Result<Q, String> {
    let pw = |k: usize| num_traits::pow(r.clone(), k);
    let num = pw(4) * (pw(3) + qi(8) * pw(2) + qi(32) * r + qi(32));
    let den = qi(4)
        * (pw(6) + qi(16) * pw(5) + qi(128) * pw(4) + qi(512) * pw(3) + qi(1280) * pw(2) + qi(2048) * r + qi(2048));
    if den.is_zero() {
        return Err("singular rational expression".into());
    }
    Ok(-num / den)
}

/// The recorded value of lambda_stag(r, M=3) at r = 1/10. This is a stored constant, not a
/// formula; other r are refused. The tests compare it with the computed Rayleigh quotient.
pub fn closed_form_lambda_stag_m3(r: &Q) -> Result<Q, String> {
    if *r == q(1, 10) {
        return Ok(BigRational::new(BigInt::from(-12188547841i64), BigInt::from(55802492242070440i64)));
    }
    Err("no closed form recorded for general r at M=3; use compute_exact_response_matrix".into())
}

/// The recorded spectrum table of G^{(2)}_{4,M} at r = 1/10: (value, multiplicity).
/// Complete for M = 1, 2, 3 (multiplicities sum to 8M); for M = 4 only the zero and the
/// negative value are recorded. Empty for anything else. Nothing here is computed.
pub fn cataloged_spectrum(m: i64, r: &Q) -> Vec<(Q, usize)> {
    if *r != q(1, 10) {
        return Vec::new();
    }
    let table: &[(&str, usize)] = match m {
        1 => &[("0", 3), ("10/21", 1), ("21/40", 1), ("420/841", 2), ("-1/706440", 1)],
        2 => &[
            ("0", 7),
            ("753995740/755374987", 2),
            ("459740/755374987", 2),
            ("2155649600/2266124961", 1),
            ("1378420/2266124961", 2),
            ("31724818747/30214999480", 1),
            ("-35281/90644998440", 1),
        ],
        3 => &[
            ("0", 11),
            ("34237411405230/22869873869701", 2),
            ("18851893230/22869873869701", 2),
            ("12576823230/22869873869701", 4),
            ("6288467430/22869873869701", 2),
            ("1440996427589221/914794954788040", 1),
            ("1989754528644000/1395062306051761", 1),
            ("-12188547841/55802492242070440", 1),
        ],
        4 => &[("0", 15), ("-14588472130734881/95169874374532062745640", 1)],
        _ => &[],
    };
    table.iter().map(|(text, mult)| (exact_rational(text).expect("table entry"), *mult)).collect()
}

/// The computed response matrix and the quantities derived from it.
pub struct ResponseMatrix {
    pub m: i64,
    pub r: Q,
    /// Normalised partition trace.
    pub x0: Q,
    /// Number of sources, 8M.
    pub dim_g: usize,
    /// Kernel dimension of G.
    pub zero_modes: usize,
    /// Numbers of positive and negative eigenvalues of G (computed inertia).
    pub positive_count: usize,
    pub negative_count: usize,
    pub v_norm_sq: usize,
    /// v^T G v for the staggered vector v.
    pub quad_form: Q,
    /// quad_form / v_norm_sq.
    pub rayleigh_stag: Q,
    pub matrix: Mat,
}

/// The staggered vector: entry (-1)^(index / 4), constant on each time slice.
pub fn staggered_vector(total_sources: usize) -> Vec<Q> {
    (0..total_sources).map(|idx| if (idx / 4) % 2 == 0 { qi(1) } else { qi(-1) }).collect()
}

/// Compute G^{(2)}_{4,M} at coupling r, exactly.
///
/// With T_k the alternating layer operators (K = 2M of them) and a_x the staggered sources,
/// the source derivatives are traces of the word T_{K-1} ... T_0 with a_x / (2M) inserted
/// after T_j. They are evaluated from prefix and suffix products of the word; the values
/// are the same rationals as multiplying each word out.
pub fn compute_exact_response_matrix(m: i64, r: &Q) -> Result<ResponseMatrix, String> {
    if m < 1 {
        return Err("M must be a positive integer".into());
    }
    if *r == qi(-m) {
        return Err("singular Trotter normalization".into());
    }
    let ops = get_fock_car_operators();
    let dim = ops.dim;
    let r_m = r / qi(m);
    let qfac = Q::one() + &r_m;
    let eye = mat_eye(dim);
    let layer = |i: usize| mat_add(&eye, &mat_scale(&ops.p[i], &r_m));
    let t0 = mat_mul(&layer(0), &layer(2));
    let t1 = mat_mul(&layer(1), &layer(3));
    let k = 2 * m as usize;
    let t: Vec<&Mat> = (0..k).map(|j| if j % 2 == 0 { &t0 } else { &t1 }).collect();
    let total = k * 4;
    let norm = Q::one() / num_traits::pow(qfac, m as usize);

    // left[j] = T_{K-1} ... T_j (left[K] = I); right[j] = T_{j-1} ... T_0 (right[0] = I).
    let mut left = vec![eye.clone(); k + 1];
    for j in (0..k).rev() {
        left[j] = mat_mul(&left[j + 1], t[j]);
    }
    let mut right = vec![eye.clone(); k + 1];
    for j in 0..k {
        right[j + 1] = mat_mul(t[j], &right[j]);
    }
    // mid[hi][lo] = T_{hi-1} ... T_lo for lo <= hi.
    let mut mid = vec![vec![eye.clone(); k + 1]; k + 1];
    for lo in 0..k {
        for hi in lo + 1..=k {
            mid[hi][lo] = mat_mul(t[hi - 1], &mid[hi - 1][lo]);
        }
    }

    let x0 = &norm * mat_trace(&left[0]);
    if x0.is_zero() {
        return Err("zero partition trace".into());
    }
    let s1 = Q::one() / qi(2 * m);
    let s2 = Q::one() / qi(4 * m * m);

    let mut dx = vec![Q::zero(); total];
    let mut d2 = mat_zeros(total, total);
    for j in 0..k {
        // trace(L_j a R_j) = trace(a R_j L_j)
        let cyc = mat_mul(&right[j], &left[j]);
        for x in 0..4 {
            dx[j * 4 + x] = &norm * &s1 * trace_of_product(&ops.a[x], &cyc);
            for x2 in 0..4 {
                let aa = mat_mul(&ops.a[x], &ops.a[x2]);
                d2[j * 4 + x][j * 4 + x2] = &norm * &s2 * trace_of_product(&aa, &cyc);
            }
        }
    }
    for hi in 0..k {
        for xh in 0..4 {
            let u = mat_mul(&left[hi], &ops.a[xh]);
            for lo in 0..hi {
                // word: L_hi a_hi (T_{hi-1} ... T_lo) a_lo R_lo
                let v = mat_mul(&right[lo], &mat_mul(&u, &mid[hi][lo]));
                for xl in 0..4 {
                    let value = &norm * &s2 * trace_of_product(&ops.a[xl], &v);
                    d2[hi * 4 + xh][lo * 4 + xl] = value.clone();
                    d2[lo * 4 + xl][hi * 4 + xh] = value;
                }
            }
        }
    }
    let d2 = mat_scale(&mat_add(&d2, &mat_transpose(&d2)), &q(1, 2));

    // G = (2M)^2 [ d2X / X0 - dX dX^T / X0^2 ]
    let scale = qi(4 * m * m);
    let x0sq = &x0 * &x0;
    let mut g = mat_zeros(total, total);
    for i in 0..total {
        for j in 0..total {
            g[i][j] = &scale * (&d2[i][j] / &x0 - (&dx[i] * &dx[j]) / &x0sq);
        }
    }

    let zero_modes = matrix_nullity(&g);
    let (positive_count, negative_count, inertia_zero) = symmetric_inertia(&g)?;
    if inertia_zero != zero_modes {
        return Err("inertia and rank disagree on the kernel dimension".into());
    }
    let v = staggered_vector(total);
    let mut quad_form = Q::zero();
    for i in 0..total {
        for j in 0..total {
            quad_form += &v[i] * &g[i][j] * &v[j];
        }
    }
    let rayleigh_stag = &quad_form / qi(total as i64);
    Ok(ResponseMatrix {
        m,
        r: r.clone(),
        x0,
        dim_g: total,
        zero_modes,
        positive_count,
        negative_count,
        v_norm_sq: total,
        quad_form,
        rayleigh_stag,
        matrix: g,
    })
}

/// The same matrix by multiplying out every word with its insertions, as the former
/// calculator did. Slow; kept so the tests can compare it with the factored evaluation.
pub fn response_matrix_by_direct_words(m: i64, r: &Q) -> Result<Mat, String> {
    if m < 1 {
        return Err("M must be a positive integer".into());
    }
    if *r == qi(-m) {
        return Err("singular Trotter normalization".into());
    }
    let ops = get_fock_car_operators();
    let dim = ops.dim;
    let r_m = r / qi(m);
    let qfac = Q::one() + &r_m;
    let eye = mat_eye(dim);
    let layer = |i: usize| mat_add(&eye, &mat_scale(&ops.p[i], &r_m));
    let t0 = mat_mul(&layer(0), &layer(2));
    let t1 = mat_mul(&layer(1), &layer(3));
    let k = 2 * m as usize;
    let t: Vec<&Mat> = (0..k).map(|j| if j % 2 == 0 { &t0 } else { &t1 }).collect();
    let total = k * 4;
    let norm = Q::one() / num_traits::pow(qfac, m as usize);
    let s1 = Q::one() / qi(2 * m);
    let s2 = Q::one() / qi(4 * m * m);

    let mut w0 = eye.clone();
    for j in (0..k).rev() {
        w0 = mat_mul(&w0, t[j]);
    }
    let x0 = &norm * mat_trace(&w0);
    if x0.is_zero() {
        return Err("zero partition trace".into());
    }
    let mut dx = vec![Q::zero(); total];
    for j in 0..k {
        for x in 0..4 {
            let mut prod = eye.clone();
            for kk in (0..k).rev() {
                prod = mat_mul(&prod, t[kk]);
                if kk == j {
                    prod = mat_mul(&prod, &mat_scale(&ops.a[x], &s1));
                }
            }
            dx[j * 4 + x] = &norm * mat_trace(&prod);
        }
    }
    let mut d2 = mat_zeros(total, total);
    for j1 in 0..k {
        for x1 in 0..4 {
            for j2 in 0..k {
                for x2 in 0..4 {
                    let mut prod = eye.clone();
                    for kk in (0..k).rev() {
                        prod = mat_mul(&prod, t[kk]);
                        if kk == j1 && kk == j2 {
                            prod = mat_mul(&prod, &mat_scale(&mat_mul(&ops.a[x1], &ops.a[x2]), &s2));
                        } else if kk == j1 {
                            prod = mat_mul(&prod, &mat_scale(&ops.a[x1], &s1));
                        } else if kk == j2 {
                            prod = mat_mul(&prod, &mat_scale(&ops.a[x2], &s1));
                        }
                    }
                    d2[j1 * 4 + x1][j2 * 4 + x2] = &norm * mat_trace(&prod);
                }
            }
        }
    }
    let d2 = mat_scale(&mat_add(&d2, &mat_transpose(&d2)), &q(1, 2));
    let scale = qi(4 * m * m);
    let x0sq = &x0 * &x0;
    let mut g = mat_zeros(total, total);
    for i in 0..total {
        for j in 0..total {
            g[i][j] = &scale * (&d2[i][j] / &x0 - (&dx[i] * &dx[j]) / &x0sq);
        }
    }
    Ok(g)
}

/// Characteristic polynomial coefficients [c_n, ..., c_0] (c_n = 1) of a square matrix,
/// by the Faddeev-LeVerrier recurrence.
pub fn characteristic_polynomial_of(a: &Mat) -> Vec<Q> {
    let n = a.len();
    let mut coeffs = vec![Q::zero(); n + 1];
    coeffs[0] = Q::one();
    let mut m_mat = mat_eye(n);
    for k in 1..=n {
        let am = mat_mul(a, &m_mat);
        let ck = -mat_trace(&am) / qi(k as i64);
        if k < n {
            m_mat = mat_add(&am, &mat_scale(&mat_eye(n), &ck));
        }
        coeffs[k] = ck;
    }
    coeffs
}

/// Characteristic polynomial coefficients [c_n, ..., c_0] of G^{(2)}_{4,M} at coupling r.
pub fn characteristic_polynomial(m: i64, r: &Q) -> Result<Vec<Q>, String> {
    Ok(characteristic_polynomial_of(&compute_exact_response_matrix(m, r)?.matrix))
}

/// Evaluate a polynomial with descending coefficients at x (Horner).
pub fn evaluate_polynomial(coeffs: &[Q], x: &Q) -> Q {
    coeffs.iter().fold(Q::zero(), |acc, c| acc * x + c)
}

/// The self-check run by the `trotter_characteristic_polynomials` binary: the M=1 matrix at
/// r = 1/10, its characteristic polynomial, and the M=1 and M=2 closed forms.
pub fn self_check() -> Result<(), String> {
    let r = q(1, 10);
    let res1 = compute_exact_response_matrix(1, &r)?;
    let expect = |ok: bool, msg: String| if ok { Ok(()) } else { Err(msg) };
    let m1_value = q(-1, 706440);
    expect(res1.dim_g == 8, format!("Unexpected dim: {}", res1.dim_g))?;
    expect(res1.zero_modes == 3, format!("Unexpected zero modes: {}", res1.zero_modes))?;
    expect(res1.rayleigh_stag == m1_value, format!("Unexpected Rayleigh: {}", res1.rayleigh_stag))?;
    let cp1 = characteristic_polynomial_of(&res1.matrix);
    expect(cp1.len() == 9, format!("Unexpected degree: {}", cp1.len()))?;
    expect(cp1[0].is_one(), "Leading coefficient must be 1".into())?;
    expect(cp1[8].is_zero() && cp1[7].is_zero() && cp1[6].is_zero(), "Zero-mode mult != 3".into())?;
    expect(evaluate_polynomial(&cp1, &m1_value).is_zero(), "Negative root eval failed".into())?;
    let m1_cf = closed_form_lambda_stag_m1(&r)?;
    let m2_cf = closed_form_lambda_stag_m2(&r)?;
    expect(m1_cf == m1_value, format!("m1 closed form mismatch: {m1_cf}"))?;
    let m2_value = BigRational::new(BigInt::from(-35281), BigInt::from(90644998440i64));
    expect(m2_cf == m2_value, format!("m2 closed form mismatch: {m2_cf}"))?;
    expect(m1_cf.abs() > m2_cf.abs(), "Decay inequality failed".into())?;
    Ok(())
}
