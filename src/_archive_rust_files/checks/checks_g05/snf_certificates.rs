//! Exact checks of Smith certificates with supplied inverses, rational rank certificates,
//! integral homology with torsion, the mod-2 coefficient-change identity (UCT), the mod-2
//! Bockstein, flat Z/n class counts, and observer soundness by rank. Every figure is
//! FINITE_COMPUTATION.
//!
//! Port of the former `scripts/check_snf_certificates.py`. Sources of the statements
//! (read-only references; statements reconstructed, nothing copied):
//! - TFQM 127b1519ded2786543d727ecb666dcdf079c1795: `code/rust/src/linear_algebra/smith_form.rs`
//!   (checked U A V = D; the 2 x 3 ternary grid against determinantal divisors; fixtures
//!   diag(2,3), [[2,4],[6,8]]), `code/rust/src/homology/rank_certificate.rs` (M = U V,
//!   L U = I_r, V R = I_r), `code/rust/src/holonomy/gauge_fixing.rs`.
//! - PFP 8050c66900899771766f33e8f5fdd200b7dd9120: `code/rust/core_homology/src/`
//!   (integral chain complexes, F2 cohomology, exact Betti numbers) and its tests (complexes,
//!   F2 tables, UCT, Bockstein, even weight, torsor); `core_holonomy/src/gauge_fixing.rs`
//!   (flat Z/n classes against gauge-orbit enumeration); `lggr_v.rs` (observer soundness).
//!
//! Reused from `cycle_balance_phi1`: `snf`, `verify_snf`, `rank_exact`, `solve_exact`, the
//! matrix helpers, `verify_cocycle_witness`, `verify_preimage` and `Refusal`. New here:
//! unimodularity by supplied integer inverses (L U = I, V R = I) in place of the
//! determinant, the cokernel criterion read from a certificate, rank certificates over Q, a
//! GF(2) rank, and the census checks below.
//!
//! The Lean counterpart is fm/lean/Math/WitnessedDifference/SmithCertificate.lean: the certificate
//! predicate, the cokernel criterion, the cocycle witness, the Bockstein shift, and decided
//! instances. The general count n^(z - r) * prod gcd(d_i, n), the UCT identity, the
//! determinantal-divisor oracle and the observer-soundness check are carried here only, as
//! finite computations; they are not Lean statements.
//!
//! The Euler identity sum (-1)^k n_k = sum (-1)^k b_k follows from rank-nullity alone; the
//! case `euler:not_evidence` shows a wrong Betti vector passing it, so it is never used as a
//! check.
//!
//! Differences from the Python script: entries are `BigInt` / `BigRational` by type, so the
//! controls `refusal:float_entry`, `refusal:bool_entry` and `refusal:rank_float` have no
//! counterpart and are dropped; the 60 pseudo-random rational matrices come from the fixed
//! linear congruential generator of `cycle_balance_phi1`, not from Python's generator.
//!
//! Usage: `check_snf_certificates [--json]`. Exit status 0 exactly when every valid control
//! is accepted and every adversarial control is refused.

use crate::cycle_balance_phi1 as cb;
use crate::jsonw::py_int_list;
use cb::{dot, ensure, mat_mul, mat_vec, rank_exact, refuse, snf, solve_exact, vec_mat, verify_snf};
use cb::{CaseResult, IMat, QMat, Refusal, Q, Z};
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeSet, HashMap, HashSet};

// ---------------------------------------------------------------- inverses and certificates
/// Inverse over Q by Gauss-Jordan; Refusal when M is not square or singular.
pub fn inverse_exact(m: &QMat) -> Result<QMat, Refusal> {
    let n = m.len();
    if m.iter().any(|r| r.len() != n) {
        return refuse("inverse: not square");
    }
    let mut x: QMat = m
        .iter()
        .enumerate()
        .map(|(i, r)| {
            let mut row = r.clone();
            row.extend((0..n).map(|j| if i == j { Q::one() } else { Q::zero() }));
            row
        })
        .collect();
    for c in 0..n {
        let p = match (c..n).find(|&r| !x[r][c].is_zero()) {
            Some(p) => p,
            None => return refuse("inverse: singular"),
        };
        x.swap(c, p);
        let lead = x[c][c].clone();
        for v in x[c].iter_mut() {
            *v = &*v / &lead;
        }
        let pivot = x[c].clone();
        for r in 0..n {
            if r != c && !x[r][c].is_zero() {
                let f = x[r][c].clone();
                for (a, b) in x[r].iter_mut().zip(&pivot) {
                    *a = &*a - &f * b;
                }
            }
        }
    }
    Ok(x.into_iter().map(|r| r[n..].to_vec()).collect())
}

pub fn integer_inverse(m: &IMat) -> Result<IMat, Refusal> {
    let inv = inverse_exact(&cb::to_q(m))?;
    if inv.iter().any(|r| r.iter().any(|x| !x.is_integer())) {
        return refuse("not unimodular: the inverse is not an integer matrix");
    }
    Ok(inv.iter().map(|r| r.iter().map(|x| x.to_integer()).collect()).collect())
}

/// Smith certificate with inverses: U A V = D, L U = I, V R = I.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Certificate {
    pub u: IMat,
    pub l: IMat,
    pub v: IMat,
    pub r: IMat,
    pub d: IMat,
}

pub fn emit_certificate(a: &IMat) -> Result<Certificate, Refusal> {
    cb::check_int_matrix(a, "A")?;
    let (u, d, v) = snf(a);
    Ok(Certificate { l: integer_inverse(&u)?, r: integer_inverse(&v)?, u, v, d })
}

/// Checks by integer identities only (no determinant). Returns the diagonal.
pub fn verify_certificate(a: &IMat, c: &Certificate) -> Result<Vec<Z>, Refusal> {
    cb::check_int_matrix(a, "A")?;
    let (m, n) = (a.len(), a[0].len());
    for (name, mat, shape) in
        [("U", &c.u, (m, m)), ("L", &c.l, (m, m)), ("V", &c.v, (n, n)), ("R", &c.r, (n, n)), ("D", &c.d, (m, n))]
    {
        cb::check_int_matrix(mat, name)?;
        if (mat.len(), mat[0].len()) != shape {
            return refuse(format!("{name}: wrong shape"));
        }
    }
    if mat_mul(&mat_mul(&c.u, a), &c.v) != c.d {
        return refuse("U A V != D");
    }
    if mat_mul(&c.l, &c.u) != cb::identity(m) {
        return refuse("L U != I: U has no supplied integer inverse");
    }
    if mat_mul(&c.v, &c.r) != cb::identity(n) {
        return refuse("V R != I: V has no supplied integer inverse");
    }
    if (0..m).any(|i| (0..n).any(|j| i != j && !c.d[i][j].is_zero())) {
        return refuse("D is not diagonal");
    }
    let ds: Vec<Z> = (0..m.min(n)).map(|i| c.d[i][i].clone()).collect();
    if ds.iter().any(|d| d.is_negative()) {
        return refuse("D has a negative entry");
    }
    let nz: Vec<Z> = ds.iter().filter(|d| !d.is_zero()).cloned().collect();
    let mut padded = nz.clone();
    padded.resize(ds.len(), Z::zero());
    if ds != padded || nz.windows(2).any(|w| !w[1].mod_floor(&w[0]).is_zero()) {
        return refuse("D breaks the divisibility chain");
    }
    Ok(ds)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Membership {
    Member { preimage: Vec<Z> },
    NonMember { row: Vec<Z>, modulus: Z },
}

impl Membership {
    pub fn is_member(&self) -> bool {
        matches!(self, Membership::Member { .. })
    }
}

/// The cokernel criterion: z in im A iff d_i | (U z)_i for each row (d_i = 0 past the
/// diagonal). Returns a replayed preimage or a re-checked cocycle witness.
pub fn image_membership(a: &IMat, cert: &Certificate, zc: &[Z]) -> Result<Membership, Refusal> {
    let ds = verify_certificate(a, cert)?;
    let (m, n) = (a.len(), a[0].len());
    cb::check_int_vec(zc, "z", m)?;
    let uz = mat_vec(&cert.u, zc);
    let mut y = vec![Z::zero(); n];
    for i in 0..m {
        let d = if i < ds.len() { ds[i].clone() } else { Z::zero() };
        if (d.is_zero() && !uz[i].is_zero()) || (!d.is_zero() && !uz[i].mod_floor(&d).is_zero()) {
            cb::verify_cocycle_witness(a, zc, &cert.u[i], &d)?;
            return Ok(Membership::NonMember { row: cert.u[i].clone(), modulus: d });
        }
        if !d.is_zero() {
            y[i] = &uz[i] / &d;
        }
    }
    let x = mat_vec(&cert.v, &y);
    cb::verify_preimage(a, zc, &x)?;
    Ok(Membership::Member { preimage: x })
}

// ---------------------------------------------------------------- rank certificates over Q
fn check_frac_matrix(m: &QMat, name: &str) -> Result<(), Refusal> {
    if m.is_empty() {
        return refuse(format!("{name}: not a nonempty matrix"));
    }
    if m.iter().any(|r| r.len() != m[0].len()) {
        return refuse(format!("{name}: ragged rows"));
    }
    Ok(())
}

pub fn transpose<T: Clone>(a: &[Vec<T>]) -> Vec<Vec<T>> {
    let cols = if a.is_empty() { 0 } else { a[0].len() };
    (0..cols).map(|j| a.iter().map(|r| r[j].clone()).collect()).collect()
}

/// M = U V with L U = I_r and V R = I_r. Rank 0 has r = 0 and empty factors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RankCertificate {
    pub r: usize,
    pub u: QMat,
    pub v: QMat,
    pub l: QMat,
    pub rr: QMat,
}

/// M = C F with C the pivot columns and F the nonzero rows of the reduced row echelon
/// form; L = (C^T C)^-1 C^T and R = F^T (F F^T)^-1. Rank 0 gives r = 0 and no factors.
pub fn emit_rank_certificate(m_in: &QMat) -> Result<RankCertificate, Refusal> {
    check_frac_matrix(m_in, "M")?;
    let (m, n) = (m_in.len(), m_in[0].len());
    let mut x = m_in.clone();
    let mut piv = Vec::new();
    let mut r = 0;
    for c in 0..n {
        let p = match (r..m).find(|&i| !x[i][c].is_zero()) {
            Some(p) => p,
            None => continue,
        };
        x.swap(r, p);
        let lead = x[r][c].clone();
        for v in x[r].iter_mut() {
            *v = &*v / &lead;
        }
        let pivot = x[r].clone();
        for i in 0..m {
            if i != r && !x[i][c].is_zero() {
                let f = x[i][c].clone();
                for (a, b) in x[i].iter_mut().zip(&pivot) {
                    *a = &*a - &f * b;
                }
            }
        }
        piv.push(c);
        r += 1;
    }
    if r == 0 {
        return Ok(RankCertificate { r: 0, u: vec![], v: vec![], l: vec![], rr: vec![] });
    }
    let c: QMat = (0..m).map(|i| piv.iter().map(|&j| m_in[i][j].clone()).collect()).collect();
    let f: QMat = x[..r].to_vec();
    let (ct, ft) = (transpose(&c), transpose(&f));
    let l = mat_mul(&inverse_exact(&mat_mul(&ct, &c))?, &ct);
    let rr = mat_mul(&ft, &inverse_exact(&mat_mul(&f, &ft))?);
    Ok(RankCertificate { r, u: c, v: f, l, rr })
}

/// Accept iff M = U V, L U = I_r, V R = I_r with the declared shapes. Returns r.
pub fn verify_rank_certificate(m_in: &QMat, c: &RankCertificate) -> Result<usize, Refusal> {
    check_frac_matrix(m_in, "M")?;
    let (m, n) = (m_in.len(), m_in[0].len());
    let r = c.r;
    if r > m.min(n) {
        return refuse("rank dimension out of range");
    }
    if r == 0 {
        if m_in.iter().any(|row| row.iter().any(|x| !x.is_zero())) {
            return refuse("r = 0 but M != 0");
        }
        return Ok(0);
    }
    for (nm, x, shape) in [("U", &c.u, (m, r)), ("V", &c.v, (r, n)), ("L", &c.l, (r, m)), ("R", &c.rr, (n, r))] {
        check_frac_matrix(x, nm)?;
        if (x.len(), x[0].len()) != shape {
            return refuse(format!("{nm}: wrong shape"));
        }
    }
    let id: QMat = (0..r).map(|i| (0..r).map(|j| if i == j { Q::one() } else { Q::zero() }).collect()).collect();
    if mat_mul(&c.u, &c.v) != *m_in {
        return refuse("M != U V");
    }
    if mat_mul(&c.l, &c.u) != id {
        return refuse("L U != I_r");
    }
    if mat_mul(&c.v, &c.rr) != id {
        return refuse("V R != I_r");
    }
    Ok(r)
}

// ---------------------------------------------------------------- GF(2)
pub type M2 = Vec<Vec<u8>>;

/// Entrywise reduction mod 2.
pub fn mod2(m: &IMat) -> M2 {
    m.iter().map(|r| r.iter().map(|x| x.is_odd() as u8).collect()).collect()
}

/// Rank over GF(2) of a 0/1 matrix.
pub fn rank2_bits(m: &M2) -> usize {
    let mut rows = m.clone();
    let cols = rows.iter().map(|r| r.len()).max().unwrap_or(0);
    let mut rank = 0;
    for c in 0..cols {
        let p = match (rank..rows.len()).find(|&i| rows[i].get(c) == Some(&1)) {
            Some(p) => p,
            None => continue,
        };
        rows.swap(rank, p);
        let pivot = rows[rank].clone();
        for i in rank + 1..rows.len() {
            if rows[i][c] == 1 {
                for (a, b) in rows[i].iter_mut().zip(&pivot) {
                    *a ^= b;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Rank over GF(2) of an integer matrix.
pub fn rank2(m: &IMat) -> usize {
    rank2_bits(&mod2(m))
}

/// Basis (0/1 vectors of length n) of {x : M x = 0 mod 2}.
pub fn nullspace2(m: &M2, n: usize) -> M2 {
    let mut r = m.clone();
    let mut piv = Vec::new();
    let mut k = 0;
    for c in 0..n {
        let p = match (k..r.len()).find(|&i| r[i][c] == 1) {
            Some(p) => p,
            None => continue,
        };
        r.swap(k, p);
        let pivot = r[k].clone();
        for i in 0..r.len() {
            if i != k && r[i][c] == 1 {
                for (a, b) in r[i].iter_mut().zip(&pivot) {
                    *a ^= b;
                }
            }
        }
        piv.push(c);
        k += 1;
    }
    let mut basis = Vec::new();
    for f in (0..n).filter(|c| !piv.contains(c)) {
        let mut x = vec![0u8; n];
        x[f] = 1;
        for (i, &c) in piv.iter().enumerate() {
            x[c] = r[i][f];
        }
        basis.push(x);
    }
    basis
}

// ---------------------------------------------------------------- complexes
/// Cell counts and boundary matrices: `ds[k-1]` is d_k, of shape n_(k-1) x n_k.
pub type Complex = (Vec<usize>, Vec<IMat>);

/// Cell counts and integer boundary matrices of the simplicial complex generated by `facets`.
pub fn simplicial(facets: &[Vec<usize>]) -> Complex {
    let mut faces: BTreeSet<Vec<usize>> = BTreeSet::new();
    for f in facets {
        let mut f = f.clone();
        f.sort();
        for k in 1..=f.len() {
            for idx in cb::combinations(f.len(), k) {
                faces.insert(idx.iter().map(|&i| f[i]).collect());
            }
        }
    }
    let top = faces.iter().map(|f| f.len()).max().unwrap_or(1) - 1;
    let cells: Vec<Vec<Vec<usize>>> =
        (0..=top).map(|k| faces.iter().filter(|s| s.len() == k + 1).cloned().collect()).collect();
    let mut ds = Vec::new();
    for k in 1..=top {
        let mut d = vec![vec![Z::zero(); cells[k].len()]; cells[k - 1].len()];
        for (j, s) in cells[k].iter().enumerate() {
            for t in 0..s.len() {
                let mut face = s.clone();
                face.remove(t);
                let i = cells[k - 1].iter().position(|c| *c == face).expect("face of a cell is a cell");
                d[i][j] += if t % 2 == 0 { 1 } else { -1 };
            }
        }
        ds.push(d);
    }
    (cells.iter().map(|c| c.len()).collect(), ds)
}

/// The nonzero invariant factors of M, from an emitted and re-verified certificate.
pub fn factors(m: &IMat) -> Result<Vec<Z>, Refusal> {
    if m.is_empty() || m[0].is_empty() || m.iter().all(|r| r.iter().all(|x| x.is_zero())) {
        return Ok(vec![]);
    }
    let cert = emit_certificate(m)?;
    Ok(verify_certificate(m, &cert)?.into_iter().filter(|d| !d.is_zero()).collect())
}

/// Per degree: (free rank, torsion coefficients > 1).
pub type Homology = Vec<(usize, Vec<Z>)>;

pub fn integral_homology(dims: &[usize], ds: &[IMat]) -> Result<Homology, Refusal> {
    let mut out = Vec::new();
    for k in 0..dims.len() {
        let below = if k >= 1 { factors(&ds[k - 1])?.len() } else { 0 };
        let above = if k < ds.len() { factors(&ds[k])? } else { vec![] };
        if below + above.len() > dims[k] {
            return refuse("ranks exceed the number of cells");
        }
        out.push((dims[k] - below - above.len(), above.into_iter().filter(|d| *d > Z::one()).collect()));
    }
    Ok(out)
}

/// dim H^k(F2) = n_k - rank2(d_(k+1)) - rank2(d_k). Negative values cannot occur for a
/// complex; they are reported as i64 so a broken input is visible rather than wrapped.
pub fn f2_dims(dims: &[usize], ds: &[IMat]) -> Vec<i64> {
    let r: Vec<usize> = ds.iter().map(|d| if !d.is_empty() && !d[0].is_empty() { rank2(d) } else { 0 }).collect();
    (0..dims.len())
        .map(|k| {
            dims[k] as i64 - (if k < ds.len() { r[k] as i64 } else { 0 }) - (if k >= 1 { r[k - 1] as i64 } else { 0 })
        })
        .collect()
}

/// rank H_k + t_k + t_(k-1), with t_k the number of even torsion coefficients of H_k.
pub fn uct_dims(dims: &[usize], ds: &[IMat]) -> Result<Vec<i64>, Refusal> {
    let h = integral_homology(dims, ds)?;
    let t: Vec<usize> = h.iter().map(|(_, tors)| tors.iter().filter(|d| d.is_even()).count()).collect();
    Ok((0..dims.len()).map(|k| (h[k].0 + t[k] + if k > 0 { t[k - 1] } else { 0 }) as i64).collect())
}

pub const SURFACE_NAMES: [&str; 7] =
    ["circle", "disk", "sphere", "octahedron", "torus", "projective plane", "Mobius band"];

/// Facets of the named simplicial complex.
pub fn surface(name: &str) -> Option<Vec<Vec<usize>>> {
    let v = |rows: &[&[usize]]| rows.iter().map(|r| r.to_vec()).collect::<Vec<_>>();
    Some(match name {
        "circle" => v(&[&[0, 1], &[1, 2], &[0, 2]]),
        "disk" => v(&[&[0, 1, 2]]),
        "sphere" => v(&[&[0, 1, 2], &[0, 1, 3], &[0, 2, 3], &[1, 2, 3]]),
        "octahedron" => {
            let mut out = Vec::new();
            for a in [0, 1] {
                for b in [2, 3] {
                    for c in [4, 5] {
                        out.push(vec![a, b, c]);
                    }
                }
            }
            out
        }
        "torus" => (0..7usize)
            .flat_map(|i| [vec![i, (i + 1) % 7, (i + 3) % 7], vec![i, (i + 2) % 7, (i + 3) % 7]])
            .collect(),
        "projective plane" => v(&[
            &[0, 1, 2],
            &[0, 2, 3],
            &[0, 3, 4],
            &[0, 4, 5],
            &[0, 1, 5],
            &[1, 2, 4],
            &[2, 3, 5],
            &[1, 3, 4],
            &[2, 4, 5],
            &[1, 3, 5],
        ]),
        "Mobius band" => (0..5usize).map(|i| vec![i, (i + 1) % 5, (i + 2) % 5]).collect(),
        _ => return None,
    })
}

/// Expected dim H^k(F2) of the named simplicial complexes.
pub const F2_TABLE: [(&str, &[i64]); 7] = [
    ("circle", &[1, 1]),
    ("disk", &[1, 0, 0]),
    ("sphere", &[1, 0, 1]),
    ("octahedron", &[1, 0, 1]),
    ("torus", &[1, 2, 1]),
    ("projective plane", &[1, 1, 1]),
    ("Mobius band", &[1, 1, 0]),
];

/// Expected (dim Z^1, dim B^1, dim H^1) over F2.
pub const COUNT_TABLE: [(&str, (usize, usize, usize)); 7] = [
    ("torus", (8, 6, 2)),
    ("projective plane", (6, 5, 1)),
    ("Mobius band", (5, 4, 1)),
    ("octahedron", (5, 5, 0)),
    ("sphere", (3, 3, 0)),
    ("circle", (3, 2, 1)),
    ("disk", (2, 2, 0)),
];

pub const CELL_NAMES: [&str; 5] =
    ["projective plane cell", "Klein bottle cell", "torus cell", "degree-3 face", "degree-4 face"];

/// One-vertex cell complexes: (dims, [d1, d2]).
pub fn cell(name: &str) -> Option<Complex> {
    Some(match name {
        "projective plane cell" => (vec![1, 1, 1], vec![cb::imat(&[[0]]), cb::imat(&[[2]])]),
        "Klein bottle cell" => (vec![1, 2, 1], vec![cb::imat(&[[0, 0]]), cb::imat(&[[0], [2]])]),
        "torus cell" => (vec![1, 2, 1], vec![cb::imat(&[[0, 0]]), cb::imat(&[[0], [0]])]),
        "degree-3 face" => (vec![1, 1, 1], vec![cb::imat(&[[0]]), cb::imat(&[[3]])]),
        "degree-4 face" => (vec![1, 1, 1], vec![cb::imat(&[[0]]), cb::imat(&[[4]])]),
        _ => return None,
    })
}

/// Expected integral homology of the cell complexes, as (free rank, torsion) per degree.
pub fn cell_homology(name: &str) -> Option<Homology> {
    let h = |rows: &[(usize, &[i64])]| rows.iter().map(|(f, t)| (*f, cb::ivec(t))).collect::<Homology>();
    Some(match name {
        "projective plane cell" => h(&[(1, &[]), (0, &[2]), (0, &[])]),
        "Klein bottle cell" => h(&[(1, &[]), (1, &[2]), (0, &[])]),
        "torus cell" => h(&[(1, &[]), (2, &[]), (1, &[])]),
        "degree-3 face" => h(&[(1, &[]), (0, &[3]), (0, &[])]),
        "degree-4 face" => h(&[(1, &[]), (0, &[4]), (0, &[])]),
        _ => return None,
    })
}

pub const CELL_F2: [(&str, &[i64]); 5] = [
    ("projective plane cell", &[1, 1, 1]),
    ("Klein bottle cell", &[1, 2, 1]),
    ("torus cell", &[1, 2, 1]),
    ("degree-3 face", &[1, 0, 0]),
    ("degree-4 face", &[1, 1, 1]),
];

pub fn complex_data(name: &str) -> Result<Complex, Refusal> {
    if let Some(c) = cell(name) {
        return Ok(c);
    }
    match surface(name) {
        Some(f) => Ok(simplicial(&f)),
        None => refuse(format!("unknown complex {name}")),
    }
}

// ---------------------------------------------------------------- Bockstein
/// Lift the 0/1 cochain c of degree k, apply the integral coboundary d_(k+1)^T, halve,
/// reduce mod 2. Refusal when c is not a mod-2 cocycle.
pub fn bockstein(ds: &[IMat], k: usize, c: &[u8]) -> Result<Vec<u8>, Refusal> {
    let d = match ds.get(k) {
        Some(d) => d,
        None => return refuse("Bockstein needs degree k + 1 in the complex"),
    };
    if c.len() != d.len() {
        return refuse("cochain: wrong length");
    }
    let lift: Vec<Z> = c.iter().map(|&x| Z::from(x)).collect();
    let cob = vec_mat(&lift, d); // (delta c)_j = sum_i c_i d[i][j]
    if cob.iter().any(|x| x.is_odd()) {
        return refuse("not a mod-2 cocycle");
    }
    let two = Z::from(2);
    Ok(cob.iter().map(|x| x.div_floor(&two).is_odd() as u8).collect())
}

/// Rank of beta : H^k(F2) -> H^(k+1)(F2), with B^(k+1) spanned by d_(k+1)^T applied to
/// the unit cochains.
pub fn bockstein_rank(dims: &[usize], ds: &[IMat], k: usize) -> Result<usize, Refusal> {
    if k + 1 >= dims.len() || k >= ds.len() {
        return refuse("Bockstein needs degree k + 1 in the complex");
    }
    let zs = nullspace2(&mod2(&transpose(&ds[k])), dims[k]);
    let bn = mod2(&ds[k]); // row i is the coboundary of the unit cochain e_i
    let mut all = bn.clone();
    for c in &zs {
        all.push(bockstein(ds, k, c)?);
    }
    if dims[k + 1] == 0 {
        return Ok(0);
    }
    Ok(rank2_bits(&all) - rank2_bits(&bn))
}

// ---------------------------------------------------------------- flat Z/n classes
/// A face as signed edge steps (edge index, multiplicity).
pub type Face = Vec<(usize, i64)>;

/// n^(z - r) * prod gcd(d_i, n) with z off-tree edges and d_i the invariant factors of
/// the face-boundary matrix in off-tree coordinates.
pub fn flat_count_formula(v: usize, edges: &[(usize, usize)], faces: &[Face], n: i64) -> Result<Z, Refusal> {
    if n < 1 {
        return refuse("group order must be a positive int");
    }
    let mut parent: Vec<usize> = (0..v).collect();
    fn find(parent: &mut [usize], mut a: usize) -> usize {
        while parent[a] != a {
            parent[a] = parent[parent[a]];
            a = parent[a];
        }
        a
    }
    let mut off = Vec::new();
    for (e, &(s, t)) in edges.iter().enumerate() {
        let (a, b) = (find(&mut parent, s), find(&mut parent, t));
        if a == b {
            off.push(e);
        } else {
            parent[a] = b;
        }
    }
    let mut m = vec![vec![Z::zero(); off.len()]; faces.len()];
    for (f, steps) in faces.iter().enumerate() {
        for &(e, sgn) in steps {
            if let Some(col) = off.iter().position(|&x| x == e) {
                m[f][col] += sgn;
            }
        }
    }
    let fs = if !faces.is_empty() && !off.is_empty() { factors(&m)? } else { vec![] };
    let nz = Z::from(n);
    let mut count = Z::one();
    for _ in 0..off.len() - fs.len() {
        count *= &nz;
    }
    for d in &fs {
        count *= d.gcd(&nz);
    }
    Ok(count)
}

/// Gauge orbits of flat Z/n edge assignments, by enumeration of all n^E assignments and
/// all n^V gauges (shares no code with the formula).
pub fn flat_count_brute(v: usize, edges: &[(usize, usize)], faces: &[Face], n: i64) -> usize {
    fn tuples(n: i64, len: usize) -> Vec<Vec<i64>> {
        let mut out = vec![vec![]];
        for _ in 0..len {
            out = out
                .into_iter()
                .flat_map(|t: Vec<i64>| {
                    (0..n).map(move |x| {
                        let mut u = t.clone();
                        u.push(x);
                        u
                    })
                })
                .collect();
        }
        out
    }
    let gauges = tuples(n, v);
    let mut seen: HashSet<Vec<i64>> = HashSet::new();
    let mut classes = 0;
    for a in tuples(n, edges.len()) {
        if seen.contains(&a) {
            continue;
        }
        if !faces.iter().all(|f| f.iter().map(|&(e, s)| s * a[e]).sum::<i64>().rem_euclid(n) == 0) {
            continue;
        }
        classes += 1;
        for g in &gauges {
            seen.insert(edges.iter().enumerate().map(|(e, &(s, t))| (a[e] + g[t] - g[s]).rem_euclid(n)).collect());
        }
    }
    classes
}

pub struct FlatCase {
    pub name: &'static str,
    pub v: usize,
    pub edges: Vec<(usize, usize)>,
    pub faces: Vec<Face>,
    /// The closed form of the class count as a function of the group order.
    pub closed: fn(i64) -> i64,
}

pub fn flat_cases() -> Vec<FlatCase> {
    fn g(a: i64, n: i64) -> i64 {
        a.gcd(&n)
    }
    let torus_faces: Vec<Face> = (0..2usize)
        .flat_map(|r| {
            (0..2usize).map(move |c| {
                vec![(2 * r + c, 1), (4 + 2 * r + (c + 1) % 2, 1), (2 * ((r + 1) % 2) + c, -1), (4 + 2 * r + c, -1)]
            })
        })
        .collect();
    vec![
        FlatCase { name: "path", v: 3, edges: vec![(0, 1), (1, 2)], faces: vec![], closed: |_| 1 },
        FlatCase { name: "triangle graph", v: 3, edges: vec![(0, 1), (1, 2), (2, 0)], faces: vec![], closed: |n| n },
        FlatCase {
            name: "theta graph",
            v: 4,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)],
            faces: vec![],
            closed: |n| n * n,
        },
        FlatCase {
            name: "two triangles",
            v: 6,
            edges: vec![(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)],
            faces: vec![],
            closed: |n| n * n,
        },
        FlatCase {
            name: "disk",
            v: 3,
            edges: vec![(0, 1), (1, 2), (2, 0)],
            faces: vec![vec![(0, 1), (1, 1), (2, 1)]],
            closed: |_| 1,
        },
        FlatCase {
            name: "sphere",
            v: 4,
            edges: vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
            faces: vec![
                vec![(0, 1), (3, 1), (1, -1)],
                vec![(0, 1), (4, 1), (2, -1)],
                vec![(1, 1), (5, 1), (2, -1)],
                vec![(3, 1), (5, 1), (4, -1)],
            ],
            closed: |_| 1,
        },
        FlatCase {
            name: "torus 2x2",
            v: 4,
            edges: vec![(0, 1), (1, 0), (2, 3), (3, 2), (0, 2), (1, 3), (2, 0), (3, 1)],
            faces: torus_faces,
            closed: |n| n * n,
        },
        FlatCase {
            name: "torus cell",
            v: 3,
            edges: vec![(0, 1), (1, 0), (0, 2), (2, 0)],
            faces: vec![vec![(0, 1), (1, 1), (2, 1), (3, 1), (1, -1), (0, -1), (3, -1), (2, -1)]],
            closed: |n| n * n,
        },
        FlatCase {
            name: "projective plane cell",
            v: 1,
            edges: vec![(0, 0)],
            faces: vec![vec![(0, 1), (0, 1)]],
            closed: |n| g(2, n),
        },
        FlatCase {
            name: "Klein bottle cell",
            v: 2,
            edges: vec![(0, 0), (0, 1), (1, 0)],
            faces: vec![vec![(0, 1), (1, 1), (2, 1), (0, -1), (1, 1), (2, 1)]],
            closed: |n| n * g(2, n),
        },
        FlatCase { name: "degree-3 face", v: 1, edges: vec![(0, 0)], faces: vec![vec![(0, 3)]], closed: |n| g(3, n) },
        FlatCase { name: "degree-4 face", v: 1, edges: vec![(0, 0)], faces: vec![vec![(0, 4)]], closed: |n| g(4, n) },
    ]
}

// ---------------------------------------------------------------- observer soundness
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Soundness {
    pub sound: bool,
    pub rank_d: usize,
    pub rank_qd: usize,
    /// Present exactly when unsound: v with D v != 0 and Q D v = 0, re-checked.
    pub witness: Option<Vec<Q>>,
}

/// Sound iff rank(Q D) = rank(D) over Q; when unsound, a witness v with D v != 0 and
/// Q D v = 0 from the basis of ker(Q D).
pub fn observer_soundness(d: &QMat, qm: &QMat) -> Result<Soundness, Refusal> {
    check_frac_matrix(d, "D")?;
    check_frac_matrix(qm, "Q")?;
    if qm[0].len() != d.len() {
        return refuse("Q columns != D rows");
    }
    let qd = mat_mul(qm, d);
    let (rd, rqd) = (rank_exact(d), rank_exact(&qd));
    if rd == rqd {
        return Ok(Soundness { sound: true, rank_d: rd, rank_qd: rqd, witness: None });
    }
    let n = d[0].len();
    for f in 0..n {
        // free columns of QD give a kernel basis; solve_exact sets other free variables to 0
        let col: Vec<Q> = qd.iter().map(|row| -row[f].clone()).collect();
        let rest: QMat =
            qd.iter().map(|row| (0..n).map(|j| if j != f { row[j].clone() } else { Q::zero() }).collect()).collect();
        let mut x = match solve_exact(&rest, &col) {
            Some(x) => x,
            None => continue,
        };
        x[f] = Q::one();
        if qd.iter().any(|r| !dot(r, &x).is_zero()) {
            continue;
        }
        if d.iter().any(|r| !dot(r, &x).is_zero()) {
            verify_unsoundness_witness(d, qm, &x)?;
            return Ok(Soundness { sound: false, rank_d: rd, rank_qd: rqd, witness: Some(x) });
        }
    }
    refuse("ranks differ but no kernel basis vector of QD lies outside ker D")
}

/// D v != 0 and Q (D v) = 0, without forming Q D.
pub fn verify_unsoundness_witness(d: &QMat, qm: &QMat, v: &[Q]) -> Result<(), Refusal> {
    check_frac_matrix(d, "D")?;
    check_frac_matrix(qm, "Q")?;
    if v.len() != d[0].len() || qm[0].len() != d.len() {
        return refuse("witness: wrong length or inexact entry");
    }
    let dv: Vec<Q> = d.iter().map(|r| dot(r, v)).collect();
    if dv.iter().all(|x| x.is_zero()) {
        return refuse("forged witness: D v = 0");
    }
    if qm.iter().any(|r| !dot(r, &dv).is_zero()) {
        return refuse("forged witness: Q D v != 0");
    }
    Ok(())
}

/// Rank of a 2-row integer matrix from its entries and 2 x 2 minors.
fn rank_by_minors_2(m: &[Vec<i64>]) -> usize {
    if m.iter().all(|r| r.iter().all(|&x| x == 0)) {
        return 0;
    }
    let c = m[0].len();
    let any_minor = (0..c).any(|i| (i + 1..c).any(|j| m[0][i] * m[1][j] - m[0][j] * m[1][i] != 0));
    if any_minor {
        2
    } else {
        1
    }
}

/// im D meets ker Q nontrivially (D is 2 x 3, Q is 1 x 2), by minors only.
fn oracle_unsound(d: &[Vec<i64>], qrow: &[i64]) -> bool {
    if qrow.iter().all(|&x| x == 0) {
        return d.iter().any(|r| r.iter().any(|&x| x != 0));
    }
    let k = [-qrow[1], qrow[0]];
    let mut aug = d.to_vec();
    aug[0].push(k[0]);
    aug[1].push(k[1]);
    rank_by_minors_2(&aug) == rank_by_minors_2(d)
}

// ---------------------------------------------------------------- cases
/// All tuples over {-1, 0, 1} of the given length, last coordinate fastest.
fn ternary(len: usize) -> Vec<Vec<i64>> {
    let mut out = vec![vec![]];
    for _ in 0..len {
        out = out
            .into_iter()
            .flat_map(|t: Vec<i64>| {
                [-1i64, 0, 1].into_iter().map(move |x| {
                    let mut u = t.clone();
                    u.push(x);
                    u
                })
            })
            .collect();
    }
    out
}

/// The invariant factors of a 2 x 3 integer matrix from its determinantal divisors.
fn expected_2x3(e: &[i64]) -> Vec<Z> {
    let d1 = e.iter().fold(0i64, |g, &x| g.gcd(&x));
    let minors = [e[0] * e[4] - e[1] * e[3], e[0] * e[5] - e[2] * e[3], e[1] * e[5] - e[2] * e[4]];
    let g2 = minors.iter().fold(0i64, |g, &x| g.gcd(&x));
    if d1 == 0 {
        vec![]
    } else if g2 == 0 {
        vec![Z::from(d1)]
    } else {
        vec![Z::from(d1), Z::from(g2 / d1)]
    }
}

fn rf<T>(r: Result<T, Refusal>) -> Result<T, String> {
    r.map_err(|e| format!("Refusal: {e}"))
}

/// Python `str` of a homology list: `[(1, []), (0, [2]), (0, [])]`.
pub fn homology_str(h: &Homology) -> String {
    let items: Vec<String> = h.iter().map(|(f, t)| format!("({}, {})", f, py_int_list(t))).collect();
    format!("[{}]", items.join(", "))
}

/// Row i of a 0/1 matrix as a bit mask over its columns (at most 64 columns).
fn row_masks(m: &IMat) -> Vec<u64> {
    m.iter().map(|r| r.iter().enumerate().fold(0u64, |acc, (j, x)| acc | ((x.is_odd() as u64) << j))).collect()
}

/// (s . M) mod 2 as a column mask, for s given as a bit mask over the rows.
fn xor_image(masks: &[u64], s: u64) -> u64 {
    masks.iter().enumerate().fold(0u64, |acc, (i, m)| if (s >> i) & 1 == 1 { acc ^ m } else { acc })
}

type ValidCase = (&'static str, fn() -> Result<String, String>);
type RefusalCase = (&'static str, fn() -> Result<(), Refusal>);

fn case_grid() -> Result<String, String> {
    for e in ternary(6) {
        let a = cb::imat(&[&e[..3], &e[3..]]);
        let cert = rf(emit_certificate(&a))?;
        let ds: Vec<Z> = rf(verify_certificate(&a, &cert))?.into_iter().filter(|d| !d.is_zero()).collect();
        let want = expected_2x3(&e);
        if ds != want {
            return Err(format!(
                "Refusal: {:?}: {} != determinantal divisors {}",
                e,
                py_int_list(&ds),
                py_int_list(&want)
            ));
        }
        rf(verify_snf(&a, &cert.u, &cert.d, &cert.v))?;
    }
    Ok("729 matrices: factors = determinantal divisors, L U = V R = I".into())
}

fn case_fixtures() -> Result<String, String> {
    let tri = cb::imat(&[[-1, 0, 1], [1, -1, 0], [0, 1, -1]]);
    let got = [
        rf(factors(&cb::imat(&[[2, 0], [0, 3]])))?,
        rf(factors(&cb::imat(&[[2, 4], [6, 8]])))?,
        rf(factors(&tri))?,
    ];
    ensure(got[0] == cb::ivec(&[1, 6]) && got[1] == cb::ivec(&[2, 4]) && got[2] == cb::ivec(&[1, 1]), || {
        format!("{got:?}")
    })?;
    Ok(format!(
        "diag(2,3) -> {}, [[2,4],[6,8]] -> {}, triangle incidence -> {}",
        py_int_list(&got[0]),
        py_int_list(&got[1]),
        py_int_list(&got[2])
    ))
}

fn case_rp2_membership() -> Result<String, String> {
    let (_, d2, zc) = cb::rp2_data();
    let cert = rf(emit_certificate(&d2))?;
    let r = rf(image_membership(&d2, &cert, &zc))?;
    let z2: Vec<Z> = zc.iter().map(|x| x * 2).collect();
    let r2 = rf(image_membership(&d2, &cert, &z2))?;
    let mod2_row = matches!(&r, Membership::NonMember { modulus, .. } if *modulus == Z::from(2));
    ensure(mod2_row && r2.is_member(), || format!("{r:?} {r2:?}"))?;
    let ds: Vec<Z> = rf(verify_certificate(&d2, &cert))?.into_iter().filter(|d| !d.is_zero()).collect();
    let mut want = cb::ivec(&[1; 9]);
    want.push(Z::from(2));
    ensure(ds == want, || py_int_list(&ds))?;
    Ok("factors 1x9, 2; z refused with a mod-2 row, 2z replayed".into())
}

fn case_cells() -> Result<String, String> {
    let mut out = Vec::new();
    for name in CELL_NAMES {
        let (dims, ds) = rf(complex_data(name))?;
        let h = rf(integral_homology(&dims, &ds))?;
        ensure(Some(&h) == cell_homology(name).as_ref(), || format!("{name} {}", homology_str(&h)))?;
        out.push(format!("{name} {}", homology_str(&h)));
    }
    Ok(out.join("; "))
}

fn case_surfaces() -> Result<String, String> {
    let (dims, ds) = rf(complex_data("projective plane"))?;
    let h = rf(integral_homology(&dims, &ds))?;
    let (dims, ds) = rf(complex_data("torus"))?;
    let t = rf(integral_homology(&dims, &ds))?;
    ensure(
        Some(&h) == cell_homology("projective plane cell").as_ref() && Some(&t) == cell_homology("torus cell").as_ref(),
        || format!("{} {}", homology_str(&h), homology_str(&t)),
    )?;
    Ok(format!("RP^2 {}; torus {}", homology_str(&h), homology_str(&t)))
}

fn case_uct() -> Result<String, String> {
    let table: Vec<(&str, &[i64])> = F2_TABLE.iter().chain(CELL_F2.iter()).cloned().collect();
    for (name, want) in &table {
        let (dims, ds) = rf(complex_data(name))?;
        let (a, b) = (f2_dims(&dims, &ds), rf(uct_dims(&dims, &ds))?);
        if !(a == b && a.as_slice() == *want) {
            return Err(format!("Refusal: {name}: GF(2) {a:?}, UCT {b:?}, table {want:?}"));
        }
    }
    Ok(format!("{} complexes: GF(2) dims = rank H_k + t_k + t_(k-1) = table", table.len()))
}

fn case_counts() -> Result<String, String> {
    let mut out = Vec::new();
    for (name, (zx, bx, hx)) in COUNT_TABLE {
        let (dims, ds) = rf(complex_data(name))?;
        let e = dims[1];
        let zr = e - if ds.len() > 1 { rank2(&ds[1]) } else { 0 };
        let br = rank2(&ds[0]);
        ensure(zr >= br && (zr, br, zr - br) == (zx, bx, hx), || format!("{name} {zr} {br}"))?;
        if e <= 15 {
            let zc = if ds.len() > 1 {
                let masks = row_masks(&ds[1]);
                (0..1u64 << e).filter(|&s| xor_image(&masks, s) == 0).count()
            } else {
                1usize << e
            };
            let masks = row_masks(&ds[0]);
            let bc = (0..1u64 << dims[0]).map(|g| xor_image(&masks, g)).collect::<HashSet<u64>>().len();
            ensure((zc, bc) == (1 << zx, 1 << bx), || format!("{name} {zc} {bc}"))?;
        }
        out.push(format!("{name} ({zx}, {bx}, {hx})"));
    }
    Ok(out.join("; ") + " (brute force where E <= 15)")
}

fn case_even_weight() -> Result<String, String> {
    for name in ["sphere", "octahedron", "projective plane", "torus"] {
        let (dims, ds) = rf(complex_data(name))?;
        let d2 = &ds[1];
        // every edge lies on exactly two faces
        let two = Z::from(2);
        ensure(d2.iter().all(|row| row.iter().fold(Z::zero(), |s, x| s + x.abs()) == two), || name.to_string())?;
        if dims[1] <= 15 {
            let masks = row_masks(d2);
            let images: HashSet<u64> = (0..1u64 << dims[1]).map(|s| xor_image(&masks, s)).collect();
            for w in 0..1u64 << dims[2] {
                ensure(images.contains(&w) == (w.count_ones() % 2 == 0), || format!("{name} {w:b}"))?;
            }
        }
    }
    Ok("closed surfaces: delta s = w solvable iff w has even weight (sphere, octahedron, RP^2); \
        torus: only the two-faces-per-edge count (21 edges, not enumerated)"
        .into())
}

fn case_torsor() -> Result<String, String> {
    let (dims, ds) = rf(complex_data("projective plane"))?;
    let masks = row_masks(&ds[1]);
    let mut sols: HashMap<u64, usize> = HashMap::new();
    for s in 0..1u64 << dims[1] {
        *sols.entry(xor_image(&masks, s)).or_insert(0) += 1;
    }
    let zc = sols.get(&0).copied().unwrap_or(0);
    ensure(sols.values().all(|&v| v == zc) && zc == 64, || format!("{zc}"))?;
    Ok(format!("RP^2: every solvable w has exactly |Z^1| = {zc} solutions"))
}

fn case_bock() -> Result<String, String> {
    let want: [((&str, usize), usize); 9] = [
        (("projective plane", 1), 1),
        (("projective plane", 0), 0),
        (("torus", 1), 0),
        (("sphere", 1), 0),
        (("projective plane cell", 1), 1),
        (("Klein bottle cell", 1), 1),
        (("torus cell", 1), 0),
        (("degree-4 face", 1), 0),
        (("degree-3 face", 1), 0),
    ];
    for ((name, k), w) in want {
        let (dims, ds) = rf(complex_data(name))?;
        let got = rf(bockstein_rank(&dims, &ds, k))?;
        ensure(got == w, || format!("{name} degree {k}: rank {got}, expected {w}"))?;
    }
    let (dims, ds) = rf(complex_data("projective plane"))?;
    let cocycles = nullspace2(&mod2(&transpose(&ds[1])), dims[1]);
    let bn = mod2(&ds[1]);
    let base_rank = rank2_bits(&bn);
    let with = |row: Vec<u8>| {
        let mut m = bn.clone();
        m.push(row);
        rank2_bits(&m)
    };
    let mut base = None;
    for zc in &cocycles {
        if with(rf(bockstein(&ds, 1, zc))?) > base_rank {
            base = Some(zc.clone());
            break;
        }
    }
    let base = base.ok_or("assertion failed: no cocycle with a nonzero Bockstein class")?;
    let beta_base = rf(bockstein(&ds, 1, &base))?;
    let d1 = mod2(&ds[0]);
    for g in 0..1u64 << dims[0] {
        let mut shift = base.clone();
        for (i, row) in d1.iter().enumerate() {
            if (g >> i) & 1 == 1 {
                for (a, b) in shift.iter_mut().zip(row) {
                    *a ^= b;
                }
            }
        }
        let beta_shift = rf(bockstein(&ds, 1, &shift))?;
        let diff: Vec<u8> = beta_base.iter().zip(&beta_shift).map(|(a, b)| a ^ b).collect();
        ensure(with(diff) == base_rank, || format!("shift {g:b} changes the class"))?;
    }
    Ok("ranks: RP^2 H^1 1, H^0 0, torus 0, Klein cell 1, Z/4 face 0; RP^2 class independent of 64 shifts".into())
}

fn case_flat() -> Result<String, String> {
    let cases = flat_cases();
    for c in &cases {
        for n in 1..7i64 {
            let closed = Z::from((c.closed)(n));
            if rf(flat_count_formula(c.v, &c.edges, &c.faces, n))? != closed {
                return Err(format!("Refusal: {}, Z/{n}: formula != closed form", c.name));
            }
            if n.pow(c.edges.len() as u32) <= 5000
                && Z::from(flat_count_brute(c.v, &c.edges, &c.faces, n)) != closed
            {
                return Err(format!("Refusal: {}, Z/{n}: gauge-orbit count != closed form", c.name));
            }
        }
    }
    Ok(format!("{} complexes, n = 1..6: formula = closed form = gauge orbits (n^E <= 5000)", cases.len()))
}

fn case_rank_certs() -> Result<String, String> {
    let mut rnd = cb::Lcg(3);
    for _ in 0..60 {
        let (m, n) = (rnd.randint(1, 4) as usize, rnd.randint(1, 4) as usize);
        let mut mat: QMat = (0..m)
            .map(|_| {
                (0..n)
                    .map(|_| {
                        let p = rnd.randint(-3, 3);
                        cb::qf(p, rnd.randint(1, 3))
                    })
                    .collect()
            })
            .collect();
        if rnd.randint(0, 9) < 3 && m > 1 {
            mat[m - 1] = mat[0].iter().map(|x| x * cb::q(2)).collect();
        }
        let c = rf(emit_rank_certificate(&mat))?;
        let r = rf(verify_rank_certificate(&mat, &c))?;
        ensure(r == rank_exact(&mat), || format!("{mat:?} {r}"))?;
    }
    Ok("60 pseudo-random rational matrices: M = UV, LU = VR = I_r, r = elimination rank".into())
}

fn case_soundness_grid() -> Result<String, String> {
    let mut bad = 0;
    let mut pairs = 0;
    for e in ternary(6) {
        if e.iter().all(|&x| x == 0) {
            continue;
        }
        let d = vec![e[..3].to_vec(), e[3..].to_vec()];
        let dq = cb::qmat(&d);
        for qrow in ternary(2) {
            let r = rf(observer_soundness(&dq, &cb::qmat(&[&qrow[..]])))?;
            if r.sound == oracle_unsound(&d, &qrow) {
                return Err(format!("Refusal: D={d:?}, Q=[{qrow:?}]: verdict disagrees with the minor oracle"));
            }
            ensure(r.sound != r.witness.is_some(), || "witness present exactly when unsound".into())?;
            bad += (!r.sound) as usize;
            pairs += 1;
        }
    }
    ensure(pairs == 728 * 9, || format!("{pairs} pairs"))?;
    Ok(format!("728 nonzero D x 9 observers: verdict = minor oracle; {bad} unsound with checked witnesses"))
}

fn case_euler() -> Result<String, String> {
    let (dims, ds) = rf(complex_data("projective plane"))?;
    let (r1, r2) = (rank_exact(&cb::to_q(&ds[0])) as i64, rank_exact(&cb::to_q(&ds[1])) as i64);
    let n: Vec<i64> = dims.iter().map(|&x| x as i64).collect();
    let good = [n[0] - r1, n[1] - r1 - r2, n[2] - r2];
    let wrong = [n[0] - r1, n[1] - r1 - (r2 - 1), n[2] - (r2 - 1)];
    let chi = n[0] - n[1] + n[2];
    ensure(good != wrong, || "the two Betti vectors coincide".into())?;
    ensure(good[0] - good[1] + good[2] == chi && wrong[0] - wrong[1] + wrong[2] == chi, || "Euler sums".into())?;
    Ok(format!(
        "Betti {} and the wrong {} both give chi = {chi}: the identity is not evidence",
        py_int_list(&good),
        py_int_list(&wrong)
    ))
}

fn valid_cases() -> Vec<ValidCase> {
    vec![
        ("snf:determinantal_divisor_grid", case_grid),
        ("snf:fixtures", case_fixtures),
        ("snf:rp2_membership", case_rp2_membership),
        ("homology:cells", case_cells),
        ("homology:surfaces", case_surfaces),
        ("uct:f2_from_integral", case_uct),
        ("f2:cocycle_counts", case_counts),
        ("f2:even_weight", case_even_weight),
        ("f2:torsor", case_torsor),
        ("bockstein:ranks_and_shift", case_bock),
        ("flat:zn_class_counts", case_flat),
        ("rank:certificates", case_rank_certs),
        ("observer:soundness_grid", case_soundness_grid),
        ("euler:not_evidence", case_euler),
    ]
}

fn good_cert() -> Result<(IMat, Certificate), Refusal> {
    let a = cb::imat(&[[2, 4], [6, 8]]);
    let c = emit_certificate(&a)?;
    Ok((a, c))
}

/// A broken setup must not count as the refusal under test: report it as "not refused".
fn setup<T>(r: Result<T, Refusal>) -> Option<T> {
    r.ok()
}

fn identity_cert(d: &IMat) -> Certificate {
    let i2 = cb::identity(2);
    Certificate { u: i2.clone(), l: i2.clone(), v: i2.clone(), r: i2, d: d.clone() }
}

fn refusal_cases() -> Vec<RefusalCase> {
    fn rank_base() -> Option<(QMat, RankCertificate)> {
        let m = cb::qmat(&[[1, 2], [2, 4]]);
        let rc = setup(emit_rank_certificate(&m))?;
        Some((m, rc))
    }
    vec![
        ("refusal:not_unimodular", || integer_inverse(&cb::imat(&[[2, 0], [0, 1]])).map(|_| ())),
        ("refusal:forged_left_inverse", || {
            let Some((a, mut c)) = setup(good_cert()) else { return Ok(()) };
            c.l = cb::identity(2);
            verify_certificate(&a, &c).map(|_| ())
        }),
        ("refusal:forged_right_inverse", || {
            let Some((a, mut c)) = setup(good_cert()) else { return Ok(()) };
            c.r = cb::identity(2);
            verify_certificate(&a, &c).map(|_| ())
        }),
        ("refusal:wrong_product", || {
            let Some((a, mut c)) = setup(good_cert()) else { return Ok(()) };
            c.d = cb::imat(&[[2, 0], [0, 8]]);
            verify_certificate(&a, &c).map(|_| ())
        }),
        ("refusal:broken_chain", || {
            let a = cb::imat(&[[2, 0], [0, 3]]);
            verify_certificate(&a, &identity_cert(&a)).map(|_| ())
        }),
        ("refusal:negative_entry", || {
            let one = cb::imat(&[[1]]);
            let a = cb::imat(&[[-2]]);
            let c = Certificate { u: one.clone(), l: one.clone(), v: one.clone(), r: one, d: a.clone() };
            verify_certificate(&a, &c).map(|_| ())
        }),
        ("refusal:not_diagonal", || {
            let a = cb::imat(&[[1, 1], [0, 1]]);
            verify_certificate(&a, &identity_cert(&a)).map(|_| ())
        }),
        ("refusal:forged_cocycle_row", || {
            cb::verify_cocycle_witness(&cb::imat(&[[2]]), &cb::ivec(&[1]), &cb::ivec(&[1]), &Z::from(4))
        }),
        ("refusal:rank_forged_left", || {
            let Some((m, mut rc)) = rank_base() else { return Ok(()) };
            rc.l = cb::qmat(&[[1, 1]]);
            verify_rank_certificate(&m, &rc).map(|_| ())
        }),
        ("refusal:rank_overclaim", || {
            let m = cb::qmat(&[[1, 2], [2, 4]]);
            let i2 = cb::qmat(&[[1, 0], [0, 1]]);
            let rc = RankCertificate { r: 2, u: i2.clone(), v: m.clone(), l: i2.clone(), rr: i2 };
            verify_rank_certificate(&m, &rc).map(|_| ())
        }),
        ("refusal:rank_wrong_factorization", || {
            let Some((m, mut rc)) = rank_base() else { return Ok(()) };
            rc.v = cb::qmat(&[[1, 3]]);
            verify_rank_certificate(&m, &rc).map(|_| ())
        }),
        ("refusal:witness_in_kernel_of_D", || {
            verify_unsoundness_witness(&cb::qmat(&[[1, 1, 0], [0, 0, 0]]), &cb::qmat(&[[0, 1]]), &cb::qvec(&[1, -1, 0]))
        }),
        ("refusal:witness_seen_by_observer", || {
            verify_unsoundness_witness(&cb::qmat(&[[1, 0, 0], [0, 1, 0]]), &cb::qmat(&[[1, 0]]), &cb::qvec(&[1, 0, 0]))
        }),
        ("refusal:bockstein_of_non_cocycle", || {
            bockstein(&[cb::imat(&[[0]]), cb::imat(&[[3]])], 1, &[1]).map(|_| ())
        }),
        ("refusal:group_order_zero", || flat_count_formula(1, &[(0, 0)], &[vec![(0, 2)]], 0).map(|_| ())),
    ]
}

/// Run every control. A valid control must return Ok; an adversarial one must be refused.
pub fn run_cases() -> Vec<CaseResult> {
    let mut out = Vec::new();
    for (name, f) in valid_cases() {
        let (detail, ok) = match f() {
            Ok(d) => (d, true),
            Err(e) => (format!("valid control failed: {e}"), false),
        };
        out.push(CaseResult { case: name.to_string(), expect: "accept", ok, detail });
    }
    for (name, f) in refusal_cases() {
        let (detail, ok) = match f() {
            Ok(()) => ("NOT refused".to_string(), false),
            Err(e) => (format!("refused: {e}"), true),
        };
        out.push(CaseResult { case: name.to_string(), expect: "refuse", ok, detail });
    }
    out
}

pub fn main(args: &[String]) -> i32 {
    match cb::parse_json_flag("check_snf_certificates", args) {
        Ok(json) => cb::report_cases(&run_cases(), json),
        Err(code) => code,
    }
}
