//! Topological simplex normal form and exact integral homology.
//!
//! Ports `normal_forms/domain/topology.py`: an exact Smith normal form over
//! the integers, and the TSNF check of a cell complex up to dimension three
//! (canonical orientation, Stokes nilpotency, invariant-factor divisibility,
//! Betti numbers, torsion, Euler-Poincare consistency). Matrix entries are
//! [`BigInt`], so the reduction cannot overflow.

use std::collections::{BTreeMap, HashMap, HashSet};

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use super::error::{DomainError, DomainResult};
use super::pyfmt;

/// Evaluation result for the topological simplex normal form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TsnfResult {
    /// All checks passed with no defect.
    pub is_tsnf: bool,
    /// `Accept`, `Reject` (orientation) or `Refuse`.
    pub status: String,
    /// Vertices sorted and unique, cells canonically oriented and unique.
    pub canonical_vertex_order: bool,
    /// Every composite boundary map is zero.
    pub stokes_nilpotent: bool,
    /// Each invariant factor divides the next.
    pub smith_invariant_divisibility: bool,
    /// Cell-count Euler characteristic equals the homological one.
    pub euler_poincare_consistent: bool,
    /// `b0`, `b1`, `b2` (and `b3` when tetrahedra are given).
    pub betti_numbers: BTreeMap<String, i64>,
    /// Invariant factors greater than one.
    pub torsion_coefficients: Vec<BigInt>,
    /// Alternating cell count.
    pub euler_characteristic: i64,
    /// Every defect found, in order.
    pub defects: Vec<String>,
}

/// Python floor division `a // b`.
fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a / b;
    let r = a - &q * b;
    if !r.is_zero() && (r.is_negative() != b.is_negative()) {
        q - 1
    } else {
        q
    }
}

fn find_pivot(a: &[Vec<BigInt>], k: usize, m: usize, n: usize) -> Option<(usize, usize)> {
    let mut best: Option<(BigInt, usize, usize)> = None;
    for row in k..m {
        for col in k..n {
            if !a[row][col].is_zero() {
                let cand = (a[row][col].abs(), row, col);
                if best.as_ref().map(|b| cand < *b).unwrap_or(true) {
                    best = Some(cand);
                }
            }
        }
    }
    best.map(|(_, r, c)| (r, c))
}

fn swap_pivot(a: &mut [Vec<BigInt>], k: usize, pr: usize, pc: usize) {
    if pr != k {
        a.swap(k, pr);
    }
    if pc != k {
        for row in a.iter_mut() {
            row.swap(k, pc);
        }
    }
}

fn eliminate_row_col(a: &mut [Vec<BigInt>], k: usize, m: usize, n: usize) -> bool {
    let mut changed = false;
    let pivot = a[k][k].clone();
    for r in k + 1..m {
        if !a[r][k].is_zero() {
            let q = floor_div(&a[r][k], &pivot);
            for c in k..n {
                let sub = &q * &a[k][c];
                a[r][c] -= sub;
            }
            if !a[r][k].is_zero() {
                changed = true;
            }
        }
    }
    for c in k + 1..n {
        if !a[k][c].is_zero() {
            let q = floor_div(&a[k][c], &pivot);
            for r in k..m {
                let sub = &q * &a[r][k];
                a[r][c] -= sub;
            }
            if !a[k][c].is_zero() {
                changed = true;
            }
        }
    }
    changed
}

fn repair_divisibility(a: &mut [Vec<BigInt>], k: usize, m: usize, n: usize) -> bool {
    let pivot = a[k][k].clone();
    let violating = (k + 1..m).find(|&row| (k + 1..n).any(|col| !(&a[row][col] % &pivot).is_zero()));
    let Some(row) = violating else {
        return false;
    };
    for c in k..n {
        let add = a[row][c].clone();
        a[k][c] += add;
    }
    true
}

fn reduce_step(a: &mut [Vec<BigInt>], k: usize, m: usize, n: usize) {
    while let Some((pr, pc)) = find_pivot(a, k, m, n) {
        swap_pivot(a, k, pr, pc);
        if !eliminate_row_col(a, k, m, n) && !repair_divisibility(a, k, m, n) {
            break;
        }
    }
    if k < m && k < n && a[k][k].is_negative() {
        for c in k..n {
            a[k][c] = -a[k][c].clone();
        }
    }
}

/// Exact Smith normal form over Z: the sorted positive invariant factors.
///
/// Rows must all have the length of the first row.
pub fn compute_smith_normal_form(matrix: &[Vec<BigInt>]) -> DomainResult<Vec<BigInt>> {
    if matrix.is_empty() || matrix[0].is_empty() {
        return Ok(Vec::new());
    }
    let n = matrix[0].len();
    if matrix.iter().any(|r| r.len() != n) {
        return Err(DomainError::index("list index out of range"));
    }
    let mut a: Vec<Vec<BigInt>> = matrix.to_vec();
    let m = a.len();
    let min_dim = m.min(n);
    for k in 0..min_dim {
        reduce_step(&mut a, k, m, n);
    }
    let mut diag: Vec<BigInt> = (0..min_dim).filter(|&i| !a[i][i].is_zero()).map(|i| a[i][i].abs()).collect();
    diag.sort();
    Ok(diag)
}

/// [`compute_smith_normal_form`] for machine-integer input.
pub fn compute_smith_normal_form_i64(matrix: &[Vec<i64>]) -> DomainResult<Vec<BigInt>> {
    let big: Vec<Vec<BigInt>> = matrix.iter().map(|r| r.iter().map(|&x| BigInt::from(x)).collect()).collect();
    compute_smith_normal_form(&big)
}

type Arrow = (i64, i64);
type Face = (i64, i64, i64);
type Tet = (i64, i64, i64, i64);

fn has_duplicates<T: std::hash::Hash + Eq>(items: &[T]) -> bool {
    let set: HashSet<&T> = items.iter().collect();
    set.len() != items.len()
}

fn check_ordering(vertices: &[i64], arrows: &[Arrow], faces: &[Face], tets: &[Tet]) -> (bool, Vec<String>) {
    let mut defects = Vec::new();
    let mut canonical = true;
    let mut sorted_unique: Vec<i64> = vertices.to_vec();
    sorted_unique.sort();
    sorted_unique.dedup();
    if has_duplicates(vertices) || vertices != sorted_unique.as_slice() {
        canonical = false;
        defects.push(format!(
            "Non-canonical vertex list (unsorted or duplicates): {}",
            pyfmt::list_repr_display(vertices)
        ));
    }
    if has_duplicates(arrows) {
        canonical = false;
        defects.push("Duplicate edges declared in 1-skeleton".to_string());
    }
    if has_duplicates(faces) {
        canonical = false;
        defects.push("Duplicate faces declared in 2-skeleton".to_string());
    }
    if has_duplicates(tets) {
        canonical = false;
        defects.push("Duplicate tetrahedra declared in 3-skeleton".to_string());
    }
    for e in arrows {
        if e.0 >= e.1 {
            canonical = false;
            defects.push(format!("Non-canonical edge orientation or duplicate: ({}, {})", e.0, e.1));
        }
    }
    for f in faces {
        if !(f.0 < f.1 && f.1 < f.2) {
            canonical = false;
            defects.push(format!("Non-canonical face orientation or duplicate: ({}, {}, {})", f.0, f.1, f.2));
        }
    }
    for t in tets {
        if !(t.0 < t.1 && t.1 < t.2 && t.2 < t.3) {
            canonical = false;
            defects.push(format!(
                "Non-canonical tetrahedron orientation or duplicate: ({}, {}, {}, {})",
                t.0, t.1, t.2, t.3
            ));
        }
    }
    (canonical, defects)
}

fn zeros(rows: usize, cols: usize) -> Vec<Vec<BigInt>> {
    vec![vec![BigInt::zero(); cols]; rows]
}

fn build_boundaries(
    vertices: &[i64],
    arrows: &[Arrow],
    faces: &[Face],
    tets: &[Tet],
    defects: &mut Vec<String>,
) -> [Vec<Vec<BigInt>>; 3] {
    let (nv, ne, nf, nt) = (vertices.len(), arrows.len(), faces.len(), tets.len());
    let mut sorted: Vec<i64> = vertices.to_vec();
    sorted.sort();
    sorted.dedup();
    let v_map: HashMap<i64, usize> = sorted.iter().enumerate().map(|(i, v)| (*v, i)).collect();
    let e_map: HashMap<Arrow, usize> = arrows.iter().enumerate().map(|(j, e)| (*e, j)).collect();
    let f_map: HashMap<Face, usize> = faces.iter().enumerate().map(|(k, f)| (*f, k)).collect();

    let mut d1 = zeros(nv, ne);
    for (j, &(u, v)) in arrows.iter().enumerate() {
        if let (Some(&iu), Some(&iv)) = (v_map.get(&u), v_map.get(&v)) {
            d1[iu][j] = BigInt::from(-1);
            d1[iv][j] = BigInt::from(1);
        }
    }
    let mut d2 = zeros(ne, nf);
    for (col, &(u, v, w)) in faces.iter().enumerate() {
        for ((a, b), sign) in [((v, w), 1i64), ((u, w), -1), ((u, v), 1)] {
            if let Some(&i) = e_map.get(&(a, b)) {
                d2[i][col] += sign;
            } else if let Some(&i) = e_map.get(&(b, a)) {
                d2[i][col] -= sign;
            } else {
                defects.push(format!("Face boundary edge ({a}, {b}) not present in edge list"));
            }
        }
    }
    let mut d3 = zeros(nf, nt);
    for (m, &(u, v, w, x)) in tets.iter().enumerate() {
        for (face, sign) in [((v, w, x), 1i64), ((u, w, x), -1), ((u, v, x), 1), ((u, v, w), -1)] {
            if let Some(&i) = f_map.get(&face) {
                d3[i][m] += sign;
            } else {
                defects.push(format!(
                    "Tetrahedron boundary face ({}, {}, {}) not present in face list",
                    face.0, face.1, face.2
                ));
            }
        }
    }
    [d1, d2, d3]
}

fn first_nonzero_product(
    left: &[Vec<BigInt>],
    right: &[Vec<BigInt>],
    rows: usize,
    inner: usize,
    cols: usize,
) -> Option<(usize, usize, BigInt)> {
    for r in 0..rows {
        for c in 0..cols {
            let total: BigInt = (0..inner).map(|k| &left[r][k] * &right[k][c]).sum();
            if !total.is_zero() {
                return Some((r, c, total));
            }
        }
    }
    None
}

/// Verify the TSNF invariants exactly on a cell complex up to dimension three.
pub fn verify_tsnf(vertices: &[i64], arrows: &[Arrow], faces: &[Face], tetrahedra: &[Tet]) -> TsnfResult {
    let (canonical, mut defects) = check_ordering(vertices, arrows, faces, tetrahedra);
    let (nv, ne, nf, nt) = (vertices.len(), arrows.len(), faces.len(), tetrahedra.len());
    let [d1, d2, d3] = build_boundaries(vertices, arrows, faces, tetrahedra, &mut defects);

    let stokes = if let Some((r, c, p)) = first_nonzero_product(&d1, &d2, nv, ne, nf) {
        defects.push(format!("Stokes nilpotency failure at d1.d2 (vertex {r}, face {c}): prod={p}"));
        false
    } else if let Some((r, c, p)) = first_nonzero_product(&d2, &d3, ne, nf, nt) {
        defects.push(format!("Stokes nilpotency failure at d2.d3 (edge {r}, tetrahedron {c}): prod={p}"));
        false
    } else {
        true
    };

    let snf = |m: &[Vec<BigInt>]| compute_smith_normal_form(m).expect("boundary matrices are rectangular");
    let snf1 = snf(&d1);
    let snf2 = snf(&d2);
    let snf3 = if nt > 0 { snf(&d3) } else { Vec::new() };

    let mut divisible = true;
    for s in [&snf1, &snf2, &snf3] {
        for i in 0..s.len().saturating_sub(1) {
            if !(&s[i + 1] % &s[i]).is_zero() {
                divisible = false;
                defects.push(format!(
                    "Invariant factor divisibility violated: {} does not divide {}",
                    s[i],
                    s[i + 1]
                ));
            }
        }
    }
    let one = BigInt::from(1);
    let torsion: Vec<BigInt> = snf1.iter().chain(&snf2).chain(&snf3).filter(|d| **d > one).cloned().collect();

    let (rank1, rank2, rank3) = (snf1.len() as i64, snf2.len() as i64, snf3.len() as i64);
    let (nv, ne, nf, nt) = (nv as i64, ne as i64, nf as i64, nt as i64);
    let b0 = nv - rank1;
    let b1 = ne - rank1 - rank2;
    let mut betti = BTreeMap::new();
    betti.insert("b0".to_string(), b0);
    betti.insert("b1".to_string(), b1);
    let (chi_cells, chi_homology) = if nt > 0 {
        let b2 = nf - rank2 - rank3;
        let b3 = nt - rank3;
        betti.insert("b2".to_string(), b2);
        betti.insert("b3".to_string(), b3);
        (nv - ne + nf - nt, b0 - b1 + b2 - b3)
    } else {
        let b2 = nf - rank2;
        betti.insert("b2".to_string(), b2);
        (nv - ne + nf, b0 - b1 + b2)
    };
    let euler = chi_cells == chi_homology;
    if !euler {
        defects.push(format!("Euler-Poincare mismatch: chi_cells={chi_cells} != chi_homology={chi_homology}"));
    }
    let is_tsnf = canonical && stokes && divisible && euler && defects.is_empty();
    let status = if is_tsnf {
        "Accept"
    } else if !canonical {
        "Reject"
    } else {
        "Refuse"
    };
    TsnfResult {
        is_tsnf,
        status: status.to_string(),
        canonical_vertex_order: canonical,
        stokes_nilpotent: stokes,
        smith_invariant_divisibility: divisible,
        euler_poincare_consistent: euler,
        betti_numbers: betti,
        torsion_coefficients: torsion,
        euler_characteristic: chi_cells,
        defects,
    }
}
