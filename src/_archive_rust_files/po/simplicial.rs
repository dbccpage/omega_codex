//! Finite abstract simplicial complexes with exact boundary, coboundary and
//! combinatorial Laplacian matrices.
//!
//! Ported from `code/python/src/po/simplicial.py` (omega_codex, 2026-11-12).
//! Reconstructed: anomalon `omega_engine/crates_rs/omega_atpu/src/complex.rs`
//! and `omega_homology/src/simplicial.rs` (anomalon cdbd787a9f) build the same
//! objects over integers but with different validation and ordering, so the
//! Python behaviour (sorted simplices, downward-closure check, sign `(-1)^i`
//! for deleting vertex `i`) is reproduced directly.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::{BTreeMap, BTreeSet};

use super::core_types::{Outcome, RationalMatrix, Refused};

/// A simplex as a strictly increasing list of vertex ids.
pub type Simplex = Vec<i64>;

/// Finite abstract simplicial complex. Simplices keep their input order;
/// `simplices_of_dim` lists them in that order, which fixes matrix indexing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SimplicialComplex {
    simplices: Vec<Simplex>,
}

fn face_without(s: &[i64], i: usize) -> Simplex {
    s.iter()
        .enumerate()
        .filter(|&(j, _)| j != i)
        .map(|(_, &v)| v)
        .collect()
}

impl SimplicialComplex {
    /// Validates: no empty simplex, each simplex strictly sorted without
    /// duplicate vertices, and every codimension-1 face present.
    pub fn new(simplices: Vec<Simplex>) -> Outcome<Self> {
        for s in &simplices {
            if s.is_empty() {
                return Err(Refused::invalid("Empty simplex is invalid"));
            }
            if s.windows(2).any(|w| w[0] >= w[1]) {
                return Err(Refused::invalid(format!(
                    "Simplex {s:?} must be strictly sorted without duplicate vertices"
                )));
            }
        }
        let set: BTreeSet<&Simplex> = simplices.iter().collect();
        for s in &simplices {
            if s.len() > 1 {
                for i in 0..s.len() {
                    let face = face_without(s, i);
                    if !set.contains(&face) {
                        return Err(Refused::invalid(format!(
                            "Face {face:?} of simplex {s:?} missing from complex (downward closure violation)"
                        )));
                    }
                }
            }
        }
        Ok(Self { simplices })
    }

    pub fn simplices(&self) -> &[Simplex] {
        &self.simplices
    }

    /// Largest simplex dimension, or `-1` for the empty complex.
    pub fn max_dim(&self) -> i64 {
        self.simplices
            .iter()
            .map(|s| s.len() as i64 - 1)
            .max()
            .unwrap_or(-1)
    }

    pub fn simplices_of_dim(&self, k: i64) -> Vec<Simplex> {
        self.simplices
            .iter()
            .filter(|s| s.len() as i64 == k + 1)
            .cloned()
            .collect()
    }

    /// Boundary matrix `∂_k : C_k -> C_{k-1}`, rows indexed by `(k-1)`-simplices.
    /// For `k <= 0` this is the `0 x |C_0|` matrix, as in the Python.
    pub fn boundary_matrix(&self, k: i64) -> RationalMatrix {
        if k <= 0 {
            return RationalMatrix::zeros(0, self.simplices_of_dim(0).len());
        }
        let c_k = self.simplices_of_dim(k);
        let c_km1 = self.simplices_of_dim(k - 1);
        if c_k.is_empty() || c_km1.is_empty() {
            return RationalMatrix::zeros(c_km1.len(), c_k.len());
        }
        let idx: BTreeMap<&Simplex, usize> = c_km1.iter().enumerate().map(|(i, s)| (s, i)).collect();
        let mut m = RationalMatrix::zeros(c_km1.len(), c_k.len());
        for (j, s) in c_k.iter().enumerate() {
            for i in 0..s.len() {
                let face = face_without(s, i);
                let sign = if i % 2 == 1 { -BigRational::one() } else { BigRational::one() };
                // Present by downward closure.
                m.data[idx[&face]][j] = sign;
            }
        }
        m
    }

    /// Coboundary `d_k : C^k -> C^{k+1}` as the transpose of `∂_{k+1}`.
    pub fn coboundary_matrix(&self, k: i64) -> RationalMatrix {
        self.boundary_matrix(k + 1).transpose()
    }

    /// Checks `∂_{k-1} ∘ ∂_k = 0` on this complex (true for `k <= 1`). The
    /// coboundary statement `d_k ∘ d_{k-1} = 0` is its transpose.
    pub fn check_nilpotence(&self, k: i64) -> bool {
        if k <= 1 {
            return true;
        }
        let b_k = self.boundary_matrix(k);
        let b_prev = self.boundary_matrix(k - 1);
        match b_prev.matmul(&b_k) {
            Ok(p) => p.is_zero(),
            Err(_) => false,
        }
    }

    /// Combinatorial Laplacian `Δ_k = ∂_k^T ∂_k + ∂_{k+1} ∂_{k+1}^T`.
    pub fn laplacian(&self, k: i64) -> RationalMatrix {
        let n = self.simplices_of_dim(k).len();
        if n == 0 {
            return RationalMatrix::zeros(0, 0);
        }
        let term1 = if k > 0 {
            let b = self.boundary_matrix(k);
            b.transpose().matmul(&b).expect("shape")
        } else {
            RationalMatrix::zeros(n, n)
        };
        let b_next = self.boundary_matrix(k + 1);
        let term2 = if b_next.cols > 0 {
            b_next.matmul(&b_next.transpose()).expect("shape")
        } else {
            RationalMatrix::zeros(n, n)
        };
        let mut out = RationalMatrix::zeros(n, n);
        for r in 0..n {
            for c in 0..n {
                out.data[r][c] = &term1.data[r][c] + &term2.data[r][c];
            }
        }
        out
    }

    /// Filled triangle: 3 vertices, 3 edges, 1 face.
    pub fn triangle() -> Self {
        Self::new(vec![
            vec![0],
            vec![1],
            vec![2],
            vec![0, 1],
            vec![0, 2],
            vec![1, 2],
            vec![0, 1, 2],
        ])
        .expect("valid fixture")
    }

    /// Boundary of the triangle: 3 vertices, 3 edges, no face.
    pub fn unfilled_triangle() -> Self {
        Self::new(vec![vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2]])
            .expect("valid fixture")
    }

    /// Cycle `C_n` (n >= 3), simplices sorted lexicographically.
    pub fn cycle(n: usize) -> Outcome<Self> {
        if n < 3 {
            return Err(Refused::invalid("Cycle must have at least 3 vertices"));
        }
        let mut s: Vec<Simplex> = (0..n as i64).map(|i| vec![i]).collect();
        for i in 0..n as i64 {
            let j = (i + 1) % n as i64;
            s.push(vec![i.min(j), i.max(j)]);
        }
        s.sort();
        Self::new(s)
    }

    /// Full 3-simplex: 4 vertices, 6 edges, 4 faces, 1 tetrahedron.
    pub fn tetrahedron() -> Self {
        let mut s: Vec<Simplex> = Vec::new();
        for i in 0..4 {
            s.push(vec![i]);
            for j in i + 1..4 {
                s.push(vec![i, j]);
                for k in j + 1..4 {
                    s.push(vec![i, j, k]);
                }
            }
        }
        s.push(vec![0, 1, 2, 3]);
        s.sort();
        Self::new(s).expect("valid fixture")
    }
}

/// True when every entry of the vector is zero.
pub fn all_zero(v: &[BigRational]) -> bool {
    v.iter().all(Zero::is_zero)
}
