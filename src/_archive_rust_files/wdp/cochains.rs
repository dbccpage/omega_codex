//! Finite oriented simplicial complexes, coboundary matrices d0, d1, d2, the
//! divergence d0*, and complete-graph counts.
//!
//! Port of `code/python/src/wdp/cochains.py` (reconstructed from the Python; the legacy
//! `omega_wdp/src/cochains.rs` depends on other crates and was not reused). Python
//! allowed `int | str` vertex labels; only integer labels were used, so vertices are `i64`.
//! Python raised `ValueError`/`KeyError` for edges or faces that name missing cells;
//! these become `INVALID_INPUT` refusals.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::{One, Signed, Zero};

use super::core_types::{invalid, Matrix, Outcome, Rat};

pub type Vertex = i64;
pub type Edge = (Vertex, Vertex);
pub type Face = (Vertex, Vertex, Vertex);
pub type Tetrahedron = (Vertex, Vertex, Vertex, Vertex);

/// Finite oriented simplicial complex. Cells are listed, not validated, on construction.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct FiniteComplex {
    pub vertices: Vec<Vertex>,
    pub edges: Vec<Edge>,
    pub faces: Vec<Face>,
    pub tetrahedra: Vec<Tetrahedron>,
}

impl FiniteComplex {
    pub fn new(vertices: Vec<Vertex>, edges: Vec<Edge>) -> Self {
        Self {
            vertices,
            edges,
            faces: Vec::new(),
            tetrahedra: Vec::new(),
        }
    }

    pub fn with_faces(mut self, faces: Vec<Face>) -> Self {
        self.faces = faces;
        self
    }

    pub fn with_tetrahedra(mut self, tetrahedra: Vec<Tetrahedron>) -> Self {
        self.tetrahedra = tetrahedra;
        self
    }

    pub(crate) fn vertex_index(&self) -> BTreeMap<Vertex, usize> {
        // Later duplicates overwrite earlier ones, as Python's dict comprehension does.
        self.vertices.iter().enumerate().map(|(i, v)| (*v, i)).collect()
    }
}

/// Degree-0 coboundary d0: C0 -> C1, one row per edge (u, v): +1 at v, -1 at u.
pub fn d0_matrix(c: &FiniteComplex) -> Outcome<Matrix> {
    let v_idx = c.vertex_index();
    let n_v = c.vertices.len();
    let mut rows = Vec::with_capacity(c.edges.len());
    for &(u, v) in &c.edges {
        let (Some(&iu), Some(&iv)) = (v_idx.get(&u), v_idx.get(&v)) else {
            return Err(invalid(format!(
                "Edge ({u}, {v}) contains vertex not in vertices"
            )));
        };
        let mut row = vec![Rat::zero(); n_v];
        row[iv] = Rat::one();
        row[iu] = &row[iu] - Rat::one();
        rows.push(row);
    }
    Ok(rows)
}

/// Degree-1 coboundary d1: C1 -> C2, one row per face (u, v, w):
/// (d1 h)(u, v, w) = h(v, w) - h(u, w) + h(u, v), with reversed edges carrying sign -1.
pub fn d1_matrix(c: &FiniteComplex) -> Outcome<Matrix> {
    let mut edge_idx: BTreeMap<Edge, (usize, i64)> = BTreeMap::new();
    for (i, &(u, v)) in c.edges.iter().enumerate() {
        edge_idx.insert((u, v), (i, 1));
        edge_idx.insert((v, u), (i, -1));
    }
    let n_e = c.edges.len();
    let mut rows = Vec::with_capacity(c.faces.len());
    for &(u, v, w) in &c.faces {
        let mut row = vec![Rat::zero(); n_e];
        for (edge, coeff) in [((v, w), 1i64), ((u, w), -1), ((u, v), 1)] {
            let Some(&(i, s)) = edge_idx.get(&edge) else {
                return Err(invalid(format!(
                    "Face boundary edge ({}, {}) not in edge set",
                    edge.0, edge.1
                )));
            };
            row[i] = &row[i] + Rat::from_integer((s * coeff).into());
        }
        rows.push(row);
    }
    Ok(rows)
}

/// Degree-2 coboundary d2: C2 -> C3, one row per tetrahedron (u, v, w, z):
/// tau(v,w,z) - tau(u,w,z) + tau(u,v,z) - tau(u,v,w), faces matched up to permutation
/// with the permutation's sign.
pub fn d2_matrix(c: &FiniteComplex) -> Outcome<Matrix> {
    let mut face_idx: BTreeMap<Face, (usize, i64)> = BTreeMap::new();
    for (i, &(u, v, w)) in c.faces.iter().enumerate() {
        face_idx.insert((u, v, w), (i, 1));
        face_idx.insert((v, w, u), (i, 1));
        face_idx.insert((w, u, v), (i, 1));
        face_idx.insert((u, w, v), (i, -1));
        face_idx.insert((w, v, u), (i, -1));
        face_idx.insert((v, u, w), (i, -1));
    }
    let n_f = c.faces.len();
    let mut rows = Vec::with_capacity(c.tetrahedra.len());
    for &(u, v, w, z) in &c.tetrahedra {
        let mut row = vec![Rat::zero(); n_f];
        for (face, coeff) in [((v, w, z), 1i64), ((u, w, z), -1), ((u, v, z), 1), ((u, v, w), -1)] {
            let Some(&(i, s)) = face_idx.get(&face) else {
                return Err(invalid(format!(
                    "Tetrahedron boundary face ({}, {}, {}) not in face set",
                    face.0, face.1, face.2
                )));
            };
            row[i] = &row[i] + Rat::from_integer((s * coeff).into());
        }
        rows.push(row);
    }
    Ok(rows)
}

/// Divergence (d0* x)(v) = sum of x on edges into v minus sum on edges out of v.
pub fn d0_adjoint(c: &FiniteComplex, cochain: &[Rat]) -> Outcome<Vec<Rat>> {
    if cochain.len() != c.edges.len() {
        return Err(invalid(format!(
            "Cochain length {} does not match edge count {}",
            cochain.len(),
            c.edges.len()
        )));
    }
    let v_idx = c.vertex_index();
    let mut div = vec![Rat::zero(); c.vertices.len()];
    for (&(u, v), val) in c.edges.iter().zip(cochain) {
        let (Some(&iu), Some(&iv)) = (v_idx.get(&u), v_idx.get(&v)) else {
            return Err(invalid(format!(
                "Edge ({u}, {v}) contains vertex not in vertices"
            )));
        };
        div[iv] = &div[iv] + val;
        div[iu] = &div[iu] - val;
    }
    Ok(div)
}

/// Induced 1-to-1 norm of d1: max over edges e of (sum over faces |d1[f][e]|) / w_e.
/// Returns 0 when there are no faces. Weights must be strictly positive.
pub fn d1_operator_norm_1to1(c: &FiniteComplex, weights: Option<&[Rat]>) -> Outcome<Rat> {
    let mat = d1_matrix(c)?;
    if mat.is_empty() {
        return Ok(Rat::zero());
    }
    let n_e = c.edges.len();
    let w: Vec<Rat> = match weights {
        Some(ws) => {
            if ws.len() != n_e {
                return Err(invalid(format!(
                    "Weight length {} does not match edge count {n_e}",
                    ws.len()
                )));
            }
            ws.to_vec()
        }
        None => vec![Rat::one(); n_e],
    };
    for weight in &w {
        if !weight.is_positive() {
            return Err(invalid(format!(
                "Edge weights must be strictly positive: {weight}"
            )));
        }
    }
    let mut max_norm = Rat::zero();
    for j in 0..n_e {
        let col_sum = mat.iter().fold(Rat::zero(), |acc, row| acc + row[j].abs());
        let col_norm = col_sum / &w[j];
        if col_norm > max_norm {
            max_norm = col_norm;
        }
    }
    Ok(max_norm)
}

fn product_is_zero(left: &Matrix, right: &Matrix) -> bool {
    let inner = right.len();
    let cols = right.first().map_or(0, |r| r.len());
    left.iter().all(|row| {
        (0..cols).all(|k| {
            (0..inner)
                .fold(Rat::zero(), |acc, j| acc + &row[j] * &right[j][k])
                .is_zero()
        })
    })
}

/// Checks d1 d0 = 0 by multiplying the two matrices of this complex.
pub fn check_nilpotence_d1_d0(c: &FiniteComplex) -> Outcome<bool> {
    let d0 = d0_matrix(c)?;
    let d1 = d1_matrix(c)?;
    if d1.is_empty() || d0.is_empty() {
        return Ok(true);
    }
    Ok(product_is_zero(&d1, &d0))
}

/// Checks d2 d1 = 0 by multiplying the two matrices of this complex.
pub fn check_nilpotence_d2_d1(c: &FiniteComplex) -> Outcome<bool> {
    let d1 = d1_matrix(c)?;
    let d2 = d2_matrix(c)?;
    if d2.is_empty() || d1.is_empty() {
        return Ok(true);
    }
    Ok(product_is_zero(&d2, &d1))
}

/// Number of edges of K_n, n(n-1)/2. Refuses negative n.
pub fn complete_graph_edges(n: i64) -> Outcome<i128> {
    if n < 0 {
        return Err(invalid(format!("Vertex count cannot be negative: {n}")));
    }
    let n = n as i128;
    Ok(n * (n - 1) / 2)
}

/// Cycle rank of K_n, (n-1)(n-2)/2, and 0 for n < 2.
pub fn complete_graph_cycle_rank(n: i64) -> i128 {
    if n < 2 {
        return 0;
    }
    let n = n as i128;
    (n - 1) * (n - 2) / 2
}
