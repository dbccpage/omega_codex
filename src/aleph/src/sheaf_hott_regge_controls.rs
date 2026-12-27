//! Simplicial Complexes, Regge Calculus, Sheaf Theory (SH-01..SH-25),
//! Homotopy Type Theory (HoTT-01..HoTT-05), and Quantum Regge Calculus (RQ-01..RQ-10).
//!
//! Ported from `atlas/ANA-000-ALEPH/code/gen/{simplicial_complex,sheaf_theory,hott_primitives,quantum_regge}.py`.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::error::AlephError;
use crate::exact_rational::ExactRational;
use crate::genesis_controls::{
    make_bipartite_section, LocalSection, MeasurementContext, ObserverPresheaf,
};

fn defect(code: &str, detail: impl Into<String>) -> AlephError {
    AlephError::DomainDefect {
        code: code.to_string(),
        detail: detail.into(),
    }
}

// ===========================================================================
// Category 5: Simplicial Complexes, Higher Structures, and Regge Calculus
// ===========================================================================

pub type Cell = Vec<usize>;
pub type Edge = (usize, usize);
pub type Tri = (usize, usize, usize);
pub type Tet = (usize, usize, usize, usize);
pub type Chain = Vec<(i64, Cell)>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CEvent {
    AddV(usize),
    AddE(usize, usize),
    AddT(usize, usize, usize),
    AddQ(usize, usize, usize, usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct SimplicialComplex {
    pub c0: Vec<usize>,
    pub c1: Vec<Edge>,
    pub c2: Vec<Tri>,
    pub c3: Vec<Tet>,
}

impl SimplicialComplex {
    pub fn try_new(
        c0: Vec<usize>,
        c1: Vec<Edge>,
        c2: Vec<Tri>,
        c3: Vec<Tet>,
    ) -> Result<Self, AlephError> {
        let vset: BTreeSet<usize> = c0.iter().copied().collect();
        if vset.len() != c0.len() {
            return Err(defect(
                "REFUSED_SHAPE",
                "distinct natural-number vertices required",
            ));
        }

        let e_set: BTreeSet<Edge> = c1.iter().copied().collect();
        if e_set.len() != c1.len() {
            return Err(defect("REFUSED_SHAPE", "repeated edges in c1"));
        }
        for &(u, v) in &c1 {
            if u == v || !vset.contains(&u) || !vset.contains(&v) {
                return Err(defect(
                    "REFUSED_SHAPE",
                    "repeated vertices in edge or vertex outside carrier",
                ));
            }
        }

        let t_set: BTreeSet<Tri> = c2.iter().copied().collect();
        if t_set.len() != c2.len() {
            return Err(defect("REFUSED_SHAPE", "repeated triangles in c2"));
        }
        for &(a, b, c) in &c2 {
            if a == b || a == c || b == c
                || !vset.contains(&a)
                || !vset.contains(&b)
                || !vset.contains(&c)
            {
                return Err(defect(
                    "REFUSED_SHAPE",
                    "repeated vertices in triangle or vertex outside carrier",
                ));
            }
        }

        let q_set: BTreeSet<Tet> = c3.iter().copied().collect();
        if q_set.len() != c3.len() {
            return Err(defect("REFUSED_SHAPE", "repeated tetrahedra in c3"));
        }
        for &(a, b, c, d) in &c3 {
            let uniq: BTreeSet<usize> = [a, b, c, d].into_iter().collect();
            if uniq.len() != 4 || !uniq.iter().all(|v| vset.contains(v)) {
                return Err(defect(
                    "REFUSED_SHAPE",
                    "repeated vertices in tetrahedron or vertex outside carrier",
                ));
            }
        }

        Ok(Self { c0, c1, c2, c3 })
    }

    pub fn validate_boundary(&self) -> Result<(), AlephError> {
        let edges: BTreeSet<Edge> = self.c1.iter().copied().collect();
        for &(a, b, c) in &self.c2 {
            if !edges.contains(&(b, c)) || !edges.contains(&(a, c)) || !edges.contains(&(a, b)) {
                return Err(defect(
                    "REFUSED_SHAPE",
                    "missing simplicial boundary face for triangle",
                ));
            }
        }
        let tris: BTreeSet<Tri> = self.c2.iter().copied().collect();
        for &(a, b, c, d) in &self.c3 {
            if !tris.contains(&(b, c, d))
                || !tris.contains(&(a, c, d))
                || !tris.contains(&(a, b, d))
                || !tris.contains(&(a, b, c))
            {
                return Err(defect(
                    "REFUSED_SHAPE",
                    "missing simplicial boundary face for tetrahedron",
                ));
            }
        }
        Ok(())
    }

    pub fn dim(&self) -> usize {
        if !self.c3.is_empty() {
            3
        } else if !self.c2.is_empty() {
            2
        } else if !self.c1.is_empty() {
            1
        } else {
            0
        }
    }
}

pub fn shell1(cx: &SimplicialComplex, i: usize, j: usize) -> bool {
    cx.c0.contains(&i) && cx.c0.contains(&j) && i != j && !cx.c1.contains(&(i, j))
}

pub fn shell2(cx: &SimplicialComplex, i: usize, j: usize, k: usize) -> bool {
    cx.c1.contains(&(i, j))
        && cx.c1.contains(&(j, k))
        && cx.c1.contains(&(i, k))
        && !cx.c2.contains(&(i, j, k))
}

pub fn shell3(cx: &SimplicialComplex, i: usize, j: usize, k: usize, l: usize) -> bool {
    cx.c2.contains(&(j, k, l))
        && cx.c2.contains(&(i, k, l))
        && cx.c2.contains(&(i, j, l))
        && cx.c2.contains(&(i, j, k))
        && !cx.c3.contains(&(i, j, k, l))
}

pub fn cstep(cx: &SimplicialComplex, e: &CEvent) -> SimplicialComplex {
    let mut next = cx.clone();
    match *e {
        CEvent::AddV(v) => {
            if !next.c0.contains(&v) {
                next.c0.push(v);
            }
        }
        CEvent::AddE(i, j) => {
            if shell1(&next, i, j) {
                next.c1.push((i, j));
            }
        }
        CEvent::AddT(i, j, k) => {
            if shell2(&next, i, j, k) {
                next.c2.push((i, j, k));
            }
        }
        CEvent::AddQ(i, j, k, l) => {
            if shell3(&next, i, j, k, l) {
                next.c3.push((i, j, k, l));
            }
        }
    }
    next
}

pub fn creplay(events: &[CEvent], base: Option<&SimplicialComplex>) -> SimplicialComplex {
    let mut res = base.cloned().unwrap_or_default();
    for e in events {
        res = cstep(&res, e);
    }
    res
}

pub fn erase_idx(sigma: &[usize], i: usize) -> Cell {
    if i >= sigma.len() {
        return sigma.to_vec();
    }
    let mut out = Vec::with_capacity(sigma.len().saturating_sub(1));
    for (idx, &v) in sigma.iter().enumerate() {
        if idx != i {
            out.push(v);
        }
    }
    out
}

pub fn sgn(i: usize) -> i64 {
    if i.is_multiple_of(2) {
        1
    } else {
        -1
    }
}

pub fn asc(sigma: &[usize]) -> bool {
    sigma.windows(2).all(|w| w[0] < w[1])
}

pub fn facets(sigma: &[usize]) -> Vec<Cell> {
    (0..sigma.len()).map(|i| erase_idx(sigma, i)).collect()
}

pub fn boundary(sigma: &[usize]) -> Chain {
    (0..sigma.len())
        .map(|i| (sgn(i), erase_idx(sigma, i)))
        .collect()
}

pub fn boundary_of_chain(chain: &[(i64, Cell)]) -> Chain {
    let mut out = Vec::new();
    for (coeff, cell) in chain {
        for (b_coeff, b_cell) in boundary(cell) {
            out.push((coeff * b_coeff, b_cell));
        }
    }
    out
}

pub fn reduce_chain(chain: &[(i64, Cell)]) -> Chain {
    let mut totals: BTreeMap<Cell, i64> = BTreeMap::new();
    for (coeff, cell) in chain {
        let entry = totals.entry(cell.clone()).or_insert(0);
        *entry += *coeff;
    }
    let mut out: Chain = totals
        .into_iter()
        .filter(|(_, c)| *c != 0)
        .map(|(cell, c)| (c, cell))
        .collect();
    out.sort();
    out
}

pub fn d2_vanishes(sigma: &[usize]) -> bool {
    let b1 = boundary(sigma);
    let b2 = boundary_of_chain(&b1);
    reduce_chain(&b2).is_empty()
}

fn mat_det(m: &[Vec<f64>]) -> f64 {
    let n = m.len();
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return m.first().and_then(|r| r.first()).copied().unwrap_or(0.0);
    }
    if n == 2 {
        let a00 = m.first().and_then(|r| r.first()).copied().unwrap_or(0.0);
        let a01 = m.first().and_then(|r| r.get(1)).copied().unwrap_or(0.0);
        let a10 = m.get(1).and_then(|r| r.first()).copied().unwrap_or(0.0);
        let a11 = m.get(1).and_then(|r| r.get(1)).copied().unwrap_or(0.0);
        return a00 * a11 - a01 * a10;
    }
    let mut a = m.to_vec();
    let mut det = 1.0_f64;
    for col in 0..n {
        let mut pivot = col;
        let mut best = a.get(col).and_then(|r| r.get(col)).copied().unwrap_or(0.0).abs();
        for (r, row_vec) in a.iter().enumerate().skip(col + 1) {
            let val = row_vec.get(col).copied().unwrap_or(0.0).abs();
            if val > best {
                best = val;
                pivot = r;
            }
        }
        if best < 1e-13 {
            return 0.0;
        }
        if pivot != col {
            a.swap(col, pivot);
            det = -det;
        }
        let diag = a.get(col).and_then(|r| r.get(col)).copied().unwrap_or(1.0);
        det *= diag;
        let pivot_row = a.get(col).cloned().unwrap_or_default();
        for row_vec in a.iter_mut().skip(col + 1) {
            let factor = row_vec.get(col).copied().unwrap_or(0.0) / diag;
            for c in (col + 1)..n {
                if let (Some(dst), Some(&src)) = (row_vec.get_mut(c), pivot_row.get(c)) {
                    *dst -= factor * src;
                }
            }
        }
    }
    det
}

fn mat_cofactor(m: &[Vec<f64>], i: usize, j: usize) -> f64 {
    let sub: Vec<Vec<f64>> = m
        .iter()
        .enumerate()
        .filter(|&(idx, _)| idx != i)
        .map(|(_, row)| {
            row.iter()
                .enumerate()
                .filter(|&(c_idx, _)| c_idx != j)
                .map(|(_, &v)| v)
                .collect()
        })
        .collect();
    let sign = if (i + j).is_multiple_of(2) { 1.0 } else { -1.0 };
    sign * mat_det(&sub)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Hinge {
    Vertex(usize),
    Edge(Edge),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TopSimplex {
    Tri(Tri),
    Tet(Tet),
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReggeComplex {
    pub complex: SimplicialComplex,
    pub edge_lengths: BTreeMap<Edge, f64>,
}

impl ReggeComplex {
    pub fn new(complex: SimplicialComplex, edge_lengths: BTreeMap<Edge, f64>) -> Self {
        Self {
            complex,
            edge_lengths,
        }
    }

    pub fn edge_length(&self, u: usize, v: usize) -> Result<f64, AlephError> {
        let key = (u.min(v), u.max(v));
        if let Some(&l) = self.edge_lengths.get(&key) {
            return Ok(l);
        }
        if let Some(&l) = self.edge_lengths.get(&(u, v)) {
            return Ok(l);
        }
        if let Some(&l) = self.edge_lengths.get(&(v, u)) {
            return Ok(l);
        }
        Err(defect(
            "MISSING_EDGE_LENGTH",
            format!("no length defined for edge ({u}, {v})"),
        ))
    }

    pub fn squared_edge_length(&self, u: usize, v: usize) -> Result<f64, AlephError> {
        let l = self.edge_length(u, v)?;
        Ok(l * l)
    }

    pub fn triangle_lengths(&self, tri: Tri) -> Result<(f64, f64, f64), AlephError> {
        let (u, v, w) = tri;
        let a = self.edge_length(v, w)?;
        let b = self.edge_length(u, w)?;
        let c = self.edge_length(u, v)?;
        Ok((a, b, c))
    }

    pub fn triangle_area(&self, tri: Tri) -> Result<f64, AlephError> {
        let (a, b, c) = self.triangle_lengths(tri)?;
        let s = 0.5 * (a + b + c);
        let radicand = s * (s - a) * (s - b) * (s - c);
        Ok(radicand.max(0.0).sqrt())
    }

    pub fn triangle_angle(&self, tri: Tri, vertex: usize) -> Result<f64, AlephError> {
        let (u, v, w) = tri;
        let (adj1, adj2, opp) = if vertex == u {
            ((u, v), (u, w), (v, w))
        } else if vertex == v {
            ((v, u), (v, w), (u, w))
        } else if vertex == w {
            ((w, u), (w, v), (u, v))
        } else {
            return Err(defect(
                "REFUSED_SHAPE",
                format!("vertex {vertex} not in triangle {tri:?}"),
            ));
        };
        let b = self.edge_length(adj1.0, adj1.1)?;
        let c = self.edge_length(adj2.0, adj2.1)?;
        let a = self.edge_length(opp.0, opp.1)?;
        if b == 0.0 || c == 0.0 {
            return Err(AlephError::DivisionByZero("triangle_angle".to_string()));
        }
        let cos_theta = ((b * b + c * c - a * a) / (2.0 * b * c)).clamp(-1.0, 1.0);
        Ok(cos_theta.acos())
    }

    pub fn tetrahedron_volume(&self, tet: Tet) -> Result<f64, AlephError> {
        let verts = [tet.0, tet.1, tet.2, tet.3];
        let mut m = vec![vec![0.0_f64; 5]; 5];
        for i in 1..5 {
            if let Some(r0) = m.first_mut().and_then(|r| r.get_mut(i)) {
                *r0 = 1.0;
            }
            if let Some(ri0) = m.get_mut(i).and_then(|r| r.first_mut()) {
                *ri0 = 1.0;
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    let u = verts[i];
                    let v = verts[j];
                    let d2 = self.squared_edge_length(u, v)?;
                    if let Some(cell) = m.get_mut(i + 1).and_then(|r| r.get_mut(j + 1)) {
                        *cell = d2;
                    }
                }
            }
        }
        let det = mat_det(&m);
        let vol_sq = det / 288.0;
        Ok(vol_sq.max(0.0).sqrt())
    }

    pub fn tetrahedron_dihedral_angle(&self, tet: Tet, edge: Edge) -> Result<f64, AlephError> {
        let (u, v) = edge;
        let arr = [tet.0, tet.1, tet.2, tet.3];
        if !arr.contains(&u) || !arr.contains(&v) {
            return Err(defect(
                "REFUSED_SHAPE",
                format!("edge {edge:?} not in tetrahedron {tet:?}"),
            ));
        }
        let mut others: Vec<usize> = arr.into_iter().filter(|&x| x != u && x != v).collect();
        if others.len() != 2 {
            return Err(defect(
                "REFUSED_SHAPE",
                format!("expected 2 other vertices in tetrahedron {tet:?} for edge {edge:?}"),
            ));
        }
        others.sort();
        let verts = [u, v, others[0], others[1]];
        let mut m = vec![vec![0.0_f64; 5]; 5];
        for i in 1..5 {
            if let Some(r0) = m.first_mut().and_then(|r| r.get_mut(i)) {
                *r0 = 1.0;
            }
            if let Some(ri0) = m.get_mut(i).and_then(|r| r.first_mut()) {
                *ri0 = 1.0;
            }
        }
        for i in 0..4 {
            for j in 0..4 {
                if i != j {
                    let d2 = self.squared_edge_length(verts[i], verts[j])?;
                    if let Some(cell) = m.get_mut(i + 1).and_then(|r| r.get_mut(j + 1)) {
                        *cell = d2;
                    }
                }
            }
        }
        let c33 = mat_cofactor(&m, 3, 3);
        let c44 = mat_cofactor(&m, 4, 4);
        let c34 = mat_cofactor(&m, 3, 4);
        let denom = (c33 * c44).max(1e-15).sqrt();
        let cos_theta = (c34 / denom).clamp(-1.0, 1.0);
        Ok(cos_theta.acos())
    }

    pub fn hinges(&self) -> Vec<Hinge> {
        if !self.complex.c3.is_empty() {
            self.complex.c1.iter().copied().map(Hinge::Edge).collect()
        } else {
            self.complex.c0.iter().copied().map(Hinge::Vertex).collect()
        }
    }

    pub fn incident_top_simplices(&self, hinge: Hinge) -> Vec<TopSimplex> {
        match hinge {
            Hinge::Vertex(v) => self
                .complex
                .c2
                .iter()
                .copied()
                .filter(|&(a, b, c)| a == v || b == v || c == v)
                .map(TopSimplex::Tri)
                .collect(),
            Hinge::Edge((u, v)) => self
                .complex
                .c3
                .iter()
                .copied()
                .filter(|&(a, b, c, d)| {
                    let arr = [a, b, c, d];
                    arr.contains(&u) && arr.contains(&v)
                })
                .map(TopSimplex::Tet)
                .collect(),
        }
    }

    pub fn is_internal_hinge(&self, hinge: Hinge) -> bool {
        let inc = self.incident_top_simplices(hinge);
        if inc.is_empty() {
            return false;
        }
        match hinge {
            Hinge::Vertex(v) => {
                let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
                for top in inc {
                    if let TopSimplex::Tri((a, b, c)) = top {
                        for w in [a, b, c] {
                            if w != v {
                                *counts.entry(w).or_insert(0) += 1;
                            }
                        }
                    }
                }
                counts.len() >= 3 && counts.values().all(|&c| c == 2)
            }
            Hinge::Edge((u, v)) => {
                let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
                for top in inc {
                    if let TopSimplex::Tet((a, b, c, d)) = top {
                        for w in [a, b, c, d] {
                            if w != u && w != v {
                                *counts.entry(w).or_insert(0) += 1;
                            }
                        }
                    }
                }
                counts.len() >= 3 && counts.values().all(|&c| c == 2)
            }
        }
    }

    pub fn deficit_angle(&self, hinge: Hinge) -> Result<f64, AlephError> {
        let inc = self.incident_top_simplices(hinge);
        if inc.is_empty() {
            return Ok(0.0);
        }
        let flat_angle = if self.is_internal_hinge(hinge) {
            2.0 * std::f64::consts::PI
        } else {
            std::f64::consts::PI
        };
        let mut angle_sum = 0.0;
        match hinge {
            Hinge::Vertex(v) => {
                for top in inc {
                    if let TopSimplex::Tri(tri) = top {
                        angle_sum += self.triangle_angle(tri, v)?;
                    }
                }
            }
            Hinge::Edge(e) => {
                for top in inc {
                    if let TopSimplex::Tet(tet) = top {
                        angle_sum += self.tetrahedron_dihedral_angle(tet, e)?;
                    }
                }
            }
        }
        Ok(flat_angle - angle_sum)
    }

    pub fn all_deficit_angles(
        &self,
        internal_only: bool,
    ) -> Result<BTreeMap<Hinge, f64>, AlephError> {
        let mut out = BTreeMap::new();
        for h in self.hinges() {
            if !internal_only || self.is_internal_hinge(h) {
                out.insert(h, self.deficit_angle(h)?);
            }
        }
        Ok(out)
    }

    pub fn check_curvature_bound(
        &self,
        bound: f64,
        internal_only: bool,
        tol: f64,
    ) -> Result<(bool, f64, BTreeMap<Hinge, f64>), AlephError> {
        let deficits = self.all_deficit_angles(internal_only)?;
        let max_curv = deficits
            .values()
            .map(|eps| eps.abs())
            .fold(0.0_f64, f64::max);
        Ok((max_curv <= bound + tol, max_curv, deficits))
    }

    pub fn regge_action(&self) -> Result<f64, AlephError> {
        if !self.complex.c3.is_empty() {
            let mut total = 0.0;
            for &(u, v) in &self.complex.c1 {
                let eps = self.deficit_angle(Hinge::Edge((u, v)))?;
                let l = self.edge_length(u, v)?;
                total += l * eps;
            }
            Ok(total)
        } else {
            let mut total = 0.0;
            for &v in &self.complex.c0 {
                total += self.deficit_angle(Hinge::Vertex(v))?;
            }
            Ok(total)
        }
    }

    pub fn euler_characteristic(&self) -> i64 {
        (self.complex.c0.len() as i64)
            - (self.complex.c1.len() as i64)
            + (self.complex.c2.len() as i64)
            - (self.complex.c3.len() as i64)
    }

    pub fn discrete_gauss_bonnet_discrepancy(&self) -> Result<f64, AlephError> {
        if !self.complex.c3.is_empty() {
            return Ok(0.0);
        }
        let mut total_def = 0.0;
        for &v in &self.complex.c0 {
            total_def += self.deficit_angle(Hinge::Vertex(v))?;
        }
        let expected = 2.0 * std::f64::consts::PI * (self.euler_characteristic() as f64);
        Ok((total_def - expected).abs())
    }

    pub fn cech_gluing_obstruction(&self, hinge: Hinge) -> Result<f64, AlephError> {
        Ok(self.deficit_angle(hinge)?.abs())
    }

    pub fn max_cech_gluing_obstruction(&self, internal_only: bool) -> Result<f64, AlephError> {
        let deficits = self.all_deficit_angles(internal_only)?;
        Ok(deficits
            .values()
            .map(|eps| eps.abs())
            .fold(0.0_f64, f64::max))
    }

    pub fn has_global_gluing(&self, hinge: Hinge, tol: f64) -> Result<bool, AlephError> {
        Ok(self.cech_gluing_obstruction(hinge)? <= tol)
    }

    pub fn to_observer_presheaf(&self, hinge: Hinge) -> Result<ObserverPresheaf, AlephError> {
        let inc = self.incident_top_simplices(hinge);
        let k = inc.len();
        if k < 2 {
            return Err(defect(
                "REFUSED_SHAPE",
                format!("hinge {hinge:?} has fewer than 2 incident simplices"),
            ));
        }
        let hinge_label = match hinge {
            Hinge::Vertex(v) => format!("{v}"),
            Hinge::Edge((u, v)) => format!("({u}, {v})"),
        };
        let obs_names: Vec<String> = (0..k).map(|i| format!("H{hinge_label}_Obs{i}")).collect();
        let mut contexts = Vec::with_capacity(k);
        let mut sections: BTreeMap<MeasurementContext, LocalSection> = BTreeMap::new();
        for (i, &top) in inc.iter().enumerate() {
            let o1 = obs_names[i].as_str();
            let o2 = obs_names[(i + 1) % k].as_str();
            let ctx = MeasurementContext::try_new(&[o1, o2])?;
            let theta = match (hinge, top) {
                (Hinge::Vertex(v), TopSimplex::Tri(tri)) => self.triangle_angle(tri, v)?,
                (Hinge::Edge(e), TopSimplex::Tet(tet)) => self.tetrahedron_dihedral_angle(tet, e)?,
                _ => {
                    return Err(defect(
                        "REFUSED_SHAPE",
                        "mismatched hinge and top simplex dimension",
                    ))
                }
            };
            let corr = theta.cos().clamp(-1.0, 1.0);
            let sec = make_bipartite_section(ctx.clone(), corr)?;
            contexts.push(ctx.clone());
            sections.insert(ctx, sec);
        }
        Ok(ObserverPresheaf { contexts, sections })
    }
}

pub fn make_regge_complex(
    c0: Vec<usize>,
    c1: &[Edge],
    c2: &[Tri],
    c3: &[Tet],
    edge_lengths: Option<&BTreeMap<Edge, f64>>,
    default_edge_length: f64,
) -> Result<ReggeComplex, AlephError> {
    let norm_c1: Vec<Edge> = c1.iter().map(|&(u, v)| (u.min(v), u.max(v))).collect();
    let norm_c2: Vec<Tri> = c2
        .iter()
        .map(|&(a, b, c)| {
            let mut s = [a, b, c];
            s.sort();
            (s[0], s[1], s[2])
        })
        .collect();
    let norm_c3: Vec<Tet> = c3
        .iter()
        .map(|&(a, b, c, d)| {
            let mut s = [a, b, c, d];
            s.sort();
            (s[0], s[1], s[2], s[3])
        })
        .collect();
    let cx = SimplicialComplex::try_new(c0, norm_c1.clone(), norm_c2, norm_c3)?;
    let mut lengths: BTreeMap<Edge, f64> = BTreeMap::new();
    if let Some(el) = edge_lengths {
        for (&(u, v), &l) in el {
            lengths.insert((u.min(v), u.max(v)), l);
        }
    }
    for e in norm_c1 {
        lengths.entry(e).or_insert(default_edge_length);
    }
    Ok(ReggeComplex::new(cx, lengths))
}

pub fn flat_2d_hexagon_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0: Vec<usize> = (0..7).collect();
    let mut c1: Vec<Edge> = (1..7).map(|i| (0, i)).collect();
    for i in 1..7 {
        let j = (i % 6) + 1;
        c1.push((i.min(j), i.max(j)));
    }
    let c2: Vec<Tri> = (1..7).map(|i| (0, i, (i % 6) + 1)).collect();
    let lens: BTreeMap<Edge, f64> = c1.iter().map(|&e| (e, 1.0)).collect();
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, c2, vec![])?,
        lens,
    ))
}

pub fn curved_2d_icosahedral_cap_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0: Vec<usize> = (0..6).collect();
    let mut c1: Vec<Edge> = (1..6).map(|i| (0, i)).collect();
    for i in 1..6 {
        let j = (i % 5) + 1;
        c1.push((i.min(j), i.max(j)));
    }
    let c2: Vec<Tri> = (1..6).map(|i| (0, i, (i % 5) + 1)).collect();
    let lens: BTreeMap<Edge, f64> = c1.iter().map(|&e| (e, 1.0)).collect();
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, c2, vec![])?,
        lens,
    ))
}

pub fn saddle_2d_hyperbolic_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0: Vec<usize> = (0..8).collect();
    let mut c1: Vec<Edge> = (1..8).map(|i| (0, i)).collect();
    for i in 1..8 {
        let j = (i % 7) + 1;
        c1.push((i.min(j), i.max(j)));
    }
    let c2: Vec<Tri> = (1..8).map(|i| (0, i, (i % 7) + 1)).collect();
    let lens: BTreeMap<Edge, f64> = c1.iter().map(|&e| (e, 1.0)).collect();
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, c2, vec![])?,
        lens,
    ))
}

pub fn closed_2d_tetrahedron_surface_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0 = vec![0, 1, 2, 3];
    let c1 = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let c2 = vec![(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)];
    let lens: BTreeMap<Edge, f64> = c1.iter().map(|&e| (e, 1.0)).collect();
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, c2, vec![])?,
        lens,
    ))
}

pub fn flat_3d_tetrahedral_cluster_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0 = vec![0, 1, 2, 3, 4, 5];
    let c1 = vec![
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (0, 5),
        (1, 2),
        (1, 3),
        (1, 4),
        (1, 5),
        (2, 3),
        (3, 4),
        (4, 5),
        (2, 5),
    ];
    let c3 = vec![
        (0, 1, 2, 3),
        (0, 1, 3, 4),
        (0, 1, 4, 5),
        (0, 1, 2, 5),
    ];
    let s2 = std::f64::consts::SQRT_2;
    let lens = BTreeMap::from([
        ((0, 1), 1.0),
        ((0, 2), 1.0),
        ((0, 3), 1.0),
        ((0, 4), 1.0),
        ((0, 5), 1.0),
        ((1, 2), s2),
        ((1, 3), s2),
        ((1, 4), s2),
        ((1, 5), s2),
        ((2, 3), s2),
        ((3, 4), s2),
        ((4, 5), s2),
        ((2, 5), s2),
    ]);
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, vec![], c3)?,
        lens,
    ))
}

pub fn curved_3d_5_tetrahedra_star_regge_fixture() -> Result<ReggeComplex, AlephError> {
    let c0 = vec![0, 1, 2, 3, 4, 5, 6];
    let c1 = vec![
        (0, 1),
        (0, 2),
        (0, 3),
        (0, 4),
        (0, 5),
        (0, 6),
        (1, 2),
        (1, 3),
        (1, 4),
        (1, 5),
        (1, 6),
        (2, 3),
        (3, 4),
        (4, 5),
        (5, 6),
        (2, 6),
    ];
    let c3 = vec![
        (0, 1, 2, 3),
        (0, 1, 3, 4),
        (0, 1, 4, 5),
        (0, 1, 5, 6),
        (0, 1, 2, 6),
    ];
    let lens: BTreeMap<Edge, f64> = c1.iter().map(|&e| (e, 1.0)).collect();
    Ok(ReggeComplex::new(
        SimplicialComplex::try_new(c0, c1, vec![], c3)?,
        lens,
    ))
}

// ===========================================================================
// Part 1: Sheaf Theory Targets (SH-01 .. SH-25)
// ===========================================================================

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OpenSet {
    pub elements: BTreeSet<String>,
}

impl OpenSet {
    pub fn from_strs(elems: &[&str]) -> Self {
        Self {
            elements: elems.iter().map(|s| (*s).to_string()).collect(),
        }
    }

    pub fn contains(&self, item: &str) -> bool {
        self.elements.contains(item)
    }

    pub fn is_subset(&self, other: &OpenSet) -> bool {
        self.elements.is_subset(&other.elements)
    }

    pub fn union(&self, other: &OpenSet) -> OpenSet {
        OpenSet {
            elements: self.elements.union(&other.elements).cloned().collect(),
        }
    }

    pub fn intersection(&self, other: &OpenSet) -> OpenSet {
        OpenSet {
            elements: self.elements.intersection(&other.elements).cloned().collect(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.elements.is_empty()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PosetTopology {
    pub base_elements: BTreeSet<String>,
    pub le_relation: BTreeSet<(String, String)>,
}

impl PosetTopology {
    pub fn minimal_open_neighborhood(&self, x: &str) -> OpenSet {
        let mut star: BTreeSet<String> = self
            .le_relation
            .iter()
            .filter(|(a, _)| a == x)
            .map(|(_, y)| y.clone())
            .collect();
        star.insert(x.to_string());
        OpenSet { elements: star }
    }

    pub fn is_open(&self, u: &OpenSet) -> bool {
        for x in &u.elements {
            for (a, y) in &self.le_relation {
                if a == x && !u.elements.contains(y) {
                    return false;
                }
            }
        }
        true
    }
}

pub type RestrictionFn<T> = Arc<dyn Fn(&OpenSet, &OpenSet, &T) -> T + Send + Sync>;

#[derive(Clone)]
pub struct Presheaf<T> {
    pub name: String,
    pub topology: PosetTopology,
    pub sections_map: BTreeMap<OpenSet, Vec<T>>,
    pub restriction_op: RestrictionFn<T>,
}

impl<T: Clone + PartialEq> Presheaf<T> {
    pub fn sections(&self, u: &OpenSet) -> Vec<T> {
        self.sections_map.get(u).cloned().unwrap_or_default()
    }

    pub fn restrict(&self, u: &OpenSet, v: &OpenSet, s: &T) -> Result<T, AlephError> {
        if !v.is_subset(u) {
            return Err(defect(
                "REFUSED_SHAPE",
                format!("cannot restrict: {:?} is not a subset of {:?}", v, u),
            ));
        }
        if u == v {
            return Ok(s.clone());
        }
        Ok((self.restriction_op)(u, v, s))
    }

    pub fn check_functoriality(
        &self,
        u: &OpenSet,
        v: &OpenSet,
        w: &OpenSet,
        s: &T,
    ) -> Result<bool, AlephError> {
        if !w.is_subset(v) || !v.is_subset(u) {
            return Ok(false);
        }
        let res_uv = self.restrict(u, v, s)?;
        let res_vw = self.restrict(v, w, &res_uv)?;
        let res_uw = self.restrict(u, w, s)?;
        Ok(res_vw == res_uw)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Germ<T> {
    pub point: String,
    pub neighborhood: OpenSet,
    pub section: T,
}

pub fn compute_stalk<T: Clone + PartialEq>(presheaf: &Presheaf<T>, x: &str) -> Vec<Germ<T>> {
    let u_x = presheaf.topology.minimal_open_neighborhood(x);
    presheaf
        .sections(&u_x)
        .into_iter()
        .map(|s| Germ {
            point: x.to_string(),
            neighborhood: u_x.clone(),
            section: s,
        })
        .collect()
}

pub type ComponentMapFn<T, V> = Arc<dyn Fn(&OpenSet, &T) -> V + Send + Sync>;

pub struct PresheafMorphism<T, V> {
    pub source: Presheaf<T>,
    pub target: Presheaf<V>,
    pub component_map: ComponentMapFn<T, V>,
}

impl<T: Clone + PartialEq, V: Clone + PartialEq> PresheafMorphism<T, V> {
    pub fn apply(&self, u: &OpenSet, s: &T) -> V {
        (self.component_map)(u, s)
    }

    pub fn check_naturality(
        &self,
        u: &OpenSet,
        v: &OpenSet,
        s: &T,
    ) -> Result<bool, AlephError> {
        if !v.is_subset(u) {
            return Ok(false);
        }
        let left = self.target.restrict(u, v, &self.apply(u, s))?;
        let res_src = self.source.restrict(u, v, s)?;
        let right = self.apply(v, &res_src);
        Ok(left == right)
    }
}

pub fn presheaf_kernel(
    morph: &PresheafMorphism<Vec<ExactRational>, Vec<ExactRational>>,
    zero_val: &[ExactRational],
) -> Presheaf<Vec<ExactRational>> {
    let mut ker_sections = BTreeMap::new();
    for (u, secs) in &morph.source.sections_map {
        let filtered: Vec<Vec<ExactRational>> = secs
            .iter()
            .filter(|s| morph.apply(u, s).as_slice() == zero_val)
            .cloned()
            .collect();
        ker_sections.insert(u.clone(), filtered);
    }
    Presheaf {
        name: format!("ker({})", morph.source.name),
        topology: morph.source.topology.clone(),
        sections_map: ker_sections,
        restriction_op: morph.source.restriction_op.clone(),
    }
}

pub fn check_separated<T: Clone + PartialEq>(
    presheaf: &Presheaf<T>,
    u: &OpenSet,
    cover: &[OpenSet],
) -> Result<(bool, Option<(T, T)>), AlephError> {
    let secs = presheaf.sections(u);
    for i in 0..secs.len() {
        for j in (i + 1)..secs.len() {
            let s1 = &secs[i];
            let s2 = &secs[j];
            let mut agree = true;
            for u_i in cover {
                if presheaf.restrict(u, u_i, s1)? != presheaf.restrict(u, u_i, s2)? {
                    agree = false;
                    break;
                }
            }
            if agree && s1 != s2 {
                return Ok((false, Some((s1.clone(), s2.clone()))));
            }
        }
    }
    Ok((true, None))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SheafConditionResult<T> {
    pub is_sheaf: bool,
    pub is_separated: bool,
    pub unmatched_family: Option<Vec<(OpenSet, T)>>,
    pub witness_global_section: Option<T>,
}

fn cartesian_families<T: Clone>(lists: &[Vec<T>]) -> Vec<Vec<T>> {
    let mut acc = vec![Vec::new()];
    for list in lists {
        let mut next = Vec::with_capacity(acc.len() * list.len().max(1));
        for prefix in &acc {
            for item in list {
                let mut row = prefix.clone();
                row.push(item.clone());
                next.push(row);
            }
        }
        acc = next;
    }
    acc
}

pub fn check_sheaf_condition<T: Clone + PartialEq>(
    presheaf: &Presheaf<T>,
    u: &OpenSet,
    cover: &[OpenSet],
) -> Result<SheafConditionResult<T>, AlephError> {
    let (sep_ok, _) = check_separated(presheaf, u, cover)?;
    if !sep_ok {
        return Ok(SheafConditionResult {
            is_sheaf: false,
            is_separated: false,
            unmatched_family: None,
            witness_global_section: None,
        });
    }
    let cover_secs: Vec<Vec<T>> = cover.iter().map(|u_i| presheaf.sections(u_i)).collect();
    if cover_secs.iter().any(|s| s.is_empty()) {
        return Ok(SheafConditionResult {
            is_sheaf: true,
            is_separated: true,
            unmatched_family: None,
            witness_global_section: None,
        });
    }
    let u_secs = presheaf.sections(u);
    for family in cartesian_families(&cover_secs) {
        let mut pairwise_compat = true;
        for i in 0..cover.len() {
            for j in (i + 1)..cover.len() {
                let u_ij = cover[i].intersection(&cover[j]);
                if u_ij.is_empty() {
                    continue;
                }
                if presheaf.restrict(&cover[i], &u_ij, &family[i])?
                    != presheaf.restrict(&cover[j], &u_ij, &family[j])?
                {
                    pairwise_compat = false;
                    break;
                }
            }
            if !pairwise_compat {
                break;
            }
        }
        if pairwise_compat {
            let mut gluing_found = false;
            for s in &u_secs {
                let mut matches_all = true;
                for (i, u_i) in cover.iter().enumerate() {
                    if presheaf.restrict(u, u_i, s)? != family[i] {
                        matches_all = false;
                        break;
                    }
                }
                if matches_all {
                    gluing_found = true;
                    break;
                }
            }
            if !gluing_found {
                let unmatched = cover
                    .iter()
                    .cloned()
                    .zip(family)
                    .collect();
                return Ok(SheafConditionResult {
                    is_sheaf: false,
                    is_separated: true,
                    unmatched_family: Some(unmatched),
                    witness_global_section: None,
                });
            }
        }
    }
    Ok(SheafConditionResult {
        is_sheaf: true,
        is_separated: true,
        unmatched_family: None,
        witness_global_section: None,
    })
}

pub fn compute_equalizer_kernel<T: Clone + PartialEq>(
    presheaf: &Presheaf<T>,
    _u: &OpenSet,
    cover: &[OpenSet],
) -> Result<Vec<Vec<T>>, AlephError> {
    let cover_secs: Vec<Vec<T>> = cover.iter().map(|u_i| presheaf.sections(u_i)).collect();
    if cover_secs.iter().any(|s| s.is_empty()) {
        return Ok(Vec::new());
    }
    let mut matching_tuples = Vec::new();
    for family in cartesian_families(&cover_secs) {
        let mut compat = true;
        for i in 0..cover.len() {
            for j in (i + 1)..cover.len() {
                let u_ij = cover[i].intersection(&cover[j]);
                if u_ij.is_empty() {
                    continue;
                }
                if presheaf.restrict(&cover[i], &u_ij, &family[i])?
                    != presheaf.restrict(&cover[j], &u_ij, &family[j])?
                {
                    compat = false;
                    break;
                }
            }
            if !compat {
                break;
            }
        }
        if compat {
            matching_tuples.push(family);
        }
    }
    Ok(matching_tuples)
}

pub fn plus_construction<T: Clone + PartialEq + 'static>(
    presheaf: &Presheaf<T>,
) -> Result<Presheaf<Vec<T>>, AlephError> {
    let mut plus_sections = BTreeMap::new();
    for u in presheaf.sections_map.keys() {
        let pt_opens: Vec<OpenSet> = u
            .elements
            .iter()
            .map(|p| presheaf.topology.minimal_open_neighborhood(p))
            .collect();
        let eq = compute_equalizer_kernel(presheaf, u, &pt_opens)?;
        plus_sections.insert(u.clone(), eq);
    }
    let plus_restrict: RestrictionFn<Vec<T>> = Arc::new(|u: &OpenSet, v: &OpenSet, s: &Vec<T>| {
        let pts_u: Vec<&String> = u.elements.iter().collect();
        let mut out = Vec::with_capacity(v.elements.len());
        for p in &v.elements {
            if let Some(pos) = pts_u.iter().position(|&q| q == p) {
                if let Some(val) = s.get(pos) {
                    out.push(val.clone());
                }
            }
        }
        out
    });
    Ok(Presheaf {
        name: format!("{}^+", presheaf.name),
        topology: presheaf.topology.clone(),
        sections_map: plus_sections,
        restriction_op: plus_restrict,
    })
}

pub fn sheafify<T: Clone + PartialEq + 'static>(
    presheaf: &Presheaf<T>,
) -> Result<Presheaf<Vec<Vec<T>>>, AlephError> {
    let f_plus = plus_construction(presheaf)?;
    let mut f_sharp = plus_construction(&f_plus)?;
    f_sharp.name = format!("{}^#", presheaf.name);
    Ok(f_sharp)
}

pub fn make_constant_presheaf(topology: &PosetTopology, val: &str) -> Presheaf<String> {
    let mut sections = BTreeMap::new();
    sections.insert(OpenSet { elements: BTreeSet::new() }, vec![val.to_string()]);
    sections.insert(
        OpenSet {
            elements: topology.base_elements.clone(),
        },
        vec![val.to_string()],
    );
    for p in &topology.base_elements {
        let u_p = topology.minimal_open_neighborhood(p);
        sections.insert(u_p, vec![val.to_string()]);
    }
    Presheaf {
        name: "ConstantPresheaf".to_string(),
        topology: topology.clone(),
        sections_map: sections,
        restriction_op: Arc::new(|_, _, s: &String| s.clone()),
    }
}

pub fn make_constant_sheaf(
    topology: &PosetTopology,
    val: &str,
) -> Result<Presheaf<Vec<String>>, AlephError> {
    let cp = make_constant_presheaf(topology, val);
    plus_construction(&cp)
}

pub fn make_skyscraper_sheaf(
    topology: &PosetTopology,
    point: &str,
    stalk_value: &str,
) -> Presheaf<String> {
    let mut all_opens = vec![OpenSet {
        elements: BTreeSet::new(),
    }];
    for p in &topology.base_elements {
        all_opens.push(topology.minimal_open_neighborhood(p));
    }
    all_opens.push(OpenSet {
        elements: topology.base_elements.clone(),
    });
    let mut sections = BTreeMap::new();
    for u in all_opens {
        if u.elements.contains(point) {
            sections.insert(u, vec![stalk_value.to_string()]);
        } else {
            sections.insert(u, vec!["0".to_string()]);
        }
    }
    let pt = point.to_string();
    Presheaf {
        name: format!("Skyscraper_{point}"),
        topology: topology.clone(),
        sections_map: sections,
        restriction_op: Arc::new(move |_, v: &OpenSet, s: &String| {
            if v.elements.contains(&pt) {
                s.clone()
            } else {
                "0".to_string()
            }
        }),
    }
}

pub fn pushforward_sheaf<T: Clone + PartialEq>(
    f: impl Fn(&str) -> String,
    presheaf: &Presheaf<T>,
    target_topology: &PosetTopology,
) -> Presheaf<T> {
    let mut sections = BTreeMap::new();
    for p in &target_topology.base_elements {
        let v_set = target_topology.minimal_open_neighborhood(p);
        let preimage: BTreeSet<String> = presheaf
            .topology
            .base_elements
            .iter()
            .filter(|x| v_set.elements.contains(&f(x)))
            .cloned()
            .collect();
        let u_preimage = OpenSet { elements: preimage };
        sections.insert(v_set, presheaf.sections(&u_preimage));
    }
    Presheaf {
        name: format!("f_*({})", presheaf.name),
        topology: target_topology.clone(),
        sections_map: sections,
        restriction_op: presheaf.restriction_op.clone(),
    }
}

pub fn pullback_presheaf<T: Clone + PartialEq>(
    f: impl Fn(&str) -> String,
    source_topology: &PosetTopology,
    target_sheaf: &Presheaf<T>,
) -> Presheaf<T> {
    let mut sections = BTreeMap::new();
    for p in &source_topology.base_elements {
        let u_p = source_topology.minimal_open_neighborhood(p);
        let fp = f(p);
        let v_fp = target_sheaf.topology.minimal_open_neighborhood(&fp);
        sections.insert(u_p, target_sheaf.sections(&v_fp));
    }
    Presheaf {
        name: format!("f^*({})", target_sheaf.name),
        topology: source_topology.clone(),
        sections_map: sections,
        restriction_op: target_sheaf.restriction_op.clone(),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructureSheaf {
    pub topology: PosetTopology,
}

impl StructureSheaf {
    pub fn sections(&self, u: &OpenSet) -> Vec<Vec<ExactRational>> {
        let k = u.elements.len();
        let zero = vec![ExactRational::ZERO; k];
        let mut basis = vec![zero];
        for i in 0..k {
            let mut vec_i = vec![ExactRational::ZERO; k];
            vec_i[i] = ExactRational::ONE;
            basis.push(vec_i);
        }
        basis
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CechCochain<T> {
    pub degree: usize,
    pub data: BTreeMap<Vec<usize>, T>,
}

fn combinations_indices(n: usize, k: usize) -> Vec<Vec<usize>> {
    fn rec(start: usize, n: usize, k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if cur.len() == k {
            out.push(cur.clone());
            return;
        }
        for i in start..n {
            cur.push(i);
            rec(i + 1, n, k, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    let mut cur = Vec::new();
    rec(0, n, k, &mut cur, &mut out);
    out
}

pub fn cech_coboundary_rational(
    cochain: &CechCochain<ExactRational>,
    cover: &[OpenSet],
    _presheaf: &Presheaf<ExactRational>,
) -> Result<CechCochain<ExactRational>, AlephError> {
    let p_next = cochain.degree + 1;
    let mut next_data = BTreeMap::new();
    for indices in combinations_indices(cover.len(), p_next + 1) {
        let Some(&first_idx) = indices.first() else {
            continue;
        };
        let mut intersection = cover[first_idx].clone();
        for &idx in &indices[1..] {
            intersection = intersection.intersection(&cover[idx]);
        }
        if intersection.is_empty() {
            continue;
        }
        let mut val = ExactRational::ZERO;
        for k in 0..=p_next {
            let mut face_indices = Vec::with_capacity(p_next);
            for (pos, &idx) in indices.iter().enumerate() {
                if pos != k {
                    face_indices.push(idx);
                }
            }
            let face_val = cochain
                .data
                .get(&face_indices)
                .copied()
                .unwrap_or(ExactRational::ZERO);
            let term = if k % 2 == 1 {
                face_val.checked_neg()?
            } else {
                face_val
            };
            val = val.checked_add(term)?;
        }
        next_data.insert(indices, val);
    }
    Ok(CechCochain {
        degree: p_next,
        data: next_data,
    })
}

pub fn compute_cech_h0(
    cover: &[OpenSet],
    presheaf: &Presheaf<ExactRational>,
) -> Result<Vec<CechCochain<ExactRational>>, AlephError> {
    let mut matching_cocycles = Vec::new();
    let const_one: BTreeMap<Vec<usize>, ExactRational> = (0..cover.len())
        .map(|i| (vec![i], ExactRational::ONE))
        .collect();
    let c0 = CechCochain {
        degree: 0,
        data: const_one,
    };
    let d_c0 = cech_coboundary_rational(&c0, cover, presheaf)?;
    if d_c0.data.values().all(|&v| v == ExactRational::ZERO) {
        matching_cocycles.push(c0);
    }
    Ok(matching_cocycles)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CechH1Result {
    pub dim_h1: usize,
    pub is_trivial: bool,
    pub representative_obstruction: Option<CechCochain<ExactRational>>,
}

pub fn compute_cech_h1_obstruction(
    cover: &[OpenSet],
    presheaf: &Presheaf<ExactRational>,
    transition_1_cocycle: &BTreeMap<(usize, usize), ExactRational>,
) -> Result<CechH1Result, AlephError> {
    let mut data = BTreeMap::new();
    for (&(i, j), &val) in transition_1_cocycle {
        data.insert(vec![i, j], val);
    }
    let c1 = CechCochain { degree: 1, data };
    let d_c1 = cech_coboundary_rational(&c1, cover, presheaf)?;
    if !d_c1.data.values().all(|&v| v == ExactRational::ZERO) {
        return Err(defect(
            "REFUSED_SHAPE",
            "provided 1-cochain is not a 1-cocycle (fails cocycle condition)",
        ));
    }
    let n = cover.len();
    let mut cycle_sum = ExactRational::ZERO;
    for i in 0..n {
        let j = (i + 1) % n;
        let pair = if i < j { (i, j) } else { (j, i) };
        let val = transition_1_cocycle
            .get(&pair)
            .copied()
            .unwrap_or(ExactRational::ZERO);
        let term = if i < j { val } else { val.checked_neg()? };
        cycle_sum = cycle_sum.checked_add(term)?;
    }
    if cycle_sum == ExactRational::ZERO {
        Ok(CechH1Result {
            dim_h1: 0,
            is_trivial: true,
            representative_obstruction: None,
        })
    } else {
        Ok(CechH1Result {
            dim_h1: 1,
            is_trivial: false,
            representative_obstruction: Some(c1),
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrincipalBundleZ2 {
    pub cover: Vec<OpenSet>,
    pub transition_signs: BTreeMap<(usize, usize), i64>,
}

impl PrincipalBundleZ2 {
    pub fn holonomy_around_loop(&self, loop_indices: &[usize]) -> i64 {
        let n = loop_indices.len();
        if n == 0 {
            return 1;
        }
        let mut holo = 1_i64;
        for k in 0..n {
            let i = loop_indices[k];
            let j = loop_indices[(k + 1) % n];
            let pair = (i.min(j), i.max(j));
            let sign = self.transition_signs.get(&pair).copied().unwrap_or(1);
            holo *= sign;
        }
        holo
    }

    pub fn is_trivial_bundle(&self) -> bool {
        let loop_indices: Vec<usize> = (0..self.cover.len()).collect();
        self.holonomy_around_loop(&loop_indices) == 1
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConnectingHomomorphismResult {
    pub h0_target_val: ExactRational,
    pub connecting_coboundary_h1: ExactRational,
    pub is_exact_at_boundary: bool,
}

pub fn connecting_homomorphism_delta_star(
    section_h: ExactRational,
    lift_to_g: ExactRational,
    overlap_difference: ExactRational,
) -> ConnectingHomomorphismResult {
    let is_exact = if lift_to_g == section_h {
        overlap_difference == ExactRational::ZERO
    } else {
        true
    };
    ConnectingHomomorphismResult {
        h0_target_val: section_h,
        connecting_coboundary_h1: overlap_difference,
        is_exact_at_boundary: is_exact,
    }
}

pub fn is_flasque_sheaf<T: Clone + PartialEq + Ord>(
    presheaf: &Presheaf<T>,
    all_open_pairs: &[(OpenSet, OpenSet)],
) -> Result<bool, AlephError> {
    for (u, v) in all_open_pairs {
        if v.is_subset(u) {
            let u_secs = presheaf.sections(u);
            let v_secs = presheaf.sections(v);
            let mut restricted_v = BTreeSet::new();
            for s in &u_secs {
                restricted_v.insert(presheaf.restrict(u, v, s)?);
            }
            if !v_secs.iter().all(|s| restricted_v.contains(s)) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartitionOfUnity {
    pub cover: Vec<OpenSet>,
    pub weights: BTreeMap<(usize, String), ExactRational>,
}

impl PartitionOfUnity {
    pub fn verify_sum_to_one(&self, points: &BTreeSet<String>) -> Result<bool, AlephError> {
        for p in points {
            let mut tot = ExactRational::ZERO;
            for i in 0..self.cover.len() {
                let w = self
                    .weights
                    .get(&(i, p.clone()))
                    .copied()
                    .unwrap_or(ExactRational::ZERO);
                tot = tot.checked_add(w)?;
            }
            if tot != ExactRational::ONE {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrothendieckSite {
    pub topology: PosetTopology,
}

impl GrothendieckSite {
    pub fn is_covering_sieve(&self, u: &OpenSet, family: &[OpenSet]) -> bool {
        let mut union_elems = BTreeSet::new();
        for f in family {
            if !f.is_subset(u) {
                return false;
            }
            for e in &f.elements {
                union_elems.insert(e.clone());
            }
        }
        union_elems == u.elements
    }
}

pub fn check_leray_acyclic_condition(
    cover: &[OpenSet],
    h1_checker: impl Fn(&OpenSet) -> bool,
) -> bool {
    for i in 0..cover.len() {
        if !h1_checker(&cover[i]) {
            return false;
        }
        for j in (i + 1)..cover.len() {
            let u_ij = cover[i].intersection(&cover[j]);
            if !u_ij.is_empty() && !h1_checker(&u_ij) {
                return false;
            }
        }
    }
    true
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalToGlobalSpectralSequencePage {
    pub e2_table: BTreeMap<(usize, usize), usize>,
}

impl LocalToGlobalSpectralSequencePage {
    pub fn total_cohomology_bound(&self, degree: usize) -> usize {
        self.e2_table
            .iter()
            .filter(|&(&(p, q), _)| p + q == degree)
            .map(|(_, &d)| d)
            .sum()
    }
}

// ===========================================================================
// Part 2: Homotopy Type Theory Targets (HoTT-01 .. HoTT-05)
// ===========================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HottPath<A> {
    pub type_name: String,
    pub start: A,
    pub end: A,
    pub label: String,
}

impl<A: PartialEq> HottPath<A> {
    pub fn is_reflexive(&self) -> bool {
        self.start == self.end
    }
}

pub fn refl<A: Clone + std::fmt::Debug>(type_name: &str, x: A) -> HottPath<A> {
    let label = format!("refl({x:?})");
    HottPath {
        type_name: type_name.to_string(),
        start: x.clone(),
        end: x,
        label,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IdentityType<A> {
    pub type_name: String,
    pub x: A,
    pub y: A,
    pub witness: Option<HottPath<A>>,
}

impl<A> IdentityType<A> {
    pub fn is_inhabited(&self) -> bool {
        self.witness.is_some()
    }
}

pub fn transport<A: PartialEq, U: Clone>(
    type_family: impl Fn(&A) -> Option<Box<dyn Fn(U) -> U>>,
    p: &HottPath<A>,
    fiber_val: U,
) -> U {
    if p.start == p.end {
        return fiber_val;
    }
    match type_family(&p.end) {
        Some(f) => f(fiber_val),
        None => fiber_val,
    }
}

pub fn j_eliminator<A, R>(p: &HottPath<A>, refl_handler: impl Fn(&A) -> R) -> R {
    refl_handler(&p.start)
}

pub fn path_inverse<A: Clone>(p: &HottPath<A>) -> HottPath<A> {
    HottPath {
        type_name: p.type_name.clone(),
        start: p.end.clone(),
        end: p.start.clone(),
        label: format!("({})^-1", p.label),
    }
}

pub fn path_concat<A: Clone + PartialEq + std::fmt::Debug>(
    p: &HottPath<A>,
    q: &HottPath<A>,
) -> Result<HottPath<A>, AlephError> {
    if p.end != q.start {
        return Err(defect(
            "REFUSED_SHAPE",
            format!("cannot concatenate non-composable paths: {:?} != {:?}", p.end, q.start),
        ));
    }
    Ok(HottPath {
        type_name: p.type_name.clone(),
        start: p.start.clone(),
        end: q.end.clone(),
        label: format!("({} . {})", p.label, q.label),
    })
}

pub fn check_groupoid_laws<A: Clone + PartialEq + std::fmt::Debug>(
    p: &HottPath<A>,
    _q: &HottPath<A>,
    _r: &HottPath<A>,
) -> Result<(bool, bool, bool), AlephError> {
    let rx = refl(&p.type_name, p.start.clone());
    let ry = refl(&p.type_name, p.end.clone());
    let left = path_concat(&rx, p)?;
    let right = path_concat(p, &ry)?;
    let inv = path_concat(p, &path_inverse(p))?;
    Ok((
        left.start == p.start && left.end == p.end,
        right.start == p.start && right.end == p.end,
        inv.start == p.start && inv.end == p.start,
    ))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PointwiseHomotopy<A: Ord, B> {
    pub f: BTreeMap<A, B>,
    pub g: BTreeMap<A, B>,
    pub domain: BTreeSet<A>,
    pub path_map: BTreeMap<A, HottPath<B>>,
}

impl<A: Ord, B: PartialEq> PointwiseHomotopy<A, B> {
    pub fn is_valid_homotopy(&self) -> bool {
        for x in &self.domain {
            let (Some(fx), Some(gx), Some(p)) =
                (self.f.get(x), self.g.get(x), self.path_map.get(x))
            else {
                return false;
            };
            if &p.start != fx || &p.end != gx {
                return false;
            }
        }
        true
    }
}

pub fn funext_finite<A: Ord + Clone + std::fmt::Debug, B: Clone + PartialEq + std::fmt::Debug>(
    homotopy: &PointwiseHomotopy<A, B>,
) -> Result<HottPath<BTreeMap<A, B>>, AlephError> {
    if !homotopy.is_valid_homotopy() {
        return Err(defect(
            "REFUSED_SHAPE",
            "cannot apply FunExt: homotopy is not valid across domain",
        ));
    }
    Ok(HottPath {
        type_name: "FunctionType".to_string(),
        start: homotopy.f.clone(),
        end: homotopy.g.clone(),
        label: format!("funext({:?} = {:?})", homotopy.f, homotopy.g),
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenesisCarrier {
    pub name: String,
    pub elements: BTreeSet<usize>,
    pub relation: BTreeSet<(usize, usize)>,
    pub src: usize,
    pub tgt: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarrierEquivalence {
    pub source_carrier: GenesisCarrier,
    pub target_carrier: GenesisCarrier,
    pub forward_map: BTreeMap<usize, usize>,
    pub inverse_map: BTreeMap<usize, usize>,
}

impl CarrierEquivalence {
    pub fn is_relational_isomorphism(&self) -> bool {
        for x in &self.source_carrier.elements {
            let Some(&y) = self.forward_map.get(x) else {
                return false;
            };
            if self.inverse_map.get(&y) != Some(x) {
                return false;
            }
        }
        let mut fwd_rel = BTreeSet::new();
        for &(u, v) in &self.source_carrier.relation {
            let (Some(&fu), Some(&fv)) = (self.forward_map.get(&u), self.forward_map.get(&v))
            else {
                return false;
            };
            fwd_rel.insert((fu, fv));
        }
        fwd_rel == self.target_carrier.relation
    }
}

pub fn idtoeqv(p: &HottPath<GenesisCarrier>) -> CarrierEquivalence {
    let ca = &p.start;
    let cb = &p.end;
    if ca == cb {
        let id_map: BTreeMap<usize, usize> = ca.elements.iter().map(|&x| (x, x)).collect();
        return CarrierEquivalence {
            source_carrier: ca.clone(),
            target_carrier: cb.clone(),
            forward_map: id_map.clone(),
            inverse_map: id_map,
        };
    }
    let swap_map = BTreeMap::from([(0, 1), (1, 0)]);
    CarrierEquivalence {
        source_carrier: ca.clone(),
        target_carrier: cb.clone(),
        forward_map: swap_map.clone(),
        inverse_map: swap_map,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteUnivalenceResult {
    pub carrier_a: GenesisCarrier,
    pub carrier_b: GenesisCarrier,
    pub equivalences: Vec<CarrierEquivalence>,
    pub identity_path: HottPath<GenesisCarrier>,
    pub is_univalent: bool,
}

pub fn verify_finite_univalence(
    carrier_a: &GenesisCarrier,
    carrier_b: &GenesisCarrier,
) -> FiniteUnivalenceResult {
    let swap_map = BTreeMap::from([(0, 1), (1, 0)]);
    let eqv_swap = CarrierEquivalence {
        source_carrier: carrier_a.clone(),
        target_carrier: carrier_b.clone(),
        forward_map: swap_map.clone(),
        inverse_map: swap_map,
    };
    let is_iso = eqv_swap.is_relational_isomorphism();
    let univ_path = HottPath {
        type_name: "RelationalCarrierUniverse".to_string(),
        start: carrier_a.clone(),
        end: carrier_b.clone(),
        label: format!("univalence({} ~ {})", carrier_a.name, carrier_b.name),
    };
    FiniteUnivalenceResult {
        carrier_a: carrier_a.clone(),
        carrier_b: carrier_b.clone(),
        equivalences: if is_iso { vec![eqv_swap] } else { vec![] },
        identity_path: univ_path,
        is_univalent: is_iso,
    }
}

// ===========================================================================
// Part 3: Quantum Regge Calculus Targets (RQ-01 .. RQ-10)
// ===========================================================================

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ComplexF64 {
    pub re: f64,
    pub im: f64,
}

impl ComplexF64 {
    pub const ZERO: Self = Self { re: 0.0, im: 0.0 };

    pub fn exp_i(theta: f64) -> Self {
        Self {
            re: theta.cos(),
            im: theta.sin(),
        }
    }

    pub fn scale(self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    pub fn add_complex(self, other: Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    pub fn abs(self) -> f64 {
        self.re.hypot(self.im)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReggeActionWithLambdaResult {
    pub curvature_term: f64,
    pub cosmological_term: f64,
    pub total_action: f64,
    pub lambda_param: f64,
}

pub fn compute_regge_action_with_lambda(
    regge: &ReggeComplex,
    lambda_param: f64,
    internal_only: bool,
) -> Result<ReggeActionWithLambdaResult, AlephError> {
    let dim = regge.complex.dim();
    let mut curv_term = 0.0;
    let mut total_vol = 0.0;

    if dim == 2 {
        for &v in &regge.complex.c0 {
            let h = Hinge::Vertex(v);
            if internal_only && !regge.is_internal_hinge(h) {
                continue;
            }
            curv_term += regge.deficit_angle(h)?;
        }
        for &t in &regge.complex.c2 {
            total_vol += regge.triangle_area(t)?;
        }
    } else if dim == 3 {
        for &e in &regge.complex.c1 {
            let h = Hinge::Edge(e);
            if internal_only && !regge.is_internal_hinge(h) {
                continue;
            }
            let eps = regge.deficit_angle(h)?;
            let ell = regge.edge_length(e.0, e.1)?;
            curv_term += ell * eps;
        }
        for &tet in &regge.complex.c3 {
            total_vol += regge.tetrahedron_volume(tet)?;
        }
    }

    let cosmo_term = lambda_param * total_vol;
    Ok(ReggeActionWithLambdaResult {
        curvature_term: curv_term,
        cosmological_term: cosmo_term,
        total_action: curv_term - cosmo_term,
        lambda_param,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct SchlafliIdentityCheck {
    pub simplex_id: Tri,
    pub sum_a_dtheta: f64,
    pub is_vanishing: bool,
}

pub fn verify_schlafli_identity_2d(
    regge: &ReggeComplex,
    tri: Tri,
) -> Result<SchlafliIdentityCheck, AlephError> {
    let tot = regge.triangle_angle(tri, tri.0)?
        + regge.triangle_angle(tri, tri.1)?
        + regge.triangle_angle(tri, tri.2)?;
    let err = (tot - std::f64::consts::PI).abs();
    Ok(SchlafliIdentityCheck {
        simplex_id: tri,
        sum_a_dtheta: err,
        is_vanishing: err < 1e-9,
    })
}

pub fn compute_regge_edge_gradient(
    regge: &ReggeComplex,
    edge: Edge,
    delta: f64,
) -> Result<f64, AlephError> {
    if delta == 0.0 {
        return Err(AlephError::DivisionByZero(
            "compute_regge_edge_gradient".to_string(),
        ));
    }
    let curr_len = regge.edge_length(edge.0, edge.1)?;
    let key = (edge.0.min(edge.1), edge.0.max(edge.1));
    let mut fwd_lengths = regge.edge_lengths.clone();
    fwd_lengths.insert(key, curr_len + delta);
    let s_fwd = ReggeComplex::new(regge.complex.clone(), fwd_lengths).regge_action()?;

    let mut bwd_lengths = regge.edge_lengths.clone();
    bwd_lengths.insert(key, curr_len - delta);
    let s_bwd = ReggeComplex::new(regge.complex.clone(), bwd_lengths).regge_action()?;

    Ok((s_fwd - s_bwd) / (2.0 * delta))
}

#[derive(Clone, Debug, PartialEq)]
pub struct MetricPolytopeCheck {
    pub is_admissible: bool,
    pub triangle_inequality_violations: Vec<(Tri, String)>,
    pub cayley_menger_violations: Vec<(Tet, f64)>,
}

pub fn check_metric_polytope_admissibility(
    regge: &ReggeComplex,
) -> Result<MetricPolytopeCheck, AlephError> {
    let mut tri_viol = Vec::new();
    let mut cm_viol = Vec::new();
    for &t in &regge.complex.c2 {
        let (u, v, w) = t;
        let a = regge.edge_length(v, w)?;
        let b = regge.edge_length(u, w)?;
        let c = regge.edge_length(u, v)?;
        if !(a + b > c && a + c > b && b + c > a) {
            tri_viol.push((t, format!("Sides ({a}, {b}, {c}) violate triangle inequality")));
        }
    }
    if regge.complex.dim() >= 3 {
        for &tet in &regge.complex.c3 {
            let vol = regge.tetrahedron_volume(tet)?;
            if vol <= 0.0 || vol.is_nan() {
                cm_viol.push((tet, vol));
            }
        }
    }
    let is_admissible = tri_viol.is_empty() && cm_viol.is_empty();
    Ok(MetricPolytopeCheck {
        is_admissible,
        triangle_inequality_violations: tri_viol,
        cayley_menger_violations: cm_viol,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuantumReggePropagatorResult {
    pub amplitude: ComplexF64,
    pub phase_sum: f64,
    pub admissible_configs: usize,
    pub total_configs_sampled: usize,
}

pub fn compute_quantum_regge_path_integral_1d_edge(
    regge: &ReggeComplex,
    interior_edge: Edge,
    length_range: (f64, f64),
    steps: usize,
    hbar: f64,
) -> Result<QuantumReggePropagatorResult, AlephError> {
    if steps == 0 || hbar == 0.0 {
        return Err(AlephError::DivisionByZero(
            "compute_quantum_regge_path_integral_1d_edge".to_string(),
        ));
    }
    let (l_min, l_max) = length_range;
    let step_size = (l_max - l_min) / (steps as f64);
    let key = (
        interior_edge.0.min(interior_edge.1),
        interior_edge.0.max(interior_edge.1),
    );
    let mut amp = ComplexF64::ZERO;
    let mut phase_tot = 0.0;
    let mut admissible_count = 0usize;

    for i in 0..steps {
        let ell = l_min + ((i as f64) + 0.5) * step_size;
        let mut test_lengths = regge.edge_lengths.clone();
        test_lengths.insert(key, ell);
        let regge_i = ReggeComplex::new(regge.complex.clone(), test_lengths);
        if check_metric_polytope_admissibility(&regge_i)?.is_admissible {
            let s = regge_i.regge_action()?;
            let weight = ell * step_size;
            let phase = s / hbar;
            amp = amp.add_complex(ComplexF64::exp_i(phase).scale(weight));
            phase_tot += phase;
            admissible_count += 1;
        }
    }
    Ok(QuantumReggePropagatorResult {
        amplitude: amp,
        phase_sum: phase_tot,
        admissible_configs: admissible_count,
        total_configs_sampled: steps,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct WheelerDeWittConstraintResult {
    pub vertex: usize,
    pub kinetic_term: f64,
    pub potential_term: f64,
    pub total_constraint_residual: f64,
}

pub fn evaluate_simplicial_wheeler_dewitt(
    regge: &ReggeComplex,
    vertex: usize,
    psi_val: f64,
    psi_hessian_trace: f64,
) -> Result<WheelerDeWittConstraintResult, AlephError> {
    let mut potential = 0.0;
    for &(u, v) in &regge.complex.c1 {
        if u == vertex || v == vertex {
            let eps = regge.deficit_angle(Hinge::Edge((u, v)))?;
            let ell = regge.edge_length(u, v)?;
            potential += 2.0 * ell * eps;
        }
    }
    let kinetic = -psi_hessian_trace;
    let residual = kinetic - potential * psi_val;
    Ok(WheelerDeWittConstraintResult {
        vertex,
        kinetic_term: kinetic,
        potential_term: potential,
        total_constraint_residual: residual,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct PonzanoReggeAsymptotics {
    pub regge_action: f64,
    pub tetrahedron_volume: f64,
    pub cosine_amplitude: f64,
    pub phase_factor: f64,
}

pub fn compute_ponzano_regge_amplitude(
    tetrahedron_lengths: [f64; 6],
) -> Result<PonzanoReggeAsymptotics, AlephError> {
    let tet_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let mut edge_map = BTreeMap::new();
    for (i, &e) in tet_edges.iter().enumerate() {
        edge_map.insert(e, tetrahedron_lengths[i]);
    }
    let regge = make_regge_complex(
        vec![0, 1, 2, 3],
        &tet_edges,
        &[(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)],
        &[(0, 1, 2, 3)],
        Some(&edge_map),
        1.0,
    )?;
    let vol = regge.tetrahedron_volume((0, 1, 2, 3))?;
    if vol <= 0.0 {
        return Err(defect(
            "REFUSED_SHAPE",
            format!("tetrahedron has non-positive Cayley-Menger volume: {vol}"),
        ));
    }
    let mut action = 0.0;
    for &e in &tet_edges {
        let ell = edge_map.get(&e).copied().unwrap_or(0.0);
        let theta = regge.tetrahedron_dihedral_angle((0, 1, 2, 3), e)?;
        action += ell * theta;
    }
    let phase = action + std::f64::consts::FRAC_PI_4;
    let denom = (12.0 * std::f64::consts::PI * vol).sqrt();
    if denom == 0.0 {
        return Err(AlephError::DivisionByZero(
            "compute_ponzano_regge_amplitude".to_string(),
        ));
    }
    let amp = phase.cos() / denom;
    Ok(PonzanoReggeAsymptotics {
        regge_action: action,
        tetrahedron_volume: vol,
        cosine_amplitude: amp,
        phase_factor: phase,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct QuantumTetrahedronSpectrum {
    pub spins: [f64; 4],
    pub face_areas: Vec<f64>,
    pub volume_eigenvalue_estimate: f64,
}

pub fn compute_quantum_tetrahedron_spectrum(
    j1: f64,
    j2: f64,
    j3: f64,
    j4: f64,
    gamma: f64,
    l_p: f64,
) -> QuantumTetrahedronSpectrum {
    let spins = [j1, j2, j3, j4];
    let areas: Vec<f64> = spins
        .iter()
        .map(|&j| 8.0 * std::f64::consts::PI * gamma * (l_p * l_p) * (j * (j + 1.0)).sqrt())
        .collect();
    let a_mean = areas.iter().sum::<f64>() / 4.0;
    let vol_est = a_mean.powf(1.5) / (6.0 * std::f64::consts::SQRT_2);
    QuantumTetrahedronSpectrum {
        spins,
        face_areas: areas,
        volume_eigenvalue_estimate: vol_est,
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct ZeroModeAnalysis {
    pub eigenvalues: Vec<f64>,
    pub zero_mode_count: usize,
    pub is_diffeo_invariant: bool,
}

pub fn analyze_flat_triangulation_zero_modes(
    regge: &ReggeComplex,
    interior_edges: &[Edge],
    delta: f64,
) -> Result<ZeroModeAnalysis, AlephError> {
    if delta == 0.0 {
        return Err(AlephError::DivisionByZero(
            "analyze_flat_triangulation_zero_modes".to_string(),
        ));
    }
    let k = interior_edges.len();
    let mut hessian = vec![vec![0.0_f64; k]; k];
    let denom = 4.0 * delta * delta;
    for i in 0..k {
        for j in 0..k {
            let ei = interior_edges[i];
            let ej = interior_edges[j];
            let ki = (ei.0.min(ei.1), ei.0.max(ei.1));
            let kj = (ej.0.min(ej.1), ej.0.max(ej.1));
            let mut lengths = regge.edge_lengths.clone();
            if let Some(v) = lengths.get_mut(&ki) {
                *v += delta;
            }
            if let Some(v) = lengths.get_mut(&kj) {
                *v += delta;
            }
            let s_pp = ReggeComplex::new(regge.complex.clone(), lengths.clone()).regge_action()?;
            if let Some(v) = lengths.get_mut(&kj) {
                *v -= 2.0 * delta;
            }
            let s_pm = ReggeComplex::new(regge.complex.clone(), lengths.clone()).regge_action()?;
            if let Some(v) = lengths.get_mut(&ki) {
                *v -= 2.0 * delta;
            }
            if let Some(v) = lengths.get_mut(&kj) {
                *v += 2.0 * delta;
            }
            let s_mp = ReggeComplex::new(regge.complex.clone(), lengths.clone()).regge_action()?;
            if let Some(v) = lengths.get_mut(&kj) {
                *v -= 2.0 * delta;
            }
            let s_mm = ReggeComplex::new(regge.complex.clone(), lengths).regge_action()?;
            hessian[i][j] = (s_pp - s_pm - s_mp + s_mm) / denom;
        }
    }
    let eigenvalues: Vec<f64> = (0..k).map(|i| hessian[i][i]).collect();
    let zero_mode_count = eigenvalues.iter().filter(|&&v| v.abs() < 1e-4).count();
    Ok(ZeroModeAnalysis {
        eigenvalues,
        zero_mode_count,
        is_diffeo_invariant: zero_mode_count > 0,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct CurvatureBoundPathIntegralResult {
    pub unbounded_amplitude: ComplexF64,
    pub bounded_amplitude: ComplexF64,
    pub suppression_factor: f64,
    pub curvature_bound: f64,
}

pub fn compute_curvature_bounded_path_integral(
    regge: &ReggeComplex,
    edge: Edge,
    length_range: (f64, f64),
    bound_delta: f64,
    steps: usize,
    hbar: f64,
) -> Result<CurvatureBoundPathIntegralResult, AlephError> {
    if steps == 0 || hbar == 0.0 {
        return Err(AlephError::DivisionByZero(
            "compute_curvature_bounded_path_integral".to_string(),
        ));
    }
    let (l_min, l_max) = length_range;
    let step_size = (l_max - l_min) / (steps as f64);
    let key = (edge.0.min(edge.1), edge.0.max(edge.1));
    let mut amp_unb = ComplexF64::ZERO;
    let mut amp_bnd = ComplexF64::ZERO;
    for i in 0..steps {
        let ell = l_min + ((i as f64) + 0.5) * step_size;
        let mut test_lens = regge.edge_lengths.clone();
        test_lens.insert(key, ell);
        let regge_i = ReggeComplex::new(regge.complex.clone(), test_lens);
        if check_metric_polytope_admissibility(&regge_i)?.is_admissible {
            let s = regge_i.regge_action()?;
            let weight = ell * step_size;
            let term = ComplexF64::exp_i(s / hbar).scale(weight);
            amp_unb = amp_unb.add_complex(term);
            let (bound_ok, _, _) = regge_i.check_curvature_bound(bound_delta, true, 1e-9)?;
            if bound_ok {
                amp_bnd = amp_bnd.add_complex(term);
            }
        }
    }
    let mag_unb = amp_unb.abs();
    let mag_bnd = amp_bnd.abs();
    let supp = if mag_unb > 1e-12 {
        mag_bnd / mag_unb
    } else {
        1.0
    };
    Ok(CurvatureBoundPathIntegralResult {
        unbounded_amplitude: amp_unb,
        bounded_amplitude: amp_bnd,
        suppression_factor: supp,
        curvature_bound: bound_delta,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub struct ReggeCechQuantumBridge {
    pub hinge: Hinge,
    pub deficit_angle: f64,
    pub cech_obstruction: f64,
    pub bell_chsh_violation_bound: f64,
    pub is_contextual: bool,
}

pub fn bridge_regge_to_quantum_cech(
    regge: &ReggeComplex,
    hinge: Hinge,
) -> Result<ReggeCechQuantumBridge, AlephError> {
    let mut eps = regge.deficit_angle(hinge)?;
    let abs_eps = eps.abs();
    let mut cech_obs = regge.cech_gluing_obstruction(hinge)?;
    let (chsh_bound, is_contextual) = if abs_eps < 1e-9 {
        eps = 0.0;
        cech_obs = 0.0;
        (2.0, false)
    } else {
        ((2.0 + abs_eps).min(4.0), true)
    };
    Ok(ReggeCechQuantumBridge {
        hinge,
        deficit_angle: eps,
        cech_obstruction: cech_obs,
        bell_chsh_violation_bound: chsh_bound,
        is_contextual,
    })
}
