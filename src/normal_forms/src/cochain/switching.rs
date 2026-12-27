//! Integral cochain gauge NF, F2 triangle signs, general F2 spanning-forest
//! switching normal form (`T1`–`T5`), BSS-NF single-edge sign elimination, and
//! MIC-NF Meron pair cancellation (`NF-20`, `NF-21`, `NF-23`).
//!
//! Mirrors `fm/lean/NormalForms/NormalFormLaws.lean`,
//! `fm/lean/NormalForms/SwitchingNormalForm.lean`, and `NormalFormsCore.lean`
//! (`OWE-4373`, `OWE-4374`).
//!
//! AuthorityEffect: None.

use std::collections::BTreeSet;
use std::error::Error;
use std::fmt;

/// Typed errors for switching, integral gauge, BSS-NF, and MIC-NF operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SwitchingError {
    Overflow,
    InvalidSign,
    InvalidMeronSigns,
    EdgeOutOfRange,
    VertexOutOfRange,
    ParentLengthMismatch,
    DepthLengthMismatch,
    CompLengthMismatch,
    ParentNotIncident { vertex: usize, edge: usize },
    DepthNotDescending { vertex: usize, edge: usize },
    EdgeCrossesComponents { edge: usize },
    MultipleRootsInComponent { comp: usize },
    MissingRootForComponent { comp: usize },
}

impl fmt::Display for SwitchingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl Error for SwitchingError {}

/// Integral 2-coordinate cochain (`NormalFormLaws.IntegralCochain`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntegralCochain {
    pub x: i64,
    pub y: i64,
}

pub fn integral_gauge(a: i64, c: IntegralCochain) -> Result<IntegralCochain, SwitchingError> {
    let two_a = a.checked_mul(2).ok_or(SwitchingError::Overflow)?;
    Ok(IntegralCochain {
        x: c.x.checked_add(a).ok_or(SwitchingError::Overflow)?,
        y: c.y.checked_add(two_a).ok_or(SwitchingError::Overflow)?,
    })
}

pub fn integral_normal(c: IntegralCochain) -> Result<IntegralCochain, SwitchingError> {
    let two_x = c.x.checked_mul(2).ok_or(SwitchingError::Overflow)?;
    Ok(IntegralCochain {
        x: 0,
        y: c.y.checked_sub(two_x).ok_or(SwitchingError::Overflow)?,
    })
}

/// 3-edge F2 triangle sign cochain (`NormalFormLaws.TriangleSigns`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TriangleSigns {
    pub s01: bool,
    pub s12: bool,
    pub s20: bool,
}

pub fn triangle_cycle(s: TriangleSigns) -> bool {
    (s.s01 ^ s.s12) ^ s.s20
}

pub fn triangle_normal(s: TriangleSigns) -> TriangleSigns {
    TriangleSigns {
        s01: false,
        s12: false,
        s20: triangle_cycle(s),
    }
}

pub fn triangle_gauge(a0: bool, a1: bool, a2: bool, s: TriangleSigns) -> TriangleSigns {
    TriangleSigns {
        s01: (s.s01 ^ a0) ^ a1,
        s12: (s.s12 ^ a1) ^ a2,
        s20: (s.s20 ^ a2) ^ a0,
    }
}

/// Graph for general F2 spanning-forest switching (`SwitchingNormalForm.Graph`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwitchGraph {
    pub n: usize,
    pub edges: Vec<(usize, usize)>,
}

impl SwitchGraph {
    pub fn incident(&self, v: usize, e: usize) -> Result<bool, SwitchingError> {
        let &(u, w) = self.edges.get(e).ok_or(SwitchingError::EdgeOutOfRange)?;
        Ok(u == v || w == v)
    }

    pub fn other(&self, v: usize, e: usize) -> Result<usize, SwitchingError> {
        let &(u, w) = self.edges.get(e).ok_or(SwitchingError::EdgeOutOfRange)?;
        Ok(if u == v { w } else { u })
    }
}

/// Supplied spanning-forest witness (`SwitchingNormalForm.Forest`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForestWitness {
    pub parent: Vec<Option<usize>>,
    pub depth: Vec<usize>,
    pub comp: Vec<usize>,
}

/// Validates every field law of `SwitchingNormalForm.Forest`.
pub fn validate_forest(g: &SwitchGraph, f: &ForestWitness) -> Result<(), SwitchingError> {
    if f.parent.len() != g.n {
        return Err(SwitchingError::ParentLengthMismatch);
    }
    if f.depth.len() != g.n {
        return Err(SwitchingError::DepthLengthMismatch);
    }
    if f.comp.len() != g.n {
        return Err(SwitchingError::CompLengthMismatch);
    }

    for &(u, w) in &g.edges {
        if u >= g.n || w >= g.n {
            return Err(SwitchingError::VertexOutOfRange);
        }
    }

    for (e, &(u, w)) in g.edges.iter().enumerate() {
        if f.comp[u] != f.comp[w] {
            return Err(SwitchingError::EdgeCrossesComponents { edge: e });
        }
    }

    for (v, opt_e) in f.parent.iter().enumerate() {
        if let Some(e) = *opt_e {
            if e >= g.edges.len() {
                return Err(SwitchingError::EdgeOutOfRange);
            }
            if !g.incident(v, e)? {
                return Err(SwitchingError::ParentNotIncident { vertex: v, edge: e });
            }
            let other = g.other(v, e)?;
            if f.depth[other] >= f.depth[v] {
                return Err(SwitchingError::DepthNotDescending { vertex: v, edge: e });
            }
        }
    }

    let mut seen_root_comps = BTreeSet::new();
    for (v, opt_e) in f.parent.iter().enumerate() {
        if opt_e.is_none() && !seen_root_comps.insert(f.comp[v]) {
            return Err(SwitchingError::MultipleRootsInComponent { comp: f.comp[v] });
        }
    }

    for &c in &f.comp {
        if !seen_root_comps.contains(&c) {
            return Err(SwitchingError::MissingRootForComponent { comp: c });
        }
    }

    Ok(())
}

/// Coboundary `(delta a)(uv) = a[u] xor a[v]`.
pub fn delta(g: &SwitchGraph, a: &[bool], e: usize) -> Result<bool, SwitchingError> {
    let &(u, w) = g.edges.get(e).ok_or(SwitchingError::EdgeOutOfRange)?;
    let au = *a.get(u).ok_or(SwitchingError::VertexOutOfRange)?;
    let aw = *a.get(w).ok_or(SwitchingError::VertexOutOfRange)?;
    Ok(au ^ aw)
}

/// Vertex switching `s xor delta a`.
pub fn switch(g: &SwitchGraph, s: &[bool], a: &[bool]) -> Result<Vec<bool>, SwitchingError> {
    if s.len() != g.edges.len() {
        return Err(SwitchingError::EdgeOutOfRange);
    }
    let mut out = Vec::with_capacity(g.edges.len());
    for (e, &se) in s.iter().enumerate() {
        out.push(se ^ delta(g, a, e)?);
    }
    Ok(out)
}

/// Forest path from `v` up to its component root.
pub fn path_to_root(
    g: &SwitchGraph,
    f: &ForestWitness,
    v: usize,
) -> Result<Vec<usize>, SwitchingError> {
    validate_forest(g, f)?;
    if v >= g.n {
        return Err(SwitchingError::VertexOutOfRange);
    }
    let mut path = Vec::new();
    let mut cur = v;
    let mut fuel = f.depth[v];
    while let Some(e) = f.parent[cur] {
        if fuel == 0 {
            return Err(SwitchingError::DepthNotDescending {
                vertex: cur,
                edge: e,
            });
        }
        path.push(e);
        cur = g.other(cur, e)?;
        fuel -= 1;
    }
    Ok(path)
}

/// Parity of a cochain along an edge walk.
pub fn parity(s: &[bool], walk: &[usize]) -> Result<bool, SwitchingError> {
    let mut acc = false;
    for &e in walk {
        let bit = *s.get(e).ok_or(SwitchingError::EdgeOutOfRange)?;
        acc ^= bit;
    }
    Ok(acc)
}

/// Forest potential: parity of the forest path from each vertex to its root.
pub fn potential(
    g: &SwitchGraph,
    f: &ForestWitness,
    s: &[bool],
) -> Result<Vec<bool>, SwitchingError> {
    validate_forest(g, f)?;
    if s.len() != g.edges.len() {
        return Err(SwitchingError::EdgeOutOfRange);
    }
    let mut pot = Vec::with_capacity(g.n);
    for v in 0..g.n {
        let path = path_to_root(g, f, v)?;
        pot.push(parity(s, &path)?);
    }
    Ok(pot)
}

/// Spanning-forest switching normal form `N_T(s) = switch s (potential T s)`.
pub fn normal(
    g: &SwitchGraph,
    f: &ForestWitness,
    s: &[bool],
) -> Result<Vec<bool>, SwitchingError> {
    let pot = potential(g, f, s)?;
    switch(g, s, &pot)
}

pub fn is_forest_edge(f: &ForestWitness, e: usize) -> bool {
    f.parent.contains(&Some(e))
}

/// Fundamental closed walk of edge `e = (u, v)`.
pub fn fundamental_cycle(
    g: &SwitchGraph,
    f: &ForestWitness,
    e: usize,
) -> Result<Vec<usize>, SwitchingError> {
    let &(u, w) = g.edges.get(e).ok_or(SwitchingError::EdgeOutOfRange)?;
    let mut p_u = path_to_root(g, f, u)?;
    p_u.reverse();
    p_u.push(e);
    let mut p_w = path_to_root(g, f, w)?;
    p_u.append(&mut p_w);
    Ok(p_u)
}

pub fn chord_count(g: &SwitchGraph, f: &ForestWitness) -> Result<usize, SwitchingError> {
    validate_forest(g, f)?;
    Ok((0..g.edges.len())
        .filter(|&e| !is_forest_edge(f, e))
        .count())
}

pub fn root_count(g: &SwitchGraph, f: &ForestWitness) -> Result<usize, SwitchingError> {
    validate_forest(g, f)?;
    Ok(f.parent.iter().filter(|p| p.is_none()).count())
}

/// BSS-NF binary edge gauge transform (`OWE-4373`).
pub fn bssnf_gauge_transform(s: i64, v_src: u64, v_dst: u64) -> Result<i64, SwitchingError> {
    if s != 1 && s != -1 {
        return Err(SwitchingError::InvalidSign);
    }
    let sum = v_src.checked_add(v_dst).ok_or(SwitchingError::Overflow)?;
    let flip = if sum % 2 == 1 { -1 } else { 1 };
    Ok(s * flip)
}

/// Chooses `v_dst` eliminating a signed edge `s ∈ {-1, 1}` to `+1`.
pub fn bssnf_eliminate_edge(s: i64, v_src: u64) -> Result<(u64, i64), SwitchingError> {
    if s != 1 && s != -1 {
        return Err(SwitchingError::InvalidSign);
    }
    let delta_bit = if s == -1 { 1 } else { 0 };
    let v_dst = v_src
        .checked_add(delta_bit)
        .ok_or(SwitchingError::Overflow)?
        % 2;
    let transformed = bssnf_gauge_transform(s, v_src, v_dst)?;
    Ok((v_dst, transformed))
}

/// MIC-NF opposite-sign equal-weight Meron pair (`OWE-4374`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeronPair {
    weight: i64,
    sign1: i64,
    sign2: i64,
}

impl MeronPair {
    pub fn try_new(weight: i64, sign1: i64, sign2: i64) -> Result<Self, SwitchingError> {
        if sign1 != 1 || sign2 != -1 {
            return Err(SwitchingError::InvalidMeronSigns);
        }
        Ok(Self {
            weight,
            sign1,
            sign2,
        })
    }

    pub fn pair_sum(&self) -> Result<i64, SwitchingError> {
        let a = self
            .weight
            .checked_mul(self.sign1)
            .ok_or(SwitchingError::Overflow)?;
        let b = self
            .weight
            .checked_mul(self.sign2)
            .ok_or(SwitchingError::Overflow)?;
        a.checked_add(b).ok_or(SwitchingError::Overflow)
    }
}

