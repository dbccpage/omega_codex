//! Shared exact arithmetic, graph, fence, and custody primitives for Layer 4 families.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-layer4:v1

use std::cmp::{max, min};
use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::{One, Zero};
use sha2::{Digest, Sha256};

use crate::datum::Datum;
use crate::exact::{rational, rationals, Rational};
use crate::graph::Graph;

/// SHA-256 hex digest of raw bytes.
pub fn sha256_bytes(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

/// Canonical JSON representation of a rational matching Python `layer4.jsonable`:
/// integer when denominator is 1, else `"p/q"` string in lowest terms.
pub fn jsonable_rational(value: &Rational) -> Datum {
    if value.denom().is_one() {
        Datum::Int(value.numer().clone())
    } else {
        Datum::Text(format!("{}/{}", value.numer(), value.denom()))
    }
}

/// String form of a rational matching Python `str(Fraction)`:
/// `"p"` when denominator is 1, else `"p/q"`.
pub fn fraction_str(value: &Rational) -> String {
    if value.denom().is_one() {
        value.numer().to_string()
    } else {
        format!("{}/{}", value.numer(), value.denom())
    }
}

/// Linear system `A x = b` over exact rationals (`A` nonempty rectangular, `b` matching rows).
pub fn linear_system(task: &Datum) -> Result<(Vec<Vec<Rational>>, Vec<Rational>), String> {
    let rows = task
        .get("A")
        .and_then(Datum::as_list)
        .filter(|rows| !rows.is_empty())
        .ok_or_else(|| "A and b required".to_owned())?;
    let b_list = task
        .get("b")
        .and_then(Datum::as_list)
        .ok_or_else(|| "A and b required".to_owned())?;
    let width = rows
        .first()
        .and_then(Datum::as_list)
        .map(<[Datum]>::len)
        .unwrap_or(0);
    if width == 0
        || rows
            .iter()
            .any(|row| row.as_list().map(<[Datum]>::len) != Some(width))
        || b_list.len() != rows.len()
    {
        return Err("A must be rectangular and match b".to_owned());
    }
    let a: Vec<Vec<Rational>> = rows
        .iter()
        .map(rationals)
        .collect::<Option<_>>()
        .ok_or_else(|| "every row of A must be a list of exact rationals".to_owned())?;
    let b = rationals(&Datum::List(b_list.to_vec()))
        .ok_or_else(|| "b must be a list of exact rationals".to_owned())?;
    Ok((a, b))
}

/// Matrix-vector product over exact rationals.
pub fn matvec(a: &[Vec<Rational>], x: &[Rational]) -> Option<Vec<Rational>> {
    a.iter()
        .map(|row| {
            if row.len() != x.len() {
                return None;
            }
            Some(
                row.iter()
                    .zip(x)
                    .fold(Rational::zero(), |acc, (lhs, rhs)| acc + lhs * rhs),
            )
        })
        .collect()
}

/// Dot product over exact rationals.
pub fn dot(x: &[Rational], y: &[Rational]) -> Option<Rational> {
    if x.len() != y.len() {
        return None;
    }
    Some(
        x.iter()
            .zip(y)
            .fold(Rational::zero(), |acc, (lhs, rhs)| acc + lhs * rhs),
    )
}

/// Exact determinant by Gaussian elimination over Q.
pub fn det(rows: &[Vec<Rational>]) -> Result<Rational, String> {
    let n = rows.len();
    if rows.iter().any(|row| row.len() != n) {
        return Err("matrix must be square".to_owned());
    }
    let mut m = rows.to_vec();
    let mut out = Rational::one();
    for col in 0..n {
        let Some(pivot) = (col..n).find(|&row| !m[row][col].is_zero()) else {
            return Ok(Rational::zero());
        };
        if pivot != col {
            m.swap(col, pivot);
            out = -out;
        }
        let diag = m[col][col].clone();
        out = &out * &diag;
        let pivot_row = m[col].clone();
        for row_vals in &mut m[(col + 1)..n] {
            let factor = &row_vals[col] / &diag;
            for (entry, piv) in row_vals.iter_mut().zip(&pivot_row) {
                *entry = &*entry - &factor * piv;
            }
        }
    }
    Ok(out)
}

/// Recursive tree of exact rationals for `rationals(...)` equality checks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RatTree {
    Scalar(Rational),
    Seq(Vec<RatTree>),
    Map(BTreeMap<String, RatTree>),
}

pub fn parse_rat_tree(datum: &Datum) -> Result<RatTree, String> {
    match datum {
        Datum::List(items) => items
            .iter()
            .map(parse_rat_tree)
            .collect::<Result<Vec<_>, _>>()
            .map(RatTree::Seq),
        Datum::Map(entries) => entries
            .iter()
            .map(|(k, v)| Ok((k.clone(), parse_rat_tree(v)?)))
            .collect::<Result<BTreeMap<_, _>, String>>()
            .map(RatTree::Map),
        other => rational(other)
            .map(RatTree::Scalar)
            .ok_or_else(|| "value must be an exact int or p/q rational".to_owned()),
    }
}

/// `h_0 = H(canonical(seed))`, `h_i = H(h_{i-1} || canonical(payload_i))`.
pub fn seal_chain(seed: &Datum, payloads: &[Datum]) -> Vec<String> {
    let mut head = sha256_bytes(seed.canonical().as_bytes());
    let mut out = vec![head.clone()];
    for payload in payloads {
        let mut buf = Vec::new();
        buf.extend_from_slice(head.as_bytes());
        buf.extend_from_slice(payload.canonical().as_bytes());
        head = sha256_bytes(&buf);
        out.push(head.clone());
    }
    out
}

/// `sha256(salt_utf8 || 0x00 || canonical(artifact))`.
pub fn commitment(salt: &str, artifact: &Datum) -> String {
    let mut buf = Vec::new();
    buf.extend_from_slice(salt.as_bytes());
    buf.push(0);
    buf.extend_from_slice(artifact.canonical().as_bytes());
    sha256_bytes(&buf)
}

#[derive(Debug, Clone)]
pub struct FenceSpan {
    pub name: String,
    pub start: usize,
    pub end: usize,
}

#[derive(Debug, Clone)]
pub struct FencedContract {
    pub task_bytes: Vec<u8>,
    pub spans: Vec<FenceSpan>,
}

fn find_subslice(haystack: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    if needle.is_empty() {
        return (from <= haystack.len()).then_some(from);
    }
    if from >= haystack.len() || needle.len() > haystack.len() - from {
        return None;
    }
    haystack[from..]
        .windows(needle.len())
        .position(|window| window == needle)
        .map(|offset| from + offset)
}

pub fn count_nonoverlapping(haystack: &[u8], needle: &[u8]) -> usize {
    if needle.is_empty() {
        return haystack.len() + 1;
    }
    let mut count = 0;
    let mut pos = 0;
    while let Some(found) = find_subslice(haystack, needle, pos) {
        count += 1;
        pos = found + needle.len();
    }
    count
}

impl FencedContract {
    pub fn from_markers(text: &str, fences: &[(&str, &str, &str)]) -> Result<Self, String> {
        let data = text.as_bytes().to_vec();
        let mut spans = Vec::with_capacity(fences.len());
        for &(begin, end, name) in fences {
            let b_bytes = begin.as_bytes();
            let e_bytes = end.as_bytes();
            let Some(start) = find_subslice(&data, b_bytes, 0) else {
                return Err("FENCE_MARKERS_NOT_UNIQUE".to_owned());
            };
            let Some(stop_pos) = find_subslice(&data, e_bytes, start + 1) else {
                return Err("FENCE_MARKERS_NOT_UNIQUE".to_owned());
            };
            if count_nonoverlapping(&data, b_bytes) != 1 {
                return Err("FENCE_MARKERS_NOT_UNIQUE".to_owned());
            }
            spans.push(FenceSpan {
                name: name.to_owned(),
                start,
                end: stop_pos + e_bytes.len(),
            });
        }
        Ok(Self {
            task_bytes: data,
            spans,
        })
    }

    pub fn check_edit(&self, edit_start: usize, edit_end: usize) -> Result<(), &'static str> {
        if edit_start > edit_end || edit_end > self.task_bytes.len() {
            return Err("INDEX_OUT_OF_BOUNDS");
        }
        for span in &self.spans {
            if edit_start < edit_end {
                let overlap_start = max(edit_start, span.start);
                let overlap_end = min(edit_end, span.end);
                if overlap_start < overlap_end {
                    return Err("PROTECTED_SPAN_MUTATION_REFUSED");
                }
            } else if span.start < edit_start && edit_start < span.end {
                return Err("PROTECTED_SPAN_MUTATION_REFUSED");
            }
        }
        Ok(())
    }

    pub fn violations(&self, candidate: &[u8]) -> Vec<String> {
        self.spans
            .iter()
            .filter(|span| {
                let fenced = &self.task_bytes[span.start..span.end];
                count_nonoverlapping(candidate, fenced) != 1
            })
            .map(|span| span.name.clone())
            .collect()
    }
}

/// Finite oriented graph whose vertices may be strings or integers, preserving first-seen order.
#[derive(Debug, Clone)]
pub struct SymbolGraph {
    /// Vertex keys as written in JSON maps (and raw `Datum` for output lists).
    pub vertices: Vec<Datum>,
    pub vertex_keys: Vec<String>,
    pub edges: Vec<(usize, usize)>,
    pub inner: Graph,
}

fn vertex_key(datum: &Datum) -> Option<String> {
    match datum {
        Datum::Text(s) => Some(s.clone()),
        Datum::Int(n) => Some(n.to_string()),
        _ => None,
    }
}

impl SymbolGraph {
    pub fn read(edges_datum: &Datum) -> Result<Self, String> {
        let list = edges_datum
            .as_list()
            .ok_or_else(|| "edges must be a list of [u, v] pairs".to_owned())?;
        let mut vertices: Vec<Datum> = Vec::new();
        let mut vertex_keys: Vec<String> = Vec::new();
        let mut edges: Vec<(usize, usize)> = Vec::new();
        let mut intern = |v: &Datum| -> Result<usize, String> {
            let key = vertex_key(v)
                .ok_or_else(|| "edge vertices must be strings or exact integers".to_owned())?;
            if let Some(pos) = vertices.iter().position(|existing| existing == v) {
                Ok(pos)
            } else {
                vertices.push(v.clone());
                vertex_keys.push(key);
                Ok(vertices.len() - 1)
            }
        };
        for item in list {
            let [u, v] = item
                .as_list()
                .ok_or_else(|| "each edge must be a [u, v] pair".to_owned())?
            else {
                return Err("each edge must be a [u, v] pair".to_owned());
            };
            let ui = intern(u)?;
            let vi = intern(v)?;
            edges.push((ui, vi));
        }
        let numbered_pairs: Vec<(BigInt, BigInt)> = edges
            .iter()
            .map(|&(u, v)| (BigInt::from(u), BigInt::from(v)))
            .collect();
        let inner = Graph::of(numbered_pairs.iter().map(|(u, v)| (u, v)));
        Ok(Self {
            vertices,
            vertex_keys,
            edges,
            inner,
        })
    }

    pub fn potential_from_map(&self, map_datum: &Datum) -> Result<Vec<Rational>, String> {
        let Datum::Map(map) = map_datum else {
            return Err("potential must be an object".to_owned());
        };
        self.vertex_keys
            .iter()
            .map(|key| {
                map.get(key)
                    .and_then(rational)
                    .ok_or_else(|| format!("missing or non-rational vertex potential for {key}"))
            })
            .collect()
    }

    pub fn coboundary(&self, phi: &[Rational]) -> Vec<Rational> {
        self.edges.iter().map(|&(u, v)| &phi[v] - &phi[u]).collect()
    }

    pub fn residual(&self, c: &[Rational], phi: &[Rational]) -> Result<Vec<Rational>, String> {
        if c.len() != self.edges.len() || phi.len() != self.vertices.len() {
            return Err("cochain or potential length mismatch".to_owned());
        }
        Ok(c.iter()
            .zip(self.coboundary(phi))
            .map(|(ci, di)| ci - di)
            .collect())
    }

    pub fn is_exact(&self, c: &[Rational]) -> Result<bool, String> {
        if c.len() != self.edges.len() {
            return Err("cochain length must match edge count".to_owned());
        }
        Ok(self.inner.defect(c).is_zero())
    }
}
