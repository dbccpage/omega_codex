//! Block-coordinate operator space on a k-site cell: a "tangent" block of
//! one-site coordinates followed by a "normal" block of two-site coordinates,
//! with the two coordinate projectors.
//!
//! Ported from `code/python/src/po/higher_cell.py` (omega_codex, 2026-11-12).
//! Reconstructed; no legacy Rust file used this layout.
//!
//! The projectors are coordinate block projections by construction, so
//! idempotence, complementarity, "1-local annihilation" and "2-local detection"
//! hold because of how vectors are embedded, not because of any operator
//! property. `partial_trace` reads the site's block of coordinates; it is not a
//! partial trace of a matrix.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

use super::core_types::{Outcome, RationalMatrix, Refused};

/// Site dimensions `d_j` and optional pair-block dimensions `d_{j,l}`
/// (default `d_j * d_l`). With custom pair dimensions, a missing pair has
/// dimension 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HigherCellOperatorSpace {
    k: usize,
    site_dims: Vec<usize>,
    pair_dims: Option<BTreeMap<(usize, usize), usize>>,
}

impl HigherCellOperatorSpace {
    pub fn new(
        k: usize,
        site_dims: Vec<usize>,
        pair_dims: Option<BTreeMap<(usize, usize), usize>>,
    ) -> Outcome<Self> {
        if k < 1 {
            return Err(Refused::invalid("Simplex must have at least 1 site"));
        }
        if site_dims.len() != k {
            return Err(Refused::invalid(format!(
                "Site dimensions count {} != k ({k})",
                site_dims.len()
            )));
        }
        if site_dims.iter().any(|&d| d < 1) {
            return Err(Refused::invalid("Site dimension must be >= 1"));
        }
        if let Some(p) = &pair_dims {
            for (&(i, j), &d) in p {
                if !(i < j && j < k) {
                    return Err(Refused::invalid(format!("Invalid pair indices ({i}, {j}) for k={k}")));
                }
                if d < 1 {
                    return Err(Refused::invalid("Pair dimension must be >= 1"));
                }
            }
        }
        Ok(Self {
            k,
            site_dims,
            pair_dims,
        })
    }

    pub fn k(&self) -> usize {
        self.k
    }

    pub fn tangent_dim(&self) -> usize {
        self.site_dims.iter().sum()
    }

    pub fn normal_dim(&self) -> usize {
        if self.k < 2 {
            return 0;
        }
        if let Some(p) = &self.pair_dims {
            return p.values().sum();
        }
        let mut s = 0;
        for i in 0..self.k {
            for j in i + 1..self.k {
                s += self.site_dims[i] * self.site_dims[j];
            }
        }
        s
    }

    pub fn total_dim(&self) -> usize {
        self.tangent_dim() + self.normal_dim()
    }

    pub fn site_offset(&self, site: usize) -> Outcome<usize> {
        if site >= self.k {
            return Err(Refused::invalid(format!("Site {site} out of bounds [0, {})", self.k)));
        }
        Ok(self.site_dims[..site].iter().sum())
    }

    fn default_or_custom_pair_dim(&self, i: usize, j: usize) -> usize {
        match &self.pair_dims {
            Some(p) => p.get(&(i, j)).copied().unwrap_or(0),
            None => self.site_dims[i] * self.site_dims[j],
        }
    }

    pub fn pair_offset(&self, site_i: usize, site_j: usize) -> Outcome<usize> {
        if !(site_i < site_j && site_j < self.k) {
            return Err(Refused::invalid(format!(
                "Pair ({site_i}, {site_j}) out of bounds [0, {})",
                self.k
            )));
        }
        let mut offset = 0;
        for i in 0..self.k {
            for j in i + 1..self.k {
                if (i, j) == (site_i, site_j) {
                    return Ok(offset);
                }
                offset += self.default_or_custom_pair_dim(i, j);
            }
        }
        unreachable!("pair bounds checked")
    }

    pub fn pair_dim(&self, site_i: usize, site_j: usize) -> Outcome<usize> {
        if !(site_i < site_j && site_j < self.k) {
            return Err(Refused::invalid(format!(
                "Pair ({site_i}, {site_j}) out of bounds [0, {})",
                self.k
            )));
        }
        Ok(self.default_or_custom_pair_dim(site_i, site_j))
    }

    fn diag_projector(&self, tangent: bool) -> RationalMatrix {
        let tot = self.total_dim();
        let t = self.tangent_dim();
        let mut m = RationalMatrix::zeros(tot, tot);
        for i in 0..tot {
            if (i < t) == tangent {
                m.data[i][i] = BigRational::one();
            }
        }
        m
    }

    /// `P = I` on the tangent block, `0` on the normal block.
    pub fn tangent_projector(&self) -> RationalMatrix {
        self.diag_projector(true)
    }

    /// `Q = 0` on the tangent block, `I` on the normal block.
    pub fn normal_projector(&self) -> RationalMatrix {
        self.diag_projector(false)
    }

    fn check_len(&self, v: &[BigRational]) -> Outcome<()> {
        if v.len() != self.total_dim() {
            return Err(Refused::invalid(format!(
                "Vector length {} != total space dimension {}",
                v.len(),
                self.total_dim()
            )));
        }
        Ok(())
    }

    pub fn project_tangent(&self, v: &[BigRational]) -> Outcome<Vec<BigRational>> {
        self.check_len(v)?;
        let t = self.tangent_dim();
        Ok(v.iter()
            .enumerate()
            .map(|(i, x)| if i < t { x.clone() } else { BigRational::zero() })
            .collect())
    }

    pub fn project_normal(&self, v: &[BigRational]) -> Outcome<Vec<BigRational>> {
        self.check_len(v)?;
        let t = self.tangent_dim();
        Ok(v.iter()
            .enumerate()
            .map(|(i, x)| if i < t { BigRational::zero() } else { x.clone() })
            .collect())
    }

    /// Place a site vector into that site's tangent coordinates.
    pub fn embed_1_local(&self, site: usize, site_vec: &[BigRational]) -> Outcome<Vec<BigRational>> {
        let start = self.site_offset(site)?;
        if site_vec.len() != self.site_dims[site] {
            return Err(Refused::invalid(format!(
                "Site vector length {} != site {site} dimension {}",
                site_vec.len(),
                self.site_dims[site]
            )));
        }
        let mut res = vec![BigRational::zero(); self.total_dim()];
        res[start..start + site_vec.len()].clone_from_slice(site_vec);
        Ok(res)
    }

    /// Place a pair vector into that pair's normal coordinates.
    pub fn embed_2_local(
        &self,
        site_i: usize,
        site_j: usize,
        pair_vec: &[BigRational],
    ) -> Outcome<Vec<BigRational>> {
        let p = self.pair_dim(site_i, site_j)?;
        if pair_vec.len() != p {
            return Err(Refused::invalid(format!(
                "Pair vector length {} != pair ({site_i}, {site_j}) dimension {p}",
                pair_vec.len()
            )));
        }
        let start = self.tangent_dim() + self.pair_offset(site_i, site_j)?;
        let mut res = vec![BigRational::zero(); self.total_dim()];
        res[start..start + p].clone_from_slice(pair_vec);
        Ok(res)
    }

    /// The site's block of tangent coordinates of `v`.
    pub fn partial_trace(&self, site: usize, v: &[BigRational]) -> Outcome<Vec<BigRational>> {
        self.check_len(v)?;
        let start = self.site_offset(site)?;
        Ok(v[start..start + self.site_dims[site]].to_vec())
    }

    /// `Q(embed_1_local(site, u)) = 0`.
    pub fn is_1_local_annihilated(&self, site: usize, site_vec: &[BigRational]) -> Outcome<bool> {
        let amb = self.embed_1_local(site, site_vec)?;
        Ok(self.project_normal(&amb)?.iter().all(Zero::is_zero))
    }

    /// `Q(w) = w != 0` for `w = embed_2_local(i, j, pair_vec)`.
    pub fn is_2_local_detected(
        &self,
        site_i: usize,
        site_j: usize,
        pair_vec: &[BigRational],
    ) -> Outcome<bool> {
        let amb = self.embed_2_local(site_i, site_j, pair_vec)?;
        let n = self.project_normal(&amb)?;
        Ok(n.iter().any(|x| !x.is_zero()) && n == amb)
    }
}
