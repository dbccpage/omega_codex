//! Generic k-dimensional Zero-Gap Compact Cover Tree (`ExactCoverTreeV1`) with exact
//! rational bounds, parent-child binary split gluing, volume conservation, pairwise interior
//! disjointness, strict positive margins, SHA-256 manifest custody, and bipartite 6-clique
//! label self-exclusion verification.
//!
//! Zero floating-point operations (binary32/binary64) anywhere in this module.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use thiserror::Error;

use crate::n6_cover::hadamard::{flat_vector_from_5_cycles, normalized_overlap_sq};
use crate::n6_cover::interval::ScaleR;

pub const SCHEMA_EXACT_COVER_TREE_V1: &str = "ExactCoverTreeV1";

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CoverError {
    #[error("unsupported schema {0:?}: expected ExactCoverTreeV1")]
    InvalidSchema(String),

    #[error("invalid dimension {0}: must be > 0")]
    ZeroDimension(usize),

    #[error("dimension mismatch: expected {expected}, got {actual}")]
    DimensionMismatch { expected: usize, actual: usize },

    #[error("split dimension {dim} out of range for dimension {dimension}")]
    InvalidSplitDimension { dim: usize, dimension: usize },

    #[error("invalid rational string {field}: {detail}")]
    InvalidRational { field: String, detail: String },

    #[error("non-positive denominator in {field}")]
    NonPositiveDenominator { field: String },

    #[error("non-canonical rational in {field}: {num}/{den} (must be reduced with no extra formatting)")]
    NonCanonicalRational {
        field: String,
        num: String,
        den: String,
    },

    #[error("invalid interval on axis {dim}: lo ({lo}) >= hi ({hi})")]
    InvalidInterval {
        dim: usize,
        lo: String,
        hi: String,
    },

    #[error("split cut {cut} on axis {dim} is not strictly interior to ({lo}, {hi})")]
    CutOutOfBounds {
        dim: usize,
        cut: String,
        lo: String,
        hi: String,
    },

    #[error("leaf box mismatch (gap or parent overflow)")]
    BoxMismatch,

    #[error("non-positive min_margin ({0})")]
    NonPositiveMinMargin(String),

    #[error("leaf margin ({margin}) is not strictly positive")]
    NonPositiveLeafMargin { margin: String },

    #[error("leaf margin ({margin}) is below declared min_margin ({min_margin})")]
    MarginBelowMinimum {
        margin: String,
        min_margin: String,
    },

    #[error("empty cover tree (0 leaves)")]
    EmptyTree,

    #[error("leaf_count mismatch: header declares {declared}, tree has {actual}")]
    LeafCountMismatch { declared: usize, actual: usize },

    #[error("volume conservation mismatch: domain {expected}, leaves {actual}")]
    VolumeMismatch {
        expected: String,
        actual: String,
    },

    #[error("interior overlap detected between leaf {leaf_a} and leaf {leaf_b}")]
    OverlapDetected { leaf_a: usize, leaf_b: usize },

    #[error("invalid witness for tag {tag:?}: {detail}")]
    InvalidWitness { tag: WitnessTag, detail: String },

    #[error("label {index} fails self-exclusion: {detail}")]
    LabelSelfOverlap { index: usize, detail: String },

    #[error("missing required graph edge ({i}, {j}) for {kind}")]
    MissingGraphEdge {
        kind: &'static str,
        i: usize,
        j: usize,
    },

    #[error("bipartite (6,6)-clique found in surviving labels")]
    Bipartite6CliqueFound,

    #[error("6-clique found in surviving labels for third basis")]
    ThirdBasis6CliqueFound,

    #[error("sha256_manifest mismatch: expected {expected}, computed {actual}")]
    ManifestHashMismatch { expected: String, actual: String },

    #[error("serialization error: {0}")]
    SerializationError(String),
}

fn parse_canonical_rat(num_str: &str, den_str: &str, field: &str) -> Result<BigRational, CoverError> {
    let num: BigInt = num_str.parse().map_err(|e| CoverError::InvalidRational {
        field: format!("{field}.num"),
        detail: format!("{e}"),
    })?;
    let den: BigInt = den_str.parse().map_err(|e| CoverError::InvalidRational {
        field: format!("{field}.den"),
        detail: format!("{e}"),
    })?;
    if !den.is_positive() {
        return Err(CoverError::NonPositiveDenominator {
            field: format!("{field}.den"),
        });
    }
    let g = num.abs().gcd(&den);
    if !g.is_one() || num_str != num.to_string() || den_str != den.to_string() {
        return Err(CoverError::NonCanonicalRational {
            field: field.to_string(),
            num: num_str.to_string(),
            den: den_str.to_string(),
        });
    }
    Ok(BigRational::new(num, den))
}

/// Exact rational number serialized as integer strings `(num, den)` with `den > 0`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExactRat {
    pub num: String,
    pub den: String,
}

impl ExactRat {
    pub fn from_big_rational(r: &BigRational) -> Self {
        Self {
            num: r.numer().to_string(),
            den: r.denom().to_string(),
        }
    }

    pub fn from_i64(num: i64, den: i64) -> Result<Self, CoverError> {
        if den <= 0 {
            return Err(CoverError::NonPositiveDenominator {
                field: "ExactRat::from_i64".to_string(),
            });
        }
        let r = BigRational::new(BigInt::from(num), BigInt::from(den));
        Ok(Self::from_big_rational(&r))
    }

    pub fn to_big_rational(&self, field: &str) -> Result<BigRational, CoverError> {
        parse_canonical_rat(&self.num, &self.den, field)
    }

    pub fn is_canonical(&self) -> bool {
        let Ok(num) = self.num.parse::<BigInt>() else {
            return false;
        };
        let Ok(den) = self.den.parse::<BigInt>() else {
            return false;
        };
        if !den.is_positive() {
            return false;
        }
        let g = num.abs().gcd(&den);
        g.is_one() && self.num == num.to_string() && self.den == den.to_string()
    }
}

/// Exact rational closed interval `[lo, hi]` serialized as integer strings.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RatInterval {
    pub lo_num: String,
    pub lo_den: String,
    pub hi_num: String,
    pub hi_den: String,
}

impl RatInterval {
    pub fn from_big_rationals(lo: &BigRational, hi: &BigRational) -> Self {
        Self {
            lo_num: lo.numer().to_string(),
            lo_den: lo.denom().to_string(),
            hi_num: hi.numer().to_string(),
            hi_den: hi.denom().to_string(),
        }
    }

    pub fn to_big_rationals(&self, dim: usize) -> Result<(BigRational, BigRational), CoverError> {
        let lo = parse_canonical_rat(&self.lo_num, &self.lo_den, &format!("interval[{dim}].lo"))?;
        let hi = parse_canonical_rat(&self.hi_num, &self.hi_den, &format!("interval[{dim}].hi"))?;
        if lo >= hi {
            return Err(CoverError::InvalidInterval {
                dim,
                lo: lo.to_string(),
                hi: hi.to_string(),
            });
        }
        Ok((lo, hi))
    }

    pub fn is_canonical(&self) -> bool {
        ExactRat {
            num: self.lo_num.clone(),
            den: self.lo_den.clone(),
        }
        .is_canonical()
            && ExactRat {
                num: self.hi_num.clone(),
                den: self.hi_den.clone(),
            }
            .is_canonical()
    }
}

/// Exact `k`-dimensional closed rational box.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RatBox {
    pub bounds: Vec<RatInterval>,
}

impl RatBox {
    pub fn from_big_bounds(bounds: &[(BigRational, BigRational)]) -> Result<Self, CoverError> {
        if bounds.is_empty() {
            return Err(CoverError::ZeroDimension(0));
        }
        let mut out = Vec::with_capacity(bounds.len());
        for (dim, (lo, hi)) in bounds.iter().enumerate() {
            if lo >= hi {
                return Err(CoverError::InvalidInterval {
                    dim,
                    lo: lo.to_string(),
                    hi: hi.to_string(),
                });
            }
            out.push(RatInterval::from_big_rationals(lo, hi));
        }
        Ok(Self { bounds: out })
    }

    pub fn dimension(&self) -> usize {
        self.bounds.len()
    }

    pub fn to_big_bounds(&self) -> Result<Vec<(BigRational, BigRational)>, CoverError> {
        if self.bounds.is_empty() {
            return Err(CoverError::ZeroDimension(0));
        }
        let mut out = Vec::with_capacity(self.bounds.len());
        for (dim, iv) in self.bounds.iter().enumerate() {
            out.push(iv.to_big_rationals(dim)?);
        }
        Ok(out)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitnessTag {
    OverlapGap,
    HadamardOrthogonalityDefect,
    QuartetBipartiteCliqueExclusion,
    NoThirdBasis6Clique,
    KrawczykContraction,
    StrictSeedNegativeR,
    TriangleExterior,
    CauchyBinetMinor,
    FourierChargeObstruction,
}

impl WitnessTag {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::OverlapGap => "OverlapGap",
            Self::HadamardOrthogonalityDefect => "HadamardOrthogonalityDefect",
            Self::QuartetBipartiteCliqueExclusion => "QuartetBipartiteCliqueExclusion",
            Self::NoThirdBasis6Clique => "NoThirdBasis6Clique",
            Self::KrawczykContraction => "KrawczykContraction",
            Self::StrictSeedNegativeR => "StrictSeedNegativeR",
            Self::TriangleExterior => "TriangleExterior",
            Self::CauchyBinetMinor => "CauchyBinetMinor",
            Self::FourierChargeObstruction => "FourierChargeObstruction",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", deny_unknown_fields)]
pub enum CertWitness {
    Bipartite6Clique {
        label_count: usize,
        max_clique_pair_tested: bool,
        ray_cover_leaf_count: usize,
        labels: Vec<RatBox>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        ortho_edges: Vec<(usize, usize)>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        unbiased_edges: Vec<(usize, usize)>,
    },
    ThirdBasis6Clique {
        label_count: usize,
        ray_cover_leaf_count: usize,
        labels: Vec<RatBox>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        ortho_edges: Vec<(usize, usize)>,
    },
    ResidualBound {
        summary: String,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum CoverNode {
    Leaf {
        box_bounds: Vec<RatInterval>,
        tag: WitnessTag,
        margin: ExactRat,
        witness: CertWitness,
    },
    Split {
        dim: usize,
        cut_num: String,
        cut_den: String,
        left: Box<CoverNode>,
        right: Box<CoverNode>,
    },
}

impl CoverNode {
    pub fn leaf(
        box_bounds: Vec<RatInterval>,
        tag: WitnessTag,
        margin: ExactRat,
        witness: CertWitness,
    ) -> Self {
        Self::Leaf {
            box_bounds,
            tag,
            margin,
            witness,
        }
    }

    pub fn split(dim: usize, cut: &BigRational, left: CoverNode, right: CoverNode) -> Self {
        Self::Split {
            dim,
            cut_num: cut.numer().to_string(),
            cut_den: cut.denom().to_string(),
            left: Box::new(left),
            right: Box::new(right),
        }
    }

    pub fn leaf_count(&self) -> usize {
        match self {
            Self::Leaf { .. } => 1,
            Self::Split { left, right, .. } => left.leaf_count() + right.leaf_count(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExactCoverTreeV1 {
    pub schema: String,
    pub dimension: usize,
    pub domain: Vec<RatInterval>,
    pub min_margin: ExactRat,
    pub tree: CoverNode,
    pub leaf_count: usize,
    pub sha256_manifest: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CoverReceiptScope {
    PartitionAndSuppliedWitnessData,
}

/// Records the partition and checks on the supplied witness data. The margins
/// are declarations. Ray-cover completeness and residual bounds require a
/// separate replay against the leaf's parameter box.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoverReceipt {
    pub scope: CoverReceiptScope,
    pub schema: String,
    pub dimension: usize,
    pub leaf_count: usize,
    pub total_volume: ExactRat,
    pub minimum_declared_leaf_margin: ExactRat,
    pub sha256_manifest: String,
}

impl ExactCoverTreeV1 {
    /// Construct a new `ExactCoverTreeV1` with computed `leaf_count` and `sha256_manifest`.
    pub fn build(
        domain: Vec<RatInterval>,
        min_margin: ExactRat,
        tree: CoverNode,
    ) -> Result<Self, CoverError> {
        let dimension = domain.len();
        let leaf_count = tree.leaf_count();
        let mut cert = Self {
            schema: SCHEMA_EXACT_COVER_TREE_V1.to_string(),
            dimension,
            domain,
            min_margin,
            tree,
            leaf_count,
            sha256_manifest: String::new(),
        };
        cert.sha256_manifest = cert.compute_manifest_sha256()?;
        Ok(cert)
    }

    /// Deterministically hash canonical header, domain, min_margin, leaf_count, and full pre-order tree.
    pub fn compute_manifest_sha256(&self) -> Result<String, CoverError> {
        let mut hasher = Sha256::new();
        hasher.update(self.schema.as_bytes());
        hasher.update(b"\0");
        hasher.update((self.dimension as u64).to_le_bytes());
        for (dim, iv) in self.domain.iter().enumerate() {
            let (lo, hi) = iv.to_big_rationals(dim)?;
            hash_rational(&mut hasher, &lo);
            hash_rational(&mut hasher, &hi);
        }
        let min_m = self.min_margin.to_big_rational("min_margin")?;
        hash_rational(&mut hasher, &min_m);
        hasher.update((self.leaf_count as u64).to_le_bytes());
        hash_node(&mut hasher, &self.tree, self.dimension)?;
        let digest = hasher.finalize();
        Ok(bytes_to_lower_hex(&digest))
    }

    pub fn to_json_pretty(&self) -> Result<String, CoverError> {
        serde_json::to_string_pretty(self)
            .map_err(|e| CoverError::SerializationError(e.to_string()))
    }

    pub fn from_json(raw: &str) -> Result<Self, CoverError> {
        serde_json::from_str(raw).map_err(|e| CoverError::SerializationError(e.to_string()))
    }
}

fn bytes_to_lower_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xf) as usize] as char);
    }
    s
}

fn hash_rational(hasher: &mut Sha256, r: &BigRational) {
    let n_s = r.numer().to_string();
    let d_s = r.denom().to_string();
    hasher.update((n_s.len() as u64).to_le_bytes());
    hasher.update(n_s.as_bytes());
    hasher.update((d_s.len() as u64).to_le_bytes());
    hasher.update(d_s.as_bytes());
}

fn hash_node(hasher: &mut Sha256, node: &CoverNode, dimension: usize) -> Result<(), CoverError> {
    match node {
        CoverNode::Leaf {
            box_bounds,
            tag,
            margin,
            witness,
        } => {
            hasher.update(b"L");
            hasher.update((box_bounds.len() as u64).to_le_bytes());
            if box_bounds.len() != dimension {
                return Err(CoverError::DimensionMismatch {
                    expected: dimension,
                    actual: box_bounds.len(),
                });
            }
            for (dim, iv) in box_bounds.iter().enumerate() {
                let (lo, hi) = iv.to_big_rationals(dim)?;
                hash_rational(hasher, &lo);
                hash_rational(hasher, &hi);
            }
            hasher.update(tag.as_str().as_bytes());
            hasher.update(b"\0");
            let m = margin.to_big_rational("leaf.margin")?;
            hash_rational(hasher, &m);
            match witness {
                CertWitness::Bipartite6Clique { labels, .. }
                | CertWitness::ThirdBasis6Clique { labels, .. } => {
                    for lb in labels {
                        let _ = lb.to_big_bounds()?;
                    }
                }
                CertWitness::ResidualBound { .. } => {}
            }
            let w_bytes = serde_json::to_vec(witness)
                .map_err(|e| CoverError::SerializationError(e.to_string()))?;
            hasher.update((w_bytes.len() as u64).to_le_bytes());
            hasher.update(&w_bytes);
            Ok(())
        }
        CoverNode::Split {
            dim,
            cut_num,
            cut_den,
            left,
            right,
        } => {
            hasher.update(b"S");
            hasher.update((*dim as u64).to_le_bytes());
            let cut = ExactRat {
                num: cut_num.clone(),
                den: cut_den.clone(),
            }
            .to_big_rational("split.cut")?;
            hash_rational(hasher, &cut);
            hash_node(hasher, left, dimension)?;
            hash_node(hasher, right, dimension)?;
            Ok(())
        }
    }
}

/// Check the exact partition, declared margins, manifest, and witness payloads.
/// Clique checks apply to the supplied labels. Residual summaries are text.
/// A geometric exclusion additionally requires evidence linking each payload
/// and margin to the entire corresponding leaf.
pub fn verify_cover_tree(cert: &ExactCoverTreeV1) -> Result<CoverReceipt, CoverError> {
    if cert.schema != SCHEMA_EXACT_COVER_TREE_V1 {
        return Err(CoverError::InvalidSchema(cert.schema.clone()));
    }
    if cert.dimension == 0 {
        return Err(CoverError::ZeroDimension(cert.dimension));
    }
    if cert.domain.len() != cert.dimension {
        return Err(CoverError::DimensionMismatch {
            expected: cert.dimension,
            actual: cert.domain.len(),
        });
    }

    let domain_bounds: Vec<(BigRational, BigRational)> = cert
        .domain
        .iter()
        .enumerate()
        .map(|(dim, iv)| iv.to_big_rationals(dim))
        .collect::<Result<_, _>>()?;

    let declared_min_margin = cert.min_margin.to_big_rational("min_margin")?;
    if !declared_min_margin.is_positive() {
        return Err(CoverError::NonPositiveMinMargin(
            declared_min_margin.to_string(),
        ));
    }

    let mut leaves: Vec<Vec<(BigRational, BigRational)>> = Vec::new();
    let mut minimum_declared_leaf_margin: Option<BigRational> = None;

    verify_node(
        &cert.tree,
        &domain_bounds,
        cert.dimension,
        &declared_min_margin,
        &mut leaves,
        &mut minimum_declared_leaf_margin,
    )?;

    if leaves.is_empty() {
        return Err(CoverError::EmptyTree);
    }
    if cert.leaf_count != leaves.len() {
        return Err(CoverError::LeafCountMismatch {
            declared: cert.leaf_count,
            actual: leaves.len(),
        });
    }

    let expected_vol = box_volume(&domain_bounds);
    let mut actual_vol = BigRational::zero();
    for leaf_box in &leaves {
        actual_vol += box_volume(leaf_box);
    }
    if actual_vol != expected_vol {
        return Err(CoverError::VolumeMismatch {
            expected: expected_vol.to_string(),
            actual: actual_vol.to_string(),
        });
    }

    check_pairwise_interior_disjointness(&leaves)?;

    let computed_sha = cert.compute_manifest_sha256()?;
    if cert.sha256_manifest != computed_sha {
        return Err(CoverError::ManifestHashMismatch {
            expected: cert.sha256_manifest.clone(),
            actual: computed_sha,
        });
    }

    let min_m = minimum_declared_leaf_margin.expect("non-empty tree must yield min margin");
    Ok(CoverReceipt {
        scope: CoverReceiptScope::PartitionAndSuppliedWitnessData,
        schema: cert.schema.clone(),
        dimension: cert.dimension,
        leaf_count: leaves.len(),
        total_volume: ExactRat::from_big_rational(&actual_vol),
        minimum_declared_leaf_margin: ExactRat::from_big_rational(&min_m),
        sha256_manifest: computed_sha,
    })
}

fn verify_node(
    node: &CoverNode,
    expected_box: &[(BigRational, BigRational)],
    dimension: usize,
    declared_min_margin: &BigRational,
    leaves: &mut Vec<Vec<(BigRational, BigRational)>>,
    minimum_declared_leaf_margin: &mut Option<BigRational>,
) -> Result<(), CoverError> {
    match node {
        CoverNode::Leaf {
            box_bounds,
            tag,
            margin,
            witness,
        } => {
            if box_bounds.len() != dimension {
                return Err(CoverError::DimensionMismatch {
                    expected: dimension,
                    actual: box_bounds.len(),
                });
            }
            let actual_box: Vec<(BigRational, BigRational)> = box_bounds
                .iter()
                .enumerate()
                .map(|(d, iv)| iv.to_big_rationals(d))
                .collect::<Result<_, _>>()?;
            if actual_box != expected_box {
                return Err(CoverError::BoxMismatch);
            }

            let m = margin.to_big_rational("leaf.margin")?;
            if !m.is_positive() {
                return Err(CoverError::NonPositiveLeafMargin {
                    margin: m.to_string(),
                });
            }
            if &m < declared_min_margin {
                return Err(CoverError::MarginBelowMinimum {
                    margin: m.to_string(),
                    min_margin: declared_min_margin.to_string(),
                });
            }

            verify_leaf_witness(*tag, witness, &actual_box, &m)?;

            match minimum_declared_leaf_margin {
                Some(cur) if &m < cur => *cur = m,
                None => *minimum_declared_leaf_margin = Some(m),
                _ => {}
            }
            leaves.push(actual_box);
            Ok(())
        }
        CoverNode::Split {
            dim,
            cut_num,
            cut_den,
            left,
            right,
        } => {
            if *dim >= dimension {
                return Err(CoverError::InvalidSplitDimension {
                    dim: *dim,
                    dimension,
                });
            }
            let cut = ExactRat {
                num: cut_num.clone(),
                den: cut_den.clone(),
            }
            .to_big_rational("split.cut")?;
            let (ref lo, ref hi) = expected_box[*dim];
            if &cut <= lo || &cut >= hi {
                return Err(CoverError::CutOutOfBounds {
                    dim: *dim,
                    cut: cut.to_string(),
                    lo: lo.to_string(),
                    hi: hi.to_string(),
                });
            }
            let mut left_box = expected_box.to_vec();
            left_box[*dim].1 = cut.clone();
            let mut right_box = expected_box.to_vec();
            right_box[*dim].0 = cut;

            verify_node(
                left,
                &left_box,
                dimension,
                declared_min_margin,
                leaves,
                minimum_declared_leaf_margin,
            )?;
            verify_node(
                right,
                &right_box,
                dimension,
                declared_min_margin,
                leaves,
                minimum_declared_leaf_margin,
            )?;
            Ok(())
        }
    }
}

fn verify_leaf_witness(
    tag: WitnessTag,
    witness: &CertWitness,
    expected_box: &[(BigRational, BigRational)],
    leaf_margin: &BigRational,
) -> Result<(), CoverError> {
    match (tag, witness) {
        (
            WitnessTag::QuartetBipartiteCliqueExclusion,
            CertWitness::Bipartite6Clique {
                label_count,
                max_clique_pair_tested,
                ray_cover_leaf_count,
                labels,
                ortho_edges,
                unbiased_edges,
            },
        ) => {
            if !*max_clique_pair_tested {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "max_clique_pair_tested must be true".to_string(),
                });
            }
            if *ray_cover_leaf_count == 0 {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "ray_cover_leaf_count must be > 0".to_string(),
                });
            }
            if *label_count == 0 {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "label_count must be > 0 (use OverlapGap when 0 rays survive)".to_string(),
                });
            }
            if labels.is_empty() {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "labels must not be empty (use OverlapGap when 0 rays survive)".to_string(),
                });
            }
            if labels.len() != *label_count {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: format!(
                        "label_count ({label_count}) != labels.len() ({})",
                        labels.len()
                    ),
                });
            }
            verify_bipartite_6_clique_exclusion(labels, ortho_edges, unbiased_edges)?;
            Ok(())
        }
        (
            WitnessTag::NoThirdBasis6Clique,
            CertWitness::ThirdBasis6Clique {
                label_count,
                ray_cover_leaf_count,
                labels,
                ortho_edges,
            },
        ) => {
            if *ray_cover_leaf_count == 0 {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "ray_cover_leaf_count must be > 0".to_string(),
                });
            }
            if *label_count == 0 {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "label_count must be > 0 (use OverlapGap when 0 rays survive)".to_string(),
                });
            }
            if labels.is_empty() {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "labels must not be empty (use OverlapGap when 0 rays survive)".to_string(),
                });
            }
            if labels.len() != *label_count {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: format!(
                        "label_count ({label_count}) != labels.len() ({})",
                        labels.len()
                    ),
                });
            }
            verify_third_basis_6_clique_exclusion(labels, ortho_edges)?;
            Ok(())
        }
        (
            WitnessTag::TriangleExterior,
            CertWitness::ResidualBound { summary },
        ) => {
            if summary.trim().is_empty() {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "ResidualBound summary must not be empty".to_string(),
                });
            }
            if expected_box.len() != 2 {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: format!(
                        "TriangleExterior requires 2D box, got {}D",
                        expected_box.len()
                    ),
                });
            }
            let (ref a0, ref a1) = expected_box[0];
            let (ref b0, ref b1) = expected_box[1];
            let sixth = BigRational::new(BigInt::one(), BigInt::from(6u32));
            let cond1 = -(a1 + b1) >= *leaf_margin;
            let cond2 = (b0 - a1) - &sixth >= *leaf_margin;
            let cond3 = a0 >= leaf_margin;
            if !(cond1 || cond2 || cond3) {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: format!(
                        "box [{a0}, {a1}] x [{b0}, {b1}] is not strictly exterior to Omega_FT with margin >= {leaf_margin}"
                    ),
                });
            }
            Ok(())
        }
        (
            WitnessTag::OverlapGap
            | WitnessTag::HadamardOrthogonalityDefect
            | WitnessTag::KrawczykContraction
            | WitnessTag::StrictSeedNegativeR
            | WitnessTag::CauchyBinetMinor
            | WitnessTag::FourierChargeObstruction,
            CertWitness::ResidualBound { summary },
        ) => {
            if summary.trim().is_empty() {
                return Err(CoverError::InvalidWitness {
                    tag,
                    detail: "ResidualBound summary must not be empty".to_string(),
                });
            }
            Ok(())
        }
        _ => Err(CoverError::InvalidWitness {
            tag,
            detail: "witness payload kind does not match tag".to_string(),
        }),
    }
}

fn rat_box_to_5d_flat_vector(
    label: &RatBox,
    idx: usize,
    tag: WitnessTag,
) -> Result<[crate::n6_cover::interval::ScaleZ; 6], CoverError> {
    let bounds = label.to_big_bounds()?;
    if bounds.len() != 5 {
        return Err(CoverError::InvalidWitness {
            tag,
            detail: format!("label {idx} has dimension {}, expected 5", bounds.len()),
        });
    }
    let mut phases = [ScaleR::ZERO; 5];
    for d in 0..5 {
        phases[d] = ScaleR::from_rational_pair(&bounds[d].0, &bounds[d].1).map_err(|e| {
            CoverError::InvalidWitness {
                tag,
                detail: format!("label {idx} phase conversion error: {e}"),
            }
        })?;
    }
    Ok(flat_vector_from_5_cycles(&phases))
}

fn check_label_self_exclusion(
    vecs: &[[crate::n6_cover::interval::ScaleZ; 6]],
) -> Result<(), CoverError> {
    let sixth = BigRational::new(BigInt::one(), BigInt::from(6u32));
    for (idx, v) in vecs.iter().enumerate() {
        let ov = normalized_overlap_sq(v, v);
        if ov.contains_zero() {
            return Err(CoverError::LabelSelfOverlap {
                index: idx,
                detail: "0 is contained in |<L_k, L_k>|^2 / 36".to_string(),
            });
        }
        if ov.contains_rational(&sixth) {
            return Err(CoverError::LabelSelfOverlap {
                index: idx,
                detail: "1/6 is contained in |<L_k, L_k>|^2 / 36".to_string(),
            });
        }
    }
    Ok(())
}

/// Independently verify a 12-label bipartite 6-clique exclusion for 4-MUB extendibility:
/// 1. Every label `L_k` (5D phase box in cycles) satisfies self-exclusion:
///    `0 not in |<L_k, L_k>|^2 / 36` and `1/6 not in |<L_k, L_k>|^2 / 36`.
/// 2. Every interval-admissible orthogonal pair (`0 in |<L_i, L_j>|^2 / 36`) is present in
///    `ortho_edges`, and every interval-admissible unbiased pair (`1/6 in |<L_i, L_j>|^2 / 36`)
///    is present in `unbiased_edges` (no self-loops allowed).
/// 3. Exhaustive graph search confirms zero disjoint 6-clique pairs `(C1, C2)` in `ortho_edges`
///    with all 36 cross-edges `(u, v) in C1 x C2` in `unbiased_edges`.
pub fn verify_bipartite_6_clique_exclusion(
    labels: &[RatBox],
    ortho_edges: &[(usize, usize)],
    unbiased_edges: &[(usize, usize)],
) -> Result<(), CoverError> {
    if labels.is_empty() {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::QuartetBipartiteCliqueExclusion,
            detail: "labels must not be empty".to_string(),
        });
    }
    let m = labels.len();
    let mut vecs = Vec::with_capacity(m);
    for (idx, lb) in labels.iter().enumerate() {
        vecs.push(rat_box_to_5d_flat_vector(
            lb,
            idx,
            WitnessTag::QuartetBipartiteCliqueExclusion,
        )?);
    }
    check_label_self_exclusion(&vecs)?;

    let mut ortho_adj = vec![vec![false; m]; m];
    for &(u, v) in ortho_edges {
        if u >= m || v >= m || u == v {
            return Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                detail: format!("invalid ortho edge ({u}, {v}) for label_count={m}"),
            });
        }
        ortho_adj[u][v] = true;
        ortho_adj[v][u] = true;
    }

    let mut unb_adj = vec![vec![false; m]; m];
    for &(u, v) in unbiased_edges {
        if u >= m || v >= m || u == v {
            return Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                detail: format!("invalid unbiased edge ({u}, {v}) for label_count={m}"),
            });
        }
        unb_adj[u][v] = true;
        unb_adj[v][u] = true;
    }

    // Verify edge soundness: certifier cannot omit any interval-admissible edge.
    let sixth = BigRational::new(BigInt::one(), BigInt::from(6u32));
    for i in 0..m {
        for j in (i + 1)..m {
            let ov = normalized_overlap_sq(&vecs[i], &vecs[j]);
            if ov.contains_zero() && !ortho_adj[i][j] {
                return Err(CoverError::MissingGraphEdge {
                    kind: "orthogonality",
                    i,
                    j,
                });
            }
            if ov.contains_rational(&sixth) && !unb_adj[i][j] {
                return Err(CoverError::MissingGraphEdge {
                    kind: "unbiasedness",
                    i,
                    j,
                });
            }
        }
    }

    if has_bipartite_6_clique(m, &ortho_adj, &unb_adj) {
        return Err(CoverError::Bipartite6CliqueFound);
    }
    Ok(())
}

/// Independently verify 6-clique exclusion for a 3rd MUB:
/// checks label self-exclusion (`0 not in |<L_k, L_k>|^2 / 36`), edge soundness,
/// and absence of any 6-clique in `ortho_edges`.
pub fn verify_third_basis_6_clique_exclusion(
    labels: &[RatBox],
    ortho_edges: &[(usize, usize)],
) -> Result<(), CoverError> {
    if labels.is_empty() {
        return Err(CoverError::InvalidWitness {
            tag: WitnessTag::NoThirdBasis6Clique,
            detail: "labels must not be empty".to_string(),
        });
    }
    let m = labels.len();
    let mut vecs = Vec::with_capacity(m);
    for (idx, lb) in labels.iter().enumerate() {
        vecs.push(rat_box_to_5d_flat_vector(
            lb,
            idx,
            WitnessTag::NoThirdBasis6Clique,
        )?);
    }
    for (idx, v) in vecs.iter().enumerate() {
        let ov = normalized_overlap_sq(v, v);
        if ov.contains_zero() {
            return Err(CoverError::LabelSelfOverlap {
                index: idx,
                detail: "0 is contained in |<L_k, L_k>|^2 / 36".to_string(),
            });
        }
    }
    let mut ortho_adj = vec![vec![false; m]; m];
    for &(u, v) in ortho_edges {
        if u >= m || v >= m || u == v {
            return Err(CoverError::InvalidWitness {
                tag: WitnessTag::NoThirdBasis6Clique,
                detail: format!("invalid ortho edge ({u}, {v}) for label_count={m}"),
            });
        }
        ortho_adj[u][v] = true;
        ortho_adj[v][u] = true;
    }
    for i in 0..m {
        for j in (i + 1)..m {
            let ov = normalized_overlap_sq(&vecs[i], &vecs[j]);
            if ov.contains_zero() && !ortho_adj[i][j] {
                return Err(CoverError::MissingGraphEdge {
                    kind: "orthogonality",
                    i,
                    j,
                });
            }
        }
    }
    if any_six_clique(&(0..m).collect::<Vec<_>>(), &ortho_adj, &mut Vec::new(), &mut |_| true) {
        return Err(CoverError::ThirdBasis6CliqueFound);
    }
    Ok(())
}

/// Visit complete cliques in increasing vertex order and stop at the first match.
/// Each recursive candidate is adjacent to every vertex already chosen.
pub(crate) fn any_six_clique(
    candidates: &[usize],
    adjacent: &[Vec<bool>],
    chosen: &mut Vec<usize>,
    accept: &mut impl FnMut(&[usize]) -> bool,
) -> bool {
    let needed = 6 - chosen.len();
    if needed == 0 {
        return accept(chosen);
    }
    for (i, &vertex) in candidates.iter().enumerate() {
        if candidates.len() - i < needed {
            break;
        }
        let next: Vec<_> = candidates[i + 1..].iter().copied()
            .filter(|&other| adjacent[vertex][other]).collect();
        chosen.push(vertex);
        let found = any_six_clique(&next, adjacent, chosen, accept);
        chosen.pop();
        if found {
            return true;
        }
    }
    false
}

fn bitset_and_into(dst: &mut [u64], a: &[u64], b: &[u64]) {
    for ((d, &x), &y) in dst.iter_mut().zip(a.iter()).zip(b.iter()) {
        *d = x & y;
    }
}

fn bitset_count(s: &[u64]) -> u32 {
    s.iter().map(|w| w.count_ones()).sum()
}

fn bitset_first_set(s: &[u64], from: usize) -> Option<usize> {
    let mut w = from >> 6;
    if w >= s.len() {
        return None;
    }
    let mut bits = s[w] & (!0u64 << (from & 63));
    loop {
        if bits != 0 {
            return Some((w << 6) + (bits.trailing_zeros() as usize));
        }
        w += 1;
        if w >= s.len() {
            return None;
        }
        bits = s[w];
    }
}

fn has_6_clique_in_bitset(ortho_masks: &[Vec<u64>], cand: &[u64], words: usize) -> bool {
    if bitset_count(cand) < 6 {
        return false;
    }
    let mut m1 = vec![0u64; words];
    let mut m2 = vec![0u64; words];
    let mut m3 = vec![0u64; words];
    let mut m4 = vec![0u64; words];
    let mut m5 = vec![0u64; words];

    let mut v0 = 0usize;
    while let Some(u0) = bitset_first_set(cand, v0) {
        v0 = u0 + 1;
        bitset_and_into(&mut m1, cand, &ortho_masks[u0]);
        if bitset_count(&m1) < 5 {
            continue;
        }
        let mut v1 = u0 + 1;
        while let Some(u1) = bitset_first_set(&m1, v1) {
            v1 = u1 + 1;
            bitset_and_into(&mut m2, &m1, &ortho_masks[u1]);
            if bitset_count(&m2) < 4 {
                continue;
            }
            let mut v2 = u1 + 1;
            while let Some(u2) = bitset_first_set(&m2, v2) {
                v2 = u2 + 1;
                bitset_and_into(&mut m3, &m2, &ortho_masks[u2]);
                if bitset_count(&m3) < 3 {
                    continue;
                }
                let mut v3 = u2 + 1;
                while let Some(u3) = bitset_first_set(&m3, v3) {
                    v3 = u3 + 1;
                    bitset_and_into(&mut m4, &m3, &ortho_masks[u3]);
                    if bitset_count(&m4) < 2 {
                        continue;
                    }
                    let mut v4 = u3 + 1;
                    while let Some(u4) = bitset_first_set(&m4, v4) {
                        v4 = u4 + 1;
                        bitset_and_into(&mut m5, &m4, &ortho_masks[u4]);
                        if bitset_first_set(&m5, u4 + 1).is_some() {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn has_bipartite_6_clique(m: usize, ortho_adj: &[Vec<bool>], unb_adj: &[Vec<bool>]) -> bool {
    if m < 12 {
        return false;
    }
    // Filter vertices that can participate in a 6-clique with >= 6 unbiased cross-neighbors.
    let active: Vec<bool> = (0..m)
        .map(|u| {
            ortho_adj[u].iter().filter(|&&e| e).count() >= 5
                && unb_adj[u].iter().filter(|&&e| e).count() >= 6
        })
        .collect();
    if active.iter().filter(|&&a| a).count() < 12 {
        return false;
    }

    let words = m.div_ceil(64);
    let mut ortho_masks = vec![vec![0u64; words]; m];
    let mut unb_masks = vec![vec![0u64; words]; m];
    let mut active_mask = vec![0u64; words];
    for i in 0..m {
        if !active[i] {
            continue;
        }
        active_mask[i >> 6] |= 1u64 << (i & 63);
        for j in 0..m {
            if active[j] && i != j {
                if ortho_adj[i][j] {
                    ortho_masks[i][j >> 6] |= 1u64 << (j & 63);
                }
                if unb_adj[i][j] {
                    unb_masks[i][j >> 6] |= 1u64 << (j & 63);
                }
            }
        }
    }

    let mut m1 = vec![0u64; words];
    let mut m2 = vec![0u64; words];
    let mut m3 = vec![0u64; words];
    let mut m4 = vec![0u64; words];
    let mut m5 = vec![0u64; words];
    let mut ub2 = vec![0u64; words];
    let mut ub3 = vec![0u64; words];
    let mut ub4 = vec![0u64; words];
    let mut ub5 = vec![0u64; words];
    let mut cand = vec![0u64; words];

    let mut v0 = 0usize;
    while let Some(u0) = bitset_first_set(&active_mask, v0) {
        v0 = u0 + 1;
        bitset_and_into(&mut m1, &active_mask, &ortho_masks[u0]);
        if bitset_count(&m1) < 5 {
            continue;
        }
        let ub1 = &unb_masks[u0];
        let mut v1 = u0 + 1;
        while let Some(u1) = bitset_first_set(&m1, v1) {
            v1 = u1 + 1;
            bitset_and_into(&mut m2, &m1, &ortho_masks[u1]);
            if bitset_count(&m2) < 4 {
                continue;
            }
            bitset_and_into(&mut ub2, ub1, &unb_masks[u1]);
            if bitset_count(&ub2) < 6 {
                continue;
            }
            let mut v2 = u1 + 1;
            while let Some(u2) = bitset_first_set(&m2, v2) {
                v2 = u2 + 1;
                bitset_and_into(&mut m3, &m2, &ortho_masks[u2]);
                if bitset_count(&m3) < 3 {
                    continue;
                }
                bitset_and_into(&mut ub3, &ub2, &unb_masks[u2]);
                if bitset_count(&ub3) < 6 {
                    continue;
                }
                let mut v3 = u2 + 1;
                while let Some(u3) = bitset_first_set(&m3, v3) {
                    v3 = u3 + 1;
                    bitset_and_into(&mut m4, &m3, &ortho_masks[u3]);
                    if bitset_count(&m4) < 2 {
                        continue;
                    }
                    bitset_and_into(&mut ub4, &ub3, &unb_masks[u3]);
                    if bitset_count(&ub4) < 6 {
                        continue;
                    }
                    let mut v4 = u3 + 1;
                    while let Some(u4) = bitset_first_set(&m4, v4) {
                        v4 = u4 + 1;
                        bitset_and_into(&mut m5, &m4, &ortho_masks[u4]);
                        bitset_and_into(&mut ub5, &ub4, &unb_masks[u4]);
                        if bitset_count(&ub5) < 6 {
                            continue;
                        }
                        let mut v5 = u4 + 1;
                        while let Some(u5) = bitset_first_set(&m5, v5) {
                            v5 = u5 + 1;
                            bitset_and_into(&mut cand, &ub5, &unb_masks[u5]);
                            for &u in &[u0, u1, u2, u3, u4, u5] {
                                cand[u >> 6] &= !(1u64 << (u & 63));
                            }
                            // Clear vertices < u0 by symmetry (every bipartite 6-clique has a unique minimum vertex).
                            let w0 = u0 >> 6;
                            for w in cand.iter_mut().take(w0) {
                                *w = 0;
                            }
                            cand[w0] &= !0u64 << (u0 & 63);
                            if has_6_clique_in_bitset(&ortho_masks, &cand, words) {
                                return true;
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

fn box_volume(bounds: &[(BigRational, BigRational)]) -> BigRational {
    let mut vol = BigRational::one();
    for (lo, hi) in bounds {
        vol *= hi - lo;
    }
    vol
}

/// Sweep-line check on axis 0 ensuring no two distinct leaves have overlapping open interiors.
fn check_pairwise_interior_disjointness(
    leaves: &[Vec<(BigRational, BigRational)>],
) -> Result<(), CoverError> {
    let mut order: Vec<usize> = (0..leaves.len()).collect();
    order.sort_by(|&a, &b| {
        leaves[a][0]
            .0
            .cmp(&leaves[b][0].0)
            .then_with(|| leaves[a][0].1.cmp(&leaves[b][0].1))
    });

    for pos_a in 0..order.len() {
        let idx_a = order[pos_a];
        let a = &leaves[idx_a];
        for &idx_b in &order[(pos_a + 1)..] {
            let b = &leaves[idx_b];
            // Sorted by axis-0 lo: once b[0].lo >= a[0].hi, no subsequent leaf can overlap a.
            if b[0].0 >= a[0].1 {
                break;
            }
            if boxes_overlap_interior(a, b) {
                return Err(CoverError::OverlapDetected {
                    leaf_a: idx_a.min(idx_b),
                    leaf_b: idx_a.max(idx_b),
                });
            }
        }
    }
    Ok(())
}

fn boxes_overlap_interior(a: &[(BigRational, BigRational)], b: &[(BigRational, BigRational)]) -> bool {
    a.iter()
        .zip(b.iter())
        .all(|((a_lo, a_hi), (b_lo, b_hi))| a_hi > b_lo && b_hi > a_lo)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rat(n: i64, d: i64) -> BigRational {
        BigRational::new(BigInt::from(n), BigInt::from(d))
    }

    fn iv(lo_n: i64, lo_d: i64, hi_n: i64, hi_d: i64) -> RatInterval {
        RatInterval::from_big_rationals(&rat(lo_n, lo_d), &rat(hi_n, hi_d))
    }

    fn small_5d_label(center_num: i64, den: i64) -> RatBox {
        // Tiny width 1/10000 box in 5D (cycles) so self-overlap is strictly close to 1
        // and cannot contain 0 or 1/6.
        let half = rat(1, 20000);
        let c = rat(center_num, den);
        let b = vec![(&c - &half, &c + &half); 5];
        RatBox::from_big_bounds(&b).unwrap()
    }

    fn build_valid_2d_cover() -> ExactCoverTreeV1 {
        let domain = vec![iv(0, 1, 1, 1), iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();

        let left_box = vec![iv(0, 1, 1, 2), iv(0, 1, 1, 1)];
        let right_box = vec![iv(1, 2, 1, 1), iv(0, 1, 1, 1)];

        let labels = vec![small_5d_label(0, 1), small_5d_label(1, 3)];
        let left_leaf = CoverNode::leaf(
            left_box,
            WitnessTag::QuartetBipartiteCliqueExclusion,
            ExactRat::from_i64(1, 500).unwrap(),
            CertWitness::Bipartite6Clique {
                label_count: 2,
                max_clique_pair_tested: true,
                ray_cover_leaf_count: 10,
                labels,
                ortho_edges: vec![],
                unbiased_edges: vec![],
            },
        );
        let right_leaf = CoverNode::leaf(
            right_box,
            WitnessTag::OverlapGap,
            ExactRat::from_i64(1, 200).unwrap(),
            CertWitness::ResidualBound {
                summary: "strict overlap gap > 1/200".to_string(),
            },
        );

        let tree = CoverNode::split(0, &rat(1, 2), left_leaf, right_leaf);
        ExactCoverTreeV1::build(domain, min_margin, tree).unwrap()
    }

    #[test]
    fn valid_cover_tree_verifies_and_roundtrips_json() {
        let cert = build_valid_2d_cover();
        let receipt = verify_cover_tree(&cert).unwrap();
        assert_eq!(receipt.leaf_count, 2);
        assert_eq!(serde_json::to_value(&receipt).unwrap()["scope"], "PartitionAndSuppliedWitnessData");
        assert_eq!(receipt.total_volume, ExactRat::from_i64(1, 1).unwrap());
        assert_eq!(receipt.minimum_declared_leaf_margin, ExactRat::from_i64(1, 500).unwrap());

        let json = cert.to_json_pretty().unwrap();
        let parsed = ExactCoverTreeV1::from_json(&json).unwrap();
        let receipt2 = verify_cover_tree(&parsed).unwrap();
        assert_eq!(receipt, receipt2);
    }

    #[test]
    fn documented_partition_roundtrips_through_the_verifier() {
        let (_, example) = include_str!("../DESIGN.md").split_once("```json\n").unwrap();
        let (json, _) = example.split_once("\n```").unwrap();
        let cert = ExactCoverTreeV1::from_json(json).unwrap();
        assert_eq!(verify_cover_tree(&cert).unwrap().leaf_count, 1);
    }

    #[test]
    fn extra_witness_fields_cannot_disappear_before_manifest_verification() {
        let mut json = serde_json::to_value(build_valid_2d_cover()).unwrap();
        json["tree"]["Split"]["right"]["Leaf"]["witness"]["verified_margin"] = true.into();
        assert!(ExactCoverTreeV1::from_json(&json.to_string()).is_err());
    }

    #[test]
    fn bipartite_pair_crosses_machine_words_and_requires_all_cross_edges() {
        let n = 132;
        let left = [0, 61, 64, 65, 127, 129];
        let right = [1, 2, 62, 63, 128, 131];
        let mut ortho = vec![vec![false; n]; n];
        let mut unbiased = vec![vec![false; n]; n];
        for side in [left, right] {
            for i in side {
                for j in side {
                    ortho[i][j] = i != j;
                }
            }
        }
        for i in left {
            for j in right {
                unbiased[i][j] = true;
                unbiased[j][i] = true;
            }
        }
        assert!(has_bipartite_6_clique(n, &ortho, &unbiased));
        unbiased[129][63] = false;
        unbiased[63][129] = false;
        assert!(!has_bipartite_6_clique(n, &ortho, &unbiased));
    }

    #[test]
    fn dense_label_graph_finds_a_pair_without_collecting_all_cliques() {
        let graph: Vec<Vec<_>> = (0..48).map(|u| (0..48).map(|v| u != v).collect()).collect();
        assert!(has_bipartite_6_clique(graph.len(), &graph, &graph));
    }

    #[test]
    fn negative_control_missing_leaf_or_gap_fails() {
        // Right leaf shrinks to [3/4, 1] instead of [1/2, 1], leaving a [1/2, 3/4] gap
        let domain = vec![iv(0, 1, 1, 1), iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let left_leaf = CoverNode::leaf(
            vec![iv(0, 1, 1, 2), iv(0, 1, 1, 1)],
            WitnessTag::OverlapGap,
            ExactRat::from_i64(1, 500).unwrap(),
            CertWitness::ResidualBound {
                summary: "ok".to_string(),
            },
        );
        let gapped_right = CoverNode::leaf(
            vec![iv(3, 4, 1, 1), iv(0, 1, 1, 1)],
            WitnessTag::OverlapGap,
            ExactRat::from_i64(1, 500).unwrap(),
            CertWitness::ResidualBound {
                summary: "gapped".to_string(),
            },
        );
        let tree = CoverNode::split(0, &rat(1, 2), left_leaf, gapped_right);
        let cert = ExactCoverTreeV1::build(domain, min_margin, tree).unwrap();
        assert!(matches!(verify_cover_tree(&cert), Err(CoverError::BoxMismatch)));
    }

    #[test]
    fn negative_control_boundary_equality_zero_margin_fails() {
        let mut cert = build_valid_2d_cover();
        cert.min_margin = ExactRat::from_i64(0, 1).unwrap();
        cert.sha256_manifest = cert.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_cover_tree(&cert),
            Err(CoverError::NonPositiveMinMargin(_))
        ));

        let mut cert2 = build_valid_2d_cover();
        if let CoverNode::Split { ref mut right, .. } = cert2.tree {
            if let CoverNode::Leaf { ref mut margin, .. } = **right {
                *margin = ExactRat::from_i64(0, 1).unwrap();
            }
        }
        cert2.sha256_manifest = cert2.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_cover_tree(&cert2),
            Err(CoverError::NonPositiveLeafMargin { .. })
        ));
    }

    #[test]
    fn negative_control_split_cut_outside_bounds_fails() {
        let mut cert = build_valid_2d_cover();
        if let CoverNode::Split {
            ref mut cut_num,
            ref mut cut_den,
            ..
        } = cert.tree
        {
            *cut_num = "1".to_string();
            *cut_den = "1".to_string(); // cut == hi (not strictly interior)
        }
        cert.sha256_manifest = cert.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_cover_tree(&cert),
            Err(CoverError::CutOutOfBounds { .. })
        ));

        if let CoverNode::Split {
            ref mut cut_num,
            ref mut cut_den,
            ..
        } = cert.tree
        {
            *cut_num = "-1".to_string();
            *cut_den = "4".to_string(); // cut < lo
        }
        cert.sha256_manifest = cert.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_cover_tree(&cert),
            Err(CoverError::CutOutOfBounds { .. })
        ));
    }

    #[test]
    fn negative_control_box_overflow_outside_parent_fails() {
        let domain = vec![iv(0, 1, 1, 1), iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let overflow_leaf = CoverNode::leaf(
            vec![iv(0, 1, 2, 1), iv(0, 1, 1, 1)], // overflows domain [0, 1]
            WitnessTag::OverlapGap,
            ExactRat::from_i64(1, 500).unwrap(),
            CertWitness::ResidualBound {
                summary: "overflow".to_string(),
            },
        );
        let cert = ExactCoverTreeV1::build(domain, min_margin, overflow_leaf).unwrap();
        assert!(matches!(verify_cover_tree(&cert), Err(CoverError::BoxMismatch)));
    }

    #[test]
    fn negative_control_corrupted_manifest_and_leaf_count_fail() {
        let mut bad_hash = build_valid_2d_cover();
        bad_hash.sha256_manifest = "0".repeat(64);
        assert!(matches!(
            verify_cover_tree(&bad_hash),
            Err(CoverError::ManifestHashMismatch { .. })
        ));

        let mut bad_count = build_valid_2d_cover();
        bad_count.leaf_count = 999;
        assert!(matches!(
            verify_cover_tree(&bad_count),
            Err(CoverError::LeafCountMismatch { .. })
        ));
    }

    #[test]
    fn negative_control_self_overlapping_label_and_bipartite_clique_fail() {
        // Wide label [0, 1]^5 contains orthogonal & unbiased vectors internally -> MUST fail
        let wide_label = RatBox::from_big_bounds(&vec![(rat(0, 1), rat(1, 1)); 5]).unwrap();
        assert!(matches!(
            verify_bipartite_6_clique_exclusion(&[wide_label], &[], &[]),
            Err(CoverError::LabelSelfOverlap { index: 0, .. })
        ));

        // Same wide label inside QuartetBipartiteCliqueExclusion leaf MUST fail verify_cover_tree
        let domain = vec![iv(0, 1, 1, 1)];
        let leaf = CoverNode::leaf(
            domain.clone(),
            WitnessTag::QuartetBipartiteCliqueExclusion,
            ExactRat::from_i64(1, 100).unwrap(),
            CertWitness::Bipartite6Clique {
                label_count: 1,
                max_clique_pair_tested: true,
                ray_cover_leaf_count: 1,
                labels: vec![RatBox::from_big_bounds(&vec![(rat(0, 1), rat(1, 1)); 5]).unwrap()],
                ortho_edges: vec![],
                unbiased_edges: vec![],
            },
        );
        let cert = ExactCoverTreeV1::build(domain, ExactRat::from_i64(1, 100).unwrap(), leaf).unwrap();
        assert!(matches!(
            verify_cover_tree(&cert),
            Err(CoverError::LabelSelfOverlap { index: 0, .. })
        ));

        // 12 small labels with a synthetic bipartite (6, 6)-clique MUST fail
        let labels_12: Vec<RatBox> = (0..12).map(|k| small_5d_label(k as i64, 24)).collect();
        let mut ortho_edges = Vec::new();
        for i in 0..6 {
            for j in (i + 1)..6 {
                ortho_edges.push((i, j));
                ortho_edges.push((i + 6, j + 6));
            }
        }
        let mut unbiased_edges = Vec::new();
        for i in 0..6 {
            for j in 6..12 {
                unbiased_edges.push((i, j));
            }
        }
        assert!(matches!(
            verify_bipartite_6_clique_exclusion(&labels_12, &ortho_edges, &unbiased_edges),
            Err(CoverError::Bipartite6CliqueFound)
        ));
    }

    #[test]
    fn negative_control_missing_edge_nonpositive_den_and_margin_below_min() {
        // Missing unbiasedness edge between identical small labels? No, identical labels have overlap 1.
        // Construct two labels whose dot product has 1/6 in its interval (e.g. [0, 1/2]^5 and [0, 1/2]^5 -> wide overlap [0, 1]).
        // Use two tiny disjoint boxes where one dot product contains 0: e.g. [0;5] and [0, 1/2, 0, 1/2, 0] -> sum 1 + 1 + 1 - 1 - 1 + 1 = 2,
        // or [0, 1/6, 1/3, 1/2, 2/3, 5/6] (roots of 1) orthogonal to [0,0,0,0,0]!
        let l0 = small_5d_label(0, 1);
        let half = rat(1, 20000);
        let l1_bounds = vec![
            (rat(1, 6) - &half, rat(1, 6) + &half),
            (rat(1, 3) - &half, rat(1, 3) + &half),
            (rat(1, 2) - &half, rat(1, 2) + &half),
            (rat(2, 3) - &half, rat(2, 3) + &half),
            (rat(5, 6) - &half, rat(5, 6) + &half),
        ];
        let l1 = RatBox::from_big_bounds(&l1_bounds).unwrap();
        // Omitting ortho_edge (0, 1) must fail closed!
        assert!(matches!(
            verify_bipartite_6_clique_exclusion(&[l0, l1], &[], &[]),
            Err(CoverError::MissingGraphEdge {
                kind: "orthogonality",
                i: 0,
                j: 1
            })
        ));

        // Zero denominator in domain or margin fails closed
        let mut bad_den = build_valid_2d_cover();
        bad_den.min_margin.den = "0".to_string();
        assert!(matches!(
            verify_cover_tree(&bad_den),
            Err(CoverError::NonPositiveDenominator { .. })
        ));

        // Leaf margin < min_margin fails closed
        let mut below_min = build_valid_2d_cover();
        below_min.min_margin = ExactRat::from_i64(1, 100).unwrap();
        below_min.sha256_manifest = below_min.compute_manifest_sha256().unwrap();
        assert!(matches!(
            verify_cover_tree(&below_min),
            Err(CoverError::MarginBelowMinimum { .. })
        ));
    }

    #[test]
    fn negative_control_empty_labels_and_zero_label_count_fail() {
        let domain = vec![iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let leaf_margin = ExactRat::from_i64(1, 500).unwrap();

        let bip_empty = CoverNode::leaf(
            domain.clone(),
            WitnessTag::QuartetBipartiteCliqueExclusion,
            leaf_margin.clone(),
            CertWitness::Bipartite6Clique {
                label_count: 12,
                max_clique_pair_tested: true,
                ray_cover_leaf_count: 1,
                labels: vec![],
                ortho_edges: vec![],
                unbiased_edges: vec![],
            },
        );
        let cert_bip_empty =
            ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), bip_empty).unwrap();
        assert!(matches!(
            verify_cover_tree(&cert_bip_empty),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                ..
            })
        ));

        let json_with_empty = cert_bip_empty.to_json_pretty().unwrap();
        let parsed_empty = ExactCoverTreeV1::from_json(&json_with_empty).unwrap();
        assert!(matches!(
            verify_cover_tree(&parsed_empty),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                ..
            })
        ));

        let mut val: serde_json::Value = serde_json::from_str(&json_with_empty).unwrap();
        val["tree"]["Leaf"]["witness"]
            .as_object_mut()
            .unwrap()
            .remove("labels")
            .expect("labels field must be serialized even when empty");
        let json_omitted_labels = serde_json::to_string(&val).unwrap();
        assert!(matches!(
            ExactCoverTreeV1::from_json(&json_omitted_labels),
            Err(CoverError::SerializationError(_))
        ));

        let tb_empty = CoverNode::leaf(
            domain.clone(),
            WitnessTag::NoThirdBasis6Clique,
            leaf_margin.clone(),
            CertWitness::ThirdBasis6Clique {
                label_count: 6,
                ray_cover_leaf_count: 1,
                labels: vec![],
                ortho_edges: vec![],
            },
        );
        let cert_tb_empty =
            ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), tb_empty).unwrap();
        assert!(matches!(
            verify_cover_tree(&cert_tb_empty),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::NoThirdBasis6Clique,
                ..
            })
        ));
        let json_tb_empty = cert_tb_empty.to_json_pretty().unwrap();
        let mut val_tb: serde_json::Value = serde_json::from_str(&json_tb_empty).unwrap();
        val_tb["tree"]["Leaf"]["witness"]
            .as_object_mut()
            .unwrap()
            .remove("labels")
            .expect("labels field must be serialized even when empty");
        let json_tb_omitted = serde_json::to_string(&val_tb).unwrap();
        assert!(matches!(
            ExactCoverTreeV1::from_json(&json_tb_omitted),
            Err(CoverError::SerializationError(_))
        ));

        for (tag, witness) in [
            (
                WitnessTag::QuartetBipartiteCliqueExclusion,
                CertWitness::Bipartite6Clique {
                    label_count: 0,
                    max_clique_pair_tested: true,
                    ray_cover_leaf_count: 1,
                    labels: vec![],
                    ortho_edges: vec![],
                    unbiased_edges: vec![],
                },
            ),
            (
                WitnessTag::NoThirdBasis6Clique,
                CertWitness::ThirdBasis6Clique {
                    label_count: 0,
                    ray_cover_leaf_count: 1,
                    labels: vec![],
                    ortho_edges: vec![],
                },
            ),
        ] {
            let leaf = CoverNode::leaf(domain.clone(), tag, leaf_margin.clone(), witness);
            let cert = ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), leaf).unwrap();
            assert!(matches!(
                verify_cover_tree(&cert),
                Err(CoverError::InvalidWitness { tag: t, .. }) if t == tag
            ));
        }

        assert!(matches!(
            verify_bipartite_6_clique_exclusion(&[], &[], &[]),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                ..
            })
        ));
        assert!(matches!(
            verify_third_basis_6_clique_exclusion(&[], &[]),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::NoThirdBasis6Clique,
                ..
            })
        ));
    }

    #[test]
    fn negative_control_label_count_mismatch_fails() {
        let domain = vec![iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let leaf_margin = ExactRat::from_i64(1, 500).unwrap();
        let one_label = vec![small_5d_label(0, 1)];

        for bad_count in [0usize, 2usize] {
            let bip = CoverNode::leaf(
                domain.clone(),
                WitnessTag::QuartetBipartiteCliqueExclusion,
                leaf_margin.clone(),
                CertWitness::Bipartite6Clique {
                    label_count: bad_count,
                    max_clique_pair_tested: true,
                    ray_cover_leaf_count: 1,
                    labels: one_label.clone(),
                    ortho_edges: vec![],
                    unbiased_edges: vec![],
                },
            );
            let cert_bip = ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), bip).unwrap();
            assert!(matches!(
                verify_cover_tree(&cert_bip),
                Err(CoverError::InvalidWitness {
                    tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                    ..
                })
            ));

            let tb = CoverNode::leaf(
                domain.clone(),
                WitnessTag::NoThirdBasis6Clique,
                leaf_margin.clone(),
                CertWitness::ThirdBasis6Clique {
                    label_count: bad_count,
                    ray_cover_leaf_count: 1,
                    labels: one_label.clone(),
                    ortho_edges: vec![],
                },
            );
            let cert_tb = ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), tb).unwrap();
            assert!(matches!(
                verify_cover_tree(&cert_tb),
                Err(CoverError::InvalidWitness {
                    tag: WitnessTag::NoThirdBasis6Clique,
                    ..
                })
            ));
        }
    }

    #[test]
    fn third_basis_6_clique_positive_and_negative_controls() {
        let domain = vec![iv(0, 1, 1, 1)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let leaf_margin = ExactRat::from_i64(1, 500).unwrap();

        let pos_labels = vec![small_5d_label(0, 1), small_5d_label(1, 3)];
        let pos_leaf = CoverNode::leaf(
            domain.clone(),
            WitnessTag::NoThirdBasis6Clique,
            leaf_margin.clone(),
            CertWitness::ThirdBasis6Clique {
                label_count: 2,
                ray_cover_leaf_count: 4,
                labels: pos_labels,
                ortho_edges: vec![],
            },
        );
        let pos_cert = ExactCoverTreeV1::build(domain.clone(), min_margin.clone(), pos_leaf).unwrap();
        let receipt = verify_cover_tree(&pos_cert).unwrap();
        assert_eq!(receipt.leaf_count, 1);

        let wide_label = RatBox::from_big_bounds(&vec![(rat(0, 1), rat(1, 1)); 5]).unwrap();
        assert!(matches!(
            verify_third_basis_6_clique_exclusion(&[wide_label], &[]),
            Err(CoverError::LabelSelfOverlap { index: 0, .. })
        ));

        let l0 = small_5d_label(0, 1);
        let half = rat(1, 20000);
        let l1_bounds = vec![
            (rat(1, 6) - &half, rat(1, 6) + &half),
            (rat(1, 3) - &half, rat(1, 3) + &half),
            (rat(1, 2) - &half, rat(1, 2) + &half),
            (rat(2, 3) - &half, rat(2, 3) + &half),
            (rat(5, 6) - &half, rat(5, 6) + &half),
        ];
        let l1 = RatBox::from_big_bounds(&l1_bounds).unwrap();
        assert!(matches!(
            verify_third_basis_6_clique_exclusion(&[l0, l1], &[]),
            Err(CoverError::MissingGraphEdge {
                kind: "orthogonality",
                i: 0,
                j: 1
            })
        ));

        let labels_6: Vec<RatBox> = (0..6).map(|k| small_5d_label(k as i64, 12)).collect();
        let mut ortho_edges = Vec::new();
        for i in 0..6 {
            for j in (i + 1)..6 {
                ortho_edges.push((i, j));
            }
        }
        assert!(matches!(
            verify_third_basis_6_clique_exclusion(&labels_6, &ortho_edges),
            Err(CoverError::ThirdBasis6CliqueFound)
        ));

        let clique_leaf = CoverNode::leaf(
            domain.clone(),
            WitnessTag::NoThirdBasis6Clique,
            leaf_margin,
            CertWitness::ThirdBasis6Clique {
                label_count: 6,
                ray_cover_leaf_count: 1,
                labels: labels_6,
                ortho_edges,
            },
        );
        let clique_cert = ExactCoverTreeV1::build(domain, min_margin, clique_leaf).unwrap();
        assert!(matches!(
            verify_cover_tree(&clique_cert),
            Err(CoverError::ThirdBasis6CliqueFound)
        ));
    }

    #[test]
    fn negative_control_non_canonical_rationals_fail() {
        let non_canonical_cases = [
            ("2", "4", true),
            ("0", "2", false),
            ("01", "2", true),
            ("-0", "1", false),
            ("+1", "2", true),
        ];

        for (num_s, den_s, is_pos) in non_canonical_cases {
            let mut cert = build_valid_2d_cover();
            cert.min_margin = ExactRat {
                num: num_s.to_string(),
                den: den_s.to_string(),
            };
            assert!(matches!(
                cert.compute_manifest_sha256(),
                Err(CoverError::NonCanonicalRational { .. })
            ));
            assert!(matches!(
                verify_cover_tree(&cert),
                Err(CoverError::NonCanonicalRational { .. })
            ));

            let mut cert_dom = build_valid_2d_cover();
            if is_pos {
                cert_dom.domain[0].hi_num = num_s.to_string();
                cert_dom.domain[0].hi_den = den_s.to_string();
            } else {
                cert_dom.domain[0].lo_num = num_s.to_string();
                cert_dom.domain[0].lo_den = den_s.to_string();
            }
            assert!(matches!(
                cert_dom.compute_manifest_sha256(),
                Err(CoverError::NonCanonicalRational { .. })
            ));
            assert!(matches!(
                verify_cover_tree(&cert_dom),
                Err(CoverError::NonCanonicalRational { .. })
            ));

            let mut cert_cut = build_valid_2d_cover();
            if let CoverNode::Split {
                ref mut cut_num,
                ref mut cut_den,
                ..
            } = cert_cut.tree
            {
                *cut_num = num_s.to_string();
                *cut_den = den_s.to_string();
            }
            assert!(matches!(
                cert_cut.compute_manifest_sha256(),
                Err(CoverError::NonCanonicalRational { .. })
            ));
            assert!(matches!(
                verify_cover_tree(&cert_cut),
                Err(CoverError::NonCanonicalRational { .. })
            ));

            let mut cert_leaf = build_valid_2d_cover();
            if let CoverNode::Split { ref mut right, .. } = cert_leaf.tree {
                if let CoverNode::Leaf { ref mut margin, .. } = **right {
                    *margin = ExactRat {
                        num: num_s.to_string(),
                        den: den_s.to_string(),
                    };
                }
            }
            assert!(matches!(
                cert_leaf.compute_manifest_sha256(),
                Err(CoverError::NonCanonicalRational { .. })
            ));
            assert!(matches!(
                verify_cover_tree(&cert_leaf),
                Err(CoverError::NonCanonicalRational { .. })
            ));

            let mut cert_lbl = build_valid_2d_cover();
            if let CoverNode::Split { ref mut left, .. } = cert_lbl.tree {
                if let CoverNode::Leaf {
                    witness: CertWitness::Bipartite6Clique { ref mut labels, .. },
                    ..
                } = **left
                {
                    if is_pos {
                        labels[0].bounds[0].hi_num = num_s.to_string();
                        labels[0].bounds[0].hi_den = den_s.to_string();
                    } else {
                        labels[0].bounds[0].lo_num = num_s.to_string();
                        labels[0].bounds[0].lo_den = den_s.to_string();
                    }
                }
            }
            assert!(matches!(
                cert_lbl.compute_manifest_sha256(),
                Err(CoverError::NonCanonicalRational { .. })
            ));
            assert!(matches!(
                verify_cover_tree(&cert_lbl),
                Err(CoverError::NonCanonicalRational { .. })
            ));
        }

        let mut bad_label = small_5d_label(0, 1);
        bad_label.bounds[0].hi_num = "2".to_string();
        bad_label.bounds[0].hi_den = "4".to_string();
        assert!(!bad_label.bounds[0].is_canonical());
        assert!(matches!(
            verify_bipartite_6_clique_exclusion(&[bad_label.clone()], &[], &[]),
            Err(CoverError::NonCanonicalRational { .. })
        ));
        assert!(matches!(
            verify_third_basis_6_clique_exclusion(&[bad_label], &[]),
            Err(CoverError::NonCanonicalRational { .. })
        ));
    }
    #[test]
    fn triangle_exterior_replay_positive_and_forged_negative_controls() {
        // Forged TriangleExterior overlapping Omega_FT:
        // [-1/12, -1/24] x [0, 1/12] satisfies a1 + b0 = -1/24 < 0 (false positive for unsound rule),
        // yet contains (-1/24, 1/12) in Omega_FT and has a1 + b1 = +1/24 > 0, b0 - a1 = 1/24 < 1/6, a0 = -1/12 < 0.
        let forged_domain = vec![iv(-1, 12, -1, 24), iv(0, 1, 1, 12)];
        let min_margin = ExactRat::from_i64(1, 1000).unwrap();
        let forged_leaf = CoverNode::leaf(
            forged_domain.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 24).unwrap(),
            CertWitness::ResidualBound {
                summary: "forged exterior using unsound a1 + b0 < 0".to_string(),
            },
        );
        let forged_cert =
            ExactCoverTreeV1::build(forged_domain, min_margin.clone(), forged_leaf).unwrap();
        assert!(matches!(
            verify_cover_tree(&forged_cert),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::TriangleExterior,
                ..
            })
        ));

        // Strictly exterior box [-1/12, -1/24] x [0, 1/48] has -(a1 + b1) = 1/48 > 0:
        // passes with margin = 1/48, fails closed if claimed margin = 1/24 > 1/48.
        let valid_domain = vec![iv(-1, 12, -1, 24), iv(0, 1, 1, 48)];
        let valid_leaf = CoverNode::leaf(
            valid_domain.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 48).unwrap(),
            CertWitness::ResidualBound {
                summary: "a1 + b1 <= -1/48".to_string(),
            },
        );
        let valid_cert =
            ExactCoverTreeV1::build(valid_domain.clone(), min_margin.clone(), valid_leaf).unwrap();
        assert!(verify_cover_tree(&valid_cert).is_ok());

        // Replay must reject a positive collar too small for the advertised target.
        let target = crate::n6_cover::dita_torus_global::default_eps_target();
        assert!(matches!(
            crate::n6_cover::dita_torus_global::verify_dita_torus_tile_slice(&valid_cert, &target),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::QuartetBipartiteCliqueExclusion,
                ..
            })
        ));

        let mut malformed = valid_cert.clone();
        malformed.tree = CoverNode::split(
            2,
            &BigRational::zero(),
            valid_cert.tree.clone(),
            valid_cert.tree.clone(),
        );
        assert!(crate::n6_cover::dita_torus_global::extract_lean_slice(&malformed).is_err());

        let overclaimed_leaf = CoverNode::leaf(
            valid_domain.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 24).unwrap(),
            CertWitness::ResidualBound {
                summary: "overclaimed margin 1/24 > 1/48".to_string(),
            },
        );
        let overclaimed_cert =
            ExactCoverTreeV1::build(valid_domain, min_margin.clone(), overclaimed_leaf).unwrap();
        assert!(matches!(
            verify_cover_tree(&overclaimed_cert),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::TriangleExterior,
                ..
            })
        ));

        // Second condition: b0 - a1 - 1/6 >= margin, e.g. [-1/12, -1/24] x [7/48, 1/6]:
        // b0 - a1 = 7/48 + 1/24 = 9/48 = 3/16; 3/16 - 1/6 = 1/48.
        let upper_domain = vec![iv(-1, 12, -1, 24), iv(7, 48, 1, 6)];
        let upper_leaf = CoverNode::leaf(
            upper_domain.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 48).unwrap(),
            CertWitness::ResidualBound {
                summary: "b0 - a1 - 1/6 >= 1/48".to_string(),
            },
        );
        let upper_cert =
            ExactCoverTreeV1::build(upper_domain, min_margin.clone(), upper_leaf).unwrap();
        assert!(verify_cover_tree(&upper_cert).is_ok());

        // 1D box tagged TriangleExterior must fail closed
        let dim1_domain = vec![iv(1, 4, 1, 2)];
        let dim1_leaf = CoverNode::leaf(
            dim1_domain.clone(),
            WitnessTag::TriangleExterior,
            ExactRat::from_i64(1, 4).unwrap(),
            CertWitness::ResidualBound {
                summary: "wrong dim".to_string(),
            },
        );
        let dim1_cert = ExactCoverTreeV1::build(dim1_domain, min_margin, dim1_leaf).unwrap();
        assert!(matches!(
            verify_cover_tree(&dim1_cert),
            Err(CoverError::InvalidWitness {
                tag: WitnessTag::TriangleExterior,
                ..
            })
        ));
    }
}
